#!/usr/bin/env python3
"""shrink_sb3.py - lossless project.json post-processing for symSC.

What it does (no behaviour change):
  * renames internal block ids to short b0, b1, ... (unique across targets)
  * drops block fields that equal the Scratch default:
      topLevel=false, shadow=false, next=null, inputs={}, fields={}
  * minifies the JSON separators
  * recompresses the .sb3

Variable/list ids are intentionally NOT renamed: Goboscript stores them by
name and the runtime resolves some references by name.

Usage:
  python3 tools/shrink_sb3.py [--keep-defaults] [--store-project] [--drop-twconfig] <in.sb3> [out.sb3]
  (out defaults to in, i.e. in-place)
"""
import json
import os
import sys
import tempfile
import zipfile

DIGITS = "0123456789abcdefghijklmnopqrstuvwxyz"


def short(n):
    if n == 0:
        return "b0"
    s = ""
    while n:
        s = DIGITS[n % 36] + s
        n //= 36
    return "b" + s


def shrink(project, keep_defaults, keep_twconfig=False):
    counter = [0]

    def new_id(_old):
        v = short(counter[0])
        counter[0] += 1
        return v

    for target in project.get("targets", []):
        # Goboscript imports PNG costumes without metadata; Scratch then
        # assumes bitmapResolution=2.  Write it explicitly so a 960x720
        # backdrop is displayed as 480x360 on every player.
        for costume in target.get("costumes", []):
            if costume.get("dataFormat") == "png" and "bitmapResolution" not in costume:
                # The asset files are authored at 2x (960x720 backdrop,
                # 560x464 palette), matching Scratch's standard bitmap scale.
                costume["bitmapResolution"] = 2
        blocks = target.get("blocks", {})
        bmap = {}
        for old in blocks:
            bmap[old] = new_id(old)

        newblocks = {}
        for old, block in blocks.items():
            if isinstance(block, list):
                newblocks[bmap[old]] = list(block)
                continue
            if not isinstance(block, dict):
                newblocks[bmap[old]] = block
                continue
            nb = dict(block)
            if isinstance(nb.get("next"), str):
                nb["next"] = bmap.get(nb["next"], None)
            if isinstance(nb.get("parent"), str):
                nb["parent"] = bmap.get(nb["parent"], None)

            inputs = nb.get("inputs")
            if isinstance(inputs, dict):
                cleaned = {}
                for name, value in inputs.items():
                    if isinstance(value, list) and len(value) >= 2:
                        value = list(value)
                        if isinstance(value[1], str) and value[1] in bmap:
                            value[1] = bmap[value[1]]
                        if len(value) >= 3 and isinstance(value[2], str) and value[2] in bmap:
                            value[2] = bmap[value[2]]
                    cleaned[name] = value
                nb["inputs"] = cleaned

            if not keep_defaults:
                if nb.get("topLevel") is False:
                    nb.pop("topLevel", None)
                if nb.get("shadow") is False:
                    nb.pop("shadow", None)
                if nb.get("next") is None:
                    nb.pop("next", None)
                if nb.get("inputs") == {}:
                    nb.pop("inputs", None)
                if nb.get("fields") == {}:
                    nb.pop("fields", None)

            newblocks[bmap[old]] = nb
        # Scratch VM's getProcedureParamNamesIdsAndDefaults() and
        # getProcedureDefinition() linearly scan this object.
        # Put procedures_prototype first (by call_count descending), then
        # procedures_definition (by call_count descending), then all other blocks.
        proto_code = {}
        def_proto = {}
        call_count = {}
        for bid, nb in newblocks.items():
            if not isinstance(nb, dict):
                continue
            op = nb.get("opcode")
            if op == "procedures_prototype":
                proto_code[bid] = (nb.get("mutation") or {}).get("proccode", "")
            elif op == "procedures_definition":
                inp = (nb.get("inputs") or {}).get("custom_block")
                if isinstance(inp, list) and len(inp) >= 2:
                    def_proto[bid] = inp[1]
            elif op == "procedures_call":
                code = (nb.get("mutation") or {}).get("proccode", "")
                call_count[code] = call_count.get(code, 0) + 1
        protos = [b for b, nb in newblocks.items() if isinstance(nb, dict) and nb.get("opcode") == "procedures_prototype"]
        defs = [b for b, nb in newblocks.items() if isinstance(nb, dict) and nb.get("opcode") == "procedures_definition"]
        protos.sort(key=lambda b: -call_count.get(proto_code.get(b, ""), 0))
        defs.sort(key=lambda b: -call_count.get(proto_code.get(def_proto.get(b, ""), ""), 0))
        ordered = {}
        for bid in protos:
            ordered[bid] = newblocks[bid]
        for bid in defs:
            ordered[bid] = newblocks[bid]
        for bid, nb in newblocks.items():
            op = nb.get("opcode") if isinstance(nb, dict) else None
            if op != "procedures_definition" and op != "procedures_prototype":
                ordered[bid] = nb
        target["blocks"] = ordered

        comments = target.get("comments", {})
        if not keep_twconfig:
            for cid in list(comments.keys()):
                if comments[cid].get("text", "").rstrip().endswith("_twconfig_"):
                    del comments[cid]
        for comment in comments.values():
            if isinstance(comment.get("blockId"), str):
                comment["blockId"] = bmap.get(comment["blockId"], None)

    return json.dumps(project, ensure_ascii=False, separators=(",", ":"))


def main(argv):
    keep_defaults = "--keep-defaults" in argv
    store_project = "--store-project" in argv
    # TurboWarp's _twconfig_ comment is kept by default; use --drop-twconfig to remove it.
    keep_twconfig = "--drop-twconfig" not in argv
    args = [a for a in argv[1:] if not a.startswith("--")]
    if not args:
        print(__doc__, file=sys.stderr)
        return 2
    src = args[0]
    dst = args[1] if len(args) > 1 else src

    with zipfile.ZipFile(src) as zin:
        entries = [(info.filename, zin.read(info.filename)) for info in zin.infolist()]

    project = None
    out_entries = []
    old_json = new_json = 0
    for name, data in entries:
        if name == "project.json":
            old_json = len(data)
            project = json.loads(data)
            data = shrink(project, keep_defaults, keep_twconfig).encode("utf-8")
            new_json = len(data)
        out_entries.append((name, data))

    if project is None:
        print("shrink_sb3: no project.json", file=sys.stderr)
        return 1

    src_size = os.path.getsize(src)
    fd, tmp = tempfile.mkstemp(suffix=".sb3", dir=os.path.dirname(os.path.abspath(dst)) or ".")
    os.close(fd)
    try:
        with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as zout:
            for name, data in out_entries:
                if store_project and name == "project.json":
                    zout.writestr(name, data, compress_type=zipfile.ZIP_STORED)
                else:
                    zout.writestr(name, data)
        os.replace(tmp, dst)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)

    print("shrink_sb3: project.json %d -> %d (-%.1f%%), sb3 %d -> %d" % (
        old_json, new_json, 100.0 * (old_json - new_json) / max(old_json, 1),
        src_size, os.path.getsize(dst)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
