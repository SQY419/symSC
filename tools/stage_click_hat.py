#!/usr/bin/env python3
"""Turn the stage's click hat into Scratch's real "when stage clicked" block.

goboscript has no dedicated stage-clicked hat: `onclick` in stage.gs compiles
to event_whenthisspriteclicked, which Scratch labels "when this sprite
clicked".  The runtime fires both opcodes for a stage click, but the block
should look right in the editor too, so rewrite the stage target's click hats
to event_whenstageclicked.

Usage: python3 tools/stage_click_hat.py symSC.sb3
"""
import json
import os
import sys
import tempfile
import zipfile

OLD = "event_whenthisspriteclicked"
NEW = "event_whenstageclicked"


def main():
    if len(sys.argv) < 2:
        sys.stderr.write("usage: stage_click_hat.py <file.sb3>\n")
        return 1
    path = sys.argv[1]
    with zipfile.ZipFile(path) as zf:
        entries = [(info, zf.read(info.filename)) for info in zf.infolist()]

    hits = 0
    out = []
    for info, data in entries:
        if info.filename == "project.json":
            project = json.loads(data.decode("utf-8"))
            for target in project.get("targets", []):
                if not target.get("isStage"):
                    continue
                for block in target.get("blocks", {}).values():
                    if isinstance(block, dict) and block.get("opcode") == OLD:
                        block["opcode"] = NEW
                        hits += 1
            data = json.dumps(project, ensure_ascii=False,
                              separators=(",", ":")).encode("utf-8")
        out.append((info, data))

    fd, tmp = tempfile.mkstemp(suffix=".sb3", dir=os.path.dirname(os.path.abspath(path)) or ".")
    os.close(fd)
    try:
        with zipfile.ZipFile(tmp, "w", compression=zipfile.ZIP_DEFLATED) as zf:
            for info, data in out:
                zf.writestr(info, data)
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)
    print("stage click hat: rewrote %d block(s)" % hits)
    return 0


if __name__ == "__main__":
    sys.exit(main())
