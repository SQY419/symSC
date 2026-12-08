#!/usr/bin/env python3
"""Print Scratch block statistics for a compiled .sb3.

Usage:
  python3 tools/blocks.py symSC.sb3 [--top 25] [--target main]

The count follows `next` chains and block-valued inputs, starting from every
top-level script.  Literal inputs are never followed, even when their text
happens to equal a block id.
"""
import argparse
import collections
import json
import sys
import zipfile


def input_refs(value):
    """Return block ids referenced by one Scratch input array."""
    if not isinstance(value, list) or len(value) < 2:
        return []
    if value[0] not in (2, 3):  # 1 = literal, 12/13 = variable/list reporter
        return []
    ref = value[1]
    if isinstance(ref, str):
        return [ref]
    if isinstance(ref, list):
        return [x for x in ref if isinstance(x, str)]
    return []


def count_script(blocks, start):
    seen = set()
    stack = [start]
    ops = collections.Counter()
    while stack:
        bid = stack.pop()
        if bid in seen or bid not in blocks:
            continue
        seen.add(bid)
        block = blocks[bid]
        if not isinstance(block, dict):
            continue
        ops[block.get("opcode")] += 1
        nxt = block.get("next")
        if nxt and isinstance(blocks.get(nxt), dict):
            if blocks[nxt].get("opcode") != "procedures_definition":
                stack.append(nxt)
        for value in (block.get("inputs") or {}).values():
            for ref in input_refs(value):
                child = blocks.get(ref)
                if isinstance(child, dict) and child.get("opcode") != "procedures_definition":
                    stack.append(ref)
    return sum(ops.values()), ops


def script_label(blocks, root):
    if root.get("opcode") == "procedures_definition":
        proto = blocks.get((root.get("inputs") or {}).get("custom_block", [None, None])[1])
        if isinstance(proto, dict):
            code = (proto.get("mutation") or {}).get("proccode")
            if code:
                return code
    return root.get("opcode", "?")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("sb3")
    ap.add_argument("--top", type=int, default=25)
    ap.add_argument("--target", default=None, help="only this sprite/stage")
    args = ap.parse_args()

    with zipfile.ZipFile(args.sb3) as zf:
        project = json.loads(zf.read("project.json").decode("utf-8"))

    grand = 0
    for target in project["targets"]:
        name = target.get("name", "?")
        blocks = target.get("blocks") or {}
        count = sum(1 for b in blocks.values() if isinstance(b, dict))
        grand += count
        if args.target and name != args.target:
            continue
        print(f"{name}: {count} blocks")
        rows = []
        for bid, block in blocks.items():
            if isinstance(block, dict) and block.get("topLevel"):
                n, ops = count_script(blocks, bid)
                rows.append((n, script_label(blocks, block), ops))
        rows.sort(reverse=True)
        for n, label, ops in rows[: args.top]:
            print(f"  {n:5d}  {label}")
        if rows:
            print(f"  top {len(rows[:args.top])} subtotal: "
                  f"{sum(n for n, _, _ in rows[:args.top])} / {count}")
    print(f"total: {grand} blocks")


if __name__ == "__main__":
    sys.exit(main())
