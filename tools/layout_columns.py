#!/usr/bin/env python3
"""Arrange a readable .sb3 into a rectangle of vertical columns.

GoboScript lays top-level scripts out in one very tall column (x = 0).
That is compact but unreadable in the Scratch editor.  This tool keeps each
script's existing vertical extent (the y spacing from the compiler) and
reflows the scripts left-to-right, top-to-bottom into a balanced grid.

The scripts themselves are not modified: only x/y on top-level blocks move.
"""
import json
import math
import os
import sys
import tempfile
import zipfile


def layout_target(target, column_width):
    blocks = target.get("blocks") or {}
    roots = []
    for bid, block in blocks.items():
        if not isinstance(block, dict) or block.get("topLevel") is not True:
            continue
        y = block.get("y")
        x = block.get("x")
        if isinstance(y, (int, float)) and math.isfinite(y):
            roots.append((float(y), float(x) if isinstance(x, (int, float)) and math.isfinite(x) else 0.0, bid))
    if len(roots) <= 1:
        return 0, 0
    roots.sort()
    heights = []
    for i in range(len(roots) - 1):
        gap = roots[i + 1][0] - roots[i][0]
        heights.append(gap if gap > 0 else 64.0)
    if heights:
        ordered = sorted(heights)
        heights.append(ordered[len(ordered) // 2])
    else:
        heights.append(64.0)

    total = sum(heights)
    ncols = max(1, int(round(math.sqrt(total / float(column_width)))))
    target_height = total / float(ncols)
    col = 0
    used = 0.0
    cursor = 0.0
    for (y, x, bid), height in zip(roots, heights):
        if used > 0 and used + height > target_height:
            col += 1
            used = 0.0
            cursor = 0.0
        block = blocks[bid]
        block["x"] = int(col * column_width)
        block["y"] = int(round(cursor))
        used += height
        cursor += height
    return len(roots), col + 1


def layout_project(project, column_width):
    for target in project.get("targets", []):
        count, columns = layout_target(target, column_width)
        if columns:
            print("layout_columns: %s: %d scripts -> %d columns" % (target.get("name", "?"), count, columns))


def rewrite_sb3(path, project):
    tmp_fd, tmp_path = tempfile.mkstemp(suffix=".sb3", dir=os.path.dirname(os.path.abspath(path)) or ".")
    os.close(tmp_fd)
    try:
        with zipfile.ZipFile(path, "r") as zin, zipfile.ZipFile(tmp_path, "w") as zout:
            for info in zin.infolist():
                data = zin.read(info.filename)
                if info.filename == "project.json":
                    data = json.dumps(project, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
                zout.writestr(info, data)
        os.replace(tmp_path, path)
    finally:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)


def main(argv):
    if not argv:
        print("usage: layout_columns.py [--column-width N] <in.sb3>", file=sys.stderr)
        return 2
    column_width = 1600
    path = None
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg == "--column-width":
            i += 1
            if i >= len(argv):
                print("layout_columns.py: --column-width needs a value", file=sys.stderr)
                return 2
            column_width = int(argv[i])
        elif arg.startswith("-"):
            print("layout_columns.py: unknown option %s" % arg, file=sys.stderr)
            return 2
        else:
            path = arg
        i += 1
    if path is None:
        print("layout_columns.py: no input .sb3", file=sys.stderr)
        return 2
    with zipfile.ZipFile(path, "r") as zin:
        project = json.loads(zin.read("project.json").decode("utf-8"))
    layout_project(project, column_width)
    rewrite_sb3(path, project)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
