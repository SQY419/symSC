#!/usr/bin/env python3
"""shrink_sb3.py 2.0 - lossless project.json post-processing & optimizer for symSC.

Passes:
  * Pass 1 (disabled by --no-peephole):
      - Strip obscured literal input shadows [3, expr, [4..10, ...]] -> [2, expr]
        (strictly preserves real block shadow references like [3, expr, "blockId"]
        and keeps mutation.tagName/children required by scratch-vm's mutationToXML)
      - Remove x/y on non-topLevel blocks
  * Pass 2 (disabled by --no-peephole):
      - Peephole copy-inlining for single-write/single-read @NNN compiler temps
        into the immediately following non-loop next statement
  * Pass 3 (disabled by --no-peephole or --no-mangle):
      - Call-graph transitive closure reach[p] + concurrent Hat reachability
        closure hat_reach[h]; greedy interference-graph coloring (by degree
        descending) to coalesce non-recursive single-proc locals & @NNN temps
        that never share across independent Hats; GC zero-ref dead vars/lists
  * Pass 4 (disabled by --no-mangle):
      - Frequency-ordered Huffman base-62 short naming for private variables,
        private lists, procedure proccodes and parameter names/ids (exempting
        all Stage vars/lists and external UI/test whitelist)
  * Always:
      - Rename internal block ids to short b0, b1, ... (unique across targets)
      - Drop default block keys unless --keep-defaults is set
      - Maintain strict block order invariant: protos (desc) < defs (desc) < others
      - Minify JSON and recompress .sb3 (optional zopfli, fallback zlib-9)

Usage:
  python3 tools/shrink_sb3.py [--keep-defaults] [--store-project]
      [--drop-twconfig] [--no-mangle] [--no-peephole] <in.sb3> [out.sb3]
"""
import collections
import json
import os
import re
import sys
import tempfile
import zipfile
import zlib

DIGITS = "0123456789abcdefghijklmnopqrstuvwxyz"
B52 = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
B62 = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
B32_ID = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"

PROTECTED_EXACT = frozenset({
    "cas_result", "err", "pr_out", "rt_err", "tex_error",
    "stex_expr", "restex_debug", "node_count", "vm_steps",
    "results", "history", "err_zh", "err_en", "err_fn",
    "cases", "finished", "bench",
})
PROTECTED_PREFIXES = ("ui_", "term_")

INLINE_TARGET_STMTS = frozenset({
    "data_setvariableto",
    "data_changevariableby",
    "data_replaceitemoflist",
    "data_addtolist",
    "data_deleteoflist",
    "data_insertatlist",
    "procedures_call",
    "control_if",
    "control_if_else",
})

LIST_WRITE_OPS = frozenset({
    "data_addtolist",
    "data_deleteoflist",
    "data_deletealloflist",
    "data_insertatlist",
    "data_replaceitemoflist",
})

PASSTHROUGH_STMTS = frozenset({
    "data_setvariableto",
    "data_changevariableby",
    "data_addtolist",
    "data_deleteoflist",
    "data_deletealloflist",
    "data_insertatlist",
    "data_replaceitemoflist",
    "procedures_call",
})

YIELD_OPCODES = frozenset({
    "event_broadcast",
    "event_broadcastandwait",
    "control_wait",
    "control_wait_until",
    "sensing_askandwait",
})

CROSS_WARP_FORBIDDEN_OPCODES = YIELD_OPCODES | frozenset({
    "control_repeat",
    "control_repeat_until",
    "control_forever",
    "procedures_call",
})

BOOL_REPORTER_OPCODES = frozenset({
    "argument_reporter_boolean",
    "data_listcontainsitem",
    "operator_equals",
    "operator_gt",
    "operator_lt",
    "operator_and",
    "operator_or",
    "operator_not",
    "operator_contains",
})

PURE_REPORTER_OPCODES = frozenset({
    "argument_reporter_string_number",
    "argument_reporter_boolean",
    "data_itemoflist",
    "data_itemnumoflist",
    "data_lengthoflist",
    "data_listcontainsitem",
    "operator_add",
    "operator_subtract",
    "operator_multiply",
    "operator_divide",
    "operator_mod",
    "operator_round",
    "operator_mathop",
    "operator_equals",
    "operator_gt",
    "operator_lt",
    "operator_and",
    "operator_or",
    "operator_not",
    "operator_join",
    "operator_letter_of",
    "operator_length",
    "operator_contains",
})

PLACEHOLDER_RE = re.compile(r"%[sb]")


def short(n):
    if n == 0:
        return "b0"
    s = ""
    while n:
        s = DIGITS[n % 36] + s
        n //= 36
    return "b" + s


def short_id32(n):
    """Low-entropy non-digit-leading base-32 ID for DFS-ordered blocks (never hoisted by V8)."""
    m = len(B32_ID)
    if n < m:
        return B32_ID[n]
    n -= m
    k = 1
    cap = m * m
    while n >= cap:
        n -= cap
        k += 1
        cap *= m
    chars = []
    for _ in range(k):
        chars.append(B32_ID[n % m])
        n //= m
    chars.append(B32_ID[n])
    return "".join(reversed(chars))


def short_alpha(n):
    """Non-integer-key base-52/62 ID: first char always a-zA-Z (never hoisted by JS V8)."""
    if n < 52:
        return B52[n]
    n -= 52
    if n < 52 * 62:
        return B52[n // 62] + B62[n % 62]
    n -= 52 * 62
    if n < 52 * 62 * 62:
        return B52[n // 3844] + B62[(n // 62) % 62] + B62[n % 62]
    n -= 52 * 62 * 62
    return B52[(n // 238328) % 52] + B62[(n // 3844) % 62] + B62[(n // 62) % 62] + B62[n % 62]


def short62(n):
    """Bijective base-62 identifier: 0..61 -> 1 char, 62..3905 -> 2 chars."""
    s = ""
    n += 1
    while n > 0:
        n -= 1
        s = B62[n % 62] + s
        n //= 62
    return s


def is_protected(name, stage_names):
    if name in stage_names or name in PROTECTED_EXACT:
        return True
    return any(name.startswith(p) for p in PROTECTED_PREFIXES)


def collect_stage_names(project):
    names = set()
    for target in project.get("targets", []):
        if target.get("isStage"):
            for vid, v in target.get("variables", {}).items():
                names.add(vid)
                if isinstance(v, list) and v:
                    names.add(v[0])
            for lid, lst in target.get("lists", {}).items():
                names.add(lid)
                if isinstance(lst, list) and lst:
                    names.add(lst[0])
    return names


def pass1_strip_shadows_and_meta(project, no_mangle=False):
    """Pass 1: strip obscured literal input shadows, redundant mutation meta,
    prototype argument shadow blocks, and block x/y coordinates (preserving
    topLevel x/y only when no_mangle=True).

    Strictly preserves argumentnames/argumentids/argumentdefaults/proccode/warp
    on procedures_prototype (required by scratch-vm's loadProject & procedure calls).
    """
    for target in project.get("targets", []):
        blocks = target.get("blocks", {})
        ext_refs = collections.Counter()
        for bid, b in blocks.items():
            if not isinstance(b, dict):
                continue
            nxt = b.get("next")
            if isinstance(nxt, str):
                ext_refs[nxt] += 1
            for iv in (b.get("inputs") or {}).values():
                if isinstance(iv, list):
                    for item in iv[1:]:
                        if isinstance(item, str):
                            ext_refs[item] += 1

        # Remove prototype-only argument_reporter_* shadow blocks & empty inputs
        to_delete = []
        for bid, block in blocks.items():
            if not isinstance(block, dict):
                continue
            if block.get("opcode") == "procedures_prototype":
                inputs = block.get("inputs")
                if isinstance(inputs, dict):
                    for key, val in list(inputs.items()):
                        if isinstance(val, list) and len(val) >= 2 and isinstance(val[1], str):
                            cid = val[1]
                            cb = blocks.get(cid)
                            if (
                                isinstance(cb, dict)
                                and cb.get("opcode") in ("argument_reporter_string_number", "argument_reporter_boolean")
                                and cb.get("parent") == bid
                                and ext_refs.get(cid, 0) == 1
                            ):
                                to_delete.append(cid)
                                del inputs[key]
                    if not inputs:
                        block.pop("inputs", None)
        for cid in to_delete:
            blocks.pop(cid, None)

        for block in blocks.values():
            if not isinstance(block, dict):
                continue
            inputs = block.get("inputs")
            if isinstance(inputs, dict):
                for key, val in list(inputs.items()):
                    if (
                        isinstance(val, list)
                        and len(val) >= 3
                        and val[0] == 3
                        and val[1] is not None
                        and isinstance(val[2], list)
                        and len(val[2]) >= 1
                        and isinstance(val[2][0], (int, float))
                        and 4 <= val[2][0] <= 10
                    ):
                        inputs[key] = [2, val[1]]
            mut = block.get("mutation")
            if isinstance(mut, dict):
                if block.get("opcode") == "procedures_call":
                    mut.pop("warp", None)
            if not no_mangle or block.get("topLevel") is not True:
                block.pop("x", None)
                block.pop("y", None)


def _is_pure_expr(expr, blocks, forbidden_var):
    """Return True if expr (blockId or primitive list) is pure and avoids forbidden_var."""
    if isinstance(expr, list):
        if len(expr) >= 2 and expr[0] == 12 and expr[1] == forbidden_var:
            return False
        return True
    if not isinstance(expr, str):
        return False
    stack = [expr]
    seen = set()
    while stack:
        cid = stack.pop()
        if cid in seen:
            continue
        seen.add(cid)
        cb = blocks.get(cid)
        if not isinstance(cb, dict):
            return False
        if cb.get("opcode") not in PURE_REPORTER_OPCODES:
            return False
        if cb.get("next") is not None:
            return False
        for iv in (cb.get("inputs") or {}).values():
            if not isinstance(iv, list):
                return False
            for item in iv[1:]:
                if isinstance(item, str):
                    stack.append(item)
                elif isinstance(item, list):
                    if len(item) >= 2 and item[0] == 12 and item[1] == forbidden_var:
                        return False
    return True


def _collect_expr_ids(expr, blocks):
    if not isinstance(expr, str):
        return set()
    stack = [expr]
    seen = set()
    while stack:
        cid = stack.pop()
        if cid in seen or cid not in blocks:
            continue
        seen.add(cid)
        cb = blocks[cid]
        if not isinstance(cb, dict):
            continue
        for iv in (cb.get("inputs") or {}).values():
            if isinstance(iv, list):
                for item in iv[1:]:
                    if isinstance(item, str):
                        stack.append(item)
    return seen


def _stmt_inputs_pure(stmt_id, blocks):
    """Verify all non-substack inputs of stmt_id are pure reporter trees."""
    sb = blocks.get(stmt_id)
    if not isinstance(sb, dict):
        return False
    for iname, iv in (sb.get("inputs") or {}).items():
        if iname in ("SUBSTACK", "SUBSTACK2"):
            continue
        if not isinstance(iv, list):
            return False
        for item in iv[1:]:
            if isinstance(item, str):
                if not _is_pure_expr(item, blocks, None):
                    return False
    return True


def _find_slot_in_parent(child_id, parent_block):
    for iname, iv in (parent_block.get("inputs") or {}).items():
        if isinstance(iv, list) and len(iv) >= 2 and iv[1] == child_id:
            return iname
    return None


def _path_to_next_stmt(rbid, r_iname, nxt_id, blocks):
    """Verify rbid lies inside a direct value input tree of nxt_id (no substack/next hops)."""
    if rbid == nxt_id:
        if r_iname in ("SUBSTACK", "SUBSTACK2"):
            return None
        return r_iname
    cur = rbid
    visited = set()
    while cur != nxt_id:
        if cur in visited:
            return None
        visited.add(cur)
        cb = blocks.get(cur)
        if not isinstance(cb, dict):
            return None
        pid = cb.get("parent")
        if not isinstance(pid, str) or pid not in blocks:
            return None
        pb = blocks[pid]
        if not isinstance(pb, dict) or pb.get("next") == cur:
            return None
        slot = _find_slot_in_parent(cur, pb)
        if slot is None or slot in ("SUBSTACK", "SUBSTACK2"):
            return None
        if pid == nxt_id:
            return slot
        cur = pid
    return None


def _collect_expr_reads(expr, blocks):
    """Collect (var_names, list_names) read by pure expression `expr`."""
    rvars = set()
    rlists = set()
    if isinstance(expr, list):
        if len(expr) >= 2:
            if expr[0] == 12:
                rvars.add(expr[1])
            elif expr[0] == 13:
                rlists.add(expr[1])
        return rvars, rlists
    if not isinstance(expr, str):
        return rvars, rlists
    stack = [expr]
    seen = set()
    while stack:
        cid = stack.pop()
        if cid in seen or cid not in blocks:
            continue
        seen.add(cid)
        cb = blocks[cid]
        if not isinstance(cb, dict):
            continue
        flds = cb.get("fields") or {}
        if "VARIABLE" in flds and isinstance(flds["VARIABLE"], list) and flds["VARIABLE"]:
            rvars.add(flds["VARIABLE"][0])
        if "LIST" in flds and isinstance(flds["LIST"], list) and flds["LIST"]:
            rlists.add(flds["LIST"][0])
        for iv in (cb.get("inputs") or {}).values():
            if isinstance(iv, list):
                for item in iv[1:]:
                    if isinstance(item, str):
                        stack.append(item)
                    elif isinstance(item, list) and len(item) >= 2:
                        if item[0] == 12:
                            rvars.add(item[1])
                        elif item[0] == 13:
                            rlists.add(item[1])
    return rvars, rlists


def _fold_double_not(blocks):
    """Collapse operator_not(operator_not(X)) -> X where boolean semantics are preserved."""
    for _ in range(8):
        ref_counts = collections.Counter()
        for b in blocks.values():
            if not isinstance(b, dict):
                continue
            nxt = b.get("next")
            if isinstance(nxt, str):
                ref_counts[nxt] += 1
            for iv in (b.get("inputs") or {}).values():
                if isinstance(iv, list):
                    for item in iv[1:]:
                        if isinstance(item, str):
                            ref_counts[item] += 1

        touched = set()
        folded = 0
        for b1_id in list(blocks.keys()):
            if b1_id in touched or b1_id not in blocks:
                continue
            b1 = blocks[b1_id]
            if not isinstance(b1, dict) or b1.get("opcode") != "operator_not":
                continue
            if ref_counts.get(b1_id, 0) != 1:
                continue
            p_id = b1.get("parent")
            if not isinstance(p_id, str) or p_id not in blocks or p_id in touched:
                continue
            pb = blocks[p_id]
            if not isinstance(pb, dict):
                continue
            pslot = _find_slot_in_parent(b1_id, pb)
            if pslot is None:
                continue

            iv1 = (b1.get("inputs") or {}).get("OPERAND")
            if not isinstance(iv1, list) or len(iv1) < 2 or not isinstance(iv1[1], str):
                continue
            b2_id = iv1[1]
            if b2_id in touched or b2_id not in blocks or b2_id == b1_id:
                continue
            b2 = blocks[b2_id]
            if not isinstance(b2, dict) or b2.get("opcode") != "operator_not":
                continue
            if ref_counts.get(b2_id, 0) != 1 or b2.get("parent") != b1_id:
                continue

            iv2 = (b2.get("inputs") or {}).get("OPERAND")
            if not isinstance(iv2, list) or len(iv2) < 2 or not isinstance(iv2[1], str):
                continue
            x_id = iv2[1]
            if x_id in touched or x_id not in blocks or x_id in (b1_id, b2_id, p_id):
                continue
            xb = blocks[x_id]
            if not isinstance(xb, dict):
                continue

            p_op = pb.get("opcode")
            in_bool_slot = (
                (p_op in ("control_if", "control_if_else", "control_repeat_until") and pslot == "CONDITION")
                or p_op in ("operator_and", "operator_or", "operator_not")
            )
            x_is_bool = xb.get("opcode") in BOOL_REPORTER_OPCODES
            if not (in_bool_slot or x_is_bool):
                continue

            old_pslot = list(pb["inputs"][pslot])
            old_pslot[1] = x_id
            pb["inputs"][pslot] = old_pslot
            xb["parent"] = p_id
            del blocks[b1_id]
            del blocks[b2_id]
            touched.update((p_id, b1_id, b2_id, x_id))
            folded += 1

        if folded == 0:
            break


def _walk_unit_writes(start_bid, blocks, skip_proto=True):
    """Collect (calls, var_refs, direct_var_writes, direct_list_writes) in a procedure/hat."""
    stack = [start_bid]
    seen = set()
    calls = set()
    var_refs = set()
    var_writes = set()
    list_writes = set()
    while stack:
        cid = stack.pop()
        if cid in seen or cid not in blocks:
            continue
        seen.add(cid)
        cb = blocks[cid]
        if not isinstance(cb, dict):
            continue
        op = cb.get("opcode")
        if skip_proto and op == "procedures_prototype":
            continue
        if op == "procedures_call":
            calls.add((cb.get("mutation") or {}).get("proccode", ""))
        flds = cb.get("fields") or {}
        if "VARIABLE" in flds and isinstance(flds["VARIABLE"], list) and flds["VARIABLE"]:
            vn = flds["VARIABLE"][0]
            var_refs.add(vn)
            if op in ("data_setvariableto", "data_changevariableby"):
                var_writes.add(vn)
        if "LIST" in flds and isinstance(flds["LIST"], list) and flds["LIST"]:
            ln = flds["LIST"][0]
            if op in LIST_WRITE_OPS:
                list_writes.add(ln)
        for iv in (cb.get("inputs") or {}).values():
            if isinstance(iv, list):
                for item in iv[1:]:
                    if isinstance(item, str):
                        stack.append(item)
                    elif isinstance(item, list) and len(item) >= 2 and item[0] == 12:
                        var_refs.add(item[1])
        if cb.get("next"):
            stack.append(cb["next"])
    return calls, var_refs, var_writes, list_writes


def _unit_has_yield(start_bid, blocks, skip_proto=True):
    """Return True if procedure/hat directly contains a frame-yielding/broadcast opcode."""
    stack = [start_bid]
    seen = set()
    while stack:
        cid = stack.pop()
        if cid in seen or cid not in blocks:
            continue
        seen.add(cid)
        cb = blocks[cid]
        if not isinstance(cb, dict):
            continue
        op = cb.get("opcode")
        if skip_proto and op == "procedures_prototype":
            continue
        if op in YIELD_OPCODES:
            return True
        for iv in (cb.get("inputs") or {}).values():
            if isinstance(iv, list):
                for item in iv[1:]:
                    if isinstance(item, str):
                        stack.append(item)
        if cb.get("next"):
            stack.append(cb["next"])
    return False


def _build_concurrent_hat_writes(hats, orphan_vars, blocks, reach, trans_write_vars):
    """Build concurrent Hat variable write sets for Pass 2 / Pass 2b copy barriers."""
    hat_vars = set(orphan_vars)
    proc_hats = collections.defaultdict(set)
    hat_trans_vw = {}
    all_hat_direct_vw = set()
    all_hat_trans_vw = set()
    for hid in hats:
        hcalls, hvrefs, hvw, _ = _walk_unit_writes(hid, blocks, skip_proto=False)
        hat_vars.update(hvrefs)
        dvw = set(hvw)
        all_hat_direct_vw |= dvw
        hr = set(hcalls)
        for q in list(hcalls):
            hr |= reach.get(q, set())
        for p in hr:
            proc_hats[p].add(hid)
        tvw = set(dvw)
        for q in hcalls:
            tvw |= trans_write_vars.get(q, set())
        hat_trans_vw[hid] = tvw
        all_hat_trans_vw |= tvw

    hat_other_vw = {}
    for h0 in hats:
        ovw = set(all_hat_direct_vw)
        for h in hats:
            if h != h0:
                ovw |= hat_trans_vw[h]
        hat_other_vw[h0] = ovw
    return hat_vars, proc_hats, hat_other_vw, all_hat_trans_vw


def pass2_inline_temps(project, stage_names):
    """Pass 2: double-not folding + call-graph-aware basic-block copy-inlining
    for single-write/single-read @NNN temps and non-recursive proc:locals."""
    for target in project.get("targets", []):
        if target.get("isStage"):
            continue
        blocks = target.get("blocks", {})
        variables = target.get("variables", {})
        comments = target.get("comments", {})

        _fold_double_not(blocks)

        # Build call graph & transitive write sets once (inlining never adds calls or writes)
        def_to_code = {}
        hats = []
        orphan_vars = set()
        for bid, b in blocks.items():
            if isinstance(b, list):
                if len(b) >= 2 and b[0] == 12:
                    orphan_vars.add(b[1])
                continue
            if not isinstance(b, dict):
                continue
            if b.get("parent") is None:
                if b.get("opcode") == "procedures_definition":
                    inp = (b.get("inputs") or {}).get("custom_block")
                    pid = inp[1] if isinstance(inp, list) and len(inp) >= 2 else None
                    if isinstance(pid, str) and pid in blocks:
                        code = (blocks[pid].get("mutation") or {}).get("proccode", "")
                        def_to_code[bid] = code
                else:
                    hats.append(bid)

        proc_calls = {}
        proc_vars = {}
        direct_vw = {}
        direct_lw = {}
        direct_yield = {}
        for did, code in def_to_code.items():
            calls, vrefs, vw, lw = _walk_unit_writes(did, blocks, skip_proto=True)
            proc_calls[code] = calls
            proc_vars[code] = vrefs
            direct_vw[code] = vw
            direct_lw[code] = lw
            direct_yield[code] = _unit_has_yield(did, blocks, skip_proto=True)

        all_procs = list(def_to_code.values())
        reach = {p: set(proc_calls.get(p, set())) for p in all_procs}
        changed = True
        while changed:
            changed = False
            for p in all_procs:
                nr = set(reach[p])
                for q in reach[p]:
                    nr |= reach.get(q, set())
                if len(nr) > len(reach[p]):
                    reach[p] = nr
                    changed = True

        rec_procs = {p for p in all_procs if p in reach[p]}
        trans_write_vars = {}
        trans_write_lists = {}
        trans_yield_procs = set()
        for p in all_procs:
            tv = set(direct_vw.get(p, set()))
            tl = set(direct_lw.get(p, set()))
            hy = bool(direct_yield.get(p))
            for q in reach[p]:
                tv |= direct_vw.get(q, set())
                tl |= direct_lw.get(q, set())
                if direct_yield.get(q):
                    hy = True
            trans_write_vars[p] = tv
            trans_write_lists[p] = tl
            if hy:
                trans_yield_procs.add(p)

        hat_vars, proc_hats, hat_other_vw, all_hat_trans_vw = _build_concurrent_hat_writes(
            hats, orphan_vars, blocks, reach, trans_write_vars
        )

        var_procs = collections.defaultdict(list)
        for p, vrefs in proc_vars.items():
            for vn in vrefs:
                var_procs[vn].append(p)

        for _ in range(20):
            var_name_counts = collections.Counter(
                v[0] for v in variables.values() if isinstance(v, list) and v
            )
            cand_owner = {}
            for vid, v in variables.items():
                if not isinstance(v, list) or not v or not isinstance(v[0], str):
                    continue
                vn = v[0]
                if var_name_counts[vn] != 1:
                    continue
                if len(v) >= 2 and v[1] not in (0, "", "0"):
                    continue
                if is_protected(vn, stage_names) or vn in hat_vars:
                    continue
                if not (vn.startswith("@") or (":" in vn and not vn.endswith(":return"))):
                    continue
                ps = var_procs.get(vn, [])
                if len(ps) == 1:
                    cand_owner[vn] = ps[0]

            if not cand_owner:
                break

            writes = collections.defaultdict(list)
            changes = collections.defaultdict(list)
            reads = collections.defaultdict(list)
            bad = set()

            for bid, b in blocks.items():
                if isinstance(b, list):
                    if len(b) >= 2 and b[0] == 12 and b[1] in cand_owner:
                        bad.add(b[1])
                    continue
                if not isinstance(b, dict):
                    continue
                op = b.get("opcode")
                flds = b.get("fields") or {}
                if "VARIABLE" in flds and isinstance(flds["VARIABLE"], list) and flds["VARIABLE"]:
                    vn = flds["VARIABLE"][0]
                    if vn in cand_owner:
                        if op == "data_setvariableto":
                            writes[vn].append(bid)
                        elif op == "data_changevariableby":
                            changes[vn].append(bid)
                        else:
                            bad.add(vn)
                for iname, iv in (b.get("inputs") or {}).items():
                    if not isinstance(iv, list):
                        continue
                    for idx, item in enumerate(iv[1:], start=1):
                        if isinstance(item, list) and len(item) >= 2 and item[0] == 12:
                            vn = item[1]
                            if vn in cand_owner:
                                if idx == 1:
                                    reads[vn].append((bid, iname))
                                else:
                                    bad.add(vn)

            touched = set()
            inlined_this_round = 0

            for vn in sorted(cand_owner):
                if vn in bad:
                    continue
                if len(writes[vn]) != 1 or len(changes[vn]) != 0 or len(reads[vn]) != 1:
                    continue
                wbid = writes[vn][0]
                rbid, r_iname = reads[vn][0]
                wb = blocks.get(wbid)
                rb = blocks.get(rbid)
                if not isinstance(wb, dict) or not isinstance(rb, dict):
                    continue
                if wb.get("topLevel") is True:
                    continue
                parent_id = wb.get("parent")
                first_nxt = wb.get("next")
                if not isinstance(parent_id, str) or parent_id not in blocks:
                    continue
                if not isinstance(first_nxt, str) or first_nxt not in blocks:
                    continue
                if wbid == rbid or wbid == first_nxt:
                    continue

                val = (wb.get("inputs") or {}).get("VALUE")
                if not isinstance(val, list) or len(val) < 2 or val[1] is None:
                    continue
                expr = val[1]
                if not _is_pure_expr(expr, blocks, vn):
                    continue

                expr_vars, expr_lists = _collect_expr_reads(expr, blocks)
                owner_p = cand_owner[vn]
                p_hats = proc_hats.get(owner_p, ())
                hat_write_vars = hat_other_vw[next(iter(p_hats))] if len(p_hats) == 1 else all_hat_trans_vw
                expr_has_conc_var = any(
                    ev in hat_write_vars or is_protected(ev, stage_names) for ev in expr_vars
                )

                # Scan forward along the straight-line `next` basic block (up to 16 stmts)
                target_stmt = None
                passed_ids = set()
                cur_id = first_nxt
                for _step in range(16):
                    if not isinstance(cur_id, str) or cur_id not in blocks or cur_id == wbid:
                        break
                    cur_block = blocks[cur_id]
                    if not isinstance(cur_block, dict):
                        break
                    cur_op = cur_block.get("opcode")
                    top_slot = _path_to_next_stmt(rbid, r_iname, cur_id, blocks)
                    if top_slot is not None:
                        if cur_op not in INLINE_TARGET_STMTS:
                            break
                        if cur_op in ("control_if", "control_if_else") and top_slot != "CONDITION":
                            break
                        if not _stmt_inputs_pure(cur_id, blocks):
                            break
                        target_stmt = cur_id
                        break

                    # Not the consumer yet: check whether cur_id is safe to pass over
                    if cur_op not in PASSTHROUGH_STMTS:
                        break
                    if not _stmt_inputs_pure(cur_id, blocks):
                        break
                    cflds = cur_block.get("fields") or {}
                    wv = set()
                    wl = set()
                    if cur_op in ("data_setvariableto", "data_changevariableby"):
                        vf = cflds.get("VARIABLE")
                        if not isinstance(vf, list) or not vf:
                            break
                        wv.add(vf[0])
                    elif cur_op in LIST_WRITE_OPS:
                        lf = cflds.get("LIST")
                        if not isinstance(lf, list) or not lf:
                            break
                        wl.add(lf[0])
                    elif cur_op == "procedures_call":
                        callee = (cur_block.get("mutation") or {}).get("proccode", "")
                        if (
                            owner_p in rec_procs
                            or callee not in trans_write_vars
                            or callee == owner_p
                            or callee in trans_yield_procs
                            or expr_has_conc_var
                        ):
                            break
                        wv = trans_write_vars[callee]
                        wl = trans_write_lists[callee]
                    if (wv & expr_vars) or (vn in wv) or (wl & expr_lists):
                        break
                    passed_ids.add(cur_id)
                    cur_id = cur_block.get("next")

                if target_stmt is None:
                    continue

                expr_ids = _collect_expr_ids(expr, blocks)
                need_nodes = {wbid, parent_id, first_nxt, target_stmt, rbid} | expr_ids | passed_ids
                if need_nodes & touched:
                    continue

                pb = blocks[parent_id]
                is_parent_next = pb.get("next") == wbid
                pslot = None if is_parent_next else _find_slot_in_parent(wbid, pb)
                if not is_parent_next and pslot is None:
                    continue

                # Commit peephole inline
                old_slot = list(rb["inputs"][r_iname])
                if isinstance(expr, str):
                    if len(old_slot) >= 3 and old_slot[0] == 3 and isinstance(old_slot[2], str):
                        new_slot = [3, expr, old_slot[2]]
                    elif len(old_slot) >= 3 and old_slot[0] == 3 and isinstance(old_slot[2], list):
                        new_slot = [3, expr, old_slot[2]]
                    else:
                        new_slot = [2, expr]
                    blocks[expr]["parent"] = rbid
                elif isinstance(expr, list) and len(expr) >= 1 and expr[0] in (12, 13):
                    expr_copy = list(expr)
                    if len(old_slot) >= 3 and old_slot[0] == 3:
                        new_slot = [3, expr_copy, old_slot[2]]
                    else:
                        new_slot = [2, expr_copy]
                elif isinstance(expr, list) and len(expr) >= 1 and isinstance(expr[0], (int, float)) and 4 <= expr[0] <= 10:
                    expr_copy = list(expr)
                    if len(old_slot) >= 3 and old_slot[0] == 3 and isinstance(old_slot[2], str):
                        new_slot = [3, expr_copy, old_slot[2]]
                    else:
                        new_slot = [1, expr_copy]
                else:
                    continue

                rb["inputs"][r_iname] = new_slot

                if is_parent_next:
                    pb["next"] = first_nxt
                else:
                    pb["inputs"][pslot][1] = first_nxt
                blocks[first_nxt]["parent"] = parent_id

                for comment in comments.values():
                    if comment.get("blockId") == wbid:
                        comment["blockId"] = first_nxt

                del blocks[wbid]
                for vid in [k for k, v in variables.items() if isinstance(v, list) and v and v[0] == vn]:
                    del variables[vid]

                touched |= need_nodes
                inlined_this_round += 1

            if inlined_this_round == 0:
                break

        _fold_double_not(blocks)


def _walk_stmt_subtree_mods(start_bid, blocks, trans_write_vars, trans_yield_procs=None):
    """Return (sub_ids, mod_vars, has_call) for a single statement and its nested inputs/substacks (excluding start_bid.next)."""
    sub_ids = set()
    mod_vars = set()
    has_call = False
    b0 = blocks.get(start_bid)
    if not isinstance(b0, dict):
        return sub_ids, mod_vars, has_call
    stack = [start_bid]
    first = True
    while stack:
        cid = stack.pop()
        if cid in sub_ids or cid not in blocks:
            continue
        sub_ids.add(cid)
        cb = blocks[cid]
        if not isinstance(cb, dict):
            continue
        op = cb.get("opcode")
        flds = cb.get("fields") or {}
        if op in ("data_setvariableto", "data_changevariableby"):
            vf = flds.get("VARIABLE")
            if isinstance(vf, list) and vf:
                mod_vars.add(vf[0])
        elif op in YIELD_OPCODES:
            mod_vars.add("*")
        elif op == "procedures_call":
            has_call = True
            callee = (cb.get("mutation") or {}).get("proccode", "")
            if callee in trans_write_vars and (not trans_yield_procs or callee not in trans_yield_procs):
                mod_vars |= trans_write_vars[callee]
            else:
                mod_vars.add("*")
        for iv in (cb.get("inputs") or {}).values():
            if isinstance(iv, list):
                for item in iv[1:]:
                    if isinstance(item, str):
                        stack.append(item)
        if not first and cb.get("next"):
            stack.append(cb["next"])
        first = False
    return sub_ids, mod_vars, has_call


def pass2b_copy_and_const_prop(project, stage_names):
    """Pass 2b: dominated copy/literal propagation for single-write, zero-change
    single-procedure locals/temps (`set x = lit` or `set x = y`)."""
    for target in project.get("targets", []):
        if target.get("isStage"):
            continue
        blocks = target.get("blocks", {})
        variables = target.get("variables", {})
        comments = target.get("comments", {})

        def_to_code = {}
        hats = []
        orphan_vars = set()
        for bid, b in blocks.items():
            if isinstance(b, list):
                if len(b) >= 2 and b[0] == 12:
                    orphan_vars.add(b[1])
                continue
            if not isinstance(b, dict):
                continue
            if b.get("parent") is None:
                if b.get("opcode") == "procedures_definition":
                    inp = (b.get("inputs") or {}).get("custom_block")
                    pid = inp[1] if isinstance(inp, list) and len(inp) >= 2 else None
                    if isinstance(pid, str) and pid in blocks:
                        code = (blocks[pid].get("mutation") or {}).get("proccode", "")
                        def_to_code[bid] = code
                else:
                    hats.append(bid)

        proc_calls = {}
        proc_vars = {}
        direct_vw = {}
        direct_yield = {}
        for did, code in def_to_code.items():
            calls, vrefs, vw, _ = _walk_unit_writes(did, blocks, skip_proto=True)
            proc_calls[code] = calls
            proc_vars[code] = vrefs
            direct_vw[code] = vw
            direct_yield[code] = _unit_has_yield(did, blocks, skip_proto=True)

        all_procs = list(def_to_code.values())
        reach = {p: set(proc_calls.get(p, set())) for p in all_procs}
        changed = True
        while changed:
            changed = False
            for p in all_procs:
                nr = set(reach[p])
                for q in reach[p]:
                    nr |= reach.get(q, set())
                if len(nr) > len(reach[p]):
                    reach[p] = nr
                    changed = True

        rec_procs = {p for p in all_procs if p in reach[p]}
        trans_write_vars = {}
        trans_yield_procs = set()
        for p in all_procs:
            tv = set(direct_vw.get(p, set()))
            hy = bool(direct_yield.get(p))
            for q in reach[p]:
                tv |= direct_vw.get(q, set())
                if direct_yield.get(q):
                    hy = True
            trans_write_vars[p] = tv
            if hy:
                trans_yield_procs.add(p)

        hat_vars, proc_hats, hat_other_vw, all_hat_trans_vw = _build_concurrent_hat_writes(
            hats, orphan_vars, blocks, reach, trans_write_vars
        )

        var_procs = collections.defaultdict(list)
        for p, vrefs in proc_vars.items():
            for vn in vrefs:
                var_procs[vn].append(p)

        for _ in range(10):
            var_name_counts = collections.Counter(
                v[0] for v in variables.values() if isinstance(v, list) and v
            )
            cand_owner = {}
            for vid, v in variables.items():
                if not isinstance(v, list) or not v or not isinstance(v[0], str):
                    continue
                vn = v[0]
                if var_name_counts[vn] != 1:
                    continue
                if len(v) >= 2 and v[1] not in (0, "", "0"):
                    continue
                if is_protected(vn, stage_names) or vn in hat_vars:
                    continue
                if not (vn.startswith("@") or (":" in vn and not vn.endswith(":return"))):
                    continue
                ps = var_procs.get(vn, [])
                if len(ps) == 1:
                    cand_owner[vn] = ps[0]

            if not cand_owner:
                break

            writes = collections.defaultdict(list)
            changes = collections.defaultdict(list)
            reads = collections.defaultdict(list)
            bad = set()

            for bid, b in blocks.items():
                if isinstance(b, list):
                    if len(b) >= 2 and b[0] == 12 and b[1] in cand_owner:
                        bad.add(b[1])
                    continue
                if not isinstance(b, dict):
                    continue
                op = b.get("opcode")
                flds = b.get("fields") or {}
                if "VARIABLE" in flds and isinstance(flds["VARIABLE"], list) and flds["VARIABLE"]:
                    vn = flds["VARIABLE"][0]
                    if vn in cand_owner:
                        if op == "data_setvariableto":
                            writes[vn].append(bid)
                        elif op == "data_changevariableby":
                            changes[vn].append(bid)
                        else:
                            bad.add(vn)
                for iname, iv in (b.get("inputs") or {}).items():
                    if not isinstance(iv, list):
                        continue
                    for idx, item in enumerate(iv[1:], start=1):
                        if isinstance(item, list) and len(item) >= 2 and item[0] == 12:
                            vn = item[1]
                            if vn in cand_owner:
                                if idx == 1:
                                    reads[vn].append((bid, iname))
                                else:
                                    bad.add(vn)

            touched_blocks = set()
            protected_src = set()
            prop_count = 0

            for vn in sorted(cand_owner):
                if vn in bad or vn in protected_src:
                    continue
                if len(writes[vn]) != 1 or len(changes[vn]) != 0 or len(reads[vn]) < 1:
                    continue
                wbid = writes[vn][0]
                if wbid in touched_blocks:
                    continue
                wb = blocks.get(wbid)
                if not isinstance(wb, dict) or wb.get("topLevel") is True:
                    continue
                parent_id = wb.get("parent")
                first_nxt = wb.get("next")
                if not isinstance(parent_id, str) or parent_id not in blocks:
                    continue
                if not isinstance(first_nxt, str) or first_nxt not in blocks:
                    continue
                if parent_id in touched_blocks or first_nxt in touched_blocks:
                    continue

                val = (wb.get("inputs") or {}).get("VALUE")
                if not isinstance(val, list) or len(val) < 2 or not isinstance(val[1], list):
                    continue
                expr = val[1]
                is_lit = len(expr) >= 2 and isinstance(expr[0], (int, float)) and 4 <= expr[0] <= 10
                is_var = len(expr) >= 3 and expr[0] == 12 and isinstance(expr[1], str) and expr[1] != vn
                if not (is_lit or is_var):
                    continue

                src_vn = expr[1] if is_var else None
                owner_p = cand_owner[vn]
                p_hats = proc_hats.get(owner_p, ())
                hat_write_vars = hat_other_vw[next(iter(p_hats))] if len(p_hats) == 1 else all_hat_trans_vw
                if is_var and (src_vn in hat_write_vars or is_protected(src_vn, stage_names)):
                    continue
                if is_var:
                    reflexive_cmp = False
                    for rbid, r_iname in reads[vn]:
                        rb = blocks.get(rbid)
                        if isinstance(rb, dict) and rb.get("opcode") in ("operator_equals", "operator_gt", "operator_lt"):
                            other_k = "OPERAND2" if r_iname == "OPERAND1" else ("OPERAND1" if r_iname == "OPERAND2" else None)
                            if other_k:
                                ov = (rb.get("inputs") or {}).get(other_k)
                                if (
                                    isinstance(ov, list)
                                    and len(ov) >= 2
                                    and isinstance(ov[1], list)
                                    and len(ov[1]) >= 2
                                    and ov[1][0] == 12
                                    and ov[1][1] == src_vn
                                ):
                                    reflexive_cmp = True
                                    break
                    if reflexive_cmp:
                        continue
                owner_rec = owner_p in rec_procs

                safe_blocks = set()
                cur_id = first_nxt
                seen_chain = set()
                while isinstance(cur_id, str) and cur_id in blocks and cur_id not in seen_chain:
                    seen_chain.add(cur_id)
                    sub_ids, mod_vars, has_call = _walk_stmt_subtree_mods(
                        cur_id, blocks, trans_write_vars, trans_yield_procs
                    )
                    if is_var:
                        if "*" in mod_vars or src_vn in mod_vars or (owner_rec and has_call):
                            break
                    safe_blocks |= sub_ids
                    cur_id = blocks[cur_id].get("next")

                rlist = reads[vn]
                if not all(rbid in safe_blocks and rbid not in touched_blocks for rbid, _ in rlist):
                    continue

                pb = blocks[parent_id]
                is_parent_next = pb.get("next") == wbid
                pslot = None if is_parent_next else _find_slot_in_parent(wbid, pb)
                if not is_parent_next and pslot is None:
                    continue

                for rbid, r_iname in rlist:
                    rb = blocks[rbid]
                    old_slot = list(rb["inputs"][r_iname])
                    expr_copy = list(expr)
                    if is_var:
                        if len(old_slot) >= 3 and old_slot[0] == 3:
                            new_slot = [3, expr_copy, old_slot[2]]
                        else:
                            new_slot = [2, expr_copy]
                    else:
                        if len(old_slot) >= 3 and old_slot[0] == 3 and isinstance(old_slot[2], str):
                            new_slot = [3, expr_copy, old_slot[2]]
                        else:
                            new_slot = [1, expr_copy]
                    rb["inputs"][r_iname] = new_slot
                    touched_blocks.add(rbid)

                if is_parent_next:
                    pb["next"] = first_nxt
                else:
                    pb["inputs"][pslot][1] = first_nxt
                blocks[first_nxt]["parent"] = parent_id

                for comment in comments.values():
                    if comment.get("blockId") == wbid:
                        comment["blockId"] = first_nxt

                del blocks[wbid]
                for vid in [k for k, v in variables.items() if isinstance(v, list) and v and v[0] == vn]:
                    del variables[vid]

                touched_blocks.update((wbid, parent_id, first_nxt))
                if is_var:
                    protected_src.add(src_vn)
                prop_count += 1

            if prop_count == 0:
                break


def _walk_unit(start_bid, blocks, skip_proto=True):
    stack = [start_bid]
    seen = set()
    calls = set()
    var_refs = collections.Counter()
    list_refs = collections.Counter()
    while stack:
        cid = stack.pop()
        if cid in seen or cid not in blocks:
            continue
        seen.add(cid)
        cb = blocks[cid]
        if not isinstance(cb, dict):
            continue
        op = cb.get("opcode")
        if skip_proto and op == "procedures_prototype":
            continue
        if op == "procedures_call":
            calls.add((cb.get("mutation") or {}).get("proccode", ""))
        flds = cb.get("fields") or {}
        if "VARIABLE" in flds and isinstance(flds["VARIABLE"], list) and flds["VARIABLE"]:
            var_refs[flds["VARIABLE"][0]] += 1
        if "LIST" in flds and isinstance(flds["LIST"], list) and flds["LIST"]:
            list_refs[flds["LIST"][0]] += 1
        for iv in (cb.get("inputs") or {}).values():
            if isinstance(iv, list):
                for item in iv[1:]:
                    if isinstance(item, str):
                        stack.append(item)
                    elif isinstance(item, list) and len(item) >= 2:
                        if item[0] == 12:
                            var_refs[item[1]] += 1
                        elif item[0] == 13:
                            list_refs[item[1]] += 1
        if cb.get("next"):
            stack.append(cb["next"])
    return calls, var_refs, list_refs


def _collect_block_var_list_refs(blocks):
    vrefs = collections.Counter()
    lrefs = collections.Counter()
    for b in blocks.values():
        if isinstance(b, list):
            if len(b) >= 2:
                if b[0] == 12:
                    vrefs[b[1]] += 1
                elif b[0] == 13:
                    lrefs[b[1]] += 1
            continue
        if not isinstance(b, dict):
            continue
        flds = b.get("fields") or {}
        if "VARIABLE" in flds and isinstance(flds["VARIABLE"], list) and flds["VARIABLE"]:
            vrefs[flds["VARIABLE"][0]] += 1
        if "LIST" in flds and isinstance(flds["LIST"], list) and flds["LIST"]:
            lrefs[flds["LIST"][0]] += 1
        for iv in (b.get("inputs") or {}).values():
            if isinstance(iv, list):
                for item in iv[1:]:
                    if isinstance(item, list) and len(item) >= 2:
                        if item[0] == 12:
                            vrefs[item[1]] += 1
                        elif item[0] == 13:
                            lrefs[item[1]] += 1
    return vrefs, lrefs


def _rewrite_var_refs(blocks, rename_map):
    if not rename_map:
        return
    for b in blocks.values():
        if isinstance(b, list):
            if len(b) >= 3 and b[0] == 12 and b[1] in rename_map:
                new_n = rename_map[b[1]]
                b[1] = new_n
                b[2] = new_n
            continue
        if not isinstance(b, dict):
            continue
        flds = b.get("fields")
        if isinstance(flds, dict) and "VARIABLE" in flds:
            fv = flds["VARIABLE"]
            if isinstance(fv, list) and len(fv) >= 2 and fv[0] in rename_map:
                new_n = rename_map[fv[0]]
                fv[0] = new_n
                fv[1] = new_n
        inputs = b.get("inputs")
        if isinstance(inputs, dict):
            for iv in inputs.values():
                if isinstance(iv, list):
                    for item in iv[1:]:
                        if isinstance(item, list) and len(item) >= 3 and item[0] == 12 and item[1] in rename_map:
                            new_n = rename_map[item[1]]
                            item[1] = new_n
                            item[2] = new_n


def _rewrite_list_refs(blocks, rename_map):
    if not rename_map:
        return
    for b in blocks.values():
        if isinstance(b, list):
            if len(b) >= 3 and b[0] == 13 and b[1] in rename_map:
                new_n = rename_map[b[1]]
                b[1] = new_n
                b[2] = new_n
            continue
        if not isinstance(b, dict):
            continue
        flds = b.get("fields")
        if isinstance(flds, dict) and "LIST" in flds:
            fl = flds["LIST"]
            if isinstance(fl, list) and len(fl) >= 2 and fl[0] in rename_map:
                new_n = rename_map[fl[0]]
                fl[0] = new_n
                fl[1] = new_n
        inputs = b.get("inputs")
        if isinstance(inputs, dict):
            for iv in inputs.values():
                if isinstance(iv, list):
                    for item in iv[1:]:
                        if isinstance(item, list) and len(item) >= 3 and item[0] == 13 and item[1] in rename_map:
                            new_n = rename_map[item[1]]
                            item[1] = new_n
                            item[2] = new_n


def pass3_coalesce_and_gc(project, stage_names):
    """Pass 3: interference-graph register coalescing + dead var/list GC."""
    for target in project.get("targets", []):
        if target.get("isStage"):
            continue
        blocks = target.get("blocks", {})
        variables = target.get("variables", {})
        lists = target.get("lists", {})

        def_to_code = {}
        hats = []
        orphan_vars = set()
        for bid, b in blocks.items():
            if isinstance(b, list):
                if len(b) >= 2 and b[0] == 12:
                    orphan_vars.add(b[1])
                continue
            if not isinstance(b, dict):
                continue
            if b.get("parent") is None:
                if b.get("opcode") == "procedures_definition":
                    inp = (b.get("inputs") or {}).get("custom_block")
                    pid = inp[1] if isinstance(inp, list) and len(inp) >= 2 else None
                    if isinstance(pid, str) and pid in blocks:
                        code = (blocks[pid].get("mutation") or {}).get("proccode", "")
                        def_to_code[bid] = code
                else:
                    hats.append(bid)

        proc_calls = {}
        proc_vars = {}
        for did, code in def_to_code.items():
            calls, vrefs, _ = _walk_unit(did, blocks, skip_proto=True)
            proc_calls[code] = calls
            proc_vars[code] = vrefs

        all_procs = list(def_to_code.values())
        reach = {p: set(proc_calls.get(p, set())) for p in all_procs}
        changed = True
        while changed:
            changed = False
            for p in all_procs:
                nr = set(reach[p])
                for q in reach[p]:
                    nr |= reach.get(q, set())
                if len(nr) > len(reach[p]):
                    reach[p] = nr
                    changed = True

        rec_procs = {p for p in all_procs if p in reach[p]}

        hat_vars = set(orphan_vars)
        proc_hats = collections.defaultdict(set)
        for hid in hats:
            hcalls, hvrefs, _ = _walk_unit(hid, blocks, skip_proto=False)
            hat_vars.update(hvrefs.keys())
            hr = set(hcalls)
            for q in list(hcalls):
                hr |= reach.get(q, set())
            for p in hr:
                proc_hats[p].add(hid)

        # Prune unreachable dead procedures (when target has at least one Hat root)
        if hats:
            dead_dids = [did for did, code in list(def_to_code.items()) if not proc_hats.get(code)]
            if dead_dids:
                dead_bids = set()
                for did in dead_dids:
                    dead_code = def_to_code.pop(did)
                    proc_calls.pop(dead_code, None)
                    proc_vars.pop(dead_code, None)
                    reach.pop(dead_code, None)
                    rec_procs.discard(dead_code)
                    dead_bids.update(_collect_subtree_ids(did, blocks))
                for dbid in dead_bids:
                    blocks.pop(dbid, None)
                comments = target.get("comments", {})
                for cid in [k for k, c in comments.items() if c.get("blockId") in dead_bids]:
                    comments[cid]["blockId"] = None
                all_procs = list(def_to_code.values())

        var_procs = collections.defaultdict(list)
        for p, vrefs in proc_vars.items():
            for vn in vrefs:
                var_procs[vn].append(p)

        # Unique variable name -> entry check
        var_name_counts = collections.Counter(
            v[0] for v in variables.values() if isinstance(v, list) and v
        )

        candidates = []
        for vid, vinfo in variables.items():
            if not isinstance(vinfo, list) or not vinfo:
                continue
            vn = vinfo[0]
            if vid != vn or var_name_counts[vn] != 1:
                continue
            if len(vinfo) >= 2 and vinfo[1] not in (0, "", "0"):
                continue
            if is_protected(vn, stage_names) or vn in hat_vars:
                continue
            if not (vn.startswith("@") or (":" in vn and not vn.endswith(":return"))):
                continue
            ps = var_procs.get(vn, [])
            if len(ps) != 1:
                continue
            owner_p = ps[0]
            if owner_p in rec_procs:
                continue
            candidates.append((vn, owner_p, proc_vars[owner_p][vn]))

        if len(candidates) >= 2:
            # Group candidates by owner_p to compute proc-level interference bitmasks fast
            proc_list = sorted({p for _, p, _ in candidates})
            p_idx = {p: i for i, p in enumerate(proc_list)}
            p_counts = [0] * len(proc_list)
            for _, p, _ in candidates:
                p_counts[p_idx[p]] += 1

            # compat_mask[i] has bit j set iff proc i and proc j CAN share registers
            n_procs = len(proc_list)
            interfere_masks = [0] * n_procs
            for i in range(n_procs):
                pi = proc_list[i]
                hi = proc_hats[pi]
                ri = reach[pi]
                mask = 1 << i  # always interferes with itself
                for j in range(i + 1, n_procs):
                    pj = proc_list[j]
                    hj = proc_hats[pj]
                    conflict = False
                    if pj in ri or pi in reach[pj]:
                        conflict = True
                    elif hi and hj and (len(hi) > 1 or len(hj) > 1 or hi != hj):
                        conflict = True
                    if conflict:
                        mask |= (1 << j)
                        interfere_masks[j] |= (1 << i)
                interfere_masks[i] |= mask

            # Compute exact degree of each candidate in variable interference graph
            cand_deg = []
            for vn, p, freq in candidates:
                i = p_idx[p]
                deg = -1  # exclude self
                m = interfere_masks[i]
                while m:
                    lsb = m & -m
                    j = lsb.bit_length() - 1
                    deg += p_counts[j]
                    m ^= lsb
                cand_deg.append((deg, freq, vn, i))

            # Degree descending greedy coloring (deterministic tie-break)
            cand_deg.sort(key=lambda item: (-item[0], -item[1], item[2]))

            # color_used_procs[c] is bitmask of procs already assigned color c
            color_proc_masks = []
            color_groups = []
            for _deg, _freq, vn, i in cand_deg:
                imask = interfere_masks[i]
                chosen = -1
                for c, pm in enumerate(color_proc_masks):
                    if (pm & imask) == 0:
                        chosen = c
                        break
                if chosen == -1:
                    chosen = len(color_proc_masks)
                    color_proc_masks.append(0)
                    color_groups.append([])
                color_proc_masks[chosen] |= (1 << i)
                color_groups[chosen].append(vn)

            # Build temporary register names avoiding collisions across vars & lists
            existing_names = (
                set(stage_names)
                | {v[0] for v in variables.values() if isinstance(v, list) and v}
                | set(variables.keys())
                | {l[0] for l in lists.values() if isinstance(l, list) and l}
                | set(lists.keys())
            )
            reg_idx = 0
            rename_map = {}
            for group in color_groups:
                if len(group) < 2:
                    continue
                while True:
                    rname = f"__r{reg_idx}"
                    reg_idx += 1
                    if rname not in existing_names:
                        existing_names.add(rname)
                        break
                for old_v in group:
                    rename_map[old_v] = rname
                    variables.pop(old_v, None)
                variables[rname] = [rname, 0]

            _rewrite_var_refs(blocks, rename_map)

        # Dead variable & dead list GC
        vrefs, lrefs = _collect_block_var_list_refs(blocks)
        for vid in list(variables.keys()):
            vinfo = variables[vid]
            vname = vinfo[0] if isinstance(vinfo, list) and vinfo else vid
            if is_protected(vname, stage_names) or is_protected(vid, stage_names):
                continue
            if vrefs.get(vname, 0) == 0 and vrefs.get(vid, 0) == 0:
                del variables[vid]

        for lid in list(lists.keys()):
            linfo = lists[lid]
            lname = linfo[0] if isinstance(linfo, list) and linfo else lid
            if is_protected(lname, stage_names) or is_protected(lid, stage_names):
                continue
            if lrefs.get(lname, 0) == 0 and lrefs.get(lid, 0) == 0:
                del lists[lid]


def _collect_subtree_ids(root_id, blocks):
    stack = [root_id]
    seen = set()
    while stack:
        cid = stack.pop()
        if cid in seen or cid not in blocks:
            continue
        seen.add(cid)
        cb = blocks[cid]
        if not isinstance(cb, dict):
            continue
        for iv in (cb.get("inputs") or {}).values():
            if isinstance(iv, list):
                for item in iv[1:]:
                    if isinstance(item, str):
                        stack.append(item)
        if cb.get("next"):
            stack.append(cb["next"])
    return seen


def pass4_huffman_mangle(project, stage_names):
    """Pass 4: frequency-ordered Huffman base-62 short names for vars, lists, procs & args."""
    for target in project.get("targets", []):
        if target.get("isStage"):
            continue
        blocks = target.get("blocks", {})
        variables = target.get("variables", {})
        lists = target.get("lists", {})

        vrefs, lrefs = _collect_block_var_list_refs(blocks)

        # 1. Mangle private variables by frequency descending
        # Note: Scratch VM stores both scalar variables and lists in target.variables
        # keyed by id, so variables and lists must share one disjoint ID namespace.
        used_ids = set(stage_names)
        var_candidates = []
        for vid, vinfo in variables.items():
            vname = vinfo[0] if isinstance(vinfo, list) and vinfo else vid
            if is_protected(vname, stage_names) or is_protected(vid, stage_names):
                used_ids.add(vname)
                used_ids.add(vid)
            else:
                freq = vrefs.get(vname, 0) + (vrefs.get(vid, 0) if vid != vname else 0)
                var_candidates.append((freq, vid, vname, vinfo))
        for lid, linfo in lists.items():
            lname = linfo[0] if isinstance(linfo, list) and linfo else lid
            if is_protected(lname, stage_names) or is_protected(lid, stage_names):
                used_ids.add(lname)
                used_ids.add(lid)

        var_candidates.sort(key=lambda x: (-x[0], x[2], x[1]))
        var_idx = 0
        var_rename = {}
        new_variables = {}
        for vid, vinfo in variables.items():
            vname = vinfo[0] if isinstance(vinfo, list) and vinfo else vid
            if is_protected(vname, stage_names) or is_protected(vid, stage_names):
                new_variables[vid] = vinfo
        for _freq, vid, vname, vinfo in var_candidates:
            while True:
                short_name = short62(var_idx)
                var_idx += 1
                if short_name not in used_ids:
                    used_ids.add(short_name)
                    break
            var_rename[vname] = short_name
            var_rename[vid] = short_name
            tail = vinfo[1:] if isinstance(vinfo, list) and len(vinfo) > 1 else [0]
            new_variables[short_name] = [short_name] + tail
        target["variables"] = new_variables
        _rewrite_var_refs(blocks, var_rename)

        # 2. Mangle private lists by frequency descending (disjoint from used_ids)
        list_candidates = []
        for lid, linfo in lists.items():
            lname = linfo[0] if isinstance(linfo, list) and linfo else lid
            if not (is_protected(lname, stage_names) or is_protected(lid, stage_names)):
                freq = lrefs.get(lname, 0) + (lrefs.get(lid, 0) if lid != lname else 0)
                list_candidates.append((freq, lid, lname, linfo))
        list_candidates.sort(key=lambda x: (-x[0], x[2], x[1]))
        list_idx = var_idx
        list_rename = {}
        new_lists = {}
        for lid, linfo in lists.items():
            lname = linfo[0] if isinstance(linfo, list) and linfo else lid
            if is_protected(lname, stage_names) or is_protected(lid, stage_names):
                new_lists[lid] = linfo
        for _freq, lid, lname, linfo in list_candidates:
            while True:
                short_name = short62(list_idx)
                list_idx += 1
                if short_name not in used_ids:
                    used_ids.add(short_name)
                    break
            list_rename[lname] = short_name
            list_rename[lid] = short_name
            tail = linfo[1:] if isinstance(linfo, list) and len(linfo) > 1 else [[]]
            new_lists[short_name] = [short_name] + tail
        target["lists"] = new_lists
        _rewrite_list_refs(blocks, list_rename)

        # 3. Mangle procedures (proccode, argumentids, argumentnames, inputs, argument_reporter_*)
        call_counts = collections.Counter()
        protos_by_code = {}
        defs_by_proto = {}
        for bid, b in blocks.items():
            if not isinstance(b, dict):
                continue
            op = b.get("opcode")
            if op == "procedures_call":
                pc = (b.get("mutation") or {}).get("proccode")
                if isinstance(pc, str):
                    call_counts[pc] += 1
            elif op == "procedures_prototype":
                pc = (b.get("mutation") or {}).get("proccode")
                if isinstance(pc, str) and pc not in protos_by_code:
                    protos_by_code[pc] = bid
            elif op == "procedures_definition":
                inp = (b.get("inputs") or {}).get("custom_block")
                pid = inp[1] if isinstance(inp, list) and len(inp) >= 2 else None
                if isinstance(pid, str):
                    defs_by_proto[pid] = bid

        proc_codes = sorted(protos_by_code.keys(), key=lambda pc: (-call_counts.get(pc, 0), pc))
        proc_map = {}  # old_pc -> (new_pc, id_map, name_map, new_argids_json, new_argnames_json)
        used_proccodes = set()
        p_idx = 0
        for old_pc in proc_codes:
            pbid = protos_by_code[old_pc]
            mut = blocks[pbid].get("mutation") or {}
            try:
                old_aids = json.loads(mut.get("argumentids", "[]"))
                old_anames = json.loads(mut.get("argumentnames", "[]"))
            except ValueError:
                continue
            phs = "".join(PLACEHOLDER_RE.findall(old_pc))
            while True:
                new_pc = short62(p_idx) + phs
                p_idx += 1
                if new_pc not in used_proccodes:
                    used_proccodes.add(new_pc)
                    break
            k = len(old_aids)
            new_args = [short62(i) for i in range(k)]
            id_map = {old_aids[i]: new_args[i] for i in range(k)}
            name_map = {old_anames[i]: new_args[i] for i in range(min(k, len(old_anames)))}
            new_aids_json = json.dumps(new_args, ensure_ascii=False, separators=(",", ":"))
            new_anames_json = new_aids_json
            proc_map[old_pc] = (new_pc, id_map, name_map, new_aids_json, new_anames_json)

        # Rewrite procedures_definition subtrees (including prototype shadow blocks)
        for old_pc, (new_pc, id_map, name_map, new_aids_json, new_anames_json) in proc_map.items():
            pbid = protos_by_code[old_pc]
            pb = blocks[pbid]
            pmut = pb["mutation"]
            pmut["proccode"] = new_pc
            pmut["argumentids"] = new_aids_json
            pmut["argumentnames"] = new_anames_json
            if isinstance(pb.get("inputs"), dict):
                pb["inputs"] = {id_map.get(k, k): v for k, v in pb["inputs"].items()}

            root_id = defs_by_proto.get(pbid, pbid)
            for sid in _collect_subtree_ids(root_id, blocks):
                sb = blocks.get(sid)
                if not isinstance(sb, dict):
                    continue
                if sb.get("opcode") in ("argument_reporter_string_number", "argument_reporter_boolean"):
                    val_fld = (sb.get("fields") or {}).get("VALUE")
                    if isinstance(val_fld, list) and val_fld and val_fld[0] in name_map:
                        val_fld[0] = name_map[val_fld[0]]

        # Rewrite all procedures_call blocks
        for bid, b in blocks.items():
            if not isinstance(b, dict) or b.get("opcode") != "procedures_call":
                continue
            mut = b.get("mutation")
            if not isinstance(mut, dict):
                continue
            old_pc = mut.get("proccode")
            if old_pc not in proc_map:
                continue
            new_pc, id_map, _name_map, new_aids_json, _new_anames_json = proc_map[old_pc]
            mut["proccode"] = new_pc
            mut["argumentids"] = new_aids_json
            if isinstance(b.get("inputs"), dict):
                b["inputs"] = {id_map.get(k, k): v for k, v in b["inputs"].items()}


def _is_warp(proto_block):
    if not isinstance(proto_block, dict):
        return False
    w = (proto_block.get("mutation") or {}).get("warp")
    return w is True or (isinstance(w, str) and w.lower() == "true")


def pass1b_inline_single_call_procs(project):
    """Pass 1b: lossless inlining of single-call, non-recursive, control_stop-free procedures."""
    for target in project.get("targets", []):
        if target.get("isStage"):
            continue
        blocks = target.get("blocks", {})
        variables = target.get("variables", {})
        lists = target.get("lists", {})
        comments = target.get("comments", {})

        existing_names = (
            {v[0] for v in variables.values() if isinstance(v, list) and v}
            | set(variables.keys())
            | {l[0] for l in lists.values() if isinstance(l, list) and l}
            | set(lists.keys())
        )
        seq = 0

        for _round in range(6):
            call_sites = collections.defaultdict(list)
            proto_code = {}
            def_proto = {}
            for bid, b in blocks.items():
                if not isinstance(b, dict):
                    continue
                op = b.get("opcode")
                if op == "procedures_call":
                    pc = (b.get("mutation") or {}).get("proccode")
                    if isinstance(pc, str):
                        call_sites[pc].append(bid)
                elif op == "procedures_prototype":
                    pc = (b.get("mutation") or {}).get("proccode")
                    if isinstance(pc, str):
                        proto_code[bid] = pc
                elif op == "procedures_definition":
                    inp = (b.get("inputs") or {}).get("custom_block")
                    if isinstance(inp, list) and len(inp) >= 2 and isinstance(inp[1], str):
                        def_proto[bid] = inp[1]

            defs_by_pc = collections.defaultdict(list)
            proc_calls = {}
            for did, pid in def_proto.items():
                if pid in proto_code and pid in blocks:
                    pc_name = proto_code[pid]
                    defs_by_pc[pc_name].append((did, pid))
                    calls, _, _ = _walk_unit(did, blocks, skip_proto=True)
                    proc_calls[pc_name] = proc_calls.get(pc_name, set()) | calls

            all_pcs = list(defs_by_pc.keys())
            reach = {p: set(proc_calls.get(p, set())) for p in all_pcs}
            changed = True
            while changed:
                changed = False
                for p in all_pcs:
                    nr = set(reach[p])
                    for q in reach[p]:
                        nr |= reach.get(q, set())
                    if len(nr) > len(reach[p]):
                        reach[p] = nr
                        changed = True
            rec_procs = {p for p in all_pcs if p in reach[p]}

            touched = set()
            inlined = 0

            for pc in sorted(defs_by_pc.keys()):
                if len(defs_by_pc[pc]) != 1 or len(call_sites.get(pc, ())) != 1 or "%b" in pc:
                    continue
                did, pid = defs_by_pc[pc][0]
                cbid = call_sites[pc][0]
                if did not in blocks or pid not in blocks or cbid not in blocks:
                    continue
                cb = blocks[cbid]
                db = blocks[did]
                pb = blocks[pid]
                if not (isinstance(cb, dict) and isinstance(db, dict) and isinstance(pb, dict)):
                    continue

                c_parent_id = cb.get("parent")
                if not isinstance(c_parent_id, str) or c_parent_id not in blocks or c_parent_id in (did, pid, cbid):
                    continue
                c_parent = blocks[c_parent_id]
                if not isinstance(c_parent, dict):
                    continue

                cur_anc = cbid
                seen_anc = set()
                caller_root = None
                while isinstance(cur_anc, str) and cur_anc in blocks and cur_anc not in seen_anc:
                    seen_anc.add(cur_anc)
                    anc_b = blocks[cur_anc]
                    if not isinstance(anc_b, dict):
                        break
                    p_anc = anc_b.get("parent")
                    if p_anc is None:
                        caller_root = anc_b
                        break
                    cur_anc = p_anc
                if caller_root is None:
                    continue
                if caller_root.get("opcode") == "procedures_definition":
                    cr_inp = (caller_root.get("inputs") or {}).get("custom_block")
                    cr_pid = cr_inp[1] if isinstance(cr_inp, list) and len(cr_inp) >= 2 else None
                    cr_pb = blocks.get(cr_pid) if isinstance(cr_pid, str) else None
                    if not isinstance(cr_pb, dict):
                        continue
                    caller_warp = _is_warp(cr_pb)
                elif caller_root.get("opcode") == "procedures_prototype":
                    continue
                else:
                    caller_warp = False
                callee_warp = _is_warp(pb)
                cross_warp = caller_warp != callee_warp

                is_p_next = c_parent.get("next") == cbid
                p_sub_slot = None
                if not is_p_next:
                    c_p_inps = c_parent.get("inputs") or {}
                    for sk in ("SUBSTACK", "SUBSTACK2"):
                        sv = c_p_inps.get(sk)
                        if isinstance(sv, list) and len(sv) >= 2 and sv[1] == cbid:
                            p_sub_slot = sk
                            break
                    if p_sub_slot is None:
                        continue

                c_next = cb.get("next")
                if c_next is not None and (not isinstance(c_next, str) or c_next not in blocks):
                    continue

                body_first = db.get("next")
                if body_first is not None and (not isinstance(body_first, str) or body_first not in blocks):
                    continue

                body_tail = None
                if body_first is not None:
                    cur = body_first
                    seen_top = set()
                    bad_chain = False
                    while True:
                        if cur in seen_top or cur not in blocks or not isinstance(blocks[cur], dict):
                            bad_chain = True
                            break
                        seen_top.add(cur)
                        nxt = blocks[cur].get("next")
                        if nxt is None:
                            body_tail = cur
                            break
                        if not isinstance(nxt, str):
                            bad_chain = True
                            break
                        cur = nxt
                    if bad_chain:
                        continue

                body_ids = _collect_subtree_ids(body_first, blocks) if body_first is not None else set()
                has_bad = False
                for bid2 in body_ids:
                    if bid2 in (cbid, did, pid, c_parent_id):
                        has_bad = True
                        break
                    b2 = blocks.get(bid2)
                    if not isinstance(b2, dict):
                        has_bad = True
                        break
                    op2 = b2.get("opcode")
                    if op2 in (
                        "control_stop",
                        "argument_reporter_boolean",
                        "procedures_definition",
                        "procedures_prototype",
                        "event_broadcast",
                        "event_broadcastandwait",
                    ):
                        has_bad = True
                        break
                    if cross_warp and op2 in CROSS_WARP_FORBIDDEN_OPCODES:
                        has_bad = True
                        break
                if has_bad:
                    continue

                pmut = pb.get("mutation") or {}
                try:
                    aids = json.loads(pmut.get("argumentids", "[]"))
                    anames = json.loads(pmut.get("argumentnames", "[]"))
                except ValueError:
                    continue
                if len(aids) != len(anames) or len(set(anames)) != len(anames) or len(set(aids)) != len(aids):
                    continue
                if pc in rec_procs and len(aids) > 0:
                    continue

                cb_inputs = cb.get("inputs") or {}
                if any(k not in aids for k in cb_inputs.keys()):
                    continue

                aname_set = set(anames)
                arg_reporters = []
                bad_ar = False
                for bid2 in body_ids:
                    b2 = blocks[bid2]
                    if b2.get("opcode") == "argument_reporter_string_number":
                        arp_id = b2.get("parent")
                        if not isinstance(arp_id, str) or arp_id not in body_ids:
                            bad_ar = True
                            break
                        arp = blocks[arp_id]
                        slot_name = _find_slot_in_parent(bid2, arp)
                        vf = (b2.get("fields") or {}).get("VALUE")
                        an = vf[0] if isinstance(vf, list) and vf and isinstance(vf[0], str) else None
                        if slot_name is None or an not in aname_set:
                            bad_ar = True
                            break
                        arg_reporters.append((bid2, arp_id, slot_name, an))
                if bad_ar:
                    continue

                proto_ids = _collect_subtree_ids(pid, blocks)
                call_sub_ids = set()
                for iv in cb_inputs.values():
                    if isinstance(iv, list):
                        for item in iv[1:]:
                            if isinstance(item, str):
                                call_sub_ids |= _collect_expr_ids(item, blocks)

                all_involved = (
                    {did, pid, cbid, c_parent_id}
                    | body_ids
                    | proto_ids
                    | call_sub_ids
                    | ({c_next} if isinstance(c_next, str) else set())
                )
                if all_involved & touched:
                    continue

                arg_var_map = {}
                set_ids = []
                for aid, aname in zip(aids, anames):
                    while True:
                        vn = f"@inl_{seq}"
                        seq += 1
                        if vn not in existing_names:
                            existing_names.add(vn)
                            break
                    variables[vn] = [vn, 0]
                    arg_var_map[aname] = vn
                    while True:
                        sbid = f"__inl_set_{seq}"
                        if sbid not in blocks:
                            break
                        seq += 1
                    raw_slot = cb_inputs.get(aid)
                    if isinstance(raw_slot, list) and len(raw_slot) >= 2 and raw_slot[1] is not None:
                        val_slot = list(raw_slot)
                        if isinstance(val_slot[1], str) and val_slot[1] in blocks:
                            blocks[val_slot[1]]["parent"] = sbid
                        if len(val_slot) >= 3 and isinstance(val_slot[2], str) and val_slot[2] in blocks:
                            blocks[val_slot[2]]["parent"] = sbid
                    else:
                        val_slot = [1, [10, ""]]
                    blocks[sbid] = {
                        "opcode": "data_setvariableto",
                        "next": None,
                        "parent": None,
                        "inputs": {"VALUE": val_slot},
                        "fields": {"VARIABLE": [vn, vn]},
                        "shadow": False,
                        "topLevel": False,
                    }
                    set_ids.append(sbid)

                for ar_id, arp_id, slot_name, an in arg_reporters:
                    vn = arg_var_map[an]
                    arp = blocks[arp_id]
                    iv = arp["inputs"][slot_name]
                    if isinstance(iv, list) and len(iv) >= 3 and iv[0] == 3 and iv[2] is not None:
                        arp["inputs"][slot_name] = [3, [12, vn, vn], iv[2]]
                    else:
                        arp["inputs"][slot_name] = [2, [12, vn, vn]]
                    del blocks[ar_id]

                if set_ids:
                    for i in range(len(set_ids) - 1):
                        blocks[set_ids[i]]["next"] = set_ids[i + 1]
                        blocks[set_ids[i + 1]]["parent"] = set_ids[i]
                    if body_first is not None:
                        blocks[set_ids[-1]]["next"] = body_first
                        blocks[body_first]["parent"] = set_ids[-1]
                        chain_head = set_ids[0]
                        chain_tail = body_tail
                    else:
                        chain_head = set_ids[0]
                        chain_tail = set_ids[-1]
                else:
                    chain_head = body_first
                    chain_tail = body_tail

                if chain_head is not None:
                    if is_p_next:
                        c_parent["next"] = chain_head
                    else:
                        c_parent["inputs"][p_sub_slot][1] = chain_head
                    blocks[chain_head]["parent"] = c_parent_id
                    blocks[chain_tail]["next"] = c_next
                    if isinstance(c_next, str) and c_next in blocks:
                        blocks[c_next]["parent"] = chain_tail
                else:
                    if is_p_next:
                        c_parent["next"] = c_next
                        if isinstance(c_next, str) and c_next in blocks:
                            blocks[c_next]["parent"] = c_parent_id
                    else:
                        if isinstance(c_next, str) and c_next in blocks:
                            c_parent["inputs"][p_sub_slot][1] = c_next
                            blocks[c_next]["parent"] = c_parent_id
                        else:
                            c_parent["inputs"].pop(p_sub_slot, None)

                del_ids = proto_ids | {cbid, did, pid} | {ar_id for ar_id, _, _, _ in arg_reporters}
                for comment in comments.values():
                    if comment.get("blockId") in del_ids:
                        comment["blockId"] = chain_head if chain_head is not None else c_next
                for dbid in del_ids:
                    blocks.pop(dbid, None)

                touched |= all_involved | set(set_ids)
                inlined += 1

            if inlined == 0:
                break


def shrink(project, keep_defaults, keep_twconfig=False, no_mangle=False, no_peephole=False):
    stage_names = collect_stage_names(project)

    if not no_peephole:
        pass1_strip_shadows_and_meta(project, no_mangle=no_mangle)
        if not no_mangle:
            pass1b_inline_single_call_procs(project)
        pass2_inline_temps(project, stage_names)
        pass2b_copy_and_const_prop(project, stage_names)
        pass2_inline_temps(project, stage_names)
        if not no_mangle:
            pass3_coalesce_and_gc(project, stage_names)
    if not no_mangle:
        pass4_huffman_mangle(project, stage_names)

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
                costume["bitmapResolution"] = 2

        blocks = target.get("blocks", {})

        # Compute final block order BEFORE assigning short IDs so DFS-adjacent
        # parent/next/input references receive nearby low-entropy IDs while
        # strictly maintaining protos (desc) < defs (desc) < others.
        orig_proto_code = {}
        orig_def_proto = {}
        orig_call_count = {}
        for bid, b in blocks.items():
            if not isinstance(b, dict):
                continue
            op = b.get("opcode")
            if op == "procedures_prototype":
                orig_proto_code[bid] = (b.get("mutation") or {}).get("proccode", "")
            elif op == "procedures_definition":
                inp = (b.get("inputs") or {}).get("custom_block")
                if isinstance(inp, list) and len(inp) >= 2:
                    orig_def_proto[bid] = inp[1]
            elif op == "procedures_call":
                code = (b.get("mutation") or {}).get("proccode", "")
                orig_call_count[code] = orig_call_count.get(code, 0) + 1

        orig_protos = [b for b, nb in blocks.items() if isinstance(nb, dict) and nb.get("opcode") == "procedures_prototype"]
        orig_defs = [b for b, nb in blocks.items() if isinstance(nb, dict) and nb.get("opcode") == "procedures_definition"]
        orig_protos.sort(key=lambda b: -orig_call_count.get(orig_proto_code.get(b, ""), 0))
        orig_defs.sort(key=lambda b: -orig_call_count.get(orig_proto_code.get(orig_def_proto.get(b, ""), ""), 0))
        pd_set = set(orig_protos) | set(orig_defs)

        if not no_mangle:
            visited_others = []
            seen = set(pd_set)

            def _dfs_visit(start_bid):
                stk = [start_bid]
                while stk:
                    cur = stk.pop()
                    if cur in seen or cur not in blocks:
                        continue
                    seen.add(cur)
                    visited_others.append(cur)
                    cb = blocks[cur]
                    if not isinstance(cb, dict):
                        continue
                    if isinstance(cb.get("next"), str):
                        stk.append(cb["next"])
                    inps = cb.get("inputs") or {}
                    for ik in sorted(inps.keys(), reverse=True):
                        iv = inps[ik]
                        if isinstance(iv, list):
                            for item in reversed(iv[1:]):
                                if isinstance(item, str):
                                    stk.append(item)

            top_hats = [b for b, nb in blocks.items() if isinstance(nb, dict) and nb.get("topLevel") and b not in pd_set]
            for root_b in orig_defs + top_hats:
                rb = blocks.get(root_b)
                if not isinstance(rb, dict):
                    continue
                if root_b not in seen:
                    _dfs_visit(root_b)
                else:
                    inps = rb.get("inputs") or {}
                    for ik in sorted(inps.keys()):
                        iv = inps[ik]
                        if isinstance(iv, list):
                            for item in iv[1:]:
                                if isinstance(item, str):
                                    _dfs_visit(item)
                    if isinstance(rb.get("next"), str):
                        _dfs_visit(rb["next"])
            for bid in blocks:
                if bid not in seen:
                    visited_others.append(bid)
            order_old = orig_protos + orig_defs + visited_others
        else:
            other_old = [b for b in blocks if b not in pd_set]
            order_old = orig_protos + orig_defs + other_old

        bmap = {}
        if not no_mangle:
            for idx, old in enumerate(order_old):
                bmap[old] = short_alpha(idx)
        else:
            for old in order_old:
                bmap[old] = new_id(old)

        emit_order = order_old
        if not no_mangle:
            emit_others = sorted(
                visited_others,
                key=lambda old: (
                    blocks[old].get("opcode", "") if isinstance(blocks[old], dict) else "",
                    bmap[old],
                ),
            )
            emit_order = orig_protos + orig_defs + emit_others

        ordered = {}
        for old in emit_order:
            block = blocks[old]
            if isinstance(block, list):
                ordered[bmap[old]] = list(block)
                continue
            if not isinstance(block, dict):
                ordered[bmap[old]] = block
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
                if not no_peephole:
                    # Strip x/y coordinates on release builds (!no_mangle);
                    # --no-mangle readable builds preserve topLevel x/y for layout_columns.py.
                    if not no_mangle or nb.get("topLevel") is not True:
                        nb.pop("x", None)
                        nb.pop("y", None)
                    flds = nb.get("fields")
                    if isinstance(flds, dict):
                        nflds = {}
                        for fk, fv in flds.items():
                            if isinstance(fv, list) and len(fv) == 2 and fv[1] is None:
                                nflds[fk] = [fv[0]]
                            else:
                                nflds[fk] = fv
                        nb["fields"] = nflds

            ordered[bmap[old]] = nb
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


def _write_sb3_zlib9(dst, out_entries, store_project):
    import struct
    import time
    import zlib

    now = time.localtime()
    dos_time = (now.tm_hour << 11) | (now.tm_min << 5) | (now.tm_sec // 2)
    dos_date = ((max(now.tm_year, 1980) - 1980) << 9) | (now.tm_mon << 5) | now.tm_mday

    fd, tmp = tempfile.mkstemp(suffix=".sb3", dir=os.path.dirname(os.path.abspath(dst)) or ".")
    os.close(fd)
    try:
        central_dir = []
        offset = 0
        with open(tmp, "wb") as fp:
            for name, data in out_entries:
                fname = name.encode("utf-8")
                crc = zlib.crc32(data) & 0xFFFFFFFF
                usize = len(data)
                if store_project and name == "project.json":
                    method = 0
                    payload = data
                else:
                    method = 8
                    mlevels = (4, 5, 6, 7, 8) if usize > 65536 else (8,)
                    payload = None
                    for ml in mlevels:
                        co = zlib.compressobj(9, zlib.DEFLATED, -15, ml)
                        cand = co.compress(data) + co.flush()
                        if payload is None or len(cand) < len(payload):
                            payload = cand
                    if len(payload) >= usize:
                        method = 0
                        payload = data
                csize = len(payload)
                lfh = struct.pack(
                    "<IHHHHHIIIHH",
                    0x04034B50, 20, 0x0800, method, dos_time, dos_date,
                    crc, csize, usize, len(fname), 0,
                )
                fp.write(lfh)
                fp.write(fname)
                fp.write(payload)
                cdfh = struct.pack(
                    "<IHHHHHHIIIHHHHHII",
                    0x02014B50, 20, 20, 0x0800, method, dos_time, dos_date,
                    crc, csize, usize, len(fname), 0, 0, 0, 0, 0, offset,
                )
                central_dir.append(cdfh + fname)
                offset += len(lfh) + len(fname) + csize

            cd_offset = offset
            cd_bytes = b"".join(central_dir)
            fp.write(cd_bytes)
            eocd = struct.pack(
                "<IHHHHIIH",
                0x06054B50, 0, 0, len(out_entries), len(out_entries),
                len(cd_bytes), cd_offset, 0,
            )
            fp.write(eocd)
        with zipfile.ZipFile(tmp) as zcheck:
            if zcheck.testzip() is not None:
                raise RuntimeError("zlib9 zip verification failed")
        os.replace(tmp, dst)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def _write_sb3_zopfli(dst, out_entries, store_project):
    """Write .sb3 compressing deflate entries via zopfli (RFC 1951), verified with testzip."""
    import struct
    import time
    import zopfli.zlib

    now = time.localtime()
    dos_time = (now.tm_hour << 11) | (now.tm_min << 5) | (now.tm_sec // 2)
    dos_date = ((max(now.tm_year, 1980) - 1980) << 9) | (now.tm_mon << 5) | now.tm_mday

    fd, tmp = tempfile.mkstemp(suffix=".sb3", dir=os.path.dirname(os.path.abspath(dst)) or ".")
    os.close(fd)
    try:
        central_dir = []
        offset = 0
        with open(tmp, "wb") as fp:
            for name, data in out_entries:
                fname = name.encode("utf-8")
                crc = zlib.crc32(data) & 0xFFFFFFFF
                usize = len(data)
                if store_project and name == "project.json":
                    method = 0
                    payload = data
                else:
                    method = 8
                    zdata = zopfli.zlib.compress(data)
                    # Strip 2-byte zlib header and 4-byte Adler32 trailer -> raw RFC 1951 DEFLATE
                    payload = zdata[2:-4]
                csize = len(payload)
                lfh = struct.pack(
                    "<IHHHHHIIIHH",
                    0x04034B50, 20, 0x0800, method, dos_time, dos_date,
                    crc, csize, usize, len(fname), 0,
                )
                fp.write(lfh)
                fp.write(fname)
                fp.write(payload)
                cdfh = struct.pack(
                    "<IHHHHHHIIIHHHHHII",
                    0x02014B50, 20, 20, 0x0800, method, dos_time, dos_date,
                    crc, csize, usize, len(fname), 0, 0, 0, 0, 0, offset,
                )
                central_dir.append(cdfh + fname)
                offset += len(lfh) + len(fname) + csize

            cd_offset = offset
            cd_bytes = b"".join(central_dir)
            fp.write(cd_bytes)
            eocd = struct.pack(
                "<IHHHHIIH",
                0x06054B50, 0, 0, len(out_entries), len(out_entries),
                len(cd_bytes), cd_offset, 0,
            )
            fp.write(eocd)
        with zipfile.ZipFile(tmp) as zcheck:
            if zcheck.testzip() is not None:
                raise RuntimeError("zopfli zip verification failed")
        os.replace(tmp, dst)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def write_sb3(dst, out_entries, store_project):
    try:
        import zopfli.zlib  # noqa: F401
    except ImportError:
        _write_sb3_zlib9(dst, out_entries, store_project)
        return
    try:
        _write_sb3_zopfli(dst, out_entries, store_project)
    except Exception:
        _write_sb3_zlib9(dst, out_entries, store_project)


def main(argv):
    keep_defaults = "--keep-defaults" in argv
    store_project = "--store-project" in argv
    # TurboWarp's _twconfig_ comment is kept by default; use --drop-twconfig to remove it.
    keep_twconfig = "--drop-twconfig" not in argv
    no_mangle = "--no-mangle" in argv
    no_peephole = "--no-peephole" in argv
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
            data = shrink(
                project,
                keep_defaults=keep_defaults,
                keep_twconfig=keep_twconfig,
                no_mangle=no_mangle,
                no_peephole=no_peephole,
            ).encode("utf-8")
            new_json = len(data)
        out_entries.append((name, data))

    if project is None:
        print("shrink_sb3: no project.json", file=sys.stderr)
        return 1

    src_size = os.path.getsize(src)
    write_sb3(dst, out_entries, store_project)

    print("shrink_sb3: project.json %d -> %d (-%.1f%%), sb3 %d -> %d" % (
        old_json, new_json, 100.0 * (old_json - new_json) / max(old_json, 1),
        src_size, os.path.getsize(dst)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
