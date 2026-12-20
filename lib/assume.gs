# Persistent assumption store and real inequality helpers (as_op).
# Uses unified 2-slot bound storage (lo=2*idx-1, hi=2*idx) and stride-6 flat interval frames.

var as_cnt = 0;
list as_var;
list as_dom;
list as_neq_csv;
list as_vsign;
list as_cmp1;

list as_bh;
list as_bt;
list as_bs;
list as_brok;
list as_brn;
list as_brd;
list as_bfok;
list as_bfv;

var as_b_cnt = 0;
list as_bak;
list as_neq_tmp;
list as_arg_copy;

proc as_clear_all {
    as_cnt = 0;
    delete as_var; delete as_dom; delete as_neq_csv;
    delete as_vsign; delete as_cmp1;
    delete as_bh; delete as_bt; delete as_bs;
    delete as_brok; delete as_brn; delete as_brd;
    delete as_bfok; delete as_bfv;
}

func as_find_raw(nm) {
    if as_cnt == 0 { return 0; }
    local key = "#" & norm_ident($nm);
    local i = 1;
    until i > as_cnt {
        if ("#" & as_var[i]) == key { return i; }
        i++;
    }
    return 0;
}

func as_find_var(nm) {
    if as_cnt == 0 or is_bound_var($nm) { return 0; }
    return as_find_raw($nm);
}

proc as_forget_var nm {
    local idx = as_find_raw($nm);
    if idx > 0 {
        local s = 2 * idx - 1;
        delete as_var[idx]; delete as_dom[idx]; delete as_neq_csv[idx];
        delete as_vsign[idx]; delete as_cmp1[idx];
        repeat 2 {
            delete as_bh[s]; delete as_bt[s]; delete as_bs[s];
            delete as_brok[s]; delete as_brn[s]; delete as_brd[s];
            delete as_bfok[s]; delete as_bfv[s];
        }
        as_cnt--;
    }
}

func as_ensure_var(nm) {
    local idx = as_find_raw($nm);
    if idx > 0 { return idx; }
    as_cnt++;
    add norm_ident($nm) to as_var;
    add 0 to as_dom;
    add "" to as_neq_csv;
    add 4 to as_vsign;
    add 4 to as_cmp1;
    repeat 2 {
        add 0 to as_bh; add "0" to as_bt; add 0 to as_bs;
        add 0 to as_brok; add 0 to as_brn; add 1 to as_brd;
        add 0 to as_bfok; add 0 to as_bfv;
    }
    return as_cnt;
}

proc as_backup {
    as_b_cnt = as_cnt;
    delete as_bak;
    local i = 1;
    until i > as_cnt {
        local s = 2 * i - 1;
        add as_var[i] to as_bak; add as_dom[i] to as_bak; add as_neq_csv[i] to as_bak;
        add as_bh[s] to as_bak; add as_bt[s] to as_bak; add as_bs[s] to as_bak;
        add as_bh[s + 1] to as_bak; add as_bt[s + 1] to as_bak; add as_bs[s + 1] to as_bak;
        i++;
    }
}

proc as_restore {
    as_clear_all;
    local se = err;
    err = "";
    local i = 1;
    until i > as_b_cnt {
        local b = (i - 1) * 9;
        local idx = as_ensure_var(as_bak[b + 1]);
        as_dom[idx] = as_bak[b + 2];
        as_neq_csv[idx] = as_bak[b + 3];
        local s = 2 * idx - 1;
        as_bh[s] = as_bak[b + 4]; as_bt[s] = as_bak[b + 5]; as_bs[s] = as_bak[b + 6];
        as_bh[s + 1] = as_bak[b + 7]; as_bt[s + 1] = as_bak[b + 8]; as_bs[s + 1] = as_bak[b + 9];
        as_refresh_cache idx;
        i++;
    }
    err = se;
}

func as_parse_const_node(txt) {
    local se = err;
    err = "";
    parse_text $txt;
    if parse_ok == false or err != "" or parse_root == 0 { err = se; return 0; }
    local r = parse_root;
    rules_simplify r;
    if err == "" and rules_simplify != 0 { r = rules_simplify; } else { err = ""; }
    err = se;
    return r;
}

func as_cmp_nodes(na, nb) {
    if $na == 0 or $nb == 0 { return 99; }
    local se = err;
    err = ""; mk_cmp $na, $nb, 2;
    if err == "" and mk_cmp != 0 and nd_kind[mk_cmp] == K.Bool and nd_num[mk_cmp] == 1 { err = se; return 0; }
    err = ""; mk_cmp $na, $nb, 0;
    if err == "" and mk_cmp != 0 and nd_kind[mk_cmp] == K.Bool and nd_num[mk_cmp] == 1 { err = se; return -1; }
    err = ""; mk_cmp $na, $nb, 1;
    if err == "" and mk_cmp != 0 and nd_kind[mk_cmp] == K.Bool and nd_num[mk_cmp] == 1 { err = se; return 1; }
    err = se;
    return 99;
}

func as_cmp_txt(ta, tb) {
    return as_cmp_nodes(as_parse_const_node($ta), as_parse_const_node($tb));
}

proc as_split_neq csv {
    delete as_neq_tmp;
    local cur = "";
    local i = 1;
    until i > length($csv) {
        if $csv[i] == "|" {
            if length(cur) > 0 { add cur to as_neq_tmp; cur = ""; }
        } else { cur &= $csv[i]; }
        i++;
    }
    if length(cur) > 0 { add cur to as_neq_tmp; }
}

func as_join_neq() {
    if length(as_neq_tmp) == 0 { return ""; }
    local out = "|";
    local i = 1;
    until i > length(as_neq_tmp) { out &= as_neq_tmp[i] & "|"; i++; }
    return out;
}

func as_calc_target_sign(s, lnode, hnode, tgt) {
    local vs = 4;
    if as_bh[$s] == 1 and $lnode != 0 {
        local c0 = as_cmp_nodes($lnode, $tgt);
        if c0 == 1 or (c0 == 0 and as_bs[$s] == 1) { vs = 1; }
        elif c0 == 0 {
            if as_bh[$s + 1] == 1 and $hnode != 0 and as_cmp_nodes($hnode, $tgt) == 0 and as_bs[$s + 1] == 0 { vs = 0; }
            else { vs = 2; }
        }
    }
    if vs == 4 and as_bh[$s + 1] == 1 and $hnode != 0 {
        local ch0 = as_cmp_nodes($hnode, $tgt);
        if ch0 == -1 or (ch0 == 0 and as_bs[$s + 1] == 1) { vs = -1; }
        elif ch0 == 0 { vs = 3; }
    }
    return vs;
}

proc as_refresh_cache idx {
    local se = err;
    err = "";
    local s = 2 * $idx - 1;
    local lnode = 0;
    local hnode = 0;
    local side = 0;
    until side > 1 {
        local sl = s + side;
        as_brok[sl] = 0; as_bfok[sl] = 0;
        if as_bh[sl] == 1 {
            local bn = as_parse_const_node(as_bt[sl]);
            if side == 0 { lnode = bn; } else { hnode = bn; }
            if bn != 0 {
                if nd_kind[bn] == K.Num {
                    as_brok[sl] = 1; as_brn[sl] = nd_num[bn]; as_brd[sl] = nd_den[bn];
                }
                env_clear; eval_expr bn;
                if err == "" and is_finite_num(eval_expr) { as_bfok[sl] = 1; as_bfv[sl] = eval_expr; }
                err = "";
            }
        }
        side++;
    }
    mk_num 0, 1; local n0 = mk_num;
    mk_num 1, 1; local n1 = mk_num;
    as_vsign[$idx] = as_calc_target_sign(s, lnode, hnode, n0);
    as_cmp1[$idx] = as_calc_target_sign(s, lnode, hnode, n1);
    err = se;
}

var as_tmp_btxt = "";

func as_validate_and_tighten(idx) {
    return vm_ineq(2, $idx, 0);
}

func as_add_bound(nm, op, btxt) {
    as_tmp_btxt = $btxt;
    return vm_ineq(4, $nm, $op);
}

func as_add_prop(nm, prop) {
    local v = norm_ident($nm);
    if not is_simple_ident(v) or is_reserved_ident(v) { set_err "assume 参数无效"; return 0; }
    local p = "#" & norm_ident($prop);
    if p == "#real" { local idx = as_ensure_var(v); as_refresh_cache idx; return 1; }
    if p == "#positive" { return as_add_bound(v, 1, "0"); }
    if p == "#negative" { return as_add_bound(v, 0, "0"); }
    if p == "#nonnegative" { return as_add_bound(v, 4, "0"); }
    if p == "#nonpositive" { return as_add_bound(v, 3, "0"); }
    if p == "#nonzero" { return as_add_bound(v, 5, "0"); }
    local want_dom = 0;
    if p == "#integer" or p == "#int" { want_dom = 1; }
    elif p == "#even" { want_dom = 2; }
    elif p == "#odd" { want_dom = 3; }
    else { set_err "assume 参数无效"; return 0; }
    local idx = as_ensure_var(v);
    local cur_dom = as_dom[idx];
    if (cur_dom == 2 and want_dom == 3) or (cur_dom == 3 and want_dom == 2) { set_err "假设条件矛盾"; return 0; }
    if want_dom > cur_dom { as_dom[idx] = want_dom; }
    return as_validate_and_tighten(idx);
}

func as_is_prop_kw(s) {
    local p = "#" & norm_ident(trim($s));
    return p == "#integer" or p == "#int" or p == "#even" or p == "#odd" or p == "#real" or p == "#positive" or p == "#negative" or p == "#nonnegative" or p == "#nonpositive" or p == "#nonzero";
}

func as_apply_cmp_ast(root) {
    return vm_laplace(11, $root, 0, 0);
}

func as_list_node() {
    return vm_ineq(3, 0, 0);
}

func cmd_assume_node() {
    if arg_count < 1 { set_err "assume 需要至少 1 个参数"; return 0; }
    delete as_arg_copy;
    local ac = arg_count;
    local k = 1;
    until k > ac { add trim(args[k]) to as_arg_copy; k++; }
    as_backup;
    local i = 1;
    local ok = 1;
    until i > ac or ok == 0 or err != "" {
        local a1 = as_arg_copy[i];
        if i < ac and is_simple_ident(a1) and as_is_prop_kw(as_arg_copy[i + 1]) {
            ok = as_add_prop(a1, as_arg_copy[i + 1]);
            i += 2;
        } else {
            local eq = find_top_eq(a1);
            if eq > 0 { a1 = substr(a1, 1, eq - 1) & " == " & substr(a1, eq + 1, length(a1)); }
            parse_text a1;
            if parse_ok == false or err != "" {
                if length(err) == 0 { set_err "assume 参数无效"; }
                ok = 0;
            } else {
                ok = as_apply_cmp_ast(parse_root);
            }
            i++;
        }
    }
    if ok == 0 or err != "" {
        local keep_err = err;
        if length(keep_err) == 0 { keep_err = "assume 参数无效"; }
        as_restore;
        set_err keep_err;
        return 0;
    }
    return as_list_node();
}

func cmd_assumptions_node() {
    if arg_count != 0 { set_err "assumptions 需要 0 个参数"; return 0; }
    return as_list_node();
}

func cmd_forget_node() {
    if arg_count == 0 { as_clear_all; return as_list_node(); }
    delete as_arg_copy;
    local i = 1;
    until i > arg_count {
        local vt = norm_ident(trim(args[i]));
        if not is_simple_ident(vt) { set_err "forget 的变量无效"; return 0; }
        add vt to as_arg_copy;
        i++;
    }
    i = 1;
    until i > length(as_arg_copy) { as_forget_var as_arg_copy[i]; i++; }
    return as_list_node();
}

func as_var_sign(nm) {
    local idx = as_find_var($nm);
    if idx == 0 { return 4; }
    return as_vsign[idx];
}

func as_linear_offset_sign(root, off_n, off_d) {
    if as_cnt == 0 or $root == 0 { return 4; }
    return vm_laplace(30, $root, $off_n, $off_d);
}

func as_linear_sign(node) {
    return as_linear_offset_sign($node, 0, 1);
}

func as_cmp_one_sign(node) {
    if $node == 0 or as_cnt == 0 { return 4; }
    if nd_kind[$node] == K.Var and not is_big($node) {
        local idx = as_find_var(nd_txt[$node]);
        if idx > 0 { return as_cmp1[idx]; }
        return 4;
    }
    return as_linear_offset_sign($node, -1, 1);
}

func as_in_open_unit(node) {
    if $node == 0 or as_cnt == 0 { return false; }
    return as_linear_offset_sign($node, -1, 1) == -1 and as_linear_offset_sign($node, 1, 1) == 1;
}

func as_int_parity(root) {
    if $root == 0 { return 0; }
    local k = nd_kind[$root];
    if k == K.Num {
        if nd_den[$root] == 1 {
            if nd_num[$root] % 2 == 0 { return 2; }
            return 3;
        }
        return 0;
    }
    if as_cnt == 0 and k == K.Var and not is_big($root) { return 0; }
    return vm_laplace(8, $root, 0, 0);
}

func as_int_nonneg(root) {
    if as_int_parity($root) == 0 { return false; }
    local s = as_linear_offset_sign($root, 0, 1);
    return s == 1 or s == 2 or s == 0;
}

func as_expr_is_real(root) {
    if $root == 0 or as_cnt == 0 or cx_needs($root) or arena_may_be_complex($root) { return false; }
    return vm_laplace(10, $root, 0, 0) == 1;
}

func as_extract_pi_mult(arg) {
    if $arg == 0 { return 0; }
    if nd_kind[$arg] == K.Pi or nd_kind[$arg] == K.EulerGamma { return 3; }
    if as_cnt == 0 or nd_kind[$arg] != K.Mul { return 0; }
    return vm_laplace(9, $arg, 0, 0);
}

# ---- Stride-6 Flat Real Inequality Interval Frames (as_op) ---------------

list iq_iv;
list iq_f_base;
var iq_f_depth = 0;
list iq_roots;
list iq_in_nodes;
var iq_tmp_lt = 0;
var iq_tmp_ln = 0;
var iq_tmp_lo = 0;
var iq_last_ho = 0;
var iq_upd_val = 0;

proc iq_push_frame {
    iq_f_depth++;
    local b = floor(length(iq_iv) / 6) + 1;
    if iq_f_depth > length(iq_f_base) { add b to iq_f_base; } else { iq_f_base[iq_f_depth] = b; }
}

proc iq_pop_frame {
    if iq_f_depth > 0 {
        local want = (iq_f_base[iq_f_depth] - 1) * 6;
        until length(iq_iv) <= want { delete iq_iv[length(iq_iv)]; }
        iq_f_depth--;
    }
}

func iq_eval_sign_at(expr, vname, pt) {
    local se = err;
    err = "";
    subst_clear; subst_add $vname, $pt; subst_expr $expr;
    if err != "" or subst_expr == 0 { err = se; return 99; }
    local val = la_simp(subst_expr);
    if val == 0 or nd_kind[val] == K.UN or nd_kind[val] == K.Inf or cx_has_i(val) or not cx_is_const_real(val) {
        err = se; return 99;
    }
    if is_zero_strong(val) { err = se; return 0; }
    mk_num 0, 1;
    local c = as_cmp_nodes(val, mk_num);
    if c == -1 or c == 0 or c == 1 { err = se; return c; }
    env_clear; eval_expr val;
    local fv = eval_expr;
    local fok = (err == "" and is_finite_num(fv));
    err = se;
    if fok {
        if fv > 1e-12 { return 1; }
        if fv < -1e-12 { return -1; }
    }
    return 99;
}

proc iq_add_root_sorted r {
    if $r != 0 and cx_is_const_real($r) and not cx_has_i($r) {
        local pos = 1;
        local n = length(iq_roots);
        local done = false;
        until pos > n or done {
            local c = as_cmp_nodes($r, iq_roots[pos]);
            if c == 0 { return 0; }
            if c == -1 { done = true; } else { pos++; }
        }
        if pos > n { add $r to iq_roots; } else { insert $r at iq_roots[pos]; }
    }
}

func as_op(op, a, b, c) {
    local res = 0;
    if $op == 1 {
        if $a == 1 { iq_push_frame; res = iq_f_depth; }
        elif $a == 2 { iq_pop_frame; res = 1; }
        elif $a == 3 {
            local top = floor(length(iq_iv) / 6);
            if $b < iq_f_depth { top = iq_f_base[$b + 1] - 1; }
            res = top - iq_f_base[$b] + 1;
        }
        elif $a == 4 { iq_tmp_lt = $b; iq_tmp_ln = $c; res = 1; }
        elif $a == 5 { iq_tmp_lo = $b; res = 1; }
        elif $a == 6 {
            add iq_tmp_lt to iq_iv; add iq_tmp_ln to iq_iv; add iq_tmp_lo to iq_iv;
            add $b to iq_iv; add $c to iq_iv; add iq_last_ho to iq_iv;
            res = 1;
        }
        elif $a == 7 { iq_last_ho = $b; res = 1; }
        elif $a == 8 {
            local dst_off = (iq_f_base[$b] - 1) * 6;
            local src_b = iq_f_base[$c];
            local src_t = floor(length(iq_iv) / 6);
            if $c < iq_f_depth { src_t = iq_f_base[$c + 1] - 1; }
            local wcnt = (src_t - src_b + 1) * 6;
            local src_off = (src_b - 1) * 6;
            local k = 1;
            until k > wcnt { iq_iv[dst_off + k] = iq_iv[src_off + k]; k++; }
            local want_len = dst_off + wcnt;
            until length(iq_iv) <= want_len { delete iq_iv[length(iq_iv)]; }
            iq_f_depth = $b;
            res = floor(wcnt / 6);
        }
    } elif $op == 2 {
        res = iq_iv[(iq_f_base[$a] + $b - 2) * 6 + $c];
    } elif $op == 3 {
        if $c == 0 { iq_upd_val = $b; }
        else { iq_iv[(iq_f_base[$a] + $b - 2) * 6 + $c] = iq_upd_val; }
        res = 1;
    } elif $op == 4 {
        res = as_cmp_nodes($a, $b);
    } elif $op == 5 {
        if $a == 1 { delete iq_roots; res = 1; }
        elif $a == 2 {
            if $b != 0 and is_container($b) {
                local i = 1;
                until i > nd_den[$b] { iq_add_root_sorted ct_elems[nd_num[$b] + i - 1]; i++; }
            }
            res = length(iq_roots);
        }
        elif $a == 3 { res = length(iq_roots); }
        elif $a == 4 { res = iq_roots[$b]; }
        elif $a == 5 { iq_add_root_sorted $b; res = length(iq_roots); }
    } elif $op == 6 {
        if $a == 1 { mk_num -1, 1; mk_add $b, mk_num; res = mk_add; }
        elif $a == 2 { mk_add $b, $c; local sm = mk_add; mk_num 1, 2; mk_mul mk_num, sm; res = mk_mul; }
        else { mk_num 1, 1; mk_add $b, mk_num; res = mk_add; }
        rules_simplify res;
        if err == "" and rules_simplify != 0 { res = rules_simplify; } else { err = ""; }
    } elif $op == 7 {
        res = iq_eval_sign_at($a, $b, $c);
    } elif $op == 9 {
        res = vm_laplace(3, $a, $b, $c);
    } elif $op == 10 {
        res = vm_laplace(4, $a, $b, -2);
    } elif $op == 11 {
        mk_cmp_node $a, $b, $c;
        res = mk_cmp_node;
    } elif $op == 12 {
        if $a == 1 { res = length(iq_in_nodes); } else { res = iq_in_nodes[$b]; }
    } elif $op == 13 {
        if $a == 1 { set_err "solve 暂不支持该不等式"; }
        elif $a == 2 { set_err "solve 不等式不支持复数"; }
        elif $a == 3 { set_err "assume 参数无效"; }
        elif $a == 4 { set_err "假设条件矛盾"; }
    } elif $op == 14 {
        if cx_needs($a) or arena_may_be_complex($a) { res = 1; }
    } elif $op == 15 {
        mk_cmp $a, $b, $c;
        if mk_cmp != 0 and nd_kind[mk_cmp] == K.Bool {
            if nd_num[mk_cmp] == 0 { set_err "假设条件矛盾"; } else { res = 1; }
        } else { set_err "assume 参数无效"; }
    } elif $op == 16 {
        local s1 = floor($b / 10);
        local rop = $b % 10;
        if s1 == 0 {
            set_err "assume 参数无效";
        } else {
            if s1 == 2 {
                if rop == 0 { rop = 1; } elif rop == 1 { rop = 0; }
                elif rop == 3 { rop = 4; } elif rop == 4 { rop = 3; }
            }
            pr_expr $c;
            res = as_add_bound($a, rop, pr_out);
            if res == 0 and length(err) == 0 { set_err "假设条件矛盾"; }
        }
    } elif $op == 17 {
        if $a == 0 { if not is_big($b) { res = as_find_var(nd_txt[$b]); } }
        elif $a == 1 { res = as_bh[$b]; }
        elif $a == 2 { res = as_bs[$b]; }
        elif $a == 3 { res = as_brok[$b]; }
        elif $a == 4 { res = as_brn[$b]; }
        elif $a == 5 { res = as_brd[$b]; }
        elif $a == 6 { res = as_bfok[$b]; }
        elif $a == 7 { res = as_bfv[$b]; }
    } elif $op == 18 {
        if $a == 1 { res = as_cnt; }
        elif $a == 2 { res = as_var[$b]; }
        elif $a == 3 { res = as_dom[$b]; }
        elif $a == 4 { res = as_bt[$b]; }
        elif $a == 5 { as_bh[$b] = $c; res = $c; }
        elif $a == 6 { as_bt[$b] = $c; res = 1; }
        elif $a == 7 { as_bs[$b] = $c; res = $c; }
        elif $a == 8 { res = as_ensure_var($b); }
        elif $a == 9 { as_refresh_cache $b; res = 1; }
        elif $a == 10 { res = as_parse_const_node($b); }
        elif $a == 11 { res = as_cmp_txt($b, $c); }
        elif $a == 12 { if is_int_node($b) { res = 1; } }
        elif $a == 13 { as_split_neq as_neq_csv[$b]; res = length(as_neq_tmp); }
        elif $a == 14 { res = as_neq_tmp[$b]; }
        elif $a == 15 { delete as_neq_tmp[$b]; res = length(as_neq_tmp); }
        elif $a == 16 { as_neq_csv[$b] = as_join_neq(); res = 1; }
        elif $a == 17 { add $c to as_neq_tmp; as_neq_csv[$b] = as_join_neq(); res = 1; }
        elif $a == 18 {
            local dnm = "real";
            if $b == 1 { dnm = "integer"; } elif $b == 2 { dnm = "even"; } elif $b == 3 { dnm = "odd"; }
            specfunc_raw dnm, $c;
            res = specfunc_raw;
        }
        elif $a == 19 { pr_expr $b; res = pr_out; }
        elif $a == 20 { res = as_tmp_btxt; }
    }
    return res;
}
