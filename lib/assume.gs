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

func as_find_var(nm) {
    if as_cnt == 0 { return 0; }
    local key = "#" & norm_ident($nm);
    local i = 1;
    until i > as_cnt {
        if ("#" & as_var[i]) == key { return i; }
        i++;
    }
    return 0;
}

proc as_forget_var nm {
    local idx = as_find_var($nm);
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
    local idx = as_find_var($nm);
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
        if c0 > 0 or (c0 == 0 and as_bs[$s] == 1) { vs = 1; }
        elif c0 == 0 {
            if as_bh[$s + 1] == 1 and $hnode != 0 and as_cmp_nodes($hnode, $tgt) == 0 and as_bs[$s + 1] == 0 { vs = 0; }
            else { vs = 2; }
        }
    }
    if vs == 4 and as_bh[$s + 1] == 1 and $hnode != 0 {
        local ch0 = as_cmp_nodes($hnode, $tgt);
        if ch0 < 0 or (ch0 == 0 and as_bs[$s + 1] == 1) { vs = -1; }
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

func as_validate_and_tighten(idx) {
    local dom = as_dom[$idx];
    local s = 2 * $idx - 1;
    if dom >= 1 {
        local side = 0;
        until side > 1 {
            local sl = s + side;
            if as_bh[sl] == 1 {
                local bn = as_parse_const_node(as_bt[sl]);
                if bn == 0 { return 0; }
                local step_d = 1 - 2 * side;
                local ib = 0;
                if as_bs[sl] == 1 {
                    local fc0 = specfunc_floor_ceil_const(bn, side);
                    if fc0 == 0 or not is_int_node(fc0) { return 0; }
                    mk_num step_d, 1; mk_add fc0, mk_num; ib = mk_add;
                } else {
                    ib = specfunc_floor_ceil_const(bn, 1 - side);
                    if ib == 0 or not is_int_node(ib) { return 0; }
                }
                local bp = as_int_parity(ib);
                if (dom == 2 and bp == 3) or (dom == 3 and bp == 2) {
                    mk_num step_d, 1; mk_add ib, mk_num; ib = mk_add;
                }
                pr_expr ib;
                as_bt[sl] = pr_out;
                as_bs[sl] = 0;
            }
            side++;
        }
    }
    local changed = true;
    until not changed {
        changed = false;
        as_split_neq as_neq_csv[$idx];
        local wi = 1;
        local nlen = length(as_neq_tmp);
        until wi > nlen {
            local pt = as_neq_tmp[wi];
            local drop = false;
            if as_bh[s] == 1 {
                local cl = as_cmp_txt(pt, as_bt[s]);
                if cl < 0 or (cl == 0 and as_bs[s] == 1) { drop = true; }
                elif cl == 0 { as_bs[s] = 1; drop = true; changed = true; }
            }
            if not drop and as_bh[s + 1] == 1 {
                local ch = as_cmp_txt(pt, as_bt[s + 1]);
                if ch > 0 or (ch == 0 and as_bs[s + 1] == 1) { drop = true; }
                elif ch == 0 { as_bs[s + 1] = 1; drop = true; changed = true; }
            }
            if drop { delete as_neq_tmp[wi]; nlen--; } else { wi++; }
        }
        as_neq_csv[$idx] = as_join_neq();
        if changed and dom >= 1 {
            local side = 0;
            until side > 1 {
                local sl = s + side;
                if as_bh[sl] == 1 and as_bs[sl] == 1 {
                    local bn2 = as_parse_const_node(as_bt[sl]);
                    local stp = 1;
                    if dom >= 2 { stp = 2; }
                    if side == 1 { stp = 0 - stp; }
                    mk_num stp, 1; mk_add bn2, mk_num; pr_expr mk_add;
                    as_bt[sl] = pr_out; as_bs[sl] = 0;
                }
                side++;
            }
        }
    }
    if as_bh[s] == 1 and as_bh[s + 1] == 1 {
        local cb = as_cmp_txt(as_bt[s], as_bt[s + 1]);
        if cb == 99 { return 0; }
        if cb > 0 or (cb == 0 and (as_bs[s] == 1 or as_bs[s + 1] == 1)) {
            set_err "假设条件矛盾";
            return 0;
        }
    }
    as_refresh_cache $idx;
    return 1;
}

func as_add_bound(nm, op, btxt) {
    local idx = as_ensure_var($nm);
    local s = 2 * idx - 1;
    if $op == 1 or $op == 4 or $op == 0 or $op == 3 {
        local is_hi = ($op == 0 or $op == 3);
        local sl = s;
        if is_hi { sl = s + 1; }
        local st = 0;
        if $op == 1 or $op == 0 { st = 1; }
        if as_bh[sl] == 0 {
            as_bh[sl] = 1; as_bt[sl] = $btxt; as_bs[sl] = st;
        } else {
            local c = as_cmp_txt($btxt, as_bt[sl]);
            if c == 99 { set_err "assume 参数无效"; return 0; }
            if (not is_hi and c > 0) or (is_hi and c < 0) {
                as_bt[sl] = $btxt; as_bs[sl] = st;
            } elif c == 0 and st == 1 {
                as_bs[sl] = 1;
            }
        }
    } elif $op == 2 or $op == 7 {
        if as_add_bound($nm, 4, $btxt) == 0 { return 0; }
        if as_add_bound($nm, 3, $btxt) == 0 { return 0; }
        if as_dom[idx] >= 1 {
            local bp = as_int_parity(as_parse_const_node($btxt));
            if bp == 0 or (as_dom[idx] == 2 and bp != 2) or (as_dom[idx] == 3 and bp != 3) {
                set_err "假设条件矛盾";
                return 0;
            }
        }
        return 1;
    } elif $op == 5 {
        as_split_neq as_neq_csv[idx];
        local dup = false;
        local k = 1;
        until k > length(as_neq_tmp) or dup {
            if as_cmp_txt(as_neq_tmp[k], $btxt) == 0 { dup = true; }
            k++;
        }
        if not dup { add $btxt to as_neq_tmp; as_neq_csv[idx] = as_join_neq(); }
    }
    return as_validate_and_tighten(idx);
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
    ctb_begin K.List;
    local i = 1;
    until i > as_cnt {
        mk_var as_var[i];
        local vn = mk_var;
        local s = 2 * i - 1;
        local dom = as_dom[i];
        if dom >= 1 {
            local dnm = "integer";
            if dom == 2 { dnm = "even"; } elif dom == 3 { dnm = "odd"; }
            specfunc_raw dnm, vn; ctb_add specfunc_raw;
        } elif as_bh[s] == 0 and as_bh[s + 1] == 0 and length(as_neq_csv[i]) == 0 {
            specfunc_raw "real", vn; ctb_add specfunc_raw;
        }
        if as_bh[s] == 1 and as_bh[s + 1] == 1 {
            local lnode = as_parse_const_node(as_bt[s]);
            local hnode = as_parse_const_node(as_bt[s + 1]);
            if as_bs[s] == 0 and as_bs[s + 1] == 0 and as_cmp_nodes(lnode, hnode) == 0 {
                mk_cmp_node vn, lnode, 2; ctb_add mk_cmp_node;
            } else {
                mk_cmp_node lnode, vn, 3 - 3 * as_bs[s]; local c1 = mk_cmp_node;
                mk_cmp_node vn, hnode, 3 - 3 * as_bs[s + 1]; local c2 = mk_cmp_node;
                mk_cmp_node c1, c2, 6; ctb_add mk_cmp_node;
            }
        } elif as_bh[s] == 1 {
            mk_cmp_node vn, as_parse_const_node(as_bt[s]), 4 - 3 * as_bs[s]; ctb_add mk_cmp_node;
        } elif as_bh[s + 1] == 1 {
            mk_cmp_node vn, as_parse_const_node(as_bt[s + 1]), 3 - 3 * as_bs[s + 1]; ctb_add mk_cmp_node;
        }
        if length(as_neq_csv[i]) > 0 {
            as_split_neq as_neq_csv[i];
            local k = 1;
            until k > length(as_neq_tmp) {
                mk_cmp_node vn, as_parse_const_node(as_neq_tmp[k]), 5;
                ctb_add mk_cmp_node;
                k++;
            }
        }
        i++;
    }
    ctb_end;
    return ctb_out;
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

list asl_stk;

func as_linear_offset_sign(root, off_n, off_d) {
    if as_cnt == 0 or $root == 0 { return 4; }
    delete asl_stk;
    local sp = 1;
    add $root to asl_stk;
    local has_lo = 1; local has_hi = 1;
    local lo_open = 0; local hi_open = 0;
    local use_float = 0;
    local lo_n = $off_n; local lo_d = $off_d;
    local hi_n = $off_n; local hi_d = $off_d;
    local lo_f = $off_n / $off_d; local hi_f = lo_f;
    local terms = 0;
    until sp == 0 {
        local cur = asl_stk[sp];
        sp--;
        if nd_kind[cur] == K.Add {
            sp++; if sp > length(asl_stk) { add nd_b[cur] to asl_stk; } else { asl_stk[sp] = nd_b[cur]; }
            sp++; if sp > length(asl_stk) { add nd_a[cur] to asl_stk; } else { asl_stk[sp] = nd_a[cur]; }
        } else {
            terms++;
            if terms > 12 { return 4; }
            local tk = nd_kind[cur];
            if tk == K.Num {
                local cn = nd_num[cur]; local cd = nd_den[cur];
                lo_f += cn / cd; hi_f += cn / cd;
                if use_float == 0 {
                    rat_add lo_n, lo_d, cn, cd; if rok { lo_n = rn; lo_d = rd; } else { err = ""; use_float = 1; }
                    rat_add hi_n, hi_d, cn, cd; if rok { hi_n = rn; hi_d = rd; } else { err = ""; use_float = 1; }
                }
            } else {
                local cn = 1; local cd = 1; local vnm = "";
                if tk == K.Var and not is_big(cur) { vnm = nd_txt[cur]; }
                elif tk == K.Mul {
                    local ma = nd_a[cur]; local mb = nd_b[cur];
                    if nd_kind[ma] == K.Num and nd_kind[mb] == K.Var and not is_big(mb) { cn = nd_num[ma]; cd = nd_den[ma]; vnm = nd_txt[mb]; }
                    elif nd_kind[mb] == K.Num and nd_kind[ma] == K.Var and not is_big(ma) { cn = nd_num[mb]; cd = nd_den[mb]; vnm = nd_txt[ma]; }
                    else { return 4; }
                } else { return 4; }
                local idx = as_find_var(vnm);
                if idx == 0 { return 4; }
                local cf = cn / cd;
                local ls = 2 * idx - 1;
                local hs = ls + 1;
                if cn < 0 { local tmp = ls; ls = hs; hs = tmp; }
                if as_bh[ls] == 0 { has_lo = 0; }
                else {
                    if as_bs[ls] == 1 { lo_open = 1; }
                    if as_brok[ls] == 1 and use_float == 0 {
                        rat_mul cn, cd, as_brn[ls], as_brd[ls];
                        if rok { local pn = rn; local pd = rd; rat_add lo_n, lo_d, pn, pd; if rok { lo_n = rn; lo_d = rd; } else { err = ""; use_float = 1; } }
                        else { err = ""; use_float = 1; }
                    } else { use_float = 1; }
                    if as_bfok[ls] == 1 { lo_f += cf * as_bfv[ls]; } else { has_lo = 0; }
                }
                if as_bh[hs] == 0 { has_hi = 0; }
                else {
                    if as_bs[hs] == 1 { hi_open = 1; }
                    if as_brok[hs] == 1 and use_float == 0 {
                        rat_mul cn, cd, as_brn[hs], as_brd[hs];
                        if rok { local pn = rn; local pd = rd; rat_add hi_n, hi_d, pn, pd; if rok { hi_n = rn; hi_d = rd; } else { err = ""; use_float = 1; } }
                        else { err = ""; use_float = 1; }
                    } else { use_float = 1; }
                    if as_bfok[hs] == 1 { hi_f += cf * as_bfv[hs]; } else { has_hi = 0; }
                }
            }
        }
    }
    if use_float == 0 {
        if has_lo == 1 {
            if lo_n > 0 or (lo_n == 0 and lo_open == 1) { return 1; }
            if lo_n == 0 and lo_open == 0 {
                if has_hi == 1 and hi_n == 0 and hi_open == 0 { return 0; }
                return 2;
            }
        }
        if has_hi == 1 {
            if hi_n < 0 or (hi_n == 0 and hi_open == 1) { return -1; }
            if hi_n == 0 and hi_open == 0 { return 3; }
        }
        return 4;
    }
    if has_lo == 1 and lo_f > 0.000000001 { return 1; }
    if has_hi == 1 and hi_f < -0.000000001 { return -1; }
    return 4;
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
    if nd_kind[$arg] == K.Pi { return 3; }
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
    }
    return res;
}
