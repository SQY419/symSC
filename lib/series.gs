# Taylor series and limits.

func series_find_eq(s) {
    local i = 1;
    until i > length($s) or $s[i] == "=" {
        i++;
    }
    return i;
}


# A substitution can leave an undefined value behind (0/0 at a removable
# singularity folds to undef).  Treat that like an evaluation failure so the
# caller falls back to the quotient-series path instead of expanding undef.
var ser_allow_cx = false;

func ser_invalid(r) {
    if $r == 0 { return true; }
    local k = nd_kind[$r];
    if k == K.UN or k == K.Inf { return true; }
    if k == K.Unknown and not is_known_specfunc(nd_txt[$r]) { return true; }
    if not ser_allow_cx and (cx_has_i($r) or cx_needs($r)) { return true; }
    return false;
}

proc series_eval_value expr, vname, point {
    subst_clear;
    subst_add $vname, $point;
    subst_expr $expr;
    if err != "" {
        series_eval_value = 0;
    } else {
        rules_simplify subst_expr;
        if err != "" { series_eval_value = 0; } else {
            exact_fold rules_simplify;
            if err != "" { series_eval_value = 0; } else {
                local r = exact_fold;
                if ser_invalid(r) { series_eval_value = 0; } else { series_eval_value = r; }
            }
        }
    }
}




proc series_split_quotient root {
    delete lim_num_facs;
    delete lim_den_facs;
    delete lim_stk;
    local sp = 0;
    sp++;
    add $root to lim_stk;
    until sp == 0 {
        local x = lim_stk[sp];
        sp--;
        if nd_kind[x] == K.Mul {
            sp++;
            if sp > length(lim_stk) { add nd_b[x] to lim_stk; } else { lim_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(lim_stk) { add nd_a[x] to lim_stk; } else { lim_stk[sp] = nd_a[x]; }
        } elif nd_kind[x] == K.Pow and nd_num[x] < 0 {
            mk_pow nd_a[x], -nd_num[x];
            add mk_pow to lim_den_facs;
        } else {
            add x to lim_num_facs;
        }
    }
}

list lim_num_facs;
list lim_den_facs;
list lim_stk;

func series_coeff(c, fact) {
    if nd_kind[$c] != K.Num or nd_den[$c] != 1 {
        return 0;
    }
    local cn = nd_num[$c] & "";
    local fn = bi_norm($fact);
    local neg = false;
    if length(cn) > 0 and cn[1] == "-" {
        neg = true;
        cn = substr(cn, 2, length(cn));
    }
    bi_gcd_str cn, fn;
    local g = bi_gcd_str;
    if g == "0" { return 0; }
    bi_div_str cn, g;
    local num = bi_div_str;
    bi_div_str fn, g;
    local den = bi_div_str;
    local out = 0;
    if den == "1" {
        if neg { num = "-" & num; }
        mk_num num + 0, 1;
        out = mk_num;
    } else {
        if length(den) <= 15 {
            mk_num den + 0, 1;
        } else {
            mk_big den;
        }
        local dn = mk_num;
        if length(den) > 15 { dn = mk_big; }
        mk_pow dn, -1;
        local inv = mk_pow;
        if num == "1" {
            if neg {
                mk_num -1, 1;
                local minus = mk_num;
                mk_mul minus, inv;
                out = mk_mul;
            } else {
                out = inv;
            }
        } else {
            if neg { num = "-" & num; }
            if length(num) <= 15 {
                mk_num num + 0, 1;
            } else {
                mk_big num;
            }
            local nn = mk_num;
            if length(num) > 15 { nn = mk_big; }
            mk_mul nn, inv;
            out = mk_mul;
        }
    }
    return out;
}

func series_diff(e, v) {
    diff_expr $e, $v;
    if err != "" {
        if ("#" & err) != "#表达式过大" and ("#" & err) != "#计算步数超限" { err = ""; }
        return 0;
    }
    rules_simplify diff_expr;
    if err != "" {
        if ("#" & err) != "#表达式过大" and ("#" & err) != "#计算步数超限" { err = ""; }
        return 0;
    }
    local d = rules_simplify;
    if ser_invalid(d) { return 0; }
    return d;
}

func series_at(e, v, point) {
    series_eval_value $e, $v, $point;
    return series_eval_value;
}

func series_simp_full(e) {
    rules_simplify $e;
    if err != "" { return 0; }
    local r = rules_simplify;
    frac_tidy r;
    if frac_tidy != 0 {
        r = frac_tidy;
        rules_simplify r;
        if err == "" { r = rules_simplify; }
    }
    if err != "" { return 0; }
    if ser_invalid(r) { return 0; }
    return r;
}

func series_simp(e) {
    rules_simplify $e;
    if err != "" { return 0; }
    local r = rules_simplify;
    if ser_invalid(r) { return 0; }
    return r;
}

func series_subst(e, v, value) {
    subst_clear;
    subst_add $v, $value;
    subst_expr $e;
    if err != "" { return 0; }
    rules_simplify subst_expr;
    if err != "" { return 0; }
    return rules_simplify;
}

proc limit_eval expr, vname, point {
    subst_clear;
    subst_add $vname, $point;
    subst_expr $expr;
    if err != "" {
        limit_eval = 0;
    } else {
        rules_simplify subst_expr;
        if err != "" { limit_eval = 0; } else {
            exact_fold rules_simplify;
            if err != "" { limit_eval = 0; } else { limit_eval = exact_fold; }
        }
    }
}

proc series_build_lim_num {
    if length(lim_num_facs) == 0 {
        mk_num 1, 1;
        series_build_lim_num = mk_num;
    } else {
        local out = lim_num_facs[1];
        local i = 2;
        until i > length(lim_num_facs) {
            mk_mul out, lim_num_facs[i];
            out = mk_mul;
            i++;
        }
        series_build_lim_num = out;
    }
}

proc series_build_lim_den {
    if length(lim_den_facs) == 0 {
        mk_num 1, 1;
        series_build_lim_den = mk_num;
    } else {
        local out = lim_den_facs[1];
        local i = 2;
        until i > length(lim_den_facs) {
            mk_mul out, lim_den_facs[i];
            out = mk_mul;
            i++;
        }
        series_build_lim_den = out;
    }
}

var lim_zo = 0;
var lim_zc = 0;
var lim_sub_depth = 0;

func lim_strict_sgn(n) {
    sign_of $n;
    local s = sign_of;
    if s == 1 or s == -1 { return s; }
    if s == 4 {
        local esav = err;
        err = "";
        env_clear;
        eval_expr $n;
        local out = 0;
        if err == "" and is_finite_num(eval_expr) {
            if eval_expr > 1e-12 { out = 1; }
            elif eval_expr < -1e-12 { out = -1; }
        }
        err = esav;
        return out;
    }
    return 0;
}

proc limit_expr expr, vname, point {
    limit_ok = false;
    limit_expr = vm_series_aux(1, $expr, $vname, $point);
}

proc limit_inf_expr expr, vname {
    limit_ok = false;
    limit_inf_expr = vm_series_aux(2, $expr, $vname, 0);
}

# ------------------------------------------------------- quotient (Laurent) series
list sq_pc;
list sq_qc;
list sq_cc;
var sq_ok = false;

func sq_p(i) {
    local idx = $i + 1;
    if $i < 0 or idx > length(sq_pc) {
        mk_num 0, 1;
        return mk_num;
    }
    return sq_pc[idx];
}

func sq_q(i) {
    local idx = $i + 1;
    if $i < 0 or idx > length(sq_qc) {
        sq_ok = false;
        return 0;
    }
    return sq_qc[idx];
}

# Taylor coefficients of an analytic expression, stored in sq_pc (slot 1) or
# sq_qc (slot 2).  The factorial is built up as an exact integer node and the
# existing series_coeff() does the big-integer reduction.
proc sq_coefs f, v, point, ord, slot {
    if $slot == 1 { delete sq_pc; } else { delete sq_qc; }
    sq_ok = true;
    local cur = $f;
    local fact = 0;
    mk_num 1, 1;
    fact = mk_num;
    local k = 0;
    until k > $ord or sq_ok == false {
        err = "";
        if k > 0 {
            mk_num k, 1;
            mk_mul fact, mk_num;
            fact = mk_mul;
        }
        local raw = series_at(cur, $v, $point);
        if err != "" or raw == 0 {
            sq_ok = false;
            err = "";
        } else {
            local c = raw;
            if k > 0 {
                local cc = series_coeff(raw, int_text(fact));
                if cc != 0 { c = cc; } else {
                    mk_pow fact, -1;
                    mk_mul raw, mk_pow;
                    c = mk_mul;
                }
            }
            if $slot == 1 { add c to sq_pc; } else { add c to sq_qc; }
            k++;
            if k <= $ord {
                local d = series_diff(cur, $v);
                if d == 0 { sq_ok = false; err = ""; } else { cur = d; }
            }
        }
    }
}

var sinf_ok = false;

func series_inf_limit(e, v) {
    sinf_ok = false;
    return vm_series_aux(3, $e, $v, 0);
}

# ------------------------------------------- structural power-series engine
list ps_co;
list ps_sb;
list ps_sl;
list ps_so;
list ps_sg;
list ps_prec;
list ps_b;
list ps_kstk;
var ps_cap = 8;
var ps_z = 0;
var ps_one = 0;
var ps_point = 0;
var ps_vname = "";
var ps_lim_ok = false;
var ps_why = "";
var ps_lim_val = 0;
var ps_side = 0;
var ps_abs_split = false;
var ps_need_more = false;

func ps_has_var(root, vname) {
    if $root == 0 { return 0; }
    delete ps_kstk;
    local sp = 1;
    add $root to ps_kstk;
    local found = 0;
    until sp == 0 or found == 1 {
        local x = ps_kstk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.Var and nd_txt[x] == $vname {
            found = 1;
        } elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(ps_kstk) { add nd_b[x] to ps_kstk; } else { ps_kstk[sp] = nd_b[x]; }
            sp++;
            if sp > length(ps_kstk) { add nd_a[x] to ps_kstk; } else { ps_kstk[sp] = nd_a[x]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
            sp++;
            if sp > length(ps_kstk) { add nd_a[x] to ps_kstk; } else { ps_kstk[sp] = nd_a[x]; }
        } elif k == K.Psi {
            sp++;
            if sp > length(ps_kstk) { add nd_b[x] to ps_kstk; } else { ps_kstk[sp] = nd_b[x]; }
            sp++;
            if sp > length(ps_kstk) { add nd_a[x] to ps_kstk; } else { ps_kstk[sp] = nd_a[x]; }
        }
    }
    return found;
}

func ps_val(n, i) {
    local k = ps_sb[$n] + $i;
    return ps_co[k];
}

proc ps_put n, i, v {
    local k = ps_sb[$n] + $i;
    ps_co[k] = $v;
}

proc ps_new n, off, len {
    ps_sb[$n] = length(ps_co) + 1;
    ps_sl[$n] = $len;
    ps_so[$n] = $off;
    ps_sg[$n] = 1;
    ps_prec[$n] = ps_cap + 1;
    local i = 0;
    until i >= $len {
        add ps_z to ps_co;
        i++;
    }
}

proc ps_norm n {
    local b = ps_sb[$n];
    local l = ps_sl[$n];
    local o = ps_so[$n];
    until l <= 1 or is_zero(ps_co[b]) == false {
        b++;
        l--;
        o++;
    }
    ps_sb[$n] = b;
    ps_sl[$n] = l;
    if is_zero(ps_co[b]) {
        ps_so[$n] = ps_prec[$n];
    } else {
        ps_so[$n] = o;
    }
}

func ps_tmp() {
    add 0 to ps_sb;
    add 0 to ps_sl;
    add 0 to ps_so;
    add 0 to ps_sg;
    add 0 to ps_prec;
    return length(ps_sb);
}

proc ps_copy src, dst {
    ps_sb[$dst] = ps_sb[$src];
    ps_sl[$dst] = ps_sl[$src];
    ps_so[$dst] = ps_so[$src];
    ps_sg[$dst] = ps_sg[$src];
    ps_prec[$dst] = ps_prec[$src];
}

proc ps_const c, dst {
    ps_new $dst, 0, 1;
    ps_put $dst, 0, $c;
    ps_prec[$dst] = ps_cap + 1;
    ps_norm $dst;
}


var ser_cur_pt = 0;
var ser_cur_ord = 0;
var ser_cur_slot = 1;
var ser_cur_dst = 1;

func ser_op(op, a, b, c) {
    if $op == 1 {
        series_split_quotient $a;
        return length(lim_den_facs);
    } elif $op == 2 {
        if $a == 1 { series_build_lim_num; return series_build_lim_num; }
        series_build_lim_den; return series_build_lim_den;
    } elif $op == 3 {
        if $a == 1 {
            err = ""; expand_expr $b;
            if err == "" and expand_expr != 0 { return expand_expr; }
            if node_count < MAX_NODES { err = ""; }
            return 0;
        } elif $a == 2 {
            err = ""; combine_fractions $b;
            if err == "" and combine_fractions != 0 { return combine_fractions; }
            if node_count < MAX_NODES { err = ""; }
            return 0;
        } elif $a == 3 {
            err = ""; rules_simplify $b;
            if err == "" and rules_simplify != 0 { return rules_simplify; }
            if node_count < MAX_NODES { err = ""; }
            return 0;
        } elif $a == 4 {
            err = ""; normalize_big_fraction $b;
            if err == "" and normalize_big_fraction != 0 { return normalize_big_fraction; }
            if node_count < MAX_NODES { err = ""; }
            return 0;
        } elif $a == 5 {
            err = ""; diff_expr $b, $c;
            if err == "" {
                rules_simplify diff_expr;
                if err == "" { return rules_simplify; }
            }
            if node_count < MAX_NODES { err = ""; }
            return 0;
        } elif $a == 6 {
            err = "";
            local sr = solve_simp($b);
            if err == "" and sr != 0 { return sr; }
            if node_count < MAX_NODES { err = ""; }
            return $b;
        } elif $a == 7 {
            if node_count >= MAX_NODES or err == "表达式过大" { return 1; }
            return 0;
        } elif $a == 8 { return MAX_NODES; }
        elif $a == 9 { return node_count; }
        elif $a == 11 {
            local snm = "#" & nd_txt[$b];
            if snm == "#sinh" { return 1; }
            if snm == "#cosh" { return 2; }
            if snm == "#tanh" { return 3; }
            if snm == "#asinh" { return 4; }
            if snm == "#acosh" { return 5; }
            if snm == "#atanh" { return 6; }
            if is_known_specfunc(nd_txt[$b]) { return 10; }
            return 0;
        }
        elif $a == 12 {
            local nm12 = norm_ident(nd_txt[$b]);
            if nm12 == "floor" or nm12 == "ceil" { return 1; }
            return 0;
        }
        else {
            local nm10 = norm_ident(nd_txt[$b]);
            if nm10 == "sgn" or nm10 == "floor" or nm10 == "ceil" { return 1; }
            return 0;
        }
    } elif $op == 4 {
        if $a == 1 {
            err = ""; limit_eval $b, $c, ser_cur_pt;
            if err != "" { err = ""; return 0; }
            return limit_eval;
        } elif $a == 2 {
            err = ""; limit_inf_lead $b, $c;
            if li_ok { li_ok = false; return li_result; }
            err = ""; return 0;
        } elif $a == 3 {
            err = ""; vm_gruntz $b, $c;
            if err != "" { err = ""; return 0; }
            return vm_gruntz;
        } elif $a == 4 { return lim_strict_sgn($b); }
        elif $a == 5 {
            if $b == 1 { limit_ok = true; }
            elif $b == 0 { limit_ok = false; }
            elif $b == 2 { sinf_ok = true; }
            elif $b == 3 { sinf_ok = false; }
            elif $b == 4 { if limit_ok { return 1; } return 0; }
            elif $b == 5 { if sinf_ok { return 1; } return 0; }
            return 1;
        } elif $a == 6 {
            if $b == 1 { lim_sub_depth++; }
            elif $b == 2 { lim_sub_depth--; }
            return lim_sub_depth;
        } elif $a == 7 {
            local prev = lim_vname;
            lim_vname = $b;
            return prev;
        } elif $a == 8 {
            if nd_sig[$b] != nd_sig[$c] { return 1; }
            return 0;
        } elif $a == 9 {
            if $b < 0 { return sp_op(1, 0 - $b, $c, 0); }
            mk_func $b, $c; return mk_func;
        }
        else { mk_genfunc nd_txt[$b], $c; return mk_genfunc; }
    } elif $op == 5 {
        if $a == 1 { ser_cur_pt = $b; return 1; }
        elif $a == 2 { lim_zo = $b; lim_zc = $c; return 1; }
        elif $a == 3 { if $b == 1 { return lim_zo; } return lim_zc; }
        elif $a == 4 { if $b == 1 { lim_ok = true; } else { lim_ok = false; } return 1; }
        else { if lim_ok { return 1; } return 0; }
    } elif $op == 6 {
        if $a == 1 {
            err = "";
            sq_coefs $b, $c, ser_cur_pt, ser_cur_ord, ser_cur_slot;
            if sq_ok { return 1; }
            err = ""; return 0;
        } elif $a == 2 { ser_cur_ord = $b; ser_cur_slot = $c; return 1; }
        elif $a == 3 {
            if $b == 1 { return length(sq_pc); }
            elif $b == 2 { return length(sq_qc); }
            else { return length(sq_cc); }
        } elif $a == 4 {
            if $b == 1 { return sq_pc[$c]; }
            elif $b == 2 { return sq_qc[$c]; }
            else { return sq_cc[$c]; }
        } else {
            if $b == 1 { delete sq_cc; }
            elif $b == 2 { add $c to sq_cc; }
            elif $b == 3 { return sq_p($c); }
            else { sq_ok = true; local r = sq_q($c); if sq_ok { return r; } return 0; }
            return 1;
        }
    } elif $op == 7 {
        if $a == 0 {
            ps_cap = $b; ps_vname = $c; ps_point = ser_cur_pt;
            ps_why = ""; ps_abs_split = false; ps_need_more = false;
            mk_num 0, 1; ps_z = mk_num;
            mk_num 1, 1; ps_one = mk_num;
            delete ps_co; delete ps_sb; delete ps_sl; delete ps_so; delete ps_sg; delete ps_prec;
            return 1;
        } elif $a == 1 { return ps_tmp(); }
        elif $a == 7 { ser_cur_dst = $b; return 1; }
        elif $a == 8 { return ps_has_var($b, ps_vname); }
        elif $a == 9 {
            if $b == 1 { return ps_so[$c]; }
            elif $b == 2 { return ps_sl[$c]; }
            elif $b == 3 { return ps_prec[$c]; }
            elif $b == 4 { return ps_val(ser_cur_dst, $c); }
            elif $b == 5 { ps_side = $c; return 1; }
            elif $b == 6 { return ps_side; }
            elif $b == 7 { if ps_abs_split { return 1; } return 0; }
            elif $b == 8 { if ps_need_more { return 1; } return 0; }
            elif $b == 9 { if $c == 1 { ps_lim_ok = true; } else { ps_lim_ok = false; } return 1; }
            elif $b == 10 { if ps_lim_ok { return 1; } return 0; }
            else { ps_lim_val = $c; return 1; }
        } elif $a == 11 { ps_new $b, 0, 1; ps_put $b, 0, $c; ps_prec[$b] = ps_cap + 1; return 1; }
        elif $a == 12 { ps_new $b, 0, 1; ps_put $b, 0, $c; return 1; }
        else { ps_new $b, 0, 2; ps_put $b, 0, ps_point; ps_put $b, 1, ps_one; ps_norm $b; return 1; }
    } elif $op == 8 {
        if $a == 1 { ps_new ser_cur_dst, $b, $c; return 1; }
        elif $a == 2 { ps_put ser_cur_dst, $b, $c; return 1; }
        elif $a == 3 { return ps_val($b, $c); }
        elif $a == 4 { ps_norm $b; return 1; }
        elif $a == 5 { ps_copy $b, $c; return 1; }
        elif $a == 6 { ps_const $b, $c; return 1; }
        elif $a == 7 { ps_so[$b] = $c; return 1; }
        elif $a == 8 { ps_prec[$b] = $c; return 1; }
        elif $a == 9 {
            if $b == 1 { return ps_cap; }
            elif $b == 2 { return ps_z; }
            elif $b == 3 { return ps_one; }
            elif $b == 4 { ps_need_more = true; return 1; }
            else { ps_abs_split = true; return 1; }
        } elif $a == 10 { delete ps_b; return 1; }
        elif $a == 11 { add $b to ps_b; return 1; }
        else { return ps_b[$b]; }
    } elif $op == 9 {
        err = "";
        if $a == 1 { local r1 = ps_cadd($b, $c); if err != "" { err = ""; return 0; } return r1; }
        elif $a == 2 { local r2 = ps_cmul($b, $c); if err != "" { err = ""; return 0; } return r2; }
        elif $a == 3 { mk_pow $b, -1; if err != "" { err = ""; return 0; } return mk_pow; }
        elif $a == 4 { mk_neg $b; if err != "" { err = ""; return 0; } return mk_neg; }
        else { local cc = series_coeff($b, int_text($c)); if err != "" { err = ""; return 0; } return cc; }
    } elif $op == 90 {
        if $a == 1 { set_err "极限无法直接求值"; }
        elif $a == 2 { set_err "极限不存在（两侧不同）"; }
        elif $a == 3 { set_err "极限无法求值"; }
        elif $a == 4 { set_err "极限无法确定"; }
        else { set_err "极限不存在（趋于无穷）"; }
    }
    return 0;
}
