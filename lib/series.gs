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
func ser_invalid(r) {
    if $r == 0 { return true; }
    local k = nd_kind[$r];
    return k == K.UN or k == K.Unknown or k == K.Inf;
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


func series_has_exp(root) {
    delete ser_scan;
    local found = false;
    local sp = 0;
    sp++; add $root to ser_scan;
    until sp == 0 {
        local x = ser_scan[sp];
        sp--;
        if nd_kind[x] == K.Exp or (nd_kind[x] == K.PowE and nd_kind[nd_a[x]] == K.E) {
            found = true;
            sp = 0;
        } elif nd_kind[x] == K.Add or nd_kind[x] == K.Mul or nd_kind[x] == K.PowE {
            sp++;
            if sp > length(ser_scan) { add nd_b[x] to ser_scan; } else { ser_scan[sp] = nd_b[x]; }
            sp++;
            if sp > length(ser_scan) { add nd_a[x] to ser_scan; } else { ser_scan[sp] = nd_a[x]; }
        } elif nd_kind[x] == K.Pow or (nd_kind[x] >= K.Sin and nd_kind[x] <= K.Atan) or nd_kind[x] == K.Unknown {
            sp++;
            if sp > length(ser_scan) { add nd_a[x] to ser_scan; } else { ser_scan[sp] = nd_a[x]; }
        }
    }
    return found;
}

list ser_scan;

list se_val;
list se_stk_node;
list se_stk_state;
var se_sp = 0;
var se_coef = 0;
var se_ok = false;

func se_linear(ex, vname) {
    se_ok = false;
    se_coef = 0;
    if nd_kind[$ex] == K.Var and nd_txt[$ex] == $vname {
        se_ok = true;
        se_coef = 1;
    } elif nd_kind[$ex] == K.Mul {
        local a = nd_a[$ex];
        local b = nd_b[$ex];
        if nd_kind[a] == K.Num and nd_kind[b] == K.Var and nd_txt[b] == $vname {
            se_ok = true;
            se_coef = nd_num[a] / nd_den[a];
        } elif nd_kind[b] == K.Num and nd_kind[a] == K.Var and nd_txt[a] == $vname {
            se_ok = true;
            se_coef = nd_num[b] / nd_den[b];
        }
    }
}

proc se_rebuild n, tv, vname {
    local k = nd_kind[$n];
    if k == K.Add {
        mk_add se_val[nd_a[$n]], se_val[nd_b[$n]];
        se_rebuild = mk_add;
    } elif k == K.Mul {
        mk_mul se_val[nd_a[$n]], se_val[nd_b[$n]];
        se_rebuild = mk_mul;
    } elif k == K.Pow {
        mk_pow se_val[nd_a[$n]], nd_num[$n];
        se_rebuild = mk_pow;
    } elif k == K.PowE {
        local e = nd_b[$n];
        local lc = se_linear(e, $vname);
        if nd_kind[nd_a[$n]] == K.E and se_ok {
            mk_pow $tv, 0 - se_coef;
            se_rebuild = mk_pow;
        } else {
            mk_pow_expr se_val[nd_a[$n]], se_val[e];
            se_rebuild = mk_pow_expr;
        }
    } elif k == K.Exp {
        local lc2 = se_linear(nd_a[$n], $vname);
        if se_ok {
            mk_pow $tv, 0 - se_coef;
            se_rebuild = mk_pow;
        } else {
            mk_func K.Exp, se_val[nd_a[$n]];
            se_rebuild = mk_func;
        }
    } elif k >= K.Sin and k <= K.Atan {
        mk_func k, se_val[nd_a[$n]];
        se_rebuild = mk_func;
    } elif k == K.Unknown {
        mk_genfunc nd_txt[$n], se_val[nd_a[$n]];
        se_rebuild = mk_genfunc;
    } else {
        se_rebuild = $n;
    }
}

proc series_exp_rewrite root, tv, vname {
    series_exp_rewrite = $root;
    if $root == 0 or err != "" { series_exp_rewrite = 0; } else {
        delete se_val;
        local i = 1;
        until i > node_count { add 0 to se_val; i++; }
        delete se_stk_node;
        delete se_stk_state;
        se_sp = 0;
        se_sp++; add $root to se_stk_node; add 0 to se_stk_state;
        until se_sp == 0 or err != "" {
            local n = se_stk_node[se_sp];
            local st = se_stk_state[se_sp];
            se_sp--;
            if st == 0 {
                se_sp++;
                if se_sp > length(se_stk_node) { add n to se_stk_node; add 1 to se_stk_state; }
                else { se_stk_node[se_sp] = n; se_stk_state[se_sp] = 1; }
                local k = nd_kind[n];
                if k == K.Add or k == K.Mul or k == K.PowE {
                    se_sp++;
                    if se_sp > length(se_stk_node) { add nd_b[n] to se_stk_node; add 0 to se_stk_state; }
                    else { se_stk_node[se_sp] = nd_b[n]; se_stk_state[se_sp] = 0; }
                    se_sp++;
                    if se_sp > length(se_stk_node) { add nd_a[n] to se_stk_node; add 0 to se_stk_state; }
                    else { se_stk_node[se_sp] = nd_a[n]; se_stk_state[se_sp] = 0; }
                } elif k == K.Pow or k == K.Exp or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
                    se_sp++;
                    if se_sp > length(se_stk_node) { add nd_a[n] to se_stk_node; add 0 to se_stk_state; }
                    else { se_stk_node[se_sp] = nd_a[n]; se_stk_state[se_sp] = 0; }
                }
            } else {
                se_rebuild n, $tv, $vname;
                if err == "" { se_val[n] = se_rebuild; }
            }
        }
        if err != "" { series_exp_rewrite = 0; } else { series_exp_rewrite = se_val[$root]; }
    }
}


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

func series_exp_rewrite_val(e, tv, v) {
    series_exp_rewrite $e, $tv, $v;
    return series_exp_rewrite;
}

func series_diff(e, v) {
    diff_expr $e, $v;
    if err != "" { return 0; }
    rules_simplify diff_expr;
    if err != "" { return 0; }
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


func lim_zero(n) {
    return nd_kind[$n] == K.Num and nd_num[$n] == 0;
}

list lim_u_stk;

func lim_has_undef_or_inf(root) {
    if $root == 0 { return true; }
    delete lim_u_stk;
    local sp = 1;
    add $root to lim_u_stk;
    local bad = false;
    until sp == 0 or bad {
        local x = lim_u_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.UN or k == K.Inf or k == K.Unknown {
            bad = true;
        } elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(lim_u_stk) { add nd_b[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(lim_u_stk) { add nd_a[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_a[x]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) {
            sp++;
            if sp > length(lim_u_stk) { add nd_a[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_a[x]; }
        }
    }
    return bad;
}

func lim_is_real_arg(root) {
    if $root == 0 { return false; }
    delete lim_u_stk;
    local sp = 1;
    add $root to lim_u_stk;
    local ok = true;
    until sp == 0 or ok == false {
        local x = lim_u_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.I or k == K.UN or k == K.Unknown or k == K.Inf or k == K.Ln or k == K.Log or k == K.Sqrt or k == K.Tan or k == K.Asin or k == K.Acos {
            ok = false;
        } elif k == K.Add or k == K.Mul {
            sp++;
            if sp > length(lim_u_stk) { add nd_b[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(lim_u_stk) { add nd_a[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_a[x]; }
        } elif k == K.Pow {
            if nd_den[x] != 1 { ok = false; }
            else {
                sp++;
                if sp > length(lim_u_stk) { add nd_a[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_a[x]; }
            }
        } elif k == K.PowE {
            local eb = nd_b[x];
            if nd_kind[eb] == K.Num and nd_den[eb] == 1 {
                sp++;
                if sp > length(lim_u_stk) { add nd_a[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_a[x]; }
            } else {
                ok = false;
            }
        } elif k == K.Sin or k == K.Cos or k == K.Atan or k == K.Abs or k == K.Sgn {
            sp++;
            if sp > length(lim_u_stk) { add nd_a[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_a[x]; }
        }
    }
    return ok;
}

func lim_is_bounded_real(root, vname) {
    if $root == 0 { return false; }
    delete lim_u_stk;
    local sp = 1;
    add $root to lim_u_stk;
    local ok = true;
    until sp == 0 or ok == false {
        local x = lim_u_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.I or k == K.UN or k == K.Unknown or k == K.Inf {
            ok = false;
        } elif k == K.Sin or k == K.Cos or k == K.Atan {
            if lim_is_real_arg(nd_a[x]) == false { ok = false; }
        } elif k == K.Add or k == K.Mul {
            sp++;
            if sp > length(lim_u_stk) { add nd_b[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(lim_u_stk) { add nd_a[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_a[x]; }
        } elif k == K.Pow {
            if nd_den[x] == 1 and nd_num[x] >= 0 {
                sp++;
                if sp > length(lim_u_stk) { add nd_a[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_a[x]; }
            } else {
                ok = false;
            }
        } elif k == K.Abs or k == K.Sgn {
            sp++;
            if sp > length(lim_u_stk) { add nd_a[x] to lim_u_stk; } else { lim_u_stk[sp] = nd_a[x]; }
        } elif k == K.Var {
            if nd_txt[x] == $vname { ok = false; }
        } elif k != K.Num and k != K.Big and k != K.Float and k != K.BigFloat and k != K.Pi and k != K.E {
            ok = false;
        }
    }
    return ok;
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

func limit_norm(e) {
    if $e == 0 { return 0; }
    if nd_kind[$e] == K.Mul {
        series_split_quotient $e;
        if length(lim_den_facs) > 0 {
            series_build_lim_num;
            local num = series_build_lim_num;
            series_build_lim_den;
            local den = series_build_lim_den;
            local onum = num;
            local oden = den;
            expand_expr num;
            if err == "" and expand_expr != 0 { num = expand_expr; }
            elif node_count >= MAX_NODES { return 0; }
            else { err = ""; num = onum; }
            combine_fractions num;
            if err == "" and combine_fractions != 0 { num = combine_fractions; }
            elif node_count >= MAX_NODES { return 0; }
            else { err = ""; }
            rules_simplify num;
            if err == "" and rules_simplify != 0 { num = rules_simplify; }
            elif node_count >= MAX_NODES { return 0; }
            else { err = ""; }
            combine_fractions den;
            if err == "" and combine_fractions != 0 { den = combine_fractions; }
            elif node_count >= MAX_NODES { return 0; }
            else { err = ""; den = oden; }
            rules_simplify den;
            if err == "" and rules_simplify != 0 { den = rules_simplify; }
            elif node_count >= MAX_NODES { return 0; }
            else { err = ""; }
            mk_pow den, -1;
            if err != "" or mk_pow == 0 {
                if node_count >= MAX_NODES { return 0; }
                err = "";
                return $e;
            }
            mk_mul num, mk_pow;
            if err != "" or mk_mul == 0 {
                if node_count >= MAX_NODES { return 0; }
                err = "";
                return $e;
            }
            return mk_mul;
        }
    }
    local cur = $e;
    expand_expr cur;
    if err == "" and expand_expr != 0 { cur = expand_expr; }
    if err == "" {
        combine_fractions cur;
        if err == "" and combine_fractions != 0 { cur = combine_fractions; }
        if err == "" {
            normalize_big_fraction cur;
            if err == "" and normalize_big_fraction != 0 { cur = normalize_big_fraction; }
        }
        if err == "" {
            rules_simplify cur;
            if err == "" and rules_simplify != 0 { cur = rules_simplify; }
        }
    }
    if err != "" {
        if node_count >= MAX_NODES { return 0; }
        err = "";
        return $e;
    }
    return cur;
}

proc limit_series_ratio num, den, vname, point {
    local f = $num;
    local g = $den;
    local k = 0;
    lim_ok = false;
    until k > 10 or lim_ok or err != "" {
        limit_eval f, $vname, $point;
        local nv = limit_eval;
        local ne = err;
        limit_eval g, $vname, $point;
        local dv = limit_eval;
        local de = err;
        if ne != "" or de != "" or lim_has_undef_or_inf(nv) or lim_has_undef_or_inf(dv) {
            k = 11;
        } elif lim_zero(nv) and lim_zero(dv) {
            diff_expr f, $vname;
            if err == "" { rules_simplify diff_expr; f = rules_simplify; }
            diff_expr g, $vname;
            if err == "" { rules_simplify diff_expr; g = rules_simplify; }
            k++;
        } elif lim_zero(nv) {
            lim_ok = true;
            mk_num 0, 1;
            limit_series_ratio = mk_num;
        } elif lim_zero(dv) {
            lim_ok = false;
            k = 11;
        } else {
            mk_pow dv, -1;
            mk_mul nv, mk_pow;
            rules_simplify mk_mul;
            if err == "" {
                lim_ok = true;
                limit_series_ratio = rules_simplify;
            } else { k = 11; }
        }
    }
}

var lim_zo = 0;
var lim_zc = 0;

proc limit_zero_info g, vname, point {
    local cur = $g;
    lim_zo = 0;
    lim_zc = 0;
    local found = false;
    until lim_zo > 8 or found or err != "" {
        limit_eval cur, $vname, $point;
        local val = limit_eval;
        if err != "" {
            found = true;
        } elif lim_zero(val) == false {
            lim_zc = val;
            found = true;
        } else {
            diff_expr cur, $vname;
            rules_simplify diff_expr;
            cur = rules_simplify;
            lim_zo++;
        }
    }
    if err != "" or found == false {
        err = "";
        lim_zo = 0;
    }
}

var lim_sub_depth = 0;
list lim_mul_facs;
list lim_mul_stk;

func lim_try_squeeze(expr, vname, point) {
    if nd_kind[$expr] != K.Mul or lim_sub_depth >= 2 { return 0; }
    delete lim_mul_facs;
    delete lim_mul_stk;
    local sp = 1;
    add $expr to lim_mul_stk;
    until sp == 0 {
        local x = lim_mul_stk[sp];
        sp--;
        if nd_kind[x] == K.Mul {
            sp++;
            if sp > length(lim_mul_stk) { add nd_b[x] to lim_mul_stk; } else { lim_mul_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(lim_mul_stk) { add nd_a[x] to lim_mul_stk; } else { lim_mul_stk[sp] = nd_a[x]; }
        } else {
            add x to lim_mul_facs;
        }
    }
    local nf = length(lim_mul_facs);
    if nf < 2 { return 0; }
    local i = 1;
    until i > nf {
        local fi = lim_mul_facs[i];
        local ok_rest = true;
        local j = 1;
        until j > nf or ok_rest == false {
            if j != i {
                if lim_is_bounded_real(lim_mul_facs[j], $vname) == false {
                    ok_rest = false;
                }
            }
            j++;
        }
        if ok_rest {
            lim_sub_depth++;
            err = "";
            limit_eval fi, $vname, $point;
            local fv = limit_eval;
            local fe = err;
            lim_sub_depth--;
            if fe == "" and fv != 0 and lim_zero(fv) {
                mk_num 0, 1;
                return mk_num;
            }
            err = "";
        }
        i++;
    }
    return 0;
}

func lim_try_inv_sides(expr, vname, point) {
    if lim_sub_depth > 0 { return 0; }
    lim_sub_depth++;
    local saved_lv = lim_vname;
    mk_var "__tsub";
    local tv = mk_var;
    mk_pow tv, -1;
    local inv = mk_pow;
    mk_add $point, inv;
    local sub_r = mk_add;
    mk_neg inv;
    mk_add $point, mk_neg;
    local sub_l = mk_add;
    local er = series_subst($expr, $vname, sub_r);
    local el = series_subst($expr, $vname, sub_l);
    local rr = 0;
    local rl = 0;
    if er != 0 and el != 0 {
        err = "";
        limit_inf_expr er, "__tsub";
        rr = limit_inf_expr;
        if err != "" or rr == 0 {
            err = "";
            vm_gruntz er, "__tsub";
            rr = vm_gruntz;
        }
        if err != "" or rr == 0 {
            err = "";
            local sr1 = series_inf_limit(er, "__tsub");
            if sinf_ok { rr = sr1; }
        }
        err = "";
        limit_inf_expr el, "__tsub";
        rl = limit_inf_expr;
        if err != "" or rl == 0 {
            err = "";
            vm_gruntz el, "__tsub";
            rl = vm_gruntz;
        }
        if err != "" or rl == 0 {
            err = "";
            local sr2 = series_inf_limit(el, "__tsub");
            if sinf_ok { rl = sr2; }
        }
    }
    lim_vname = saved_lv;
    lim_sub_depth--;
    if rr == 0 or rl == 0 or lim_has_undef_or_inf(rr) or lim_has_undef_or_inf(rl) {
        if rr != 0 and rl != 0 and nd_kind[rr] == K.Inf and nd_kind[rl] == K.Inf {
            if nd_num[rr] == nd_num[rl] {
                limit_ok = true;
                return rr;
            }
            set_err "极限不存在（两侧不同）";
            return 0;
        }
        err = "";
        return 0;
    }
    err = "";
    mk_neg rl;
    mk_add rr, mk_neg;
    rules_simplify mk_add;
    if err == "" and rules_simplify != 0 and lim_zero(rules_simplify) {
        limit_ok = true;
        return rr;
    }
    err = "";
    set_err "极限不存在（两侧不同）";
    return 0;
}

proc limit_expr_raw expr, vname, point {
    limit_ok = false;
    series_split_quotient $expr;
    if length(lim_den_facs) == 0 {
        limit_eval $expr, $vname, $point;
        if err == "" and limit_eval != 0 and lim_has_undef_or_inf(limit_eval) == false {
            limit_expr_raw = limit_eval;
            limit_ok = true;
        } else {
            if node_count >= MAX_NODES {
                limit_expr_raw = 0;
            } else {
                err = "";
                local sq = lim_try_squeeze($expr, $vname, $point);
                if sq != 0 {
                    limit_expr_raw = sq;
                    limit_ok = true;
                } else {
                    local sv = lim_try_inv_sides($expr, $vname, $point);
                    if limit_ok {
                        limit_expr_raw = sv;
                    } elif err != "" {
                        limit_expr_raw = 0;
                    } else {
                        set_err "极限无法直接求值";
                        limit_expr_raw = 0;
                    }
                }
            }
        }
    } else {
        series_build_lim_num;
        local num = series_build_lim_num;
        series_build_lim_den;
        local den = series_build_lim_den;
        # The denominator may itself be a sum of fractions
        # (1/sin(x) - 1/x).  Combine it, then move its own denominator into
        # the numerator so the ratio is a quotient of two functions analytic
        # at the limit point.  This makes l'Hopital/Taylor apply to limits such
        # as x/(1/sin(x)-1/x) -> 6.
        combine_fractions den;
        if err == "" and combine_fractions != 0 { den = combine_fractions; }
        if err != "" {
            if node_count >= MAX_NODES { limit_expr_raw = 0; return 0; }
            err = "";
        }
        series_split_quotient den;
        if length(lim_den_facs) > 0 {
            series_build_lim_num;
            local den_num = series_build_lim_num;
            series_build_lim_den;
            local den_den = series_build_lim_den;
            mk_mul num, den_den;
            if err == "" { num = mk_mul; }
            den = den_num;
        }
        local onum = num;
        local oden = den;
        limit_series_ratio onum, oden, $vname, $point;
        local k = 0;
        local done = false;
        if lim_ok {
            limit_expr_raw = limit_series_ratio;
            limit_ok = true;
            done = true;
        } elif node_count >= MAX_NODES or err == "表达式过大" {
            limit_expr_raw = 0;
            done = true;
        } else {
            err = "";
        }
        until k > 6 or done or err != "" {
            limit_eval num, $vname, $point;
            local nv = limit_eval;
            local ne = err;
            limit_eval den, $vname, $point;
            local dv = limit_eval;
            local de = err;
            if ne != "" or de != "" or lim_has_undef_or_inf(nv) or lim_has_undef_or_inf(dv) {
                set_err "极限无法求值";
                k = 7;
            } elif lim_zero(dv) {
                if lim_zero(nv) {
                    diff_expr num, $vname;
                    if err != "" { k = 7; } else {
                        rules_simplify diff_expr;
                        if err != "" { k = 7; } else { num = rules_simplify; }
                    }
                    if k < 7 {
                        diff_expr den, $vname;
                        if err != "" { k = 7; } else {
                            rules_simplify diff_expr;
                            if err != "" { k = 7; } else { den = rules_simplify; }
                        }
                    }
                    k++;
                } else {
                    limit_zero_info den, $vname, $point;
                    if lim_zo > 0 {
                        if lim_zo % 2 == 1 {
                            set_err "极限不存在（两侧不同）";
                            k = 7;
                        } else {
                            sign_of lim_zc;
                            local sg = sign_of;
                            sign_of nv;
                            local sn = sign_of;
                            mk_inf sg * sn;
                            limit_expr_raw = mk_inf;
                            limit_ok = true;
                            done = true;
                        }
                    } else {
                        set_err "极限不存在（趋于无穷）";
                        k = 7;
                    }
                }
            } elif lim_zero(nv) {
                mk_num 0, 1;
                limit_expr_raw = mk_num;
                limit_ok = true;
                done = true;
            } else {
                mk_pow dv, -1;
                mk_mul nv, mk_pow;
                rules_simplify mk_mul;
                if err == "" {
                    limit_expr_raw = rules_simplify;
                    limit_ok = true;
                    done = true;
                }
            }
        }
        if done == false {
            if node_count >= MAX_NODES or err == "表达式过大" {
                limit_expr_raw = 0;
            } else {
                err = "";
                local pv = ps_limit($expr, $vname, $point);
                if ps_lim_ok {
                    limit_expr_raw = pv;
                    limit_ok = true;
                } elif err != "" {
                    limit_expr_raw = 0;
                } else {
                    set_err "极限无法确定";
                    limit_expr_raw = 0;
                }
            }
        }
    }
}

# Rewrite atan at +infinity into its leading asymptotic form:
#   atan(x)   ~ pi/2 - 1/x
#   atan(c/x) ~ c/x
# This is enough to expose the leading term to limit_inf_lead.
func inf_atan_inv(e, v) {
    if nd_kind[$e] == K.Pow and nd_kind[nd_a[$e]] == K.Var and nd_txt[nd_a[$e]] == $v and nd_num[$e] == -1 {
        mk_num 1, 1;
        return mk_num;
    }
    if nd_kind[$e] == K.Mul {
        local a = nd_a[$e];
        local b = nd_b[$e];
        if nd_kind[b] == K.Pow and nd_kind[nd_a[b]] == K.Var and nd_txt[nd_a[b]] == $v and nd_num[b] == -1 {
            return a;
        }
        if nd_kind[a] == K.Pow and nd_kind[nd_a[a]] == K.Var and nd_txt[nd_a[a]] == $v and nd_num[a] == -1 {
            return b;
        }
    }
    return 0;
}

func inf_atan_scale(e, v) {
    if nd_kind[$e] == K.Var and nd_txt[$e] == $v {
        mk_num 1, 1;
        return mk_num;
    }
    if nd_kind[$e] == K.Mul {
        local a = nd_a[$e];
        local b = nd_b[$e];
        if nd_kind[b] == K.Var and nd_txt[b] == $v { return a; }
        if nd_kind[a] == K.Var and nd_txt[a] == $v { return b; }
    }
    return 0;
}

list la_val;
list la_node;
list la_state;
list lt_val;
list lt_node;
list lt_state;

# Iterative post-order rewrite of atan at +infinity.  Scratch/GoboScript
# custom-block locals are not re-entrant, so recursive tree walks that pass a
# local into another recursive call can clobber the kind/child being built.
func limit_inf_atan_rewrite(e, v) {
    delete la_val;
    delete la_node;
    delete la_state;
    local i = 1;
    until i > node_count { add 0 to la_val; i++; }
    local sp = 1;
    add $e to la_node;
    add 0 to la_state;
    until sp == 0 {
        local n = la_node[sp];
        local st = la_state[sp];
        sp--;
        if st == 0 {
            sp++;
            if sp > length(la_node) { add n to la_node; add 1 to la_state; }
            else { la_node[sp] = n; la_state[sp] = 1; }
            local k0 = nd_kind[n];
            if k0 == K.Add or k0 == K.Mul or k0 == K.PowE {
                sp++;
                if sp > length(la_node) { add nd_b[n] to la_node; add 0 to la_state; }
                else { la_node[sp] = nd_b[n]; la_state[sp] = 0; }
                sp++;
                if sp > length(la_node) { add nd_a[n] to la_node; add 0 to la_state; }
                else { la_node[sp] = nd_a[n]; la_state[sp] = 0; }
            } elif k0 == K.Pow or k0 == K.Exp or k0 == K.Ln or k0 == K.Sqrt or k0 == K.Abs or (k0 >= K.Sin and k0 <= K.Atan) or k0 == K.Unknown {
                sp++;
                if sp > length(la_node) { add nd_a[n] to la_node; add 0 to la_state; }
                else { la_node[sp] = nd_a[n]; la_state[sp] = 0; }
            }
        } else {
            local k = nd_kind[n];
            if k == K.Atan {
                local arg = nd_a[n];
                local cinv = inf_atan_inv(arg, $v);
                if cinv != 0 {
                    mk_var $v;
                    local xv = mk_var;
                    mk_pow xv, -1;
                    local inv = mk_pow;
                    mk_mul cinv, inv;
                    la_val[n] = mk_mul;
                } else {
                    local cl = inf_atan_scale(arg, $v);
                    if cl != 0 {
                        sign_of cl;
                        local sc = sign_of;
                        mk_var "pi";
                        local pv = mk_var;
                        mk_num 1, 2;
                        local half = mk_num;
                        mk_mul pv, half;
                        local pi2 = mk_mul;
                        if sc < 0 { mk_neg pi2; pi2 = mk_neg; }
                        mk_var $v;
                        local xv2 = mk_var;
                        mk_mul cl, xv2;
                        local cx = mk_mul;
                        mk_pow cx, -1;
                        local invcx = mk_pow;
                        mk_neg invcx;
                        local tail = mk_neg;
                        mk_add pi2, tail;
                        la_val[n] = mk_add;
                    } else {
                        mk_func K.Atan, la_val[arg];
                        la_val[n] = mk_func;
                    }
                }
            } elif k == K.Add {
                mk_add la_val[nd_a[n]], la_val[nd_b[n]];
                la_val[n] = mk_add;
            } elif k == K.Mul {
                mk_mul la_val[nd_a[n]], la_val[nd_b[n]];
                la_val[n] = mk_mul;
            } elif k == K.Pow {
                mk_pow la_val[nd_a[n]], nd_num[n];
                la_val[n] = mk_pow;
            } elif k == K.PowE {
                mk_pow_expr la_val[nd_a[n]], la_val[nd_b[n]];
                la_val[n] = mk_pow_expr;
            } elif k == K.Exp or k == K.Ln or k == K.Sqrt or k == K.Abs or (k >= K.Sin and k <= K.Atan) {
                mk_func k, la_val[nd_a[n]];
                la_val[n] = mk_func;
            } elif k == K.Unknown {
                mk_genfunc nd_txt[n], la_val[nd_a[n]];
                la_val[n] = mk_genfunc;
            } else {
                la_val[n] = n;
            }
        }
    }
    return la_val[$e];
}

# Replace tan(u) by sin(u)/cos(u).  This turns a 0*infinity product at a
# finite point into a quotient that limit_expr_raw can handle by l'Hopital.
func limit_split_tan(e) {
    delete lt_val;
    delete lt_node;
    delete lt_state;
    local i = 1;
    until i > node_count { add 0 to lt_val; i++; }
    local sp = 1;
    add $e to lt_node;
    add 0 to lt_state;
    until sp == 0 {
        local n = lt_node[sp];
        local st = lt_state[sp];
        sp--;
        if st == 0 {
            sp++;
            if sp > length(lt_node) { add n to lt_node; add 1 to lt_state; }
            else { lt_node[sp] = n; lt_state[sp] = 1; }
            local k0 = nd_kind[n];
            if k0 == K.Add or k0 == K.Mul or k0 == K.PowE {
                sp++;
                if sp > length(lt_node) { add nd_b[n] to lt_node; add 0 to lt_state; }
                else { lt_node[sp] = nd_b[n]; lt_state[sp] = 0; }
                sp++;
                if sp > length(lt_node) { add nd_a[n] to lt_node; add 0 to lt_state; }
                else { lt_node[sp] = nd_a[n]; lt_state[sp] = 0; }
            } elif k0 == K.Pow or k0 == K.Exp or k0 == K.Ln or k0 == K.Sqrt or k0 == K.Abs or (k0 >= K.Sin and k0 <= K.Atan) or k0 == K.Unknown {
                sp++;
                if sp > length(lt_node) { add nd_a[n] to lt_node; add 0 to lt_state; }
                else { lt_node[sp] = nd_a[n]; lt_state[sp] = 0; }
            }
        } else {
            local k = nd_kind[n];
            if k == K.Tan {
                local u = lt_val[nd_a[n]];
                mk_func K.Sin, u;
                local sn = mk_func;
                mk_func K.Cos, u;
                local cs = mk_func;
                mk_pow cs, -1;
                local inv = mk_pow;
                mk_mul sn, inv;
                lt_val[n] = mk_mul;
            } elif k == K.Add {
                mk_add lt_val[nd_a[n]], lt_val[nd_b[n]];
                lt_val[n] = mk_add;
            } elif k == K.Mul {
                mk_mul lt_val[nd_a[n]], lt_val[nd_b[n]];
                lt_val[n] = mk_mul;
            } elif k == K.Pow {
                mk_pow lt_val[nd_a[n]], nd_num[n];
                lt_val[n] = mk_pow;
            } elif k == K.PowE {
                mk_pow_expr lt_val[nd_a[n]], lt_val[nd_b[n]];
                lt_val[n] = mk_pow_expr;
            } elif k == K.Exp or k == K.Ln or k == K.Sqrt or k == K.Abs or (k >= K.Sin and k <= K.Atan) {
                mk_func k, lt_val[nd_a[n]];
                lt_val[n] = mk_func;
            } elif k == K.Unknown {
                mk_genfunc nd_txt[n], lt_val[nd_a[n]];
                lt_val[n] = mk_genfunc;
            } else {
                lt_val[n] = n;
            }
        }
    }
    return lt_val[$e];
}

func limit_pow_indet(expr, vname, point, at_inf) {
    if nd_kind[$expr] != K.PowE {
        return 0;
    }
    local base = nd_a[$expr];
    local ex = nd_b[$expr];
    if $at_inf == 1 {
        limit_inf_expr_raw base, $vname;
    } else {
        limit_expr_raw base, $vname, $point;
    }
    local lb = 0;
    if $at_inf == 1 { lb = limit_inf_expr_raw; } else { lb = limit_expr_raw; }
    if err != "" or lb == 0 or nd_kind[lb] != K.Num or nd_num[lb] != 1 or nd_den[lb] != 1 {
        err = "";
        return 0;
    }
    mk_num -1, 1;
    local minus = mk_num;
    mk_add base, minus;
    local u = mk_add;
    mk_mul u, ex;
    local prod0 = limit_split_tan(mk_mul);
    local prod = limit_norm(prod0);
    if $at_inf == 1 {
        limit_inf_expr_raw prod, $vname;
    } else {
        limit_expr_raw prod, $vname, $point;
    }
    local lv = 0;
    if $at_inf == 1 { lv = limit_inf_expr_raw; } else { lv = limit_expr_raw; }
    if err != "" or lv == 0 {
        err = "";
        return 0;
    }
    if nd_kind[lv] == K.Inf {
        if nd_num[lv] > 0 {
            mk_inf 1;
            limit_ok = true;
            return mk_inf;
        }
        mk_num 0, 1;
        limit_ok = true;
        return mk_num;
    }
    mk_var "e";
    local eb = mk_var;
    mk_pow_expr eb, lv;
    local r = mk_pow_expr;
    local sr = solve_simp(r);
    if err == "" and sr != 0 { r = sr; }
    err = "";
    limit_ok = true;
    return r;
}

proc limit_expr_old expr, vname, point {
    limit_ok = false;
    local ne = limit_norm($expr);
    local pr = limit_pow_indet(ne, $vname, $point, 0);
    if pr != 0 {
        limit_expr_old = pr;
    } else {
        err = "";
        limit_expr_raw ne, $vname, $point;
        limit_expr_old = limit_expr_raw;
    }
}

# Composed expressions (sin(tan x), x^x, e^(x^2), ...) are hopeless for
# l'Hopital: their derivatives explode.  For those the Laurent expansion of
# the structural engine is used instead.
proc limit_expr expr, vname, point {
    limit_ok = false;
    if series_composed($expr, $vname) == 1 {
        local pv = ps_limit($expr, $vname, $point);
        if ps_lim_ok {
            err = "";
            limit_ok = true;
            limit_expr = pv;
        } elif err != "" {
            limit_expr = 0;
        } else {
            limit_expr_old $expr, $vname, $point;
            limit_expr = limit_expr_old;
        }
    } else {
        limit_expr_old $expr, $vname, $point;
        limit_expr = limit_expr_old;
    }
}



proc limit_inf_expr expr, vname {
    limit_ok = false;
    local ne = limit_norm($expr);
    local pr = limit_pow_indet(ne, $vname, 0, 1);
    if pr != 0 {
        limit_inf_expr = pr;
    } else {
        err = "";
        limit_inf_expr_raw ne, $vname;
        limit_inf_expr = limit_inf_expr_raw;
    }
}

proc limit_inf_expr_raw expr, vname {
    local re = limit_inf_atan_rewrite($expr, $vname);
    if re != 0 {
        expand_expr re;
        if err == "" and expand_expr != 0 { re = expand_expr; } else { err = ""; }
        rules_simplify re;
        if err == "" and rules_simplify != 0 { re = rules_simplify; } else { err = ""; }
    }
    if nd_sig[re] != nd_sig[$expr] and re != 0 {
        limit_inf_expr_raw re, $vname;
    } else {
        limit_inf_expr_raw_body $expr, $vname;
        limit_inf_expr_raw = limit_inf_expr_raw_body;
    }
}

proc limit_inf_expr_raw_body expr, vname {
    limit_inf_expr_raw_body = 0;
    limit_inf_lead $expr, $vname;
    if li_ok {
        limit_inf_expr_raw_body = li_result;
        li_ok = false;
    }
    if limit_inf_expr_raw_body == 0 and nd_kind[$expr] == K.PowE {
        local base = nd_a[$expr];
        local ex = nd_b[$expr];
        local ok = false;
        if nd_kind[ex] == K.Var and nd_txt[ex] == $vname {
            local one = 0;
            local term = 0;
            if nd_kind[base] == K.Add {
                if nd_kind[nd_a[base]] == K.Num and nd_num[nd_a[base]] == 1 {
                    one = nd_a[base];
                    term = nd_b[base];
                } elif nd_kind[nd_b[base]] == K.Num and nd_num[nd_b[base]] == 1 {
                    one = nd_b[base];
                    term = nd_a[base];
                }
            }
            if one != 0 {
                local c = 0;
                if nd_kind[term] == K.Pow and nd_kind[nd_a[term]] == K.Var and nd_txt[nd_a[term]] == $vname and nd_num[term] == -1 {
                    mk_num 1, 1;
                    c = mk_num;
                } elif nd_kind[term] == K.Mul {
                    local f1 = nd_a[term];
                    local f2 = nd_b[term];
                    if nd_kind[f1] == K.Pow and nd_kind[nd_a[f1]] == K.Var and nd_txt[nd_a[f1]] == $vname and nd_num[f1] == -1 {
                        c = f2;
                    } elif nd_kind[f2] == K.Pow and nd_kind[nd_a[f2]] == K.Var and nd_txt[nd_a[f2]] == $vname and nd_num[f2] == -1 {
                        c = f1;
                    }
                }
                if c != 0 {
                    mk_var "e";
                    mk_pow_expr mk_var, c;
                    rules_simplify mk_pow_expr;
                    limit_inf_expr_raw_body = rules_simplify;
                }
            }
        }
    }
}

# ------------------------------------------------------- quotient (Laurent) series
#
# taylor() evaluates every derivative at the expansion point, so it cannot
# handle a removable singularity (sin x / x, 1/sin(x)^2 - 1/x^2) or a pole
# (1/x): both make some derivative value fail.  Normalize the expression into
# a single fraction p/q, expand p and q at the point (both are analytic
# there) and divide the two power series.  Negative powers are kept, so a
# pole produces a Laurent expansion instead of an error.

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

func series_quot(e, v, point, ord) {
    err = "";
    local norm = $e;
    combine_fractions $e;
    if err == "" and combine_fractions != 0 { norm = combine_fractions; }
    elif node_count >= MAX_NODES { return 0; }
    else { err = ""; }
    series_split_quotient norm;
    if length(lim_den_facs) == 0 { return 0; }
    series_build_lim_num;
    local num = series_build_lim_num;
    series_build_lim_den;
    local den = series_build_lim_den;
    local qmax = $ord + 8;
    sq_coefs den, $v, $point, qmax, 2;
    if sq_ok == false or length(sq_qc) == 0 { err = ""; return 0; }
    local m = 0;
    local mi = 1;
    local scan = false;
    until scan {
        if mi > length(sq_qc) { scan = true; } else {
            if is_zero(sq_qc[mi]) == false { scan = true; } else { m++; mi++; }
        }
    }
    if mi > length(sq_qc) {
        qmax = $ord + 16;
        if qmax > 28 { qmax = 28; }
        sq_coefs den, $v, $point, qmax, 2;
        if sq_ok == false or length(sq_qc) == 0 { err = ""; return 0; }
        m = 0;
        mi = 1;
        scan = false;
        until scan {
            if mi > length(sq_qc) { scan = true; } else {
                if is_zero(sq_qc[mi]) == false { scan = true; } else { m++; mi++; }
            }
        }
    }
    if mi > length(sq_qc) or m > 16 { err = ""; return 0; }
    sq_coefs num, $v, $point, $ord + m, 1;
    if sq_ok == false or length(sq_pc) == 0 { err = ""; return 0; }
    local n = 0;
    local ni = 1;
    scan = false;
    until scan {
        if ni > length(sq_pc) { scan = true; } else {
            if is_zero(sq_pc[ni]) == false { scan = true; } else { n++; ni++; }
        }
    }
    if ni > length(sq_pc) {
        mk_num 0, 1;
        return mk_num;
    }
    local need_q = $ord + 2 * m - n;
    if need_q > qmax {
        if need_q > 36 { err = ""; return 0; }
        sq_coefs den, $v, $point, need_q, 2;
        if sq_ok == false or length(sq_qc) <= need_q { err = ""; return 0; }
    }
    mk_var $v;
    local xv = mk_var;
    mk_neg $point;
    local np = mk_neg;
    mk_add xv, np;
    local t = mk_add;
    if err != "" or t == 0 { err = ""; return 0; }
    # c_i = (p_{n+i} - sum_{j=1..i} q_{m+j} c_{i-j}) / q_m
    delete sq_cc;
    local D = $ord - n + m;
    local i = 0;
    until i > D {
        local acc = sq_p(n + i);
        if acc == 0 or err != "" { err = ""; return 0; }
        local j = 1;
        until j > i {
            local qj = sq_q(m + j);
            if sq_ok == false or qj == 0 { err = ""; return 0; }
            local cidx = i - j + 1;
            local cj = sq_cc[cidx];
            mk_mul qj, cj;
            if err != "" or mk_mul == 0 { err = ""; return 0; }
            mk_neg mk_mul;
            if err != "" or mk_neg == 0 { err = ""; return 0; }
            mk_add acc, mk_neg;
            if err != "" or mk_add == 0 { err = ""; return 0; }
            acc = mk_add;
            j++;
        }
        local q0 = sq_q(m);
        if sq_ok == false or q0 == 0 { err = ""; return 0; }
        mk_pow q0, -1;
        if err != "" or mk_pow == 0 { err = ""; return 0; }
        mk_mul acc, mk_pow;
        local c = mk_mul;
        if err != "" or c == 0 { err = ""; return 0; }
        rules_simplify c;
        if err == "" and rules_simplify != 0 {
            c = rules_simplify;
        } elif node_count >= MAX_NODES {
            return 0;
        } else {
            err = "";
        }
        if c == 0 { err = ""; return 0; }
        add c to sq_cc;
        i++;
    }
    local out = 0;
    i = 0;
    until i > D {
        local ci = i + 1;
        local c2 = sq_cc[ci];
        if c2 == 0 { err = ""; return 0; }
        if is_zero(c2) == false {
            local ex = n - m + i;
            local term = c2;
            if ex != 0 {
                mk_pow t, ex;
                if err != "" or mk_pow == 0 { err = ""; return 0; }
                mk_mul term, mk_pow;
                if err != "" or mk_mul == 0 { err = ""; return 0; }
                term = mk_mul;
            }
            if out == 0 { out = term; } else {
                mk_add out, term;
                if err != "" or mk_add == 0 { err = ""; return 0; }
                out = mk_add;
            }
        }
        i++;
    }
    if out == 0 or err != "" {
        err = "";
        return 0;
    }
    rules_simplify out;
    if err == "" and rules_simplify != 0 { out = rules_simplify; }
    elif node_count >= MAX_NODES { return 0; }
    else { err = ""; }
    return out;
}

# ---------------------------------------------- limits at +infinity via t = 1/x
#
# The leading-term walk cannot see a cancellation between two terms that both
# diverge, so it reports oo for x*(x*(e^(1/x)-1)-1) even though the difference
# is bounded.  When the expression is analytic in t = 1/x at 0 (polynomials,
# rational functions, sqrt, exp/sin/cos of 1/x, ...) its limit at +infinity is
# read straight off the Laurent expansion in t: with p = t^n*P and
# q = t^m*Q (P(0), Q(0) != 0) and p/q the normalized expression,
#   n > m  -> 0,      n < m -> sign(P(0)/Q(0)) * oo,      n = m -> P(0)/Q(0).
# Anything non-analytic (e^x, ln(x), x^x, ...) fails here and the caller keeps
# the Gruntz result.

var sinf_ok = false;

func series_inf_limit(e, v) {
    sinf_ok = false;
    if node_count >= MAX_NODES { return 0; }
    err = "";
    mk_var "__tinf";
    local tv = mk_var;
    mk_pow tv, -1;
    local inv = mk_pow;
    local e2 = series_subst($e, $v, inv);
    if e2 == 0 { err = ""; return 0; }
    e2 = series_simp(e2);
    if e2 == 0 { err = ""; return 0; }
    # Expand and combine so the substituted expression is a single fraction
    # p/q with p and q analytic at t = 0: ((e^t-1)/t - 1)/t becomes
    # (e^t-1-t)/t^2.
    local ne = limit_norm(e2);
    if ne == 0 { err = ""; return 0; }
    series_split_quotient ne;
    series_build_lim_num;
    local num = series_build_lim_num;
    series_build_lim_den;
    local den = series_build_lim_den;
    mk_num 0, 1;
    local z = mk_num;
    sq_coefs den, "__tinf", z, 8, 2;
    if sq_ok == false or length(sq_qc) == 0 { err = ""; return 0; }
    local m = 0;
    local mi = 1;
    local scan = false;
    until scan {
        if mi > length(sq_qc) { scan = true; } else {
            if is_zero(sq_qc[mi]) == false { scan = true; } else { m++; mi++; }
        }
    }
    if mi > length(sq_qc) { err = ""; return 0; }
    sq_coefs num, "__tinf", z, m, 1;
    if sq_ok == false or length(sq_pc) == 0 { err = ""; return 0; }
    local n = 0;
    local ni = 1;
    scan = false;
    until scan {
        if ni > length(sq_pc) { scan = true; } else {
            if is_zero(sq_pc[ni]) == false { scan = true; } else { n++; ni++; }
        }
    }
    if ni > length(sq_pc) or n > m {
        mk_num 0, 1;
        sinf_ok = true;
        return mk_num;
    }
    local pn = sq_pc[ni];
    local qm = sq_qc[mi];
    mk_pow qm, -1;
    mk_mul pn, mk_pow;
    local r = mk_mul;
    rules_simplify r;
    if err == "" and rules_simplify != 0 { r = rules_simplify; } else { err = ""; }
    if r == 0 or nd_kind[r] == K.UN { err = ""; return 0; }
    if n < m {
        sign_of r;
        local sg = sign_of;
        if sg == 0 { err = ""; return 0; }
        mk_inf sg;
        sinf_ok = true;
        return mk_inf;
    }
    sinf_ok = true;
    return r;
}

# ------------------------------------------- structural power-series engine
#
# taylor() differentiates symbolically.  For a composed expression such as
# sin(tan(x)) the k-th derivative grows explosively: by order 7 the arena
# overflows ("表达式过大") or the limit needs unlimit() and minutes.
#
# This engine builds truncated Laurent series structurally instead.  Every
# node maps to a coefficient vector in u = x - point (u^off, u^(off+1), ...)
# and a composed function f(g(x)) is obtained from f's Taylor coefficients at
# g(0) by Horner composition, so no high-order derivatives are ever formed.
#
# Coefficients live in the pool ps_co; ps_sb/ps_sl/ps_so describe each node's
# slice (start, length, lowest exponent).  A live slice never starts with a
# zero coefficient (ps_norm shifts it away); "past the window" means the
# series is zero up to the requested order.

list ps_co;
list ps_sb;
list ps_sl;
list ps_so;
list ps_sg;
list ps_prec;
list ps_b;
list ps_hv;
list ps_lin;
list ps_cmp;
list ps_stk_n;
list ps_stk_s;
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
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) {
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


func ps_add2(a, b, dst) {
    local oa = ps_so[$a];
    local la = ps_sl[$a];
    local ob = ps_so[$b];
    local lb = ps_sl[$b];
    local prec = ps_prec[$a];
    if ps_prec[$b] < prec { prec = ps_prec[$b]; }
    local lo = oa;
    if ob < lo { lo = ob; }
    local ea = oa + la;
    local eb = ob + lb;
    local hi = ea;
    if eb > hi { hi = eb; }
    if lo >= prec {
        ps_new $dst, prec, 1;
        ps_prec[$dst] = prec;
        ps_norm $dst;
        return 1;
    }
    if hi > prec { hi = prec; }
    local len = hi - lo;
    if len < 1 { len = 1; }
    ps_new $dst, lo, len;
    ps_prec[$dst] = prec;
    local i = 0;
    until i >= len {
        local e = lo + i;
        local sum = ps_z;
        if e >= oa {
            local ia = e - oa;
            if ia < la {
                local va = ps_val($a, ia);
                if is_zero(va) == false { sum = va; }
            }
        }
        if e >= ob {
            local ib = e - ob;
            if ib < lb {
                local vb = ps_val($b, ib);
                if is_zero(vb) == false {
                    sum = ps_cadd(sum, vb);
                }
            }
        }
        if sum == 0 or err != "" { err = ""; return 0; }
        ps_put $dst, i, sum;
        i++;
    }
    ps_norm $dst;
    return 1;
}

func ps_mul2(a, b, dst) {
    local oa = ps_so[$a];
    local la = ps_sl[$a];
    local pa = ps_prec[$a];
    local ob = ps_so[$b];
    local lb = ps_sl[$b];
    local pb = ps_prec[$b];
    local off = oa + ob;
    local prec = oa + pb;
    local p2 = ob + pa;
    if p2 < prec { prec = p2; }
    if prec > ps_cap + 1 { prec = ps_cap + 1; }
    if off >= prec {
        ps_new $dst, prec, 1;
        ps_prec[$dst] = prec;
        ps_norm $dst;
        return 1;
    }
    local len = la + lb - 1;
    if off + len > prec { len = prec - off; }
    if len < 1 { len = 1; }
    ps_new $dst, off, len;
    ps_prec[$dst] = prec;
    local k = 0;
    until k >= len {
        local sum = ps_z;
        local i = 0;
        until i >= la {
            local j = k - i;
            if j >= 0 and j < lb {
                local va = ps_val($a, i);
                if is_zero(va) == false {
                    local vb = ps_val($b, j);
                    if is_zero(vb) == false {
                        local pr = ps_cmul(va, vb);
                        if pr == 0 or err != "" { err = ""; return 0; }
                        sum = ps_cadd(sum, pr);
                        if sum == 0 or err != "" { err = ""; return 0; }
                    }
                }
            }
            i++;
        }
        ps_put $dst, k, sum;
        k++;
    }
    ps_norm $dst;
    return 1;
}

# 1/s for a Laurent series s with s[0] != 0.
func ps_inv(s, dst) {
    local o = ps_so[$s];
    local l = ps_sl[$s];
    local ms = ps_prec[$s];
    if o >= ms {
        ps_need_more = true;
        return 0;
    }
    local c0 = ps_val($s, 0);
    if is_zero(c0) { return 0; }
    local rel = ms - o;
    local off = 0 - o;
    local prec = off + rel;
    local top = ps_cap + 1;
    if prec > top {
        prec = top;
        rel = prec - off;
    }
    if off >= prec or rel <= 0 {
        ps_new $dst, prec, 1;
        ps_prec[$dst] = prec;
        ps_norm $dst;
        return 1;
    }
    local len = rel;
    ps_new $dst, off, len;
    ps_prec[$dst] = prec;
    mk_pow c0, -1;
    local inv0 = mk_pow;
    if inv0 == 0 or err != "" { err = ""; return 0; }
    ps_put $dst, 0, inv0;
    local k = 1;
    until k >= len {
        local acc = ps_z;
        local j = 1;
        until j > k {
            local cj = ps_z;
            if j < l { cj = ps_val($s, j); }
            local dj = ps_val($dst, k - j);
            if is_zero(cj) == false and is_zero(dj) == false {
                local pr = ps_cmul(cj, dj);
                if pr == 0 or err != "" { err = ""; return 0; }
                acc = ps_cadd(acc, pr);
                if acc == 0 or err != "" { err = ""; return 0; }
            }
            j++;
        }
        local t = ps_cmul(acc, inv0);
        if t == 0 or err != "" { err = ""; return 0; }
        mk_neg t;
        if mk_neg == 0 or err != "" { err = ""; return 0; }
        ps_put $dst, k, mk_neg;
        k++;
    }
    ps_norm $dst;
    return 1;
}

func ps_pow(s, e, dst) {
    if $e == 0 {
        ps_const ps_one, $dst;
        return 1;
    }
    if $e < 0 {
        local t = ps_tmp();
        if ps_inv($s, t) == 0 { return 0; }
        return ps_pow(t, 0 - $e, $dst);
    }
    local base = ps_tmp();
    ps_copy $s, base;
    local acc = ps_tmp();
    ps_const ps_one, acc;
    local ex = $e;
    until ex <= 0 {
        if ex % 2 == 1 {
            local t2 = ps_tmp();
            local rr = ps_mul2(acc, base, t2);
            ps_copy t2, acc;
        }
        ex = floor(ex / 2);
        if ex > 0 {
            local t3 = ps_tmp();
            local rr2 = ps_mul2(base, base, t3);
            ps_copy t3, base;
        }
    }
    ps_copy acc, $dst;
    return 1;
}

# Taylor coefficients of the plain function `kind` around a0, up to n.
# Only simple one-variable functions are differentiated here, so the
# expressions stay tiny.
func ps_outer(kind, a0, n) {
    delete ps_b;
    mk_var "__psz";
    local z = mk_var;
    mk_func $kind, z;
    local f = mk_func;
    local fact = 0;
    mk_num 1, 1;
    fact = mk_num;
    local j = 0;
    until j > $n {
        if j > 0 {
            mk_num j, 1;
            mk_mul fact, mk_num;
            fact = mk_mul;
        }
        err = "";
        local raw = series_at(f, "__psz", $a0);
        if raw == 0 { return 0; }
        local c = raw;
        if j > 0 {
            local cc = series_coeff(raw, int_text(fact));
            if cc != 0 { c = cc; } else {
                mk_pow fact, -1;
                mk_mul raw, mk_pow;
                c = mk_mul;
            }
        }
        add c to ps_b;
        if j < $n {
            local d = series_diff(f, "__psz");
            if d == 0 { return 0; }
            f = d;
        }
        j++;
    }
    return 1;
}

# f(g(x)) from f's coefficients at g(0) and Horner in h = g - g(0).
func ps_compose(kind, g, dst) {
    local og = ps_so[$g];
    if og < 0 { return 0; }
    if og >= ps_prec[$g] {
        if ps_prec[$g] <= ps_cap {
            ps_need_more = true;
            return 0;
        }
        og = ps_prec[$g];
    }
    local a0 = ps_z;
    if og == 0 { a0 = ps_val($g, 0); }
    local h = ps_tmp();
    ps_copy $g, h;
    if og == 0 {
        ps_new h, 0, ps_sl[$g];
        ps_prec[h] = ps_prec[$g];
        ps_so[h] = ps_so[$g];
        local zi = 1;
        until zi >= ps_sl[$g] {
            ps_put h, zi, ps_val($g, zi);
            zi++;
        }
        ps_norm h;
    }
    if ps_so[h] == 0 { return 0; }
    if ps_so[h] >= ps_prec[h] and ps_prec[h] <= ps_cap {
        ps_need_more = true;
        return 0;
    }
    if ps_outer($kind, a0, ps_cap) == 0 { return 0; }
    if ps_so[h] >= ps_prec[h] {
        ps_const ps_b[1], $dst;
        return 1;
    }
    local bn = ps_cap + 1;
    local acc = ps_tmp();
    ps_const ps_b[bn], acc;
    local j = ps_cap - 1;
    until j < 0 {
        local t = ps_tmp();
        if ps_mul2(acc, h, t) == 0 { return 0; }
        local jj = j + 1;
        local c = ps_b[jj];
        if is_zero(c) == false {
            local tc = ps_tmp();
            ps_const c, tc;
            local t2 = ps_tmp();
            if ps_add2(t, tc, t2) == 0 { return 0; }
            ps_copy t2, t;
        }
        ps_copy t, acc;
        j--;
    }
    ps_copy acc, $dst;
    return 1;
}

func ps_node(n) {
    local k = nd_kind[$n];
    if k == K.Num or k == K.Big or k == K.Float or k == K.Pi or k == K.E or k == K.BigFloat {
        ps_new $n, 0, 1;
        ps_put $n, 0, $n;
        return 1;
    }
    if k == K.Var {
        if nd_txt[$n] == ps_vname {
            ps_new $n, 0, 2;
            ps_put $n, 0, ps_point;
            ps_put $n, 1, ps_one;
            ps_norm $n;
            return 1;
        }
        ps_new $n, 0, 1;
        ps_put $n, 0, $n;
        return 1;
    }
    if k == K.Add {
        local a = nd_a[$n];
        local b = nd_b[$n];
        if ps_sg[a] == 0 or ps_sg[b] == 0 { return 0; }
        return ps_add2(a, b, $n);
    }
    if k == K.Mul {
        local a2 = nd_a[$n];
        local b2 = nd_b[$n];
        if ps_sg[a2] == 0 or ps_sg[b2] == 0 { return 0; }
        return ps_mul2(a2, b2, $n);
    }
    if k == K.Pow {
        local a3 = nd_a[$n];
        if ps_sg[a3] == 0 { return 0; }
        if nd_den[$n] != 1 { return 0; }
        return ps_pow(a3, nd_num[$n], $n);
    }
    if k == K.PowE {
        local a4 = nd_a[$n];
        local e4 = nd_b[$n];
        if ps_sg[a4] == 0 { return 0; }
        if ps_has_var(e4, ps_vname) == 0 {
            if nd_kind[e4] == K.Num and nd_den[e4] == 1 {
                return ps_pow(a4, nd_num[e4], $n);
            }
            return 0;
        }
        if ps_sg[e4] == 0 { return 0; }
        local l4 = ps_tmp();
        if ps_compose(K.Ln, a4, l4) == 0 { return 0; }
        local m4 = ps_tmp();
        if ps_mul2(e4, l4, m4) == 0 { return 0; }
        return ps_compose(K.Exp, m4, $n);
    }
    if k == K.Sqrt {
        local a5 = nd_a[$n];
        if ps_sg[a5] == 0 { return 0; }
        local og = ps_so[a5];
        if og >= ps_prec[a5] {
            ps_need_more = true;
            return 0;
        }
        if og % 2 != 0 { return 0; }
        local sh = floor(og / 2);
        local odd_abs = 0;
        if sh != 0 and abs(sh) % 2 == 1 {
            odd_abs = 1;
            if ps_side == 0 {
                ps_abs_split = true;
                return 0;
            }
        }
        local t = ps_tmp();
        ps_copy a5, t;
        ps_so[t] = 0;
        local pt = ps_prec[a5] - og;
        if pt > ps_cap + 1 { pt = ps_cap + 1; }
        ps_prec[t] = pt;
        local r = ps_tmp();
        if ps_compose(K.Sqrt, t, r) == 0 { return 0; }
        if odd_abs == 1 and ps_side == -1 {
            local rl = ps_sl[r];
            ps_new $n, ps_so[r] + sh, rl;
            local qi = 0;
            until qi >= rl {
                mk_neg ps_val(r, qi);
                if mk_neg == 0 or err != "" { err = ""; return 0; }
                ps_put $n, qi, mk_neg;
                qi++;
            }
        } else {
            ps_copy r, $n;
            ps_so[$n] = ps_so[r] + sh;
        }
        local pn = ps_prec[r] + sh;
        if pn > ps_cap + 1 { pn = ps_cap + 1; }
        ps_prec[$n] = pn;
        return 1;
    }
    if k == K.Exp or k == K.Ln or (k >= K.Sin and k <= K.Atan) {
        local a6 = nd_a[$n];
        if ps_sg[a6] == 0 { return 0; }
        if ps_has_var(a6, ps_vname) == 0 {
            ps_new $n, 0, 1;
            ps_put $n, 0, $n;
            ps_prec[$n] = ps_cap + 1;
            return 1;
        }
        return ps_compose(k, a6, $n);
    }
    return 0;
}

func ps_solve(e, v, point, order) {
    ps_cap = $order;
    ps_vname = $v;
    ps_point = $point;
    ps_why = "";
    ps_abs_split = false;
    ps_need_more = false;
    mk_num 0, 1;
    ps_z = mk_num;
    mk_num 1, 1;
    ps_one = mk_num;
    delete ps_co;
    delete ps_sb;
    delete ps_sl;
    delete ps_so;
    delete ps_sg;
    delete ps_prec;
    delete ps_stk_n;
    delete ps_stk_s;
    local i = 1;
    until i > node_count {
        add 0 to ps_sb;
        add 0 to ps_sl;
        add 0 to ps_so;
        add 0 to ps_sg;
        add 0 to ps_prec;
        i++;
    }
    local sp = 1;
    add $e to ps_stk_n;
    add 0 to ps_stk_s;
    until sp == 0 {
        local n = ps_stk_n[sp];
        local st = ps_stk_s[sp];
        sp--;
        if st == 0 {
            sp++;
            if sp > length(ps_stk_n) { add n to ps_stk_n; add 1 to ps_stk_s; }
            else { ps_stk_n[sp] = n; ps_stk_s[sp] = 1; }
            local k = nd_kind[n];
            if k == K.Add or k == K.Mul or k == K.PowE {
                sp++;
                if sp > length(ps_stk_n) { add nd_b[n] to ps_stk_n; add 0 to ps_stk_s; }
                else { ps_stk_n[sp] = nd_b[n]; ps_stk_s[sp] = 0; }
                sp++;
                if sp > length(ps_stk_n) { add nd_a[n] to ps_stk_n; add 0 to ps_stk_s; }
                else { ps_stk_n[sp] = nd_a[n]; ps_stk_s[sp] = 0; }
            } elif k == K.Pow or k == K.Sqrt or k == K.Exp or k == K.Ln or (k >= K.Sin and k <= K.Atan) {
                sp++;
                if sp > length(ps_stk_n) { add nd_a[n] to ps_stk_n; add 0 to ps_stk_s; }
                else { ps_stk_n[sp] = nd_a[n]; ps_stk_s[sp] = 0; }
            }
        } else {
            ps_sg[n] = ps_node(n);
            if ps_sg[n] == 0 { ps_why = ps_why & nd_kind[n] & ","; }
        }
    }
    return ps_sg[$e];
}

# Assemble sum c_i u^(off+i), u = x - point.
func ps_build(n, v, point, out_cap) {
    local o = ps_so[$n];
    local l = ps_sl[$n];
    local prec = ps_prec[$n];
    mk_var $v;
    local xv = mk_var;
    mk_neg $point;
    local np = mk_neg;
    mk_add xv, np;
    local u = mk_add;
    local acc = 0;
    local i = 0;
    until i >= l {
        local c = ps_val($n, i);
        local e = o + i;
        if is_zero(c) == false and e <= $out_cap and e < prec {
            local term = c;
            if e != 0 {
                mk_pow u, e;
                mk_mul c, mk_pow;
                term = mk_mul;
            }
            if acc == 0 { acc = term; } else { mk_add acc, term; acc = mk_add; }
        }
        i++;
    }
    if acc == 0 { mk_num 0, 1; acc = mk_num; }
    return acc;
}

# Does any function in the tree take a non-linear argument?  Such
# expressions are what the derivative-based taylor() cannot handle.
func series_composed(e, v) {
    ps_vname = $v;
    delete ps_cmp;
    delete ps_hv;
    delete ps_lin;
    delete ps_stk_n;
    delete ps_stk_s;
    local i = 1;
    until i > node_count {
        add 0 to ps_cmp;
        add 0 to ps_hv;
        add 0 to ps_lin;
        i++;
    }
    local sp = 1;
    add $e to ps_stk_n;
    add 0 to ps_stk_s;
    until sp == 0 {
        local n = ps_stk_n[sp];
        local st = ps_stk_s[sp];
        sp--;
        if st == 0 {
            sp++;
            if sp > length(ps_stk_n) { add n to ps_stk_n; add 1 to ps_stk_s; }
            else { ps_stk_n[sp] = n; ps_stk_s[sp] = 1; }
            local k0 = nd_kind[n];
            if k0 == K.Add or k0 == K.Mul or k0 == K.PowE {
                sp++;
                if sp > length(ps_stk_n) { add nd_b[n] to ps_stk_n; add 0 to ps_stk_s; }
                else { ps_stk_n[sp] = nd_b[n]; ps_stk_s[sp] = 0; }
                sp++;
                if sp > length(ps_stk_n) { add nd_a[n] to ps_stk_n; add 0 to ps_stk_s; }
                else { ps_stk_n[sp] = nd_a[n]; ps_stk_s[sp] = 0; }
            } elif k0 == K.Pow or k0 == K.Sqrt or k0 == K.Exp or k0 == K.Ln or (k0 >= K.Sin and k0 <= K.Atan) {
                sp++;
                if sp > length(ps_stk_n) { add nd_a[n] to ps_stk_n; add 0 to ps_stk_s; }
                else { ps_stk_n[sp] = nd_a[n]; ps_stk_s[sp] = 0; }
            }
        } else {
            local k = nd_kind[n];
            local h = 0;
            local li = 0;
            local cp = 0;
            if k == K.Var {
                if nd_txt[n] == ps_vname {
                    h = 1;
                    li = 1;
                }
            } elif k == K.Add {
                local a = nd_a[n];
                local b = nd_b[n];
                if ps_hv[a] == 1 or ps_hv[b] == 1 { h = 1; }
                if ps_lin[a] == 1 and ps_lin[b] == 1 { li = 1; }
                if ps_cmp[a] == 1 or ps_cmp[b] == 1 { cp = 1; }
            } elif k == K.Mul {
                local a2 = nd_a[n];
                local b2 = nd_b[n];
                if ps_hv[a2] == 1 or ps_hv[b2] == 1 { h = 1; }
                if (ps_lin[a2] == 1 and ps_hv[b2] == 0) or (ps_hv[a2] == 0 and ps_lin[b2] == 1) { li = 1; }
                if ps_cmp[a2] == 1 or ps_cmp[b2] == 1 { cp = 1; }
            } elif k == K.Pow {
                local a3 = nd_a[n];
                if ps_hv[a3] == 1 { h = 1; }
                if ps_hv[a3] == 0 { li = 1; }
                elif nd_num[n] == 1 and nd_den[n] == 1 and ps_lin[a3] == 1 { li = 1; }
                if ps_cmp[a3] == 1 { cp = 1; }
            } elif k == K.PowE {
                local a4 = nd_a[n];
                local b4 = nd_b[n];
                if ps_hv[a4] == 1 or ps_hv[b4] == 1 { h = 1; }
                if ps_hv[a4] == 0 and ps_hv[b4] == 0 { li = 1; }
                if ps_cmp[a4] == 1 or ps_cmp[b4] == 1 { cp = 1; }
                if ps_hv[a4] == 1 or (ps_hv[b4] == 1 and ps_lin[b4] == 0) { cp = 1; }
            } elif k == K.Sqrt or k == K.Exp or k == K.Ln or (k >= K.Sin and k <= K.Atan) {
                local a5 = nd_a[n];
                if ps_hv[a5] == 1 { h = 1; }
                if ps_hv[a5] == 0 { li = 1; }
                if ps_cmp[a5] == 1 { cp = 1; }
                if ps_hv[a5] == 1 and ps_lin[a5] == 0 { cp = 1; }
            }
            ps_hv[n] = h;
            ps_lin[n] = li;
            ps_cmp[n] = cp;
        }
    }
    return ps_cmp[$e];
}

# Total of the negative exponents in the tree: a term divided by u^k needs k
# more coefficients than the requested order.
func ps_shift(e) {
    delete ps_kstk;
    local k = 0;
    local sp = 1;
    add $e to ps_kstk;
    until sp == 0 {
        local n = ps_kstk[sp];
        sp--;
        local kk = nd_kind[n];
        if kk == K.Pow and nd_num[n] < 0 and nd_den[n] == 1 {
            k = k - nd_num[n];
        } elif kk == K.Sqrt {
            k = k + 4;
            sp++;
            if sp > length(ps_kstk) { add nd_a[n] to ps_kstk; } else { ps_kstk[sp] = nd_a[n]; }
        } elif kk == K.Add or kk == K.Mul or kk == K.PowE {
            sp++;
            if sp > length(ps_kstk) { add nd_b[n] to ps_kstk; } else { ps_kstk[sp] = nd_b[n]; }
            sp++;
            if sp > length(ps_kstk) { add nd_a[n] to ps_kstk; } else { ps_kstk[sp] = nd_a[n]; }
        } elif kk == K.Pow or kk == K.Sqrt or kk == K.Exp or kk == K.Ln or (kk >= K.Sin and kk <= K.Atan) {
            sp++;
            if sp > length(ps_kstk) { add nd_a[n] to ps_kstk; } else { ps_kstk[sp] = nd_a[n]; }
        }
    }
    return k;
}

func series_ps(e, v, point, order) {
    err = "";
    local lim = MAX_NODES * 3 / 4;
    if $order > 12 or $order < 0 or node_count > lim { return 0; }
    local cap = $order + ps_shift($e);
    if cap < $order { cap = $order; }
    if cap > 24 { cap = 24; }
    ps_side = 0;
    if $v == "__tser" { ps_side = 1; }
    local ok = 0;
    local tries = 0;
    until tries >= 3 or ok == 1 {
        if ps_solve($e, $v, $point, cap) == 1 and ps_prec[$e] > $order {
            ok = 1;
        } elif ps_abs_split {
            tries = 3;
        } elif (ps_need_more or ps_prec[$e] <= $order) and cap < 24 {
            cap = cap * 2;
            if cap > 24 { cap = 24; }
            tries++;
        } else {
            tries = 3;
        }
    }
    if ok == 0 { err = ""; return 0; }
    local r = ps_build($e, $v, $point, $order);
    if r == 0 { err = ""; return 0; }
    rules_simplify r;
    if err == "" and rules_simplify != 0 { r = rules_simplify; } else { err = ""; }
    return r;
}

func ps_limit_side(e, v, point, side) {
    ps_lim_ok = false;
    ps_lim_val = 0;
    local cap = 8;
    local tries = 0;
    local solved = 0;
    until tries >= 3 or solved == 1 {
        ps_side = $side;
        if ps_solve($e, $v, $point, cap) == 1 and ps_so[$e] < ps_prec[$e] {
            solved = 1;
        } elif ps_abs_split {
            tries = 3;
        } elif (ps_need_more or ps_so[$e] >= ps_prec[$e]) and cap < 24 {
            cap = cap + 8;
            tries++;
        } else {
            tries = 3;
        }
    }
    ps_side = 0;
    if solved == 0 { err = ""; return 0; }
    local o = ps_so[$e];
    if o > 0 {
        mk_num 0, 1;
        ps_lim_val = mk_num;
        ps_lim_ok = true;
        return ps_lim_val;
    }
    local c = ps_val($e, 0);
    if o < 0 {
        local k = 0 - o;
        if k % 2 == 1 and $side == 0 {
            set_err "极限不存在（两侧不同）";
            return 0;
        }
        sign_of c;
        local sg = sign_of;
        if sg == 0 or sg == 4 { err = ""; return 0; }
        if k % 2 == 1 and $side == -1 { sg = 0 - sg; }
        mk_inf sg;
        ps_lim_val = mk_inf;
        ps_lim_ok = true;
        return ps_lim_val;
    }
    rules_simplify c;
    if err == "" and rules_simplify != 0 { c = rules_simplify; } else { err = ""; }
    ps_lim_val = c;
    ps_lim_ok = true;
    return c;
}

# Limit at a finite point from the Laurent expansion.  ps_lim_ok tells the
# caller whether the answer is available.
func ps_limit(e, v, point) {
    ps_lim_ok = false;
    ps_lim_val = 0;
    if $e == 0 { return 0; }
    local v0 = ps_limit_side($e, $v, $point, 0);
    if ps_lim_ok { return v0; }
    if ps_abs_split {
        err = "";
        local vp = ps_limit_side($e, $v, $point, 1);
        local okp = ps_lim_ok;
        err = "";
        local vn = ps_limit_side($e, $v, $point, -1);
        local okn = ps_lim_ok;
        err = "";
        ps_lim_ok = false;
        ps_lim_val = 0;
        if okp and okn {
            if nd_kind[vp] == K.Inf or nd_kind[vn] == K.Inf {
                if nd_kind[vp] == K.Inf and nd_kind[vn] == K.Inf and nd_num[vp] == nd_num[vn] {
                    ps_lim_val = vp;
                    ps_lim_ok = true;
                    return vp;
                }
            } else {
                mk_neg vn;
                mk_add vp, mk_neg;
                rules_simplify mk_add;
                if err == "" and rules_simplify != 0 and is_zero(rules_simplify) {
                    ps_lim_val = vp;
                    ps_lim_ok = true;
                    return vp;
                }
                err = "";
            }
        }
        set_err "极限不存在（两侧不同）";
        return 0;
    }
    return 0;
}
