# Rationalize simple square-root denominators.

list ra_val;
list ra_stk_node;
list ra_stk_state;

list ra_check;

proc ra_has_sqrt root {
    delete ra_check;
    ra_has_sqrt = false;
    local sp = 0;
    sp++; add $root to ra_check;
    until sp == 0 {
        local n = ra_check[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Sqrt { ra_has_sqrt = true; sp = 0; }
        elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(ra_check) { add nd_b[n] to ra_check; } else { ra_check[sp] = nd_b[n]; }
            sp++;
            if sp > length(ra_check) { add nd_a[n] to ra_check; } else { ra_check[sp] = nd_a[n]; }
        } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
            sp++;
            if sp > length(ra_check) { add nd_a[n] to ra_check; } else { ra_check[sp] = nd_a[n]; }
        }
    }
}

var ra_s_c = "0";
var ra_s_d = "0";

func ra_int_str(n) {
    if nd_kind[$n] == K.Big {
        return bi_norm(nd_txt[$n]);
    }
    if nd_kind[$n] == K.Num and nd_den[$n] == 1 {
        return nd_num[$n] & "";
    }
    return "";
}

proc ra_int_node s {
    local t = bi_norm($s);
    local body = t;
    if length(body) > 0 and body[1] == "-" { body = substr(body, 2, length(body)); }
    if length(body) <= 15 {
        mk_num t + 0, 1;
        ra_int_node = mk_num;
    } else {
        mk_big t;
        ra_int_node = mk_big;
    }
}

func ra_surd_info(n) {
    ra_s_c = "";
    ra_s_d = "";
    if nd_kind[$n] == K.Sqrt and nd_kind[nd_a[$n]] == K.Num and nd_den[nd_a[$n]] == 1 {
        ra_s_c = "1";
        ra_s_d = nd_num[nd_a[$n]] & "";
        return 1;
    }
    if nd_kind[$n] == K.Mul {
        local a = nd_a[$n];
        local b = nd_b[$n];
        if nd_kind[a] == K.Sqrt and nd_kind[nd_a[a]] == K.Num and nd_den[nd_a[a]] == 1 {
            local ca = ra_int_str(b);
            if ca != "" {
                ra_s_c = ca;
                ra_s_d = nd_num[nd_a[a]] & "";
                return 1;
            }
        }
        if nd_kind[b] == K.Sqrt and nd_kind[nd_a[b]] == K.Num and nd_den[nd_a[b]] == 1 {
            local cb = ra_int_str(a);
            if cb != "" {
                ra_s_c = cb;
                ra_s_d = nd_num[nd_a[b]] & "";
                return 1;
            }
        }
    }
    return 0;
}

proc ra_surd_add k, c, d {
    ra_surd_add = 0;
    local kk = bi_norm($k);
    local cc = bi_norm($c);
    local dd = bi_norm($d);
    bi_mul_str kk, kk;
    local k2 = bi_mul_str;
    bi_mul_str cc, cc;
    local c2 = bi_mul_str;
    bi_mul_str dd, c2;
    local dc2 = bi_mul_str;
    bi_sub_str k2, dc2;
    local norm = bi_sub_str;
    if norm == "1" or norm == "-1" {
        local nk = kk;
        local nc = cc;
        if norm == "-1" {
            if length(nk) > 0 and nk[1] == "-" { nk = substr(nk, 2, length(nk)); }
            else { nk = "-" & nk; }
            if length(nc) > 0 and nc[1] == "-" { nc = substr(nc, 2, length(nc)); }
            else { nc = "-" & nc; }
        }
        # (k + c*sqrt(d)) / norm -> k/norm + c/norm*sqrt(d)
        # and divide the conjugate by norm: k/norm - c/norm*sqrt(d)
        if length(nc) > 0 and nc[1] == "-" { nc = substr(nc, 2, length(nc)); }
        else { nc = "-" & nc; }
        local out = 0;
        if bi_norm(nk) != "0" {
            ra_int_node nk;
            out = ra_int_node;
        }
        if bi_norm(nc) != "0" {
            local sq = 0;
            if bi_norm(nc) == "1" or bi_norm(nc) == "-1" {
                mk_num dd + 0, 1;
                mk_func K.Sqrt, mk_num;
                sq = mk_func;
                if bi_norm(nc) == "-1" {
                    mk_neg sq;
                    sq = mk_neg;
                }
            } else {
                ra_int_node nc;
                local cn = ra_int_node;
                mk_num dd + 0, 1;
                mk_func K.Sqrt, mk_num;
                local sv = mk_func;
                mk_mul cn, sv;
                sq = mk_mul;
            }
            if out == 0 { out = sq; } else { mk_add out, sq; out = mk_add; }
        }
        if out == 0 { mk_num 0, 1; out = mk_num; }
        ra_surd_add = out;
    }
}

func ra_try_add_terms(a, b) {
    if ra_surd_info($a) == 1 {
        local k = ra_int_str($b);
        if k != "" {
            ra_surd_add k, ra_s_c, ra_s_d;
            return ra_surd_add;
        }
    }
    if ra_surd_info($b) == 1 {
        local k2 = ra_int_str($a);
        if k2 != "" {
            ra_surd_add k2, ra_s_c, ra_s_d;
            return ra_surd_add;
        }
    }
    return 0;
}

proc ra_den den {
    ra_den = 0;
    pc_has_var $den;
    if pc_has_var {
        ra_den = 0;
    } else {
    ra_has_sqrt $den;
    if ra_has_sqrt == false {
        ra_den = 0;
    } else {
    local k = nd_kind[$den];
    if k == K.Sqrt {
        local u = nd_a[$den];
        mk_pow u, -1; local inv = mk_pow;
        mk_mul $den, inv;
        ra_den = mk_mul;
    } elif k == K.Mul {
        delete ra_facs;
        delete ra_fstk;
        local sp = 0;
        sp++; add $den to ra_fstk;
        until sp == 0 {
            local x = ra_fstk[sp];
            sp--;
            if nd_kind[x] == K.Mul {
                sp++;
                if sp > length(ra_fstk) { add nd_b[x] to ra_fstk; } else { ra_fstk[sp] = nd_b[x]; }
                sp++;
                if sp > length(ra_fstk) { add nd_a[x] to ra_fstk; } else { ra_fstk[sp] = nd_a[x]; }
            } else { add x to ra_facs; }
        }
        local sf = 0;
        local coef = 1;
        local i = 1;
        until i > length(ra_facs) {
            local f = ra_facs[i];
            if nd_kind[f] == K.Sqrt and sf == 0 { sf = f; }
            elif nd_kind[f] == K.Sqrt { sf = -1; }
            else {
                if coef == 1 { coef = f; } else { mk_mul coef, f; coef = mk_mul; }
            }
            i++;
        }
        if sf > 0 {
            local u = nd_a[sf];
            mk_pow u, -1; local uinv = mk_pow;
            mk_mul coef, uinv; local den2 = mk_mul;
            mk_pow den2, -1; local inv2 = mk_pow;
            mk_mul sf, inv2;
            ra_den = mk_mul;
        }
    } elif k == K.Add {
        local a = nd_a[$den];
        local b = nd_b[$den];
        local direct = ra_try_add_terms(a, b);
        if direct != 0 {
            ra_den = direct;
        } else {
        mk_neg b; local nb = mk_neg;
        mk_add a, nb; local num = mk_add;
        mk_pow a, 2; local a2 = mk_pow;
        mk_pow b, 2; local b2 = mk_pow;
        mk_neg b2; local nb2 = mk_neg;
        mk_add a2, nb2; local d2 = mk_add;
        local saved_err = err;
        expand_expr d2;
        if err == "" { d2 = expand_expr; } else { err = saved_err; }
        if err == "" { rules_simplify d2; if err == "" { d2 = rules_simplify; } else { err = saved_err; } }
        if is_zero(d2) {
            local base = b;
            if nd_kind[a] == K.Sqrt and nd_kind[b] != K.Sqrt { base = a; }
            local eq_zero = -1;
            local sum_s = $den;
            expand_expr sum_s;
            if err == "" { sum_s = expand_expr; } else { err = saved_err; }
            if err == "" { rules_simplify sum_s; if err == "" { sum_s = rules_simplify; } else { err = saved_err; } }
            if is_zero(sum_s) {
                eq_zero = 1;
            } else {
                local diff_s = num;
                expand_expr diff_s;
                if err == "" { diff_s = expand_expr; } else { err = saved_err; }
                if err == "" { rules_simplify diff_s; if err == "" { diff_s = rules_simplify; } else { err = saved_err; } }
                if is_zero(diff_s) {
                    eq_zero = 0;
                }
            }
            if eq_zero == -1 {
                env_clear;
                eval_expr a;
                local oka = (err == "") and is_finite_num(eval_expr);
                local va = eval_expr;
                err = saved_err;
                eval_expr b;
                local okb = (err == "") and is_finite_num(eval_expr);
                local vb = eval_expr;
                err = saved_err;
                if oka and okb {
                    local sv = abs(va + vb);
                    local dv = abs(va - vb);
                    if sv < dv { eq_zero = 1; }
                    elif dv < sv { eq_zero = 0; }
                    elif sv == 0 and dv == 0 { eq_zero = 1; }
                } elif cx_needs($den) {
                    cx_pair a;
                    local coka = (err == "") and cx_pok;
                    local ar = cx_pr; local ai = cx_pi;
                    err = saved_err;
                    cx_pair b;
                    local cokb = (err == "") and cx_pok;
                    local br = cx_pr; local bi = cx_pi;
                    err = saved_err;
                    if coka and cokb {
                        eval_expr ar; local ok_ar = (err == ""); local var_v = eval_expr; err = saved_err;
                        eval_expr ai; local ok_ai = (err == ""); local vai_v = eval_expr; err = saved_err;
                        eval_expr br; local ok_br = (err == ""); local vbr_v = eval_expr; err = saved_err;
                        eval_expr bi; local ok_bi = (err == ""); local vbi_v = eval_expr; err = saved_err;
                        if ok_ar and ok_ai and ok_br and ok_bi {
                            local csv = abs(var_v + vbr_v) + abs(vai_v + vbi_v);
                            local cdv = abs(var_v - vbr_v) + abs(vai_v - vbi_v);
                            if csv < cdv { eq_zero = 1; }
                            elif cdv < csv { eq_zero = 0; }
                            elif csv == 0 and cdv == 0 { eq_zero = 1; }
                        }
                    }
                }
            }
            if eq_zero == 1 {
                mk_undef;
                ra_den = mk_undef;
            } elif eq_zero == 0 {
                if nd_kind[base] == K.Sqrt {
                    local u = nd_a[base];
                    mk_num 2, 1;
                    mk_mul mk_num, u;
                    local den2 = mk_mul;
                    mk_pow den2, -1;
                    mk_mul base, mk_pow;
                    ra_den = mk_mul;
                } else {
                    mk_num 1, 2;
                    mk_pow base, -1;
                    mk_mul mk_num, mk_pow;
                    ra_den = mk_mul;
                }
            } else {
                ra_den = 0;
            }
        } elif nd_kind[d2] == K.UN {
            ra_den = 0;
        } else {
            mk_pow d2, -1; local inv = mk_pow;
            mk_mul num, inv;
            ra_den = mk_mul;
        }
        }
    }
    }
    }
}

proc ra_rebuild n {
    local k = nd_kind[$n];
    if k == K.Add {
        mk_add ra_val[nd_a[$n]], ra_val[nd_b[$n]];
        ra_rebuild = mk_add;
    } elif k == K.Mul {
        mk_mul ra_val[nd_a[$n]], ra_val[nd_b[$n]];
        ra_rebuild = mk_mul;
    } elif k == K.Pow {
        if nd_num[$n] == -1 {
            ra_den ra_val[nd_a[$n]];
            if ra_den != 0 { ra_rebuild = ra_den; }
            else { mk_pow ra_val[nd_a[$n]], -1; ra_rebuild = mk_pow; }
        } else {
            mk_pow ra_val[nd_a[$n]], nd_num[$n];
            ra_rebuild = mk_pow;
        }
    } elif k == K.PowE {
        mk_pow_expr ra_val[nd_a[$n]], ra_val[nd_b[$n]];
        ra_rebuild = mk_pow_expr;
    } elif k == K.Num or k == K.Var or k == K.Pi or k == K.E or k == K.Float or k == K.UN or k == K.Inf {
        ra_rebuild = $n;
    } elif k == K.Unknown {
        mk_genfunc nd_txt[$n], ra_val[nd_a[$n]];
        ra_rebuild = mk_genfunc;
    } elif k >= K.Sin and k <= K.Atan {
        mk_func k, ra_val[nd_a[$n]];
        ra_rebuild = mk_func;
    } else {
        ra_rebuild = $n;
    }
}

proc rationalize_expr root {
    delete ra_val;
    local i = 1;
    until i > node_count { add 0 to ra_val; i++; }
    delete ra_stk_node;
    delete ra_stk_state;
    local sp = 0;
    sp++; add $root to ra_stk_node; add 0 to ra_stk_state;
    until sp == 0 or err != "" {
        local n = ra_stk_node[sp];
        local st = ra_stk_state[sp];
        sp--;
        if st == 0 {
            sp++;
            if sp > length(ra_stk_node) { add n to ra_stk_node; add 1 to ra_stk_state; }
            else { ra_stk_node[sp] = n; ra_stk_state[sp] = 1; }
            local k = nd_kind[n];
            if k == K.Add or k == K.Mul or k == K.PowE {
                sp++;
                if sp > length(ra_stk_node) { add nd_b[n] to ra_stk_node; add 0 to ra_stk_state; }
                else { ra_stk_node[sp] = nd_b[n]; ra_stk_state[sp] = 0; }
                sp++;
                if sp > length(ra_stk_node) { add nd_a[n] to ra_stk_node; add 0 to ra_stk_state; }
                else { ra_stk_node[sp] = nd_a[n]; ra_stk_state[sp] = 0; }
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
                sp++;
                if sp > length(ra_stk_node) { add nd_a[n] to ra_stk_node; add 0 to ra_stk_state; }
                else { ra_stk_node[sp] = nd_a[n]; ra_stk_state[sp] = 0; }
            }
        } else {
            ra_rebuild n;
            if err == "" { ra_val[n] = ra_rebuild; }
        }
    }
    if err != "" { rationalize_expr = 0; } else { rationalize_expr = ra_val[$root]; }
}

list ra_facs;
list ra_fstk;
