# n-variate modular GCD/lcm by evaluating all but two variables and
# interpolating the bivariate modular GCD (explicit grid, no recursion).

var ng_nv = 0;
var ng_ex = 0;
var ng_grid = 0;
var ng_mx = 0;
var ng_my = 0;
var ng_ok = true;
var ng_p = 0;
var ng_q = 0;
var ng_mode = 1;
list ng_vars;
list ng_dims;
list ng_strides;
list ng_vals_n;
list ng_vals_d;
list ng_result_n;
list ng_result_d;
list ng_pts;
list ng_pts_off;
var ng_p_lcy = 0;
var ng_q_lcy = 0;

proc ng_reset {
    ng_nv = 0;
    ng_ex = 0;
    ng_grid = 0;
    ng_mx = 0;
    ng_my = 0;
    ng_ok = true;
    delete ng_vars;
    delete ng_dims;
    delete ng_strides;
    delete ng_vals_n;
    delete ng_vals_d;
    delete ng_result_n;
    delete ng_result_d;
}

proc ng_collect_vars p, q {
    poly_reset;
    collect_vars_ast $p;
    collect_vars_ast $q;
    ng_nv = pv_count;
    delete ng_vars;
    local i = 1;
    until i > pv_count {
        add pv_name[i] to ng_vars;
        i++;
    }
}

proc ng_degree_terms pid, nv {
    # max exponent per variable in pid; results in ng_dmax
    delete ng_dmax;
    local v = 1;
    until v > $nv {
        add 0 to ng_dmax;
        v++;
    }
    local t = 1;
    until t > pt_count {
        if pt_poly[t] == $pid {
            v = 1;
            until v > $nv {
                local e = pt_exp[(t - 1) * $nv + v];
                if e > ng_dmax[v] { ng_dmax[v] = e; }
                v++;
            }
        }
        t++;
    }
}

list ng_dmax;

proc ng_setup p, q {
    ng_reset;
    ng_p = $p;
    ng_q = $q;
    ng_collect_vars $p, $q;
    if ng_nv < 3 {
        ng_ok = false;
    } else {
        poly_reset;
        collect_vars_ast $p;
        collect_vars_ast $q;
        poly_from_ast $p;
        local pp = poly_from_ast;
        poly_from_ast $q;
        local qq = poly_from_ast;
        ng_degree_terms pp, ng_nv;
        delete ng_dp;
        local v = 1;
        until v > ng_nv { add ng_dmax[v] to ng_dp; v++; }
        ng_degree_terms qq, ng_nv;
        delete ng_dq;
        v = 1;
        until v > ng_nv { add ng_dmax[v] to ng_dq; v++; }
        ng_min_terms pp;
        delete ng_minp;
        local v = 1;
        until v > ng_nv { add ng_mins[v] to ng_minp; v++; }
        ng_min_terms qq;
        delete ng_cmins;
        v = 3;
        until v > ng_nv {
            local c = ng_minp[v];
            if ng_mins[v] < c { c = ng_mins[v]; }
            add c to ng_cmins;
            v++;
        }
        ng_p_lcy = 0;
        local ti = 1;
        until ti > pt_count {
            if pt_poly[ti] == pp and pt_n[ti] != 0 {
                if pt_exp[(ti - 1) * ng_nv + 1] == ng_dp[1] {
                    local ey = pt_exp[(ti - 1) * ng_nv + 2];
                    if ey > ng_p_lcy { ng_p_lcy = ey; }
                }
            }
            ti++;
        }
        ng_q_lcy = 0;
        ti = 1;
        until ti > pt_count {
            if pt_poly[ti] == qq and pt_n[ti] != 0 {
                if pt_exp[(ti - 1) * ng_nv + 1] == ng_dq[1] {
                    local ey = pt_exp[(ti - 1) * ng_nv + 2];
                    if ey > ng_q_lcy { ng_q_lcy = ey; }
                }
            }
            ti++;
        }
        ng_bounds 1;
    }
}

proc ng_min_terms pid {
    delete ng_mins;
    local v = 1;
    until v > ng_nv { add 1000000 to ng_mins; v++; }
    local t = 1;
    until t > pt_count {
        if pt_poly[t] == $pid {
            v = 1;
            until v > ng_nv {
                local e = pt_exp[(t - 1) * ng_nv + v];
                if e < ng_mins[v] { ng_mins[v] = e; }
                v++;
            }
        }
        t++;
    }
}

proc ng_bounds mode {
    if $mode == 1 {
        ng_mx = ng_dp[1];
        if ng_dq[1] < ng_mx { ng_mx = ng_dq[1]; }
        ng_my = ng_dp[2];
        if ng_dq[2] < ng_my { ng_my = ng_dq[2]; }
    } elif $mode == 2 {
        ng_mx = ng_dp[1] + ng_dq[1];
        ng_my = ng_dp[2] + ng_dq[2];
    } else {
        ng_mx = ng_dp[1] - ng_dq[1];
        ng_my = ng_dp[2] - ng_dq[2];
        if ng_mx < 0 or ng_my < 0 { ng_ok = false; }
    }
    ng_ex = ng_nv - 2;
    delete ng_dims;
    delete ng_lmax;
    ng_grid = 1;
    local v = 3;
    until v > ng_nv {
        local d = 0;
        if $mode == 1 {
            d = ng_dp[v];
            if ng_dq[v] < d { d = ng_dq[v]; }
        } elif $mode == 2 {
            d = ng_dp[v] + ng_dq[v];
        } else {
            d = ng_dp[v] - ng_dq[v];
            if d < 0 { ng_ok = false; }
        }
        local m = d + 1;
        add m to ng_dims;
        local lm = ng_dp[v];
        if ng_dq[v] > lm { lm = ng_dq[v]; }
        add lm to ng_lmax;
        ng_grid *= m;
        v++;
    }
    if ng_grid > 256 {
        ng_ok = false;
    } else {
        delete ng_strides;
        v = 1;
        until v > ng_ex { add 0 to ng_strides; v++; }
        local stride = 1;
        v = ng_ex;
        until v < 1 {
            ng_strides[v] = stride;
            stride *= ng_dims[v];
            v--;
        }
    }
}

list ng_dp;
list ng_dq;

proc ng_eval_roots_offset p, q, point, off {
    subst_clear;
    local rem = $point;
    local v = 1;
    until v > ng_ex {
        local m = ng_dims[v];
        local coord = (rem % m) + 1 + $off;
        rem = floor(rem / m);
        mk_num coord, 1;
        subst_add ng_vars[v + 2], mk_num;
        v++;
    }
    subst_expr $p;
    ng_eval_roots = subst_expr;
    subst_expr $q;
    ng_eval_roots2 = subst_expr;
}

proc ng_eval_roots_1d p, q, coord {
    subst_clear;
    mk_num $coord, 1;
    subst_add ng_vars[3], mk_num;
    subst_expr $p;
    ng_eval_roots = subst_expr;
    subst_expr $q;
    ng_eval_roots2 = subst_expr;
}

var ng_eval_roots2 = 0;

proc ng_run mode {
    local se = err;
    local dmy = vm_alg_run(51, $mode, 0, 0);
    if ("#" & err) != "#表达式过大" { err = se; }
}

list ng_iv_n;
list ng_iv_d;
list ng_ic_n;
list ng_ic_d;
list ng_basis;
list ng_exps;
list ng_cmins;
list ng_mins;
list ng_minp;
list ng_candmin;
list ng_lmax;
list ng_delta;

proc ng_term_ast coeff_n, coeff_d {
    local mono = 0;
    local v = 1;
    until v > ng_nv {
        local e = ng_exps[v];
        if e > 0 {
            mk_var ng_vars[v];
            local vn = mk_var;
            mk_pow vn, e;
            local f = mk_pow;
            if mono == 0 { mono = f; } else { mk_mul mono, f; mono = mk_mul; }
        }
        v++;
    }
    if mono == 0 {
        mk_num $coeff_n, $coeff_d;
        ng_term_ast = mk_num;
    } elif $coeff_n == 1 and $coeff_d == 1 {
        ng_term_ast = mono;
    } else {
        mk_num $coeff_n, $coeff_d;
        local c = mk_num;
        mk_mul c, mono;
        ng_term_ast = mk_mul;
    }
}

proc ng_build_ast {
    local se = err;
    ng_build_ast = vm_alg_run(44, 0, 0, 0);
    if ("#" & err) != "#表达式过大" { err = se; }
}

func ng_verify_mul_eq(a_ast, b_ast, q_ast) {
    poly_reset;
    collect_vars_ast $a_ast;
    collect_vars_ast $b_ast;
    collect_vars_ast $q_ast;
    poly_from_ast $a_ast;
    local pa = poly_from_ast;
    if poly_ok == false or pa == 0 or err != "" {
        err = "";
        return false;
    }
    poly_from_ast $b_ast;
    local pb = poly_from_ast;
    if poly_ok == false or pb == 0 or err != "" {
        err = "";
        return false;
    }
    poly_from_ast $q_ast;
    local pq = poly_from_ast;
    if poly_ok == false or pq == 0 or err != "" {
        err = "";
        return false;
    }
    poly_mul pb, pq;
    if poly_ok == false or err != "" {
        err = "";
        return false;
    }
    poly_sub pa, poly_mul;
    if poly_ok == false or err != "" {
        err = "";
        return false;
    }
    return poly_is_zero(poly_sub);
}

func ng_verify_divides_both(p_ast, q_ast, g_ast) {
    poly_reset;
    collect_vars_ast $p_ast;
    collect_vars_ast $q_ast;
    collect_vars_ast $g_ast;
    poly_from_ast $p_ast;
    local pp = poly_from_ast;
    if poly_ok == false or pp == 0 or err != "" {
        err = "";
        return false;
    }
    poly_from_ast $q_ast;
    local pq = poly_from_ast;
    if poly_ok == false or pq == 0 or err != "" {
        err = "";
        return false;
    }
    poly_from_ast $g_ast;
    local pg = poly_from_ast;
    if poly_ok == false or pg == 0 or err != "" {
        err = "";
        return false;
    }
    if poly_is_zero(pg) { return false; }
    local ok = poly_divides_both(pp, pq, pg);
    if err != "" { err = ""; return false; }
    return ok and poly_ok;
}

proc ng_div_roots a, b {
    ng_setup $a, $b;
    if ng_nv <= 2 {
        bp_begin $a, $b;
        if bp_ok == false {
            ng_div_roots = 0;
        } else {
            bp_gx = bp_bx;
            bp_gy = bp_by;
            delete bp_gn;
            delete bp_gd;
            local i = 1;
            until i > length(bp_bn) {
                add bp_bn[i] to bp_gn;
                add bp_bd[i] to bp_gd;
                i++;
            }
            bp_q_div 1;
            if bp_ok == false { ng_div_roots = 0; } else {
                bp_q_to_ast;
                local qast = bp_q_to_ast;
                if ng_verify_mul_eq($a, $b, qast) {
                    ng_div_roots = qast;
                } else {
                    ng_div_roots = 0;
                }
            }
        }
    } else {
        if ng_ok == false { ng_div_roots = 0; } else {
            ng_run 3;
            if ng_ok == false { ng_div_roots = 0; } else {
                ng_build_ast;
                local qast = ng_build_ast;
                if ng_verify_mul_eq($a, $b, qast) {
                    ng_div_roots = qast;
                } else {
                    ng_ok = false;
                    ng_div_roots = 0;
                }
            }
        }
    }
}

proc ng_try_cancel_fraction root {
    local saved_rs_tcf = rules_simplify;
    if err != "" or nd_kind[$root] != K.Mul {
        ng_try_cancel_fraction = 0;
    } else {
        ng_try_cancel_fraction = 0;
        frac_flatten $root;
        delete frac_nums;
        delete frac_dens;
        local i = 1;
        until i > length(frac_facs) {
            local f = frac_facs[i];
            if nd_kind[f] == K.Pow and nd_num[f] < 0 {
                mk_pow nd_a[f], -nd_num[f];
                add mk_pow to frac_dens;
            } else {
                add f to frac_nums;
            }
            i++;
        }
        if length(frac_dens) == 0 {
            ng_try_cancel_fraction = 0;
        } else {
            frac_build_num; local na = frac_build_num;
            frac_build_den; local da = frac_build_den;
            ng_setup na, da;
            if ng_nv <= 2 {
                try_cancel_fraction $root;
                if try_cancel_fraction == 0 or err != "" {
                    err = "";
                    ng_try_cancel_fraction = 0;
                } else {
                    ng_try_cancel_fraction = try_cancel_fraction;
                }
            } else {
                local g = ng_gcd_exact_ast(na, da);
                if g == 0 or err != "" or is_one(g) {
                    err = "";
                    ng_try_cancel_fraction = 0;
                } else {
                    ng_div_roots na, g; local nq = ng_div_roots;
                    if nq == 0 or err != "" {
                        err = "";
                        ng_try_cancel_fraction = 0;
                    } else {
                        ng_div_roots da, g; local dq = ng_div_roots;
                        if dq == 0 or err != "" {
                            err = "";
                            ng_try_cancel_fraction = 0;
                        } else {
                            if nd_kind[dq] == K.Num and nd_num[dq] == 1 and nd_den[dq] == 1 {
                                ng_try_cancel_fraction = nq;
                            } else {
                                mk_pow dq, -1;
                                mk_mul nq, mk_pow;
                                ng_try_cancel_fraction = mk_mul;
                            }
                        }
                    }
                }
            }
        }
        if ng_try_cancel_fraction == 0 or err != "" {
            err = "";
            ng_try_cancel_fraction = 0;
        }
    }
    rules_simplify = saved_rs_tcf;
}

proc ng_monomial_lcm p, q {
    poly_reset;
    collect_vars_ast $p;
    collect_vars_ast $q;
    poly_from_ast $p; local pp = poly_from_ast;
    poly_from_ast $q; local qq = poly_from_ast;
    local cp = 0;
    local cq = 0;
    local t = 1;
    until t > pt_count {
        if pt_poly[t] == pp { cp++; }
        if pt_poly[t] == qq { cq++; }
        t++;
    }
    if cp != 1 or cq != 1 {
        ng_monomial_lcm = 0;
    } else {
        delete ng_vars;
        local v = 1;
        until v > pv_count { add pv_name[v] to ng_vars; v++; }
        ng_nv = pv_count;
        delete ng_exps;
        v = 1;
        until v > ng_nv { add 0 to ng_exps; v++; }
        t = 1;
        until t > pt_count {
            if pt_poly[t] == pp {
                v = 1;
                until v > ng_nv {
                    local e = pt_exp[(t - 1) * ng_nv + v];
                    if e > ng_exps[v] { ng_exps[v] = e; }
                    v++;
                }
            }
            if pt_poly[t] == qq {
                v = 1;
                until v > ng_nv {
                    local e = pt_exp[(t - 1) * ng_nv + v];
                    if e > ng_exps[v] { ng_exps[v] = e; }
                    v++;
                }
            }
            t++;
        }
        ng_term_ast 1, 1;
        ng_monomial_lcm = ng_term_ast;
    }
}

# Exact fallback for the n-ary case.  The modular/interpolation path is fast
# but loses factors that live purely in the extra variables (z+1) and can
# distort rational coefficients sampled on a grid.  Dense Kronecker GCD is
# slower but exact, so try it first for small n-ary inputs and keep the
# modular path as a fallback when Kronecker exceeds its limits.
list ngf_a;
list ngf_b;
list ngf_used;
list ngc_keys;
list ngc_e1;
list ngc_e2;
list ngc_basts;
var ngc_cont = 0;
var ngc_prim = 0;

func ng_poly_gcd_ast(a, b) {
    err = "";
    poly_reset;
    collect_vars_ast $a;
    collect_vars_ast $b;
    poly_from_ast $a;
    local pa = poly_from_ast;
    if pa == 0 or not poly_ok { return 0; }
    poly_from_ast $b;
    local pb = poly_from_ast;
    if pb == 0 or not poly_ok { return 0; }
    poly_gcd pa, pb;
    if err != "" or not poly_ok or poly_gcd == 0 { return 0; }
    poly_to_ast poly_gcd;
    local r2 = poly_to_ast;
    if r2 == 0 { return 0; }
    rules_simplify r2;
    if err == "" and rules_simplify != 0 { return rules_simplify; }
    return 0;
}

func ng_small_gcd(a, b) {
    if $a == 0 or $b == 0 { return 0; }
    if is_zero($a) { return $b; }
    if is_zero($b) { return $a; }
    local se = err;
    err = "";
    bp_begin $a, $b;
    if bp_ok {
        bp_dgy = bp_ay;
        if bp_by < bp_dgy { bp_dgy = bp_by; }
        bp_gcd_q;
        if bp_ok {
            bp_matrix_to_ast 2;
            local res = bp_matrix_to_ast;
            rules_simplify res;
            if err == "" and rules_simplify != 0 { res = rules_simplify; }
            err = se;
            return res;
        }
    }
    local r2 = ng_poly_gcd_ast($a, $b);
    err = se;
    return r2;
}

func ng_gcd_exact_ast(p, q) {
    local saved_rs_gcd = rules_simplify;
    local se = err;
    local rv = vm_alg_run(52, $p, $q, 0);
    rules_simplify = saved_rs_gcd;
    if ("#" & err) != "#表达式过大" { err = se; }
    return rv;
}

func ng_op(a, b, c) {
    if $a == 5 {
        if $b == 0 {
            ng_mode = $c; ng_bounds $c;
            if not ng_ok { return 0; }
            local tot = (ng_mx + 1) * (ng_my + 1) * ng_grid;
            delete ng_vals_n; delete ng_vals_d;
            local i5 = 1; until i5 > tot { add 0 to ng_vals_n; add 1 to ng_vals_d; i5++; }
            delete ng_pts; delete ng_pts_off;
            return 1;
        }
        if $b == 1 {
            err = "";
            ng_eval_roots_1d ng_p, ng_q, $c;
            bp_begin ng_eval_roots, ng_eval_roots2;
            if ("#" & err) != "#表达式过大" { err = ""; }
            if bp_ok { return 1; }
            return 0;
        }
        if $b == 2 {
            err = "";
            ng_eval_roots_offset ng_p, ng_q, $c, bp_tmp;
            bp_begin ng_eval_roots, ng_eval_roots2;
            if ("#" & err) != "#表达式过大" { err = ""; }
            if bp_ok { return 1; }
            return 0;
        }
        if $b == 3 {
            if $c == 1 { return ng_dp[1]; }
            if $c == 2 { return ng_dq[1]; }
            if $c == 3 { return ng_p_lcy; }
            return ng_q_lcy;
        }
        if $b == 4 {
            if $c == 0 { delete ng_pts; return 1; }
            if $c == 1 { add bp_tmp to ng_pts; return 1; }
            if $c == 2 { add 0 to ng_pts_off; return 1; }
            add length(ng_pts) to ng_pts_off;
            return 1;
        }
        if $c < 0 {
            ng_vals_n[bp_tmp] = bp_gn[0 - $c];
            ng_vals_d[bp_tmp] = bp_gd[0 - $c];
            return 1;
        }
        if $c > 0 {
            ng_vals_n[bp_tmp] = bp_qn[$c];
            ng_vals_d[bp_tmp] = bp_qd[$c];
            return 1;
        }
        ng_vals_n[bp_tmp] = 0;
        ng_vals_d[bp_tmp] = 1;
        return 1;
    }
    if $b == 0 {
        local r60 = ng_poly_gcd_ast(bp_tmp, $c);
        if ("#" & err) != "#表达式过大" { err = ""; }
        return r60;
    }
    if $b == 1 {
        local v61 = ng_verify_divides_both(rn_fn, rn_fd, $c);
        if ("#" & err) != "#表达式过大" { err = ""; }
        if v61 { return 1; }
        return 0;
    }
    if $b == 2 {
        err = "";
        ng_setup $c, bp_tmp;
        if ("#" & err) != "#表达式过大" { err = ""; }
        return ng_nv;
    }
    if $b == 3 { return ng_vars[$c]; }
    if $b == 4 { return ng_small_gcd(bp_tmp, $c); }
    if $b == 5 {
        err = "";
        poly_reset;
        local fp65 = factor_run($c, "x", 0);
        if err != "" {
            if ("#" & err) != "#表达式过大" { err = ""; }
            return 0;
        }
        return fp65;
    }
    if $b == 6 {
        if $c == 0 { delete ngf_a; delete ngf_b; delete ngf_used; return 1; }
        if $c == 1 { add bp_tmp to ngf_a; return 1; }
        if $c == 2 { add bp_tmp to ngf_b; return 1; }
        if $c == 3 { return length(ngf_a); }
        if $c == 4 { return length(ngf_b); }
        if $c == 5 { return ngf_a[bp_tmp]; }
        if $c == 6 { return ngf_b[bp_tmp]; }
        if $c == 7 {
            local u67 = 1;
            until u67 > length(ngf_used) {
                if ngf_used[u67] == bp_tmp { return 1; }
                u67++;
            }
            return 0;
        }
        add bp_tmp to ngf_used;
        return 1;
    }
    if $c == 1 { return ngc_cont; }
    return ngc_prim;
}
