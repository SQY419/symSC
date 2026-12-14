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
list ng_strides2;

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

func ng_is_degen() {
    if bp_ax < ng_dp[1] or bp_bx < ng_dq[1] {
        return true;
    }
    local pay = -1;
    local j = bp_ay;
    until j < 0 or pay >= 0 {
        if bp_an[bp_ax * (bp_ay + 1) + j + 1] != 0 { pay = j; }
        j--;
    }
    if pay < ng_p_lcy { return true; }
    local pby = -1;
    j = bp_by;
    until j < 0 or pby >= 0 {
        if bp_bn[bp_bx * (bp_by + 1) + j + 1] != 0 { pby = j; }
        j--;
    }
    if pby < ng_q_lcy { return true; }
    return false;
}

var ng_eval_roots2 = 0;

proc ng_set_cell mono, point, n, d {
    local idx = $mono * ng_grid + $point + 1;
    ng_vals_n[idx] = $n;
    ng_vals_d[idx] = $d;
}

proc ng_store_bp_point point, mode {
    local mi = 0;
    until mi > ng_mx {
        local mj = 0;
        until mj > ng_my {
            local mono = mi * (ng_my + 1) + mj;
            local n = 0;
            local d = 1;
            if $mode == 2 or $mode == 3 {
                if mi <= bp_qx and mj <= bp_qy {
                    local qi = mi * (bp_qy + 1) + mj + 1;
                    n = bp_qn[qi];
                    d = bp_qd[qi];
                }
            } else {
                if mi <= bp_gx and mj <= bp_gy {
                    local gi = mi * (bp_gy + 1) + mj + 1;
                    n = bp_gn[gi];
                    d = bp_gd[gi];
                }
            }
            ng_set_cell mono, $point, n, d;
            mj++;
        }
        mi++;
    }
}

proc ng_run mode {
    ng_mode = $mode;
    ng_bounds $mode;
    if ng_ok == false { return 0; }
    local mono_count = (ng_mx + 1) * (ng_my + 1);
    delete ng_vals_n;
    delete ng_vals_d;
    local total = mono_count * ng_grid;
    local i = 1;
    until i > total {
        add 0 to ng_vals_n;
        add 1 to ng_vals_d;
        i++;
    }
    delete ng_pts;
    delete ng_pts_off;
    if ng_ex == 1 {
        # 1D extra variable (trivariate): dynamically collect ng_grid lucky
        # evaluation points, discarding leading-term degenerations and any
        # unlucky collision points whose gcd bidegree exceeds the minimum.
        add 0 to ng_pts_off;
        local collected = 0;
        local min_gx = 1000000;
        local min_gy = 1000000;
        local coord = 1;
        local limit = ng_grid * 6 + 32;
        local aborted = 0;
        until coord > limit or collected >= ng_grid or aborted == 1 {
            ng_eval_roots_1d ng_p, ng_q, coord;
            local r1 = ng_eval_roots;
            local r2 = ng_eval_roots2;
            bp_begin r1, r2;
            if bp_ok and not ng_is_degen() {
                bp_dgy = bp_ay;
                if bp_by < bp_dgy { bp_dgy = bp_by; }
                if $mode == 3 {
                    bp_gx = bp_bx;
                    bp_gy = bp_by;
                    delete bp_gn;
                    delete bp_gd;
                    local gi = 1;
                    until gi > length(bp_bn) {
                        add bp_bn[gi] to bp_gn;
                        add bp_bd[gi] to bp_gd;
                        gi++;
                    }
                    bp_q_div 1;
                    if bp_ok == false {
                        aborted = 1;
                    } else {
                        add coord to ng_pts;
                        ng_store_bp_point collected, 3;
                        collected++;
                    }
                } else {
                    bp_gcd_q;
                    if bp_ok {
                        local is_less = (bp_gx < min_gx) or (bp_gx == min_gx and bp_gy < min_gy);
                        local is_eq = (bp_gx == min_gx and bp_gy == min_gy);
                        if is_less {
                            min_gx = bp_gx;
                            min_gy = bp_gy;
                            delete ng_pts;
                            collected = 0;
                            is_eq = true;
                        }
                        if is_eq {
                            local pt_ok = 1;
                            if $mode == 2 {
                                bp_q_mul;
                                bp_h_to_a;
                                bp_q_div 1;
                                if bp_ok == false { pt_ok = 0; }
                            }
                            if pt_ok == 1 {
                                add coord to ng_pts;
                                ng_store_bp_point collected, $mode;
                                collected++;
                            }
                        }
                    }
                }
            }
            coord++;
        }
        if aborted == 1 or collected < ng_grid {
            ng_ok = false;
        }
    } else {
        # Multi-extra-variable tensor grid: test shifted grids until all points
        # are non-degenerate and share a consistent minimum bidegree.
        local grid_ok = 0;
        local off = 0;
        until off >= 8 or grid_ok == 1 {
            local batch_ok = 1;
            local ref_gx = -1;
            local ref_gy = -1;
            local point = 0;
            until point >= ng_grid or batch_ok == 0 {
                ng_eval_roots_offset ng_p, ng_q, point, off;
                local r1 = ng_eval_roots;
                local r2 = ng_eval_roots2;
                bp_begin r1, r2;
                if bp_ok == false or ng_is_degen() {
                    batch_ok = 0;
                } else {
                    bp_dgy = bp_ay;
                    if bp_by < bp_dgy { bp_dgy = bp_by; }
                    if $mode == 3 {
                        bp_gx = bp_bx;
                        bp_gy = bp_by;
                        delete bp_gn;
                        delete bp_gd;
                        local gi = 1;
                        until gi > length(bp_bn) {
                            add bp_bn[gi] to bp_gn;
                            add bp_bd[gi] to bp_gd;
                            gi++;
                        }
                        bp_q_div 1;
                        if bp_ok == false { batch_ok = 0; }
                    } else {
                        bp_gcd_q;
                        if bp_ok == false {
                            batch_ok = 0;
                        } else {
                            if ref_gx < 0 {
                                ref_gx = bp_gx;
                                ref_gy = bp_gy;
                            } elif bp_gx != ref_gx or bp_gy != ref_gy {
                                batch_ok = 0;
                            }
                            if batch_ok == 1 and $mode == 2 {
                                bp_q_mul;
                                bp_h_to_a;
                                bp_q_div 1;
                                if bp_ok == false { batch_ok = 0; }
                            }
                        }
                    }
                    if batch_ok == 1 {
                        ng_store_bp_point point, $mode;
                    }
                }
                point++;
            }
            if batch_ok == 1 and $mode != 3 {
                # Probe one out-of-grid point to catch uniform grid collisions.
                ng_eval_roots_offset ng_p, ng_q, 0, off + ng_dims[1] + 1;
                bp_begin ng_eval_roots, ng_eval_roots2;
                if bp_ok and not ng_is_degen() {
                    bp_dgy = bp_ay;
                    if bp_by < bp_dgy { bp_dgy = bp_by; }
                    bp_gcd_q;
                    if bp_ok and ((bp_gx < ref_gx) or (bp_gx == ref_gx and bp_gy < ref_gy)) {
                        batch_ok = 0;
                    }
                }
            }
            if batch_ok == 1 {
                grid_ok = 1;
                local d = 1;
                until d > ng_ex {
                    add length(ng_pts) to ng_pts_off;
                    local q = 1;
                    until q > ng_dims[d] {
                        add (q + off) to ng_pts;
                        q++;
                    }
                    d++;
                }
            }
            off++;
        }
        if grid_ok == 0 {
            ng_ok = false;
        }
    }
    if ng_ok == false {
        ng_ok = false;
    } else {
        ng_interpolate_all mono_count;
    }
}

list ng_iv_n;
list ng_iv_d;
list ng_ic_n;
list ng_ic_d;

proc ng_interp_one_mono mono {
    local d = 1;
    until d > ng_ex {
        local m = ng_dims[d];
        local st = ng_strides[d];
        local blocks = ng_grid / (m * st);
        local block = 0;
        until block >= blocks {
            local off = 0;
            until off >= st {
                local posb = block * m * st + off;
                # gather values
                delete ng_iv_n;
                delete ng_iv_d;
                local q = 0;
                until q >= m {
                    local idx = $mono * ng_grid + posb + q * st + 1;
                    add ng_vals_n[idx] to ng_iv_n;
                    add ng_vals_d[idx] to ng_iv_d;
                    q++;
                }
                # interpolate through points stored in ng_pts[pts_off+1..pts_off+m]
                local pts_off = ng_pts_off[d];
                delete ng_ic_n;
                delete ng_ic_d;
                q = 1;
                until q > m { add 0 to ng_ic_n; add 1 to ng_ic_d; q++; }
                local s = 1;
                until s > m or ng_ok == false {
                    local xs = ng_pts[pts_off + s];
                    delete ng_basis;
                    q = 1;
                    until q > m { add 0 to ng_basis; q++; }
                    ng_basis[1] = 1;
                    local den = 1;
                    local t = 1;
                    until t > m or ng_ok == false {
                        if t != s {
                            local xt = ng_pts[pts_off + t];
                            if not safe_mul_ok(den, xs - xt) {
                                ng_ok = false;
                            } else {
                                den *= (xs - xt);
                            }
                            local z = m - 1;
                            until z < 0 {
                                local prev = 0;
                                if z > 0 { prev = ng_basis[z]; }
                                ng_basis[z + 1] = prev - xt * ng_basis[z + 1];
                                z--;
                            }
                        }
                        t++;
                    }
                    if ng_ok {
                        rat_div ng_iv_n[s], ng_iv_d[s], den, 1;
                        if rok == false {
                            ng_ok = false;
                        } else {
                            local scale_n = rn;
                            local scale_d = rd;
                            q = 1;
                            until q > m or ng_ok == false {
                                rat_mul scale_n, scale_d, ng_basis[q], 1;
                                if rok == false {
                                    ng_ok = false;
                                } else {
                                    rat_add ng_ic_n[q], ng_ic_d[q], rn, rd;
                                    if rok == false {
                                        ng_ok = false;
                                    } else {
                                        ng_ic_n[q] = rn;
                                        ng_ic_d[q] = rd;
                                    }
                                }
                                q++;
                            }
                        }
                    }
                    s++;
                }
                # write coefficients
                q = 0;
                until q >= m {
                    local ci = $mono * ng_grid + posb + q * st + 1;
                    ng_vals_n[ci] = ng_ic_n[q + 1];
                    ng_vals_d[ci] = ng_ic_d[q + 1];
                    q++;
                }
                off++;
            }
            block++;
        }
        d++;
    }
}

list ng_basis;
list ng_exps;

proc ng_interpolate_all mono_count {
    local mono = 0;
    until mono >= $mono_count or ng_ok == false {
        ng_interp_one_mono mono;
        mono++;
    }
}

var ng_cmin = 0;
list ng_cmins;
list ng_mins;
list ng_minp;
list ng_candmin;
list ng_candmax;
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
    # candidate minimum exponent per extra variable
    delete ng_candmin;
    delete ng_candmax;
    local vv = 1;
    until vv > ng_ex { add 1000000 to ng_candmin; add 0 to ng_candmax; vv++; }
    local mm = 0;
    until mm >= (ng_mx + 1) * (ng_my + 1) {
        local qq = 0;
        until qq >= ng_grid {
            if ng_vals_n[mm * ng_grid + qq + 1] != 0 {
                local rr = qq;
                vv = 1;
                until vv > ng_ex {
                    local mm2 = ng_dims[vv];
                    local ee = rr % mm2;
                    if ee < ng_candmin[vv] { ng_candmin[vv] = ee; }
                    if ee > ng_candmax[vv] { ng_candmax[vv] = ee; }
                    rr = floor(rr / mm2);
                    vv++;
                }
            }
            qq++;
        }
        mm++;
    }
    delete ng_delta;
    vv = 1;
    until vv > ng_ex {
        local dd = 0;
        if ng_mode == 1 {
            if ng_cmins[vv] > ng_candmin[vv] { dd = ng_cmins[vv] - ng_candmin[vv]; }
        }
        add dd to ng_delta;
        vv++;
    }
    local sum = 0;
    local mono_count = (ng_mx + 1) * (ng_my + 1);
    local mono = 0;
    until mono >= mono_count or ng_ok == false {
        local mi = floor(mono / (ng_my + 1));
        local mj = mono % (ng_my + 1);
        local q = 0;
        until q >= ng_grid or ng_ok == false {
            local idx = mono * ng_grid + q + 1;
            if ng_vals_n[idx] != 0 {
                # decode extra exponents
                delete ng_exps;
                local v = 1;
                until v > ng_nv { add 0 to ng_exps; v++; }
                ng_exps[1] = mi;
                ng_exps[2] = mj;
                local rem = q;
                v = 1;
                until v > ng_ex {
                    local m = ng_dims[v];
                    ng_exps[v + 2] = (rem % m) + ng_delta[v];
                    rem = floor(rem / m);
                    v++;
                }
                ng_term_ast ng_vals_n[idx], ng_vals_d[idx];
                local term = ng_term_ast;
                if sum == 0 { sum = term; } else { mk_add sum, term; sum = mk_add; }
            }
            q++;
        }
        mono++;
    }
    if sum == 0 {
        mk_num 1, 1;
        sum = mk_num;
    }
    ng_build_ast = sum;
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
list ngf_tmp;
list ngf_a;
list ngf_b;
list ngf_used;

proc ngf_collect_a root {
    delete ngf_a;
    delete ngf_tmp;
    local sp = 1;
    add $root to ngf_tmp;
    until sp == 0 {
        local fx = ngf_tmp[sp];
        sp--;
        if nd_kind[fx] == K.Mul {
            sp++;
            if sp > length(ngf_tmp) { add nd_b[fx] to ngf_tmp; } else { ngf_tmp[sp] = nd_b[fx]; }
            sp++;
            if sp > length(ngf_tmp) { add nd_a[fx] to ngf_tmp; } else { ngf_tmp[sp] = nd_a[fx]; }
        } elif nd_kind[fx] != K.Num {
            add fx to ngf_a;
        }
    }
}

proc ngf_collect_b root {
    delete ngf_b;
    delete ngf_tmp;
    local sp = 1;
    add $root to ngf_tmp;
    until sp == 0 {
        local fy = ngf_tmp[sp];
        sp--;
        if nd_kind[fy] == K.Mul {
            sp++;
            if sp > length(ngf_tmp) { add nd_b[fy] to ngf_tmp; } else { ngf_tmp[sp] = nd_b[fy]; }
            sp++;
            if sp > length(ngf_tmp) { add nd_a[fy] to ngf_tmp; } else { ngf_tmp[sp] = nd_a[fy]; }
        } elif nd_kind[fy] != K.Num {
            add fy to ngf_b;
        }
    }
}

func ng_factor_gcd(p, q) {
    local saved_rs_fg = rules_simplify;
    poly_reset;
    local fp = factor_run($p, "x", 0);
    if err != "" { err = ""; rules_simplify = saved_rs_fg; return 0; }
    ngf_collect_a fp;
    poly_reset;
    local fq = factor_run($q, "x", 0);
    if err != "" { err = ""; rules_simplify = saved_rs_fg; return 0; }
    ngf_collect_b fq;
    delete ngf_used;
    local result = 0;
    local i = 1;
    until i > length(ngf_a) {
        local fa = ngf_a[i];
        local j = 1;
        local found = 0;
        until j > length(ngf_b) or found > 0 {
            local used = false;
            local u = 1;
            until u > length(ngf_used) or used {
                if ngf_used[u] == j { used = true; }
                else { u++; }
            }
            if used == false and nd_sig[ngf_b[j]] == nd_sig[fa] { found = j; }
            else { j++; }
        }
        if found > 0 {
            add found to ngf_used;
            if result == 0 { result = fa; }
            else { mk_mul result, fa; result = mk_mul; }
        }
        i++;
    }
    if result == 0 { mk_num 1, 1; result = mk_num; }
    rules_simplify result;
    local out = result;
    if err == "" and rules_simplify != 0 { out = rules_simplify; }
    rules_simplify = saved_rs_fg;
    return out;
}

list ngc_keys;
list ngc_e1;
list ngc_e2;
list ngc_basts;
var ngc_cont = 0;
var ngc_prim = 0;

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
    err = "";
    poly_reset;
    collect_vars_ast $a;
    collect_vars_ast $b;
    poly_from_ast $a;
    local pa = poly_from_ast;
    if pa != 0 and poly_ok {
        poly_from_ast $b;
        local pb = poly_from_ast;
        if pb != 0 and poly_ok {
            poly_gcd pa, pb;
            if poly_ok and poly_gcd != 0 {
                poly_to_ast poly_gcd;
                local r2 = poly_to_ast;
                if r2 != 0 {
                    rules_simplify r2;
                    if err == "" and rules_simplify != 0 { r2 = rules_simplify; }
                    err = se;
                    return r2;
                }
            }
        }
    }
    err = se;
    return 0;
}

proc ng_split_content_1 poly_ast, v1, v2 {
    ngc_cont = 0;
    ngc_prim = $poly_ast;
    local se = err;
    err = "";
    poly_reset;
    collect_vars_ast $poly_ast;
    poly_from_ast $poly_ast;
    local pid = poly_from_ast;
    if pid == 0 or poly_ok == false or pv_count <= 2 {
        err = se;
        mk_num 1, 1;
        ngc_cont = mk_num;
        return 0;
    }
    local i1 = 0;
    local i2 = 0;
    local v = 1;
    until v > pv_count {
        if pv_name[v] == $v1 { i1 = v; }
        elif pv_name[v] == $v2 { i2 = v; }
        v++;
    }
    if i1 == 0 and i2 == 0 {
        err = se;
        ngc_cont = $poly_ast;
        mk_num 1, 1;
        ngc_prim = mk_num;
        return 0;
    }
    delete ngc_keys;
    delete ngc_e1;
    delete ngc_e2;
    delete ngc_basts;
    local t = 1;
    until t > pt_count or err != "" {
        if pt_poly[t] == pid and pt_n[t] != 0 {
            local e1 = 0;
            local e2 = 0;
            if i1 > 0 { e1 = pt_exp[(t - 1) * pv_count + i1]; }
            if i2 > 0 { e2 = pt_exp[(t - 1) * pv_count + i2]; }
            local key = e1 & "," & e2;
            mk_num pt_n[t], pt_d[t];
            local mono = mk_num;
            v = 1;
            until v > pv_count {
                if v != i1 and v != i2 {
                    local ev = pt_exp[(t - 1) * pv_count + v];
                    if ev > 0 {
                        mk_var pv_name[v];
                        local vn = mk_var;
                        if ev > 1 { mk_pow vn, ev; vn = mk_pow; }
                        mk_mul mono, vn;
                        mono = mk_mul;
                    }
                }
                v++;
            }
            local idx = 0;
            local bi = 1;
            until bi > length(ngc_keys) or idx > 0 {
                if ("#" & ngc_keys[bi]) == ("#" & key) { idx = bi; }
                else { bi++; }
            }
            if idx > 0 {
                mk_add ngc_basts[idx], mono;
                ngc_basts[idx] = mk_add;
            } else {
                add key to ngc_keys;
                add e1 to ngc_e1;
                add e2 to ngc_e2;
                add mono to ngc_basts;
            }
        }
        t++;
    }
    if err != "" or length(ngc_basts) == 0 {
        err = se;
        mk_num 1, 1;
        ngc_cont = mk_num;
        return 0;
    }
    local cp = ngc_basts[1];
    local k = 2;
    until k > length(ngc_basts) or is_one(cp) or cp == 0 {
        cp = ng_small_gcd(cp, ngc_basts[k]);
        k++;
    }
    if cp == 0 or is_num_like(cp) {
        err = se;
        mk_num 1, 1;
        ngc_cont = mk_num;
        return 0;
    }
    local prim = 0;
    local div_ok = true;
    k = 1;
    until k > length(ngc_basts) or not div_ok {
        ng_div_roots ngc_basts[k], cp;
        local qk = ng_div_roots;
        if qk == 0 or err != "" {
            div_ok = false;
        } else {
            local term = qk;
            if ngc_e1[k] > 0 {
                mk_var $v1;
                local n1 = mk_var;
                if ngc_e1[k] > 1 { mk_pow n1, ngc_e1[k]; n1 = mk_pow; }
                mk_mul term, n1;
                term = mk_mul;
            }
            if ngc_e2[k] > 0 {
                mk_var $v2;
                local n2 = mk_var;
                if ngc_e2[k] > 1 { mk_pow n2, ngc_e2[k]; n2 = mk_pow; }
                mk_mul term, n2;
                term = mk_mul;
            }
            if prim == 0 { prim = term; }
            else { mk_add prim, term; prim = mk_add; }
        }
        k++;
    }
    err = se;
    if div_ok and prim != 0 {
        ngc_cont = cp;
        ngc_prim = prim;
    } else {
        mk_num 1, 1;
        ngc_cont = mk_num;
        ngc_prim = $poly_ast;
    }
}

func ng_gcd_exact_ast(p, q) {
    local saved_rs_gcd = rules_simplify;
    poly_reset;
    collect_vars_ast $p;
    collect_vars_ast $q;
    poly_from_ast $p;
    local pp = poly_from_ast;
    if pp != 0 and poly_ok {
        poly_from_ast $q;
        local qq = poly_from_ast;
        if qq != 0 and poly_ok {
            poly_gcd pp, qq;
            local g = poly_gcd;
            if err == "" and poly_ok and g != 0 {
                poly_to_ast g;
                local r = poly_to_ast;
                if r != 0 {
                    rules_simplify r;
                    local sr = rules_simplify;
                    rules_simplify = saved_rs_gcd;
                    if err == "" and sr != 0 {
                        if ng_verify_divides_both($p, $q, sr) {
                            return sr;
                        }
                    }
                }
            }
        }
    }
    err = "";
    ng_setup $p, $q;
    if ng_nv > 2 {
        local mv1 = ng_vars[1];
        local mv2 = ng_vars[2];
        ng_split_content_1 $p, mv1, mv2;
        local cp = ngc_cont;
        local p_prim = ngc_prim;
        ng_split_content_1 $q, mv1, mv2;
        local cq = ngc_cont;
        local q_prim = ngc_prim;
        local cg = 0;
        if cp != 0 and cq != 0 and not is_one(cp) and not is_one(cq) {
            cg = ng_small_gcd(cp, cq);
        }
        if cg == 0 { mk_num 1, 1; cg = mk_num; }
        local g_prim = 0;
        ng_setup p_prim, q_prim;
        if ng_nv <= 2 {
            g_prim = ng_small_gcd(p_prim, q_prim);
        } else {
            poly_reset;
            collect_vars_ast p_prim;
            collect_vars_ast q_prim;
            poly_from_ast p_prim;
            local pp2 = poly_from_ast;
            if pp2 != 0 and poly_ok {
                poly_from_ast q_prim;
                local qq2 = poly_from_ast;
                if qq2 != 0 and poly_ok {
                    poly_gcd pp2, qq2;
                    if err == "" and poly_ok and poly_gcd != 0 {
                        poly_to_ast poly_gcd;
                        if poly_to_ast != 0 {
                            rules_simplify poly_to_ast;
                            if err == "" and rules_simplify != 0 and ng_verify_divides_both(p_prim, q_prim, rules_simplify) {
                                g_prim = rules_simplify;
                            }
                        }
                    }
                }
            }
            if g_prim == 0 {
                err = "";
                ng_setup p_prim, q_prim;
                if ng_ok and ng_nv > 2 {
                    ng_run 1;
                    if ng_ok {
                        ng_build_ast;
                        if ng_build_ast != 0 {
                            rules_simplify ng_build_ast;
                            if err == "" and rules_simplify != 0 and ng_verify_divides_both(p_prim, q_prim, rules_simplify) {
                                g_prim = rules_simplify;
                            }
                        }
                    }
                }
            }
        }
        if g_prim != 0 {
            local comb = g_prim;
            if not is_one(cg) {
                if is_one(g_prim) { comb = cg; }
                else { mk_mul cg, g_prim; comb = mk_mul; }
            }
            expand_expr comb;
            if err == "" and expand_expr != 0 { comb = expand_expr; } else { err = ""; }
            rules_simplify comb;
            local sr_c = comb;
            if err == "" and rules_simplify != 0 { sr_c = rules_simplify; } else { err = ""; }
            rules_simplify = saved_rs_gcd;
            if ng_verify_divides_both($p, $q, sr_c) {
                return sr_c;
            }
        }
    }
    err = "";
    local fg = ng_factor_gcd($p, $q);
    rules_simplify = saved_rs_gcd;
    if fg != 0 and ng_verify_divides_both($p, $q, fg) { return fg; }
    return 0;
}
