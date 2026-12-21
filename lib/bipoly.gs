# Bivariate polynomial layer and modular GCD (evaluation/interpolation).
# Supports at most two variables; univariate inputs are treated as y=0.

var bp_ok = true;
var bp_ax = 0;
var bp_ay = 0;
var bp_bx = 0;
var bp_by = 0;
list bp_an;
list bp_ad;
list bp_bn;
list bp_bd;

var bp_gx = 0;
var bp_gy = 0;
list bp_gn;
list bp_gd;

list bp_primes = [10000019, 10000079, 10000103, 10000121, 10000139, 10000141, 10000169, 10000189, 10000223, 10000229, 10000247, 10000253, 10000261, 10000271, 10000303, 10000339];
list bp_orig_an;
list bp_orig_ad;
list bp_orig_bn;
list bp_orig_bd;
var bp_orig_ax = 0;
var bp_orig_ay = 0;
var bp_orig_bx = 0;
var bp_orig_by = 0;

list bpy_p;
list bpy_crt_c;
list bpy_cand_v;
list bp_crt_vals;
list bp_crt_cand;
list bp_tn;
list bp_td;
list bp_num_qn;
list bp_num_qd;
list bp_den_qn;
list bp_den_qd;
var bp_num_qx = 0;
var bp_num_qy = 0;
var bp_den_qx = 0;
var bp_den_qy = 0;
var bpy_res_off = 0;
var bpy_res_len = 0;
var bpy_last_cont = 1;
var bp_tmp = 0;
list bp_prev_cand;

proc bp_reset {
    bp_ok = true;
    bp_ax = 0;
    bp_ay = 0;
    bp_bx = 0;
    bp_by = 0;
    delete bp_an;
    delete bp_ad;
    delete bp_bn;
    delete bp_bd;
    bp_gx = 0;
    bp_gy = 0;
    delete bp_gn;
    delete bp_gd;
}

proc bp_make_matrix pid, target {
    local mx = 0;
    local my = 0;
    local t = 1;
    until t > pt_count {
        if pt_poly[t] == $pid {
            local ex = 0;
            local ey = 0;
            if pv_count >= 1 {
                ex = pt_exp[(t - 1) * pv_count + 1];
            }
            if pv_count >= 2 {
                ey = pt_exp[(t - 1) * pv_count + 2];
            }
            if ex > mx {
                mx = ex;
            }
            if ey > my {
                my = ey;
            }
        }
        t++;
    }
    local len = (mx + 1) * (my + 1);
    if $target == 1 {
        bp_ax = mx;
        bp_ay = my;
        delete bp_an;
        delete bp_ad;
        local i = 1;
        until i > len {
            add 0 to bp_an;
            add 1 to bp_ad;
            i++;
        }
    } else {
        bp_bx = mx;
        bp_by = my;
        delete bp_bn;
        delete bp_bd;
        local i = 1;
        until i > len {
            add 0 to bp_bn;
            add 1 to bp_bd;
            i++;
        }
    }
    t = 1;
    until t > pt_count {
        if pt_poly[t] == $pid {
            local ex = 0;
            local ey = 0;
            if pv_count >= 1 {
                ex = pt_exp[(t - 1) * pv_count + 1];
            }
            if pv_count >= 2 {
                ey = pt_exp[(t - 1) * pv_count + 2];
            }
            local idx = ex * (my + 1) + ey + 1;
            if $target == 1 {
                bp_an[idx] = pt_n[t];
                bp_ad[idx] = pt_d[t];
            } else {
                bp_bn[idx] = pt_n[t];
                bp_bd[idx] = pt_d[t];
            }
        }
        t++;
    }
}

proc bp_begin p, q {
    bp_reset;
    poly_reset;
    collect_vars_ast $p;
    collect_vars_ast $q;
    if pv_count > 2 {
        bp_ok = false;
    } else {
        poly_from_ast $p;
        local pp = poly_from_ast;
        poly_from_ast $q;
        local qq = poly_from_ast;
        if poly_ok == false or pp == 0 or qq == 0 {
            bp_ok = false;
        } else {
            bp_make_matrix pp, 1;
            bp_make_matrix qq, 2;
        }
    }
}

proc bp_term_ast i, j, n, d {
    local mono = 0;
    if $i > 0 {
        mk_var pv_name[1];
        local v1 = mk_var;
        mk_pow v1, $i;
        mono = mk_pow;
    }
    if $j > 0 {
        if pv_count < 2 {
            bp_term_ast = 0;
        } else {
            mk_var pv_name[2];
            local v2 = mk_var;
            mk_pow v2, $j;
            local f2 = mk_pow;
            if mono == 0 {
                mono = f2;
            } else {
                mk_mul mono, f2;
                mono = mk_mul;
            }
        }
    }
    if mono == 0 {
        mk_num $n, $d;
        bp_term_ast = mk_num;
    } elif $n == 1 and $d == 1 {
        bp_term_ast = mono;
    } else {
        mk_num $n, $d;
        local c = mk_num;
        mk_mul c, mono;
        bp_term_ast = mk_mul;
    }
}

proc bp_matrix_to_ast target {
    local sum = 0;
    if $target == 1 {
        local i = 0;
        until i > bp_ax {
            local j = 0;
            until j > bp_ay {
                local idx = i * (bp_ay + 1) + j + 1;
                if bp_an[idx] != 0 {
                    local cn = bp_an[idx];
                    local cd = bp_ad[idx];
                    bp_term_ast i, j, cn, cd;
                    local term = bp_term_ast;
                    if sum == 0 { sum = term; } else { mk_add sum, term; sum = mk_add; }
                }
                j++;
            }
            i++;
        }
    } else {
        local i = 0;
        until i > bp_gx {
            local j = 0;
            until j > bp_gy {
                local idx = i * (bp_gy + 1) + j + 1;
                if bp_gn[idx] != 0 {
                    local cn = bp_gn[idx];
                    local cd = bp_gd[idx];
                    bp_term_ast i, j, cn, cd;
                    local term = bp_term_ast;
                    if sum == 0 { sum = term; } else { mk_add sum, term; sum = mk_add; }
                }
                j++;
            }
            i++;
        }
    }
    if sum == 0 {
        mk_num 0, 1;
        sum = mk_num;
    }
    bp_matrix_to_ast = sum;
}

# ---------- modular & bivariate GCD / exact division (DSL-backed) ----------

list ug_a;
list ug_b;
list ug_r;
list ug_g;
list bp_sx;
list bp_sc;
list bp_cg;
var bp_dgy = 0;
list bp_lag;

func bp_mod(x, p) {
    local r = $x % $p;
    if r < 0 { r += $p; }
    return r;
}

func bp_inv(a, p) {
    local b = bp_mod($a, $p);
    local r = 1;
    local ee = $p - 2;
    until ee <= 0 {
        if ee % 2 == 1 { r = bp_mod(r * b, $p); }
        b = bp_mod(b * b, $p);
        ee = floor(ee / 2);
    }
    return r;
}

proc ug_gcd_mod n, p {
    delete ug_g;
    local i = 1;
    until i > $n { add 0 to ug_g; i++; }
    local da = $n - 1;
    until da < 0 or ug_a[da + 1] != 0 { da--; }
    local db = $n - 1;
    until db < 0 or ug_b[db + 1] != 0 { db--; }
    local maxs = ($n + 2) * ($n + 2);
    if maxs < 400 { maxs = 400; }
    local steps = 0;
    until db < 0 or steps > maxs or bp_ok == false {
        delete ug_r;
        i = 1;
        until i > $n { add ug_a[i] to ug_r; i++; }
        local dr = da;
        local ilb = bp_inv(ug_b[db + 1], $p);
        until dr < db or dr < 0 or steps > maxs {
            local f = bp_mod(ug_r[dr + 1] * ilb, $p);
            local shift = dr - db;
            local j = 0;
            until j > db {
                local k = j + shift + 1;
                ug_r[k] = bp_mod(ug_r[k] - bp_mod(f * ug_b[j + 1], $p), $p);
                j++;
            }
            until dr < 0 or ug_r[dr + 1] != 0 { dr--; }
            steps++;
        }
        delete ug_a;
        i = 1; until i > $n { add ug_b[i] to ug_a; i++; }
        da = db;
        delete ug_b;
        i = 1; until i > $n { add ug_r[i] to ug_b; i++; }
        db = dr;
        steps++;
    }
    if db >= 0 { bp_ok = false; }
    elif da >= 0 {
        local il = bp_inv(ug_a[da + 1], $p);
        i = 0;
        until i > da {
            ug_g[i + 1] = bp_mod(ug_a[i + 1] * il, $p);
            i++;
        }
    }
}

proc bp_trim_candidate {
    local mx = 0;
    local my = 0;
    local i = 0;
    until i > bp_gx {
        local j = 0;
        until j > bp_gy {
            if bp_gn[i * (bp_gy + 1) + j + 1] != 0 {
                if i > mx { mx = i; }
                if j > my { my = j; }
            }
            j++;
        }
        i++;
    }
    local oldy = bp_gy;
    delete bp_tn;
    delete bp_td;
    i = 0;
    until i > mx {
        local j = 0;
        until j > my {
            local oi = i * (oldy + 1) + j + 1;
            add bp_gn[oi] to bp_tn;
            add bp_gd[oi] to bp_td;
            j++;
        }
        i++;
    }
    delete bp_gn;
    delete bp_gd;
    i = 1;
    until i > length(bp_tn) {
        add bp_tn[i] to bp_gn;
        add bp_td[i] to bp_gd;
        i++;
    }
    bp_gx = mx;
    bp_gy = my;
}

proc bp_backup_inputs {
    bp_orig_ax = bp_ax;
    bp_orig_ay = bp_ay;
    bp_orig_bx = bp_bx;
    bp_orig_by = bp_by;
    delete bp_orig_an;
    delete bp_orig_ad;
    local i = 1;
    until i > length(bp_an) {
        add bp_an[i] to bp_orig_an;
        add bp_ad[i] to bp_orig_ad;
        i++;
    }
    delete bp_orig_bn;
    delete bp_orig_bd;
    i = 1;
    until i > length(bp_bn) {
        add bp_bn[i] to bp_orig_bn;
        add bp_bd[i] to bp_orig_bd;
        i++;
    }
}

proc bp_restore_inputs {
    bp_ax = bp_orig_ax;
    bp_ay = bp_orig_ay;
    bp_bx = bp_orig_bx;
    bp_by = bp_orig_by;
    delete bp_an;
    delete bp_ad;
    local i = 1;
    until i > length(bp_orig_an) {
        add bp_orig_an[i] to bp_an;
        add bp_orig_ad[i] to bp_ad;
        i++;
    }
    delete bp_bn;
    delete bp_bd;
    i = 1;
    until i > length(bp_orig_bn) {
        add bp_orig_bn[i] to bp_bn;
        add bp_orig_bd[i] to bp_bd;
        i++;
    }
}

proc bp_trim_xy target {
    local mx = 0;
    local my = 0;
    local ax = bp_ax;
    local ay = bp_ay;
    if $target == 2 { ax = bp_bx; ay = bp_by; }
    local i = 0;
    until i > ax {
        local j = 0;
        until j > ay {
            local v = 0;
            if $target == 1 { v = bp_an[i * (ay + 1) + j + 1]; }
            else { v = bp_bn[i * (ay + 1) + j + 1]; }
            if v != 0 {
                if i > mx { mx = i; }
                if j > my { my = j; }
            }
            j++;
        }
        i++;
    }
    delete bp_tn;
    delete bp_td;
    i = 0;
    until i > mx {
        local j = 0;
        until j > my {
            local idx = i * (ay + 1) + j + 1;
            if $target == 1 { add bp_an[idx] to bp_tn; add bp_ad[idx] to bp_td; }
            else { add bp_bn[idx] to bp_tn; add bp_bd[idx] to bp_td; }
            j++;
        }
        i++;
    }
    if $target == 1 {
        bp_ax = mx; bp_ay = my;
        delete bp_an; delete bp_ad;
        i = 1;
        until i > length(bp_tn) { add bp_tn[i] to bp_an; add bp_td[i] to bp_ad; i++; }
    } else {
        bp_bx = mx; bp_by = my;
        delete bp_bn; delete bp_bd;
        i = 1;
        until i > length(bp_tn) { add bp_tn[i] to bp_bn; add bp_td[i] to bp_bd; i++; }
    }
}

# Q dense division; quotient in bp_qn/bp_qd
var bp_qx = 0;
var bp_qy = 0;
list bp_qn;
list bp_qd;
list bp_rn;
list bp_rd;

proc bp_normalize_quot_pair {
    local se = err;
    local dmy = vm_alg_run(48, 0, 0, 0);
    if ("#" & err) != "#表达式过大" { err = se; }
}

proc bp_q_div target {
    local se = err;
    local dmy = vm_alg_run(47, $target, 0, 0);
    if ("#" & err) != "#表达式过大" { err = se; }
}

# ---------- lcm and quotient output ----------

var bp_hx = 0;
var bp_hy = 0;
list bp_hn;
list bp_hd;

proc bp_q_mul {
    local se = err;
    local dmy = vm_alg_run(49, 0, 0, 0);
    if ("#" & err) != "#表达式过大" { err = se; }
}

proc bp_q_monic {
    local se = err;
    local dmy = vm_alg_run(50, 0, 0, 0);
    if ("#" & err) != "#表达式过大" { err = se; }
}

proc bp_q_to_ast {
    local sum = 0;
    local i = 0;
    until i > bp_qx {
        local j = 0;
        until j > bp_qy {
            local idx = i * (bp_qy + 1) + j + 1;
            if bp_qn[idx] != 0 {
                local cn = bp_qn[idx];
                local cd = bp_qd[idx];
                bp_term_ast i, j, cn, cd;
                local term = bp_term_ast;
                if sum == 0 {
                    sum = term;
                } else {
                    mk_add sum, term;
                    sum = mk_add;
                }
            }
            j++;
        }
        i++;
    }
    if sum == 0 {
        mk_num 0, 1;
        sum = mk_num;
    }
    bp_q_to_ast = sum;
}

list bp_ta_n;
list bp_tb_n;
var bp_ta_x = 0;
var bp_ta_y = 0;
var bp_tb_x = 0;
var bp_tb_y = 0;

proc bp_save_tilde {
    bp_ta_x = bp_ax; bp_ta_y = bp_ay;
    bp_tb_x = bp_bx; bp_tb_y = bp_by;
    delete bp_ta_n;
    local i = 1;
    until i > length(bp_an) { add bp_an[i] to bp_ta_n; i++; }
    delete bp_tb_n;
    i = 1;
    until i > length(bp_bn) { add bp_bn[i] to bp_tb_n; i++; }
}

proc bp_restore_tilde {
    bp_ax = bp_ta_x; bp_ay = bp_ta_y;
    bp_bx = bp_tb_x; bp_by = bp_tb_y;
    delete bp_an; delete bp_ad;
    local i = 1;
    until i > length(bp_ta_n) { add bp_ta_n[i] to bp_an; add 1 to bp_ad; i++; }
    delete bp_bn; delete bp_bd;
    i = 1;
    until i > length(bp_tb_n) { add bp_tb_n[i] to bp_bn; add 1 to bp_bd; i++; }
}

proc bp_gcd_q {
    local se = err;
    local dmy = vm_alg_run(46, 0, 0, 0);
    if ("#" & err) != "#表达式过大" { err = se; }
}

func bp_op(op, a, b) {
    if $op == 1 {
        if $a == 0 { bp_tmp = $b; return 1; }
        if $a == 1 { if bp_ok { return 1; } return 0; }
        if $a == 2 { bp_ok = ($b == 1); return 1; }
        if $a == 3 { return bp_ax; }
        if $a == 4 { return bp_ay; }
        if $a == 5 { return bp_bx; }
        if $a == 6 { return bp_by; }
        if $a == 7 { return bp_gx; }
        if $a == 8 { return bp_gy; }
        if $a == 9 { return bp_dgy; }
        if $a == 10 { bp_dgy = $b; return 1; }
        if $a == 11 { return bp_num_qx; }
        if $a == 12 { return bp_num_qy; }
        if $a == 13 { return bp_den_qx; }
        if $a == 14 { return bp_den_qy; }
        if $a == 15 { if $b == 0 { return length(bp_primes); } return bp_primes[$b]; }
        if $a == 16 { if safe_mul_ok(bp_tmp, $b) { return 1; } return 0; }
        if $a == 17 { if safe_add_ok(bp_tmp, $b) { return 1; } return 0; }
        if $a == 18 { bp_backup_inputs; delete bpy_p; return 1; }
        if $a == 19 { bp_restore_inputs; return 1; }
        if $a == 20 { bp_save_tilde; return 1; }
        if $a == 21 { bp_restore_tilde; return 1; }
        if $a == 22 { bp_trim_xy $b; return 1; }
        if $a == 23 { bp_trim_candidate; return 1; }
        if $a == 24 { if is_safe_int_str($b) { return 1; } return 0; }
        if $a == 25 { return $b + 0; }
        if $a == 26 { return $b & ""; }
        if $a == 27 { return bp_qx; }
        return bp_qy;
    }
    if $op == 2 {
        if $a == 1 { return bp_an[$b]; }
        if $a == 2 { return bp_ad[$b]; }
        if $a == 3 { return bp_bn[$b]; }
        if $a == 4 { return bp_bd[$b]; }
        if $a == 5 { return bp_gn[$b]; }
        if $a == 6 { return bp_gd[$b]; }
        if $a == 7 { return bp_rn[$b]; }
        if $a == 8 { return bp_rd[$b]; }
        if $a == 9 { return bp_num_qn[$b]; }
        if $a == 10 { return bp_num_qd[$b]; }
        if $a == 11 { return bp_den_qn[$b]; }
        if $a == 12 { return bp_den_qd[$b]; }
        if $a == 13 { return bp_qn[$b]; }
        return bp_qd[$b];
    }
    if $op == 3 {
        if $a == 1 {
            bp_gx = bp_tmp; bp_gy = $b; delete bp_gn; delete bp_gd;
            local i3 = 1; local l3 = (bp_gx + 1) * (bp_gy + 1);
            until i3 > l3 { add 0 to bp_gn; add 1 to bp_gd; i3++; }
            return 1;
        }
        if $a == 2 {
            bp_qx = bp_tmp; bp_qy = $b; delete bp_qn; delete bp_qd;
            local i3 = 1; local l3 = (bp_qx + 1) * (bp_qy + 1);
            until i3 > l3 { add 0 to bp_qn; add 1 to bp_qd; i3++; }
            return 1;
        }
        if $a == 3 {
            delete bp_rn; delete bp_rd; local i3 = 1;
            if $b == 1 { until i3 > length(bp_an) { add bp_an[i3] to bp_rn; add bp_ad[i3] to bp_rd; i3++; } }
            else { until i3 > length(bp_bn) { add bp_bn[i3] to bp_rn; add bp_bd[i3] to bp_rd; i3++; } }
            return 1;
        }
        if $a == 4 {
            delete bp_gn; delete bp_gd; local i3 = 1;
            if $b == 1 { bp_gx = bp_ax; bp_gy = bp_ay; until i3 > length(bp_an) { add bp_an[i3] to bp_gn; add bp_ad[i3] to bp_gd; i3++; } }
            else { bp_gx = bp_bx; bp_gy = bp_by; until i3 > length(bp_bn) { add bp_bn[i3] to bp_gn; add bp_bd[i3] to bp_gd; i3++; } }
            return 1;
        }
        if $a == 5 { delete bp_tn; local i3 = 1; until i3 > $b { add 0 to bp_tn; i3++; } return 1; }
        if $a == 6 {
            bp_gy = $b; delete bp_gn; delete bp_gd; local i3 = 1;
            until i3 > length(bp_tn) { add bp_tn[i3] to bp_gn; add 1 to bp_gd; i3++; }
            bp_trim_candidate; return 1;
        }
        if $a == 7 {
            bp_gx = bp_tmp; bp_gy = $b; delete bp_gn; delete bp_gd;
            local i3 = 1; local l3 = (bp_gx + 1) * (bp_gy + 1);
            until i3 > l3 { add bp_cg[i3] to bp_gn; add 1 to bp_gd; i3++; }
            bp_trim_candidate; return 1;
        }
        if $a == 8 {
            bp_hx = bp_ax + bp_bx; bp_hy = bp_ay + bp_by;
            delete bp_hn; delete bp_hd;
            local i3 = 1; local l3 = (bp_hx + 1) * (bp_hy + 1);
            until i3 > l3 { add 0 to bp_hn; add 1 to bp_hd; i3++; }
            return bp_hy;
        }
        delete bp_an; delete bp_ad; local i3 = 1;
        until i3 > length(bp_hn) { add bp_hn[i3] to bp_an; add bp_hd[i3] to bp_ad; i3++; }
        bp_ax = bp_hx; bp_ay = bp_hy;
        return 1;
    }
    if $op == 4 {
        if $a == 1 { bp_an[$b] = bp_tmp; bp_ad[$b] = 1; return 1; }
        if $a == 2 { bp_bn[$b] = bp_tmp; bp_bd[$b] = 1; return 1; }
        if $a == 3 { bp_gn[$b] = bp_tmp; bp_gd[$b] = 1; return 1; }
        if $a == 4 { bp_tn[$b] = bp_tmp; return 1; }
        if $a == 5 { bp_num_qn[$b] = bp_tmp; return 1; }
        if $a == 6 { bp_den_qn[$b] = bp_tmp; return 1; }
        if $a == 7 { rn_fn = bp_gn[$b]; rn_fd = bp_gd[$b]; return 1; }
        if $a == 8 {
            rat_div bp_gn[$b], bp_gd[$b], rn_fn, rn_fd;
            if not rok { bp_ok = false; return 0; }
            bp_gn[$b] = rn; bp_gd[$b] = rd; return 1;
        }
        if $a == 9 {
            rat_div bp_rn[bp_tmp], bp_rd[bp_tmp], bp_gn[$b], bp_gd[$b];
            if not rok { return 0; }
            rn_fn = rn; rn_fd = rd; return 1;
        }
        if $a == 10 { bp_qn[$b] = rn_fn; bp_qd[$b] = rn_fd; return 1; }
        if $a == 11 {
            rat_mul rn_fn, rn_fd, bp_gn[$b], bp_gd[$b];
            if not rok { return 0; }
            rat_add bp_rn[bp_tmp], bp_rd[bp_tmp], 0 - rn, rd;
            if not rok { return 0; }
            bp_rn[bp_tmp] = rn; bp_rd[bp_tmp] = rd; return 1;
        }
        if $a == 12 { rn_fn = bp_an[$b]; rn_fd = bp_ad[$b]; return 1; }
        if $a == 13 {
            rat_mul rn_fn, rn_fd, bp_bn[$b], bp_bd[$b];
            if not rok { bp_ok = false; return 0; }
            rat_add bp_hn[bp_tmp], bp_hd[bp_tmp], rn, rd;
            if not rok { bp_ok = false; return 0; }
            bp_hn[bp_tmp] = rn; bp_hd[bp_tmp] = rd; return 1;
        }
        if $a == 14 { rn_fn = bp_qn[$b]; rn_fd = bp_qd[$b]; return 1; }
        rat_div bp_qn[$b], bp_qd[$b], rn_fn, rn_fd;
        if not rok { bp_ok = false; return 0; }
        bp_qn[$b] = rn; bp_qd[$b] = rd; return 1;
    }
    if $op == 5 {
        if $a == 1 { local o5 = length(bpy_p) + 1; local i5 = 0; until i5 >= $b { add 0 to bpy_p; i5++; } return o5; }
        if $a == 2 { return bpy_p[$b]; }
        if $a == 3 { bpy_p[$b] = bp_tmp; return 1; }
        if $a == 4 { bpy_res_off = bp_tmp; bpy_res_len = $b; return 1; }
        if $a == 5 { if $b == 1 { return bpy_res_off; } if $b == 2 { return bpy_res_len; } return bpy_last_cont; }
        if $a == 6 { bpy_last_cont = $b; return 1; }
        if $a == 7 { delete bpy_crt_c; local z5 = 0; until z5 > $b { add "0" to bpy_crt_c; z5++; } return 1; }
        if $a == 8 { return bpy_crt_c[$b]; }
        if $a == 9 { bpy_crt_c[bp_tmp] = $b; return 1; }
        if $a == 10 { delete bp_crt_vals; return 1; }
        if $a == 11 { add $b to bp_crt_vals; return 1; }
        if $a == 12 { return bp_crt_vals[$b]; }
        if $a == 13 { bp_crt_vals[bp_tmp] = $b; return 1; }
        if $a == 14 { delete bp_crt_cand; return 1; }
        if $a == 15 { add $b to bp_crt_cand; return 1; }
        if $a == 16 { return bp_crt_cand[$b]; }
        if $a == 17 {
            if length(bp_prev_cand) != $b { return 0; }
            local p5 = 1; until p5 > $b { if bp_prev_cand[p5] != bp_crt_cand[p5] { return 0; } p5++; }
            return 1;
        }
        if $a == 18 { delete bp_prev_cand; local c5 = 1; until c5 > length(bp_crt_cand) { add bp_crt_cand[c5] to bp_prev_cand; c5++; } return 1; }
        if $a == 19 { delete bp_prev_cand; return 1; }
        if $a == 20 { delete bpy_cand_v; return 1; }
        if $a == 21 { add $b to bpy_cand_v; return 1; }
        return bpy_cand_v[$b];
    }
    if $op == 6 {
        if $a == 1 { delete ug_a; delete ug_b; local u6 = 1; until u6 > $b { add 0 to ug_a; add 0 to ug_b; u6++; } return 1; }
        if $a == 2 { ug_a[bp_tmp] = $b; return 1; }
        if $a == 4 { ug_b[bp_tmp] = $b; return 1; }
        if $a == 12 { return ug_g[$b]; }
        if $a == 13 { delete bp_sx; delete bp_sc; return 1; }
        if $a == 14 { add $b to bp_sx; return 1; }
        if $a == 15 { return bp_sx[$b]; }
        if $a == 16 { add $b to bp_sc; return 1; }
        if $a == 17 { return bp_sc[$b]; }
        if $a == 18 { delete bp_cg; local g6 = 1; until g6 > $b { add 0 to bp_cg; g6++; } return 1; }
        if $a == 19 { return bp_cg[$b]; }
        if $a == 20 { bp_cg[bp_tmp] = $b; return 1; }
        if $a == 21 { delete bp_lag; local l6 = 1; until l6 > $b { add 0 to bp_lag; l6++; } bp_lag[1] = 1; return 1; }
        if $a == 22 { return bp_lag[$b]; }
        if $a == 24 { ug_gcd_mod bp_tmp, $b; return 1; }
        bp_lag[bp_tmp] = $b; return 1;
    }
    return 0;
}

# ---------- fraction cancellation ----------

list frac_facs;
list frac_stk;
list frac_nums;
list frac_dens;

proc frac_flatten root {
    delete frac_facs;
    delete frac_stk;
    local sp = 0;
    sp++;
    add $root to frac_stk;
    until sp == 0 {
        local x = frac_stk[sp];
        sp--;
        if nd_kind[x] == K.Mul {
            sp++;
            if sp > length(frac_stk) { add nd_b[x] to frac_stk; } else { frac_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(frac_stk) { add nd_a[x] to frac_stk; } else { frac_stk[sp] = nd_a[x]; }
        } else {
            add x to frac_facs;
        }
    }
}

proc frac_build_num {
    if length(frac_nums) == 0 {
        mk_num 1, 1;
        frac_build_num = mk_num;
    } else {
        local out = frac_nums[1];
        local i = 2;
        until i > length(frac_nums) {
            mk_mul out, frac_nums[i];
            out = mk_mul;
            i++;
        }
        frac_build_num = out;
    }
}

proc frac_build_den {
    if length(frac_dens) == 0 {
        mk_num 1, 1;
        frac_build_den = mk_num;
    } else {
        local out = frac_dens[1];
        local i = 2;
        until i > length(frac_dens) {
            mk_mul out, frac_dens[i];
            out = mk_mul;
            i++;
        }
        frac_build_den = out;
    }
}

proc tcf_exact na, da {
    tcf_exact = 0;
    if err == "" {
        poly_reset;
        collect_vars_ast $na;
        collect_vars_ast $da;
        if pv_count == 1 {
            poly_from_ast $na;
            local pp = poly_from_ast;
            poly_from_ast $da;
            local qq = poly_from_ast;
            local maxd = 0;
            local t = 1;
            until t > pt_count {
                if pt_poly[t] == pp or pt_poly[t] == qq {
                    if pt_exp[(t - 1) * pv_count + 1] > maxd { maxd = pt_exp[(t - 1) * pv_count + 1]; }
                }
                t++;
            }
            local base = maxd + 1;
            upoly_from_poly pp, base;
            local ua = upoly_from_poly;
            upoly_from_poly qq, base;
            local ub = upoly_from_poly;
            if ua != 0 and ub != 0 {
                upoly_exact_quot ua, ub;
                if upoly_exact_quot != 0 {
                    upoly_to_poly upoly_exact_quot, base;
                    poly_to_ast upoly_to_poly;
                    tcf_exact = poly_to_ast;
                }
            }
        }
        if tcf_exact == 0 or err != "" {
            tcf_exact = 0;
            err = "";
        }
    }
}

proc try_cancel_fraction root {
    if err != "" or nd_kind[$root] != K.Mul {
        try_cancel_fraction = 0;
    } else {
        try_cancel_fraction = 0;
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
            try_cancel_fraction = 0;
        } else {
            frac_build_num; local na = frac_build_num;
            frac_build_den; local da = frac_build_den;
            bp_begin na, da;
            if bp_ok == false {
                try_cancel_fraction = 0;
            } else {
                tcf_exact = 0;
                if bp_ax > 4 or bp_bx > 4 { tcf_exact na, da; }
                if tcf_exact != 0 and err == "" {
                    try_cancel_fraction = tcf_exact;
                    simp_exact = true;
                } else {
                    bp_dgy = bp_ay;
                    if bp_by < bp_dgy { bp_dgy = bp_by; }
                    bp_gcd_q;
                    if bp_ok == false {
                        tcf_exact na, da;
                        if tcf_exact != 0 and err == "" {
                            try_cancel_fraction = tcf_exact;
                            simp_exact = true;
                        } else {
                            try_cancel_fraction = 0;
                        }
                    } elif bp_gx == 0 and bp_gy == 0 and bp_gn[1] == 1 and bp_gd[1] == 1 {
                        try_cancel_fraction = 0;
                    } else {
                        bp_q_div 1;
                        if bp_ok == false {
                            try_cancel_fraction = 0;
                        } else {
                            bp_num_qx = bp_qx; bp_num_qy = bp_qy;
                            delete bp_num_qn; delete bp_num_qd;
                            local qi = 1;
                            until qi > length(bp_qn) {
                                add bp_qn[qi] to bp_num_qn;
                                add bp_qd[qi] to bp_num_qd;
                                qi++;
                            }
                            bp_q_div 2;
                            if bp_ok == false {
                                try_cancel_fraction = 0;
                            } else {
                                bp_den_qx = bp_qx; bp_den_qy = bp_qy;
                                delete bp_den_qn; delete bp_den_qd;
                                qi = 1;
                                until qi > length(bp_qn) {
                                    add bp_qn[qi] to bp_den_qn;
                                    add bp_qd[qi] to bp_den_qd;
                                    qi++;
                                }
                                bp_normalize_quot_pair;
                                bp_qx = bp_num_qx; bp_qy = bp_num_qy;
                                delete bp_qn; delete bp_qd;
                                qi = 1;
                                until qi > length(bp_num_qn) {
                                    add bp_num_qn[qi] to bp_qn;
                                    add bp_num_qd[qi] to bp_qd;
                                    qi++;
                                }
                                bp_q_to_ast; local nq = bp_q_to_ast;
                                bp_qx = bp_den_qx; bp_qy = bp_den_qy;
                                delete bp_qn; delete bp_qd;
                                qi = 1;
                                until qi > length(bp_den_qn) {
                                    add bp_den_qn[qi] to bp_qn;
                                    add bp_den_qd[qi] to bp_qd;
                                    qi++;
                                }
                                bp_q_to_ast; local dq = bp_q_to_ast;
                                if nd_kind[dq] == K.Num and nd_num[dq] == 1 and nd_den[dq] == 1 {
                                    try_cancel_fraction = nq;
                                } else {
                                    mk_pow dq, -1;
                                    mk_mul nq, mk_pow;
                                    try_cancel_fraction = mk_mul;
                                }
                            }
                        }
                    }
                }
            }
        }
        if try_cancel_fraction == 0 or err != "" {
            try_cancel_fraction = 0;
            err = "";
        }
    }
}
