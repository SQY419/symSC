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
var bp_cmx = 0;
var bp_cmy = 0;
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
list bp_gamma;
list bp_cg_y;
list bp_la_y;
list bp_lb_y;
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
var bpy_q_off = 0;
var bpy_q_len = 0;
var bpy_divok = 1;
var bpy_last_cont = 1;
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
            bp_common_monomial;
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

# ---------- modular arithmetic ----------

func bp_mod(x, p) {
    local r = $x - floor($x / $p) * $p;
    if r < 0 {
        r += $p;
    }
    return r;
}

proc bp_powmod base, e, p {
    local b = bp_mod($base, $p);
    local r = 1;
    local ee = $e;
    until ee <= 0 {
        if bp_mod(ee, 2) == 1 {
            r = bp_mod(r * b, $p);
        }
        b = bp_mod(b * b, $p);
        ee = floor(ee / 2);
    }
    bp_powmod = r;
}

proc bp_inv a, p {
    bp_powmod $a, $p - 2, $p;
    bp_inv = bp_powmod;
}

proc bp_mod_matrix target, p {
    # Results are stored in bp_mn / bp_md (d=1) for now.
    delete bp_mn;
    if $target == 1 {
        local len = (bp_ax + 1) * (bp_ay + 1);
        local i = 1;
        until i > len {
            local n = bp_an[i];
            local d = bp_ad[i];
            if n == 0 {
                add 0 to bp_mn;
            } else {
                local dm = bp_mod(d, $p);
                bp_inv dm, $p;
                add bp_mod(bp_mod(n, $p) * bp_inv, $p) to bp_mn;
            }
            i++;
        }
        bp_mod_matrix = 1;
    } else {
        local len = (bp_bx + 1) * (bp_by + 1);
        local i = 1;
        until i > len {
            local n = bp_bn[i];
            local d = bp_bd[i];
            if n == 0 {
                add 0 to bp_mn;
            } else {
                local dm = bp_mod(d, $p);
                bp_inv dm, $p;
                add bp_mod(bp_mod(n, $p) * bp_inv, $p) to bp_mn;
            }
            i++;
        }
        bp_mod_matrix = 2;
    }
}

list bp_mn;
list bp_rm;

# ---------- univariate gcd over F_p ----------

list ug_a;
list ug_b;
list ug_r;
list ug_g;

proc ug_copy_b src {
    delete ug_b;
    local i = 1;
    until i > length($src) {
        add $src[i] to ug_b;
        i++;
    }
}

proc ug_gcd_mod n, p {
    # caller fills ug_a/ug_b, both length n; result in ug_g
    delete ug_g;
    local i = 1;
    until i > $n {
        add 0 to ug_g;
        i++;
    }
    local da = $n - 1;
    until da < 0 or ug_a[da + 1] != 0 {
        da--;
    }
    local db = $n - 1;
    until db < 0 or ug_b[db + 1] != 0 {
        db--;
    }
    local maxs = ($n + 2) * ($n + 2);
    if maxs < 400 { maxs = 400; }
    local steps = 0;
    until db < 0 or steps > maxs or bp_ok == false {
        delete ug_r;
        i = 1;
        until i > $n {
            add ug_a[i] to ug_r;
            i++;
        }
        local dr = da;
        local lb = ug_b[db + 1];
        bp_inv lb, $p;
        local ilb = bp_inv;
        until dr < db or dr < 0 or steps > maxs {
            local lr = ug_r[dr + 1];
            local f = bp_mod(lr * ilb, $p);
            local shift = dr - db;
            local j = 0;
            until j > db {
                local k = j + shift;
                local prod = bp_mod(f * ug_b[j + 1], $p);
                ug_r[k + 1] = bp_mod(ug_r[k + 1] - prod, $p);
                j++;
            }
            until dr < 0 or ug_r[dr + 1] != 0 {
                dr--;
            }
            steps++;
        }
        # a <- b, b <- r
        delete ug_a;
        i = 1;
        until i > $n {
            add ug_b[i] to ug_a;
            i++;
        }
        da = db;
        delete ug_b;
        i = 1;
        until i > $n {
            add ug_r[i] to ug_b;
            i++;
        }
        db = dr;
        steps++;
    }
    if db >= 0 {
        bp_ok = false;
        return 0;
    }
    # normalize a monic
    if da >= 0 {
        local lead = ug_a[da + 1];
        bp_inv lead, $p;
        local il = bp_inv;
        i = 0;
        until i > da {
            ug_g[i + 1] = bp_mod(ug_a[i + 1] * il, $p);
            i++;
        }
    }
    ug_g[1] = ug_g[1];
}

# ---------- modular bivariate gcd: evaluate in y, interpolate ----------

list bp_ev;
list bp_sx;
list bp_sc;
var bp_scount = 0;
var bp_sdg = 0;
list bp_cg;
list bp_r1;
list bp_r2;
var bp_dgx = 0;
var bp_dgy = 0;
var bp_last_p = 0;

proc bp_eval_y_mod target, a, p, n {
    delete bp_ev;
    local i = 0;
    until i >= $n {
        add 0 to bp_ev;
        i++;
    }
    local mx = bp_ax;
    local my = bp_ay;
    if $target == 2 {
        mx = bp_bx;
        my = bp_by;
    }
    i = 0;
    until i > mx {
        local j = 0;
        local val = 0;
        local ap = 1;
        until j > my {
            local idx = i * (my + 1) + j + 1;
            local nn = 0;
            local dd = 1;
            if $target == 1 {
                nn = bp_an[idx];
                dd = bp_ad[idx];
            } else {
                nn = bp_bn[idx];
                dd = bp_bd[idx];
            }
            if nn != 0 {
                bp_inv bp_mod(dd, $p), $p;
                local cn = bp_mod(bp_mod(nn, $p) * bp_inv, $p);
                val = bp_mod(val + cn * ap, $p);
            }
            ap = bp_mod(ap * $a, $p);
            j++;
        }
        bp_ev[i + 1] = val;
        i++;
    }
}

proc bp_sample_prime p, n {
    delete bp_sx;
    delete bp_sc;
    bp_scount = 0;
    bp_sdg = 1000000;
    local a = 1;
    local limit = bp_dgy + 6;
    until a > limit {
        bp_eval_y_mod 1, a, $p, $n;
        local ea = 0;
        local i = 1;
        until i > $n {
            if bp_ev[i] != 0 { ea = 1; }
            i++;
        }
        bp_eval_y_mod 2, a, $p, $n;
        local eb = 0;
        i = 1;
        until i > $n {
            if bp_ev[i] != 0 { eb = 1; }
            i++;
        }
        if ea == 1 and eb == 1 {
            # need both evals; rebuild A's evaluation into ug_a
            bp_eval_y_mod 1, a, $p, $n;
            delete ug_a;
            local ca = 1;
            until ca > $n {
                add bp_ev[ca] to ug_a;
                ca++;
            }
            bp_eval_y_mod 2, a, $p, $n;
            delete ug_b;
            local cb = 1;
            until cb > $n {
                add bp_ev[cb] to ug_b;
                cb++;
            }
            ug_gcd_mod $n, $p;
            local dg = $n - 1;
            until dg < 0 or ug_g[dg + 1] != 0 {
                dg--;
            }
            # Evaluations at a few unlucky points can produce an
            # artificially high-degree gcd.  The generic gcd is the minimum
            # degree observed over the sample set.
            if dg < bp_sdg {
                bp_sdg = dg;
                delete bp_sx;
                delete bp_sc;
                bp_scount = 0;
            }
            if dg == bp_sdg {
                bp_scount++;
                add a to bp_sx;
                i = 1;
                until i > $n {
                    add ug_g[i] to bp_sc;
                    i++;
                }
            }
        }
        a++;
    }
    if bp_scount < bp_dgy + 1 {
        bp_ok = false;
    }
}

proc bp_interpolate n, p {
    # use first dgy+1 samples; coefficients in bp_cg
    delete bp_cg;
    local m = bp_dgy + 1;
    local len = (bp_sdg + 1) * (bp_dgy + 1);
    local q = 1;
    until q > len {
        add 0 to bp_cg;
        q++;
    }
    local i = 0;
    until i > bp_sdg {
        local s = 1;
        until s > m {
            local xs = bp_sx[s];
            local den = 1;
            local t = 1;
            until t > m {
                if t != s {
                    den = bp_mod(den * (xs - bp_sx[t]), $p);
                }
                t++;
            }
            bp_inv den, $p;
            local invden = bp_inv;
            local sidx = (s - 1) * $n + i;
            local sval = bp_sc[sidx + 1];
            local scale = bp_mod(sval * invden, $p);
            # basis polynomial starts at 1; degree <= m-1
            delete bp_lag;
            local z = 1;
            until z > m + 1 {
                add 0 to bp_lag;
                z++;
            }
            bp_lag[1] = 1;
            t = 1;
            until t > m {
                if t != s {
                    local ptx = bp_sx[t];
                    local d = m - 1;
                    until d < 0 {
                        local prev = 0;
                        if d > 0 {
                            prev = bp_lag[d];
                        }
                        bp_lag[d + 1] = bp_mod(prev - ptx * bp_lag[d + 1], $p);
                        d--;
                    }
                }
                t++;
            }
            local j = 0;
            until j > bp_dgy {
                bp_cg[i * (bp_dgy + 1) + j + 1] = bp_mod(bp_cg[i * (bp_dgy + 1) + j + 1] + bp_mod(scale * bp_lag[j + 1], $p), $p);
                j++;
            }
            s++;
        }
        i++;
    }
    bp_dgx = bp_sdg;
    bp_gy = bp_dgy;
    bp_gx = bp_dgx;
}

list bp_lag;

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

proc bp_candidate_from_cg p {
    # bp_gx/bp_gy set by interpolate; fill bp_gn/gd
    delete bp_gn;
    delete bp_gd;
    local len = (bp_gx + 1) * (bp_gy + 1);
    local i = 1;
    until i > len {
        add 0 to bp_gn;
        add 1 to bp_gd;
        i++;
    }
    i = 0;
    until i > bp_gx {
        local j = 0;
        until j > bp_gy {
            local idx = i * (bp_gy + 1) + j + 1;
            bp_gn[idx] = bp_cg[i * (bp_dgy + 1) + j + 1];
            bp_gd[idx] = 1;
            j++;
        }
        i++;
    }
}

proc bp_mod_rem_zero target, p {
    # uses bp_mn (mod matrix of target) and bp_gn as candidate
    local mx = bp_ax;
    local my = bp_ay;
    if $target == 2 {
        mx = bp_bx;
        my = bp_by;
    }
    delete bp_rm;
    local i = 1;
    local len = (mx + 1) * (my + 1);
    until i > len {
        add bp_mn[i] to bp_rm;
        i++;
    }
    local steps = 0;
    local ok = true;
    until steps > 500 or ok == false {
        # leading term of remainder
        local ri = -1;
        local rj = -1;
        local x = mx;
        until x < 0 or ri >= 0 {
            local y = my;
            until y < 0 or ri >= 0 {
                if bp_rm[x * (my + 1) + y + 1] != 0 {
                    ri = x;
                    rj = y;
                }
                y--;
            }
            x--;
        }
        if ri < 0 {
            ok = true;
            steps = 1000;
        } else {
            # leading of gcd
            local gi = -1;
            local gj = -1;
            x = bp_gx;
            until x < 0 or gi >= 0 {
                local y = bp_gy;
                until y < 0 or gi >= 0 {
                    if bp_gn[x * (bp_gy + 1) + y + 1] != 0 {
                        gi = x;
                        gj = y;
                    }
                    y--;
                }
                x--;
            }
            if gi < 0 or ri < gi or rj < gj {
                ok = false;
            } else {
                local lr = bp_rm[ri * (my + 1) + rj + 1];
                local lg = bp_gn[gi * (bp_gy + 1) + gj + 1];
                bp_inv lg, $p;
                local f = bp_mod(lr * bp_inv, $p);
                local si = ri - gi;
                local sj = rj - gj;
                local a = 0;
                until a > bp_gx {
                    local b = 0;
                    until b > bp_gy {
                        local gv = bp_gn[a * (bp_gy + 1) + b + 1];
                        if gv != 0 {
                            local ti = a + si;
                            local tj = b + sj;
                            local pv = bp_mod(f * gv, $p);
                            local idx = ti * (my + 1) + tj + 1;
                            bp_rm[idx] = bp_mod(bp_rm[idx] - pv, $p);
                        }
                        b++;
                    }
                    a++;
                }
                steps++;
            }
        }
    }
    # check zero
    local allzero = true;
    i = 1;
    until i > len or allzero == false {
        if bp_rm[i] != 0 {
            allzero = false;
        } else {
            i++;
        }
    }
    bp_mod_rem_zero = allzero;
}

proc bp_bi_modp a, m {
    bi_mod_str $a, $m;
    local r = bi_mod_str;
    if length(r) > 0 and r[1] == "-" {
        bi_add_str r, $m;
        r = bi_add_str;
    }
    bp_bi_modp = r;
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

proc bp_clear_denoms_one target {
    local len = (bp_ax + 1) * (bp_ay + 1);
    if $target == 2 { len = (bp_bx + 1) * (bp_by + 1); }
    local lcm_s = "1";
    local gcd_s = "0";
    local i = 1;
    until i > len {
        local nn = 0;
        local dd = 1;
        if $target == 1 { nn = bp_an[i]; dd = bp_ad[i]; }
        else { nn = bp_bn[i]; dd = bp_bd[i]; }
        if nn != 0 {
            bi_lcm_str lcm_s, dd & "";
            lcm_s = bi_lcm_str;
            bi_gcd_str gcd_s, nn & "";
            gcd_s = bi_gcd_str;
        }
        i++;
    }
    if gcd_s != "0" {
        local max_s = MAX_SAFE & "";
        local min_s = "-" & max_s;
        i = 1;
        until i > len or bp_ok == false {
            local nn = 0;
            local dd = 1;
            if $target == 1 { nn = bp_an[i]; dd = bp_ad[i]; }
            else { nn = bp_bn[i]; dd = bp_bd[i]; }
            if nn != 0 {
                bi_div_str lcm_s, dd & "";
                bi_mul_str nn & "", bi_div_q;
                bi_div_str bi_mul_str, gcd_s;
                local vs = bi_div_q;
                if bi_cmp_str(vs, max_s) > 0 or bi_cmp_str(vs, min_s) < 0 {
                    bp_ok = false;
                } else {
                    if $target == 1 { bp_an[i] = vs + 0; bp_ad[i] = 1; }
                    else { bp_bn[i] = vs + 0; bp_bd[i] = 1; }
                }
            } else {
                if $target == 1 { bp_ad[i] = 1; }
                else { bp_bd[i] = 1; }
            }
            i++;
        }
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

# Univariate integer polynomials in y, stored in bpy_p.
proc bpy_new len {
    bpy_res_off = length(bpy_p) + 1;
    bpy_res_len = $len;
    local i = 0;
    until i >= $len { add 0 to bpy_p; i++; }
}

func bpy_trim_len(off, len) {
    local n = $len;
    until n <= 0 or bpy_p[$off + n - 1] != 0 { n--; }
    return n;
}

proc bpy_prim off, len {
    local n = bpy_trim_len($off, $len);
    if n == 0 {
        bpy_last_cont = 0;
        bpy_new 0;
    } else {
        local g = 0;
        local i = 0;
        until i >= n {
            local c = abs(bpy_p[$off + i]);
            if c != 0 { g = gcd_i(g, c); }
            i++;
        }
        if g == 0 { g = 1; }
        if bpy_p[$off + n - 1] < 0 { g = -g; }
        bpy_last_cont = g;
        bpy_new n;
        i = 0;
        until i >= n {
            bpy_p[bpy_res_off + i] = bpy_p[$off + i] / g;
            i++;
        }
    }
}

proc bpy_scale off, len, k {
    local n = bpy_trim_len($off, $len);
    if n == 0 or $k == 0 {
        bpy_new 0;
    } else {
        bpy_new n;
        local i = 0;
        until i >= n or bp_ok == false {
            if not safe_mul_ok(bpy_p[$off + i], $k) {
                bp_ok = false;
            } else {
                bpy_p[bpy_res_off + i] = bpy_p[$off + i] * $k;
            }
            i++;
        }
    }
}

proc bpy_exact_div ao, al, bo, bl {
    local na = bpy_trim_len($ao, $al);
    local nb = bpy_trim_len($bo, $bl);
    bpy_divok = 1;
    if nb == 0 {
        bpy_divok = 0;
        bpy_q_off = 1;
        bpy_q_len = 0;
    } elif na == 0 {
        bpy_new 0;
        bpy_q_off = bpy_res_off;
        bpy_q_len = 0;
    } elif na < nb {
        bpy_divok = 0;
        bpy_q_off = 1;
        bpy_q_len = 0;
    } else {
        local nq = na - nb + 1;
        bpy_new nq;
        local qo = bpy_res_off;
        bpy_new na;
        local ro = bpy_res_off;
        local i = 0;
        until i >= na { bpy_p[ro + i] = bpy_p[$ao + i]; i++; }
        local dr = na - 1;
        local leadb = bpy_p[$bo + nb - 1];
        until dr < nb - 1 or bpy_divok == 0 {
            local leadr = bpy_p[ro + dr];
            if leadr % leadb != 0 {
                bpy_divok = 0;
            } else {
                local qq = leadr / leadb;
                local sh = dr - (nb - 1);
                bpy_p[qo + sh] = qq;
                local j = 0;
                until j >= nb or bpy_divok == 0 {
                    if not safe_mul_ok(qq, bpy_p[$bo + j]) {
                        bpy_divok = 0;
                    } else {
                        local prod = qq * bpy_p[$bo + j];
                        if not safe_add_ok(bpy_p[ro + sh + j], -prod) {
                            bpy_divok = 0;
                        } else {
                            bpy_p[ro + sh + j] = bpy_p[ro + sh + j] - prod;
                        }
                    }
                    j++;
                }
                dr = bpy_trim_len(ro, dr + 1) - 1;
            }
        }
        if bpy_divok == 1 {
            if bpy_trim_len(ro, na) != 0 { bpy_divok = 0; }
        }
        bpy_q_off = qo;
        bpy_q_len = bpy_trim_len(qo, nq);
    }
}

proc bpy_mul ao, al, bo, bl {
    local na = bpy_trim_len($ao, $al);
    local nb = bpy_trim_len($bo, $bl);
    if na == 0 or nb == 0 {
        bpy_new 0;
    } else {
        local nc = na + nb - 1;
        bpy_new nc;
        local co = bpy_res_off;
        local i = 0;
        until i >= na or bp_ok == false {
            local j = 0;
            until j >= nb or bp_ok == false {
                if not safe_mul_ok(bpy_p[$ao + i], bpy_p[$bo + j]) {
                    bp_ok = false;
                } else {
                    local pr = bpy_p[$ao + i] * bpy_p[$bo + j];
                    if not safe_add_ok(bpy_p[co + i + j], pr) {
                        bp_ok = false;
                    } else {
                        bpy_p[co + i + j] = bpy_p[co + i + j] + pr;
                    }
                }
                j++;
            }
            i++;
        }
        bpy_res_off = co;
        bpy_res_len = bpy_trim_len(co, nc);
    }
}

proc bpy_gcd ao, al, bo, bl {
    bpy_prim $ao, $al;
    local a0 = bpy_res_off;
    local al0 = bpy_res_len;
    local ca = abs(bpy_last_cont);
    bpy_prim $bo, $bl;
    local b0 = bpy_res_off;
    local bl0 = bpy_res_len;
    local cb = abs(bpy_last_cont);
    local cg = gcd_i(ca, cb);
    if cg == 0 { cg = 1; }
    if al0 == 0 {
        bpy_scale b0, bl0, cb;
    } elif bl0 == 0 {
        bpy_scale a0, al0, ca;
    } elif al0 == 1 or bl0 == 1 {
        bpy_new 1;
        bpy_p[bpy_res_off] = cg;
    } else {
        local la = abs(bpy_p[a0 + al0 - 1]);
        local lb = abs(bpy_p[b0 + bl0 - 1]);
        local g_lc = gcd_i(la, lb);
        local nmax = al0;
        if bl0 > nmax { nmax = bl0; }
        local m_str = "1";
        local best_dg = 1000000;
        local found = 0;
        local pi = 1;
        until pi > length(bp_primes) or found == 1 or bp_ok == false {
            local p = bp_primes[pi];
            if la % p != 0 and lb % p != 0 {
                delete ug_a; delete ug_b;
                local k = 0;
                until k >= nmax {
                    if k < al0 { add bp_mod(bpy_p[a0 + k], p) to ug_a; } else { add 0 to ug_a; }
                    if k < bl0 { add bp_mod(bpy_p[b0 + k], p) to ug_b; } else { add 0 to ug_b; }
                    k++;
                }
                ug_gcd_mod nmax, p;
                local dg = nmax - 1;
                until dg < 0 or ug_g[dg + 1] != 0 { dg--; }
                if dg <= 0 {
                    bpy_new 1;
                    bpy_p[bpy_res_off] = 1;
                    found = 1;
                } else {
                    if dg < best_dg {
                        best_dg = dg;
                        m_str = "1";
                        delete bpy_crt_c;
                        local zi = 0;
                        until zi > dg { add "0" to bpy_crt_c; zi++; }
                    }
                    if dg == best_dg {
                        local glc_m = bp_mod(g_lc, p);
                        local p_str = p & "";
                        if m_str == "1" {
                            m_str = p_str;
                            k = 0;
                            until k > dg {
                                bpy_crt_c[k + 1] = bp_mod(ug_g[k + 1] * glc_m, p) & "";
                                k++;
                            }
                        } else {
                            bp_bi_modp m_str, p_str;
                            local mp = bp_bi_modp + 0;
                            bp_inv mp, p;
                            local inv = bp_inv;
                            k = 0;
                            until k > dg {
                                local vi = bp_mod(ug_g[k + 1] * glc_m, p);
                                bp_bi_modp bpy_crt_c[k + 1], p_str;
                                local cp = bp_bi_modp + 0;
                                local kk = bp_mod((vi - cp) * inv, p);
                                bi_mul_str m_str, kk & "";
                                bi_add_str bpy_crt_c[k + 1], bi_mul_str;
                                bpy_crt_c[k + 1] = bi_add_str;
                                k++;
                            }
                            bi_mul_str m_str, p_str;
                            m_str = bi_mul_str;
                        }
                        bi_div_str m_str, "2";
                        local half_m = bi_div_str;
                        delete bpy_cand_v;
                        local fit_safe = 1;
                        local max_s = MAX_SAFE & "";
                        local min_s = "-" & max_s;
                        k = 0;
                        until k > dg or fit_safe == 0 {
                            local vs = bpy_crt_c[k + 1];
                            if bi_cmp_str(vs, half_m) > 0 {
                                bi_sub_str vs, m_str;
                                vs = bi_sub_str;
                            }
                            if bi_cmp_str(vs, max_s) > 0 or bi_cmp_str(vs, min_s) < 0 {
                                fit_safe = 0;
                            } else {
                                add (vs + 0) to bpy_cand_v;
                            }
                            k++;
                        }
                        if fit_safe == 1 {
                            bpy_new dg + 1;
                            local cand = bpy_res_off;
                            k = 0;
                            until k > dg { bpy_p[cand + k] = bpy_cand_v[k + 1]; k++; }
                            bpy_prim cand, dg + 1;
                            local c2 = bpy_res_off;
                            local c2l = bpy_res_len;
                            if c2l > 0 {
                                bpy_exact_div a0, al0, c2, c2l;
                                if bpy_divok == 1 {
                                    bpy_exact_div b0, bl0, c2, c2l;
                                    if bpy_divok == 1 {
                                        bpy_scale c2, c2l, cg;
                                        found = 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            pi++;
        }
        if found == 0 { bp_ok = false; }
    }
}

func bpy_eval_mod(off, len, a, p) {
    local val = 0;
    local ap = 1;
    local i = 0;
    until i >= $len {
        local c = bpy_p[$off + i];
        if c != 0 {
            val = bp_mod(val + bp_mod(c, $p) * ap, $p);
        }
        ap = bp_mod(ap * $a, $p);
        i++;
    }
    return val;
}

proc bp_row_to_bpy target, row {
    local my = bp_ay;
    if $target == 2 { my = bp_by; }
    bpy_new my + 1;
    local ro = bpy_res_off;
    local j = 0;
    until j > my {
        if $target == 1 { bpy_p[ro + j] = bp_an[$row * (my + 1) + j + 1]; }
        else { bpy_p[ro + j] = bp_bn[$row * (my + 1) + j + 1]; }
        j++;
    }
    bpy_res_off = ro;
    bpy_res_len = bpy_trim_len(ro, my + 1);
}

proc bp_sample_prime_gb p, n, la_off, la_len, lb_off, lb_len, goff, glen {
    delete bp_sx;
    delete bp_sc;
    bp_scount = 0;
    bp_sdg = 1000000;
    local a = 1;
    local need_pts = bp_dgy + 1;
    local limit = bp_dgy * 4 + 40;
    local hit_const = 0;
    until a > limit or (bp_scount >= need_pts and bp_sdg < 1000000) or hit_const == 1 {
        local lca = bpy_eval_mod($la_off, $la_len, a, $p);
        local lcb = bpy_eval_mod($lb_off, $lb_len, a, $p);
        if lca != 0 and lcb != 0 {
            bp_eval_y_mod 1, a, $p, $n;
            delete ug_a;
            local ca = 1;
            until ca > $n { add bp_ev[ca] to ug_a; ca++; }
            bp_eval_y_mod 2, a, $p, $n;
            delete ug_b;
            local cb = 1;
            until cb > $n { add bp_ev[cb] to ug_b; cb++; }
            ug_gcd_mod $n, $p;
            local dg = $n - 1;
            until dg < 0 or ug_g[dg + 1] != 0 { dg--; }
            if dg == 0 {
                bp_sdg = 0;
                hit_const = 1;
            } elif dg > 0 {
                local ga = bpy_eval_mod($goff, $glen, a, $p);
                if ga != 0 {
                    if dg < bp_sdg {
                        bp_sdg = dg;
                        delete bp_sx;
                        delete bp_sc;
                        bp_scount = 0;
                    }
                    if dg == bp_sdg {
                        bp_scount++;
                        add a to bp_sx;
                        local i = 1;
                        until i > $n {
                            add bp_mod(ug_g[i] * ga, $p) to bp_sc;
                            i++;
                        }
                    }
                }
            }
        }
        a++;
    }
    if hit_const == 0 and bp_scount < need_pts {
        bp_ok = false;
    }
}

proc bp_g_monic {
    local gi = -1;
    local gj = -1;
    local i = bp_gx;
    until i < 0 or gi >= 0 {
        local j = bp_gy;
        until j < 0 or gi >= 0 {
            if bp_gn[i * (bp_gy + 1) + j + 1] != 0 {
                gi = i; gj = j;
            }
            j--;
        }
        i--;
    }
    if gi >= 0 {
        local leadn = bp_gn[gi * (bp_gy + 1) + gj + 1];
        local leadd = bp_gd[gi * (bp_gy + 1) + gj + 1];
        i = 0;
        until i > bp_gx or bp_ok == false {
            local j = 0;
            until j > bp_gy or bp_ok == false {
                local idx = i * (bp_gy + 1) + j + 1;
                if bp_gn[idx] != 0 {
                    rat_div bp_gn[idx], bp_gd[idx], leadn, leadd;
                    if rok == false {
                        bp_ok = false;
                    } else {
                        bp_gn[idx] = rn;
                        bp_gd[idx] = rd;
                    }
                }
                j++;
            }
            i++;
        }
    }
}

proc bp_normalize_quot_pair {
    # When both quotient numerator and denominator already have integer
    # coefficients, divide out their common integer gcd and normalize sign so
    # e.g. 2 / (4*x - 2) reduces to 1 / (2*x - 1) without scaling rational numerators.
    local all_int = 1;
    local gcd_s = "0";
    local len1 = (bp_num_qx + 1) * (bp_num_qy + 1);
    local i = 1;
    until i > len1 or all_int == 0 {
        if bp_num_qn[i] != 0 {
            if bp_num_qd[i] != 1 { all_int = 0; }
            else {
                bi_gcd_str gcd_s, bp_num_qn[i] & "";
                gcd_s = bi_gcd_str;
            }
        }
        i++;
    }
    local len2 = (bp_den_qx + 1) * (bp_den_qy + 1);
    i = 1;
    until i > len2 or all_int == 0 {
        if bp_den_qn[i] != 0 {
            if bp_den_qd[i] != 1 { all_int = 0; }
            else {
                bi_gcd_str gcd_s, bp_den_qn[i] & "";
                gcd_s = bi_gcd_str;
            }
        }
        i++;
    }
    if all_int == 1 and gcd_s != "0" and gcd_s != "1" {
        local dsign = 1;
        local gi = -1;
        local xi = bp_den_qx;
        until xi < 0 or gi >= 0 {
            local yj = bp_den_qy;
            until yj < 0 or gi >= 0 {
                local v = bp_den_qn[xi * (bp_den_qy + 1) + yj + 1];
                if v != 0 {
                    gi = xi;
                    if v < 0 { dsign = -1; }
                }
                yj--;
            }
            xi--;
        }
        if is_safe_int_str(gcd_s) {
            local g_num = gcd_s + 0;
            if dsign < 0 { g_num = -g_num; }
            i = 1;
            until i > len1 {
                if bp_num_qn[i] != 0 { bp_num_qn[i] = bp_num_qn[i] / g_num; }
                i++;
            }
            i = 1;
            until i > len2 {
                if bp_den_qn[i] != 0 { bp_den_qn[i] = bp_den_qn[i] / g_num; }
                i++;
            }
        } else {
            i = 1;
            until i > len1 {
                if bp_num_qn[i] != 0 {
                    bi_div_str bp_num_qn[i] & "", gcd_s;
                    local qn1 = bi_div_str + 0;
                    if dsign < 0 { qn1 = -qn1; }
                    bp_num_qn[i] = qn1;
                }
                i++;
            }
            i = 1;
            until i > len2 {
                if bp_den_qn[i] != 0 {
                    bi_div_str bp_den_qn[i] & "", gcd_s;
                    local qn2 = bi_div_str + 0;
                    if dsign < 0 { qn2 = -qn2; }
                    bp_den_qn[i] = qn2;
                }
                i++;
            }
        }
    }
}

# Q dense division; quotient in bp_qn/bp_qd
var bp_qx = 0;
var bp_qy = 0;
list bp_qn;
list bp_qd;
list bp_rn;
list bp_rd;

proc bp_q_div target {
    local ax = bp_ax;
    local ay = bp_ay;
    if $target == 2 {
        ax = bp_bx;
        ay = bp_by;
    }
    local zero_div = false;
    if ax == 0 and ay == 0 {
        if ($target == 1 and bp_an[1] == 0) or ($target == 2 and bp_bn[1] == 0) {
            zero_div = true;
        }
    }
    if zero_div {
        bp_qx = 0;
        bp_qy = 0;
        delete bp_qn;
        delete bp_qd;
        add 0 to bp_qn;
        add 1 to bp_qd;
        return 0;
    }
    if bp_gx > ax or bp_gy > ay {
        bp_ok = false;
    } else {
        bp_qx = ax - bp_gx;
        bp_qy = ay - bp_gy;
        delete bp_qn;
        delete bp_qd;
        delete bp_rn;
        delete bp_rd;
        local lenq = (bp_qx + 1) * (bp_qy + 1);
        local i = 1;
        until i > lenq {
            add 0 to bp_qn;
            add 1 to bp_qd;
            i++;
        }
        local lenr = (ax + 1) * (ay + 1);
        i = 1;
        until i > lenr {
            if $target == 1 {
                add bp_an[i] to bp_rn;
                add bp_ad[i] to bp_rd;
            } else {
                add bp_bn[i] to bp_rn;
                add bp_bd[i] to bp_rd;
            }
            i++;
        }
        local maxs = (ax + 1) * (ay + 1) + 1;
        if maxs < 400 { maxs = 400; }
        local steps = 0;
        local ok = true;
        local done_zero = false;
        until done_zero or steps > maxs or ok == false {
            local ri = -1;
            local rj = -1;
            local x = ax;
            until x < 0 or ri >= 0 {
                local y = ay;
                until y < 0 or ri >= 0 {
                    if bp_rn[x * (ay + 1) + y + 1] != 0 {
                        ri = x;
                        rj = y;
                    }
                    y--;
                }
                x--;
            }
            if ri < 0 {
                done_zero = true;
            } else {
                local gi = -1;
                local gj = -1;
                x = bp_gx;
                until x < 0 or gi >= 0 {
                    local y = bp_gy;
                    until y < 0 or gi >= 0 {
                        if bp_gn[x * (bp_gy + 1) + y + 1] != 0 {
                            gi = x;
                            gj = y;
                        }
                        y--;
                    }
                    x--;
                }
                if gi < 0 or ri < gi or rj < gj {
                    ok = false;
                } else {
                    local rnum = bp_rn[ri * (ay + 1) + rj + 1];
                    local rden = bp_rd[ri * (ay + 1) + rj + 1];
                    local gnum = bp_gn[gi * (bp_gy + 1) + gj + 1];
                    local gden = bp_gd[gi * (bp_gy + 1) + gj + 1];
                    rat_div rnum, rden, gnum, gden;
                    if rok == false {
                        ok = false;
                    } else {
                        local qn = rn;
                        local qd = rd;
                        local qi = ri - gi;
                        local qj = rj - gj;
                        bp_qn[qi * (bp_qy + 1) + qj + 1] = qn;
                        bp_qd[qi * (bp_qy + 1) + qj + 1] = qd;
                        local a = 0;
                        until a > bp_gx or ok == false {
                            local b = 0;
                            until b > bp_gy or ok == false {
                                local gv_n = bp_gn[a * (bp_gy + 1) + b + 1];
                                local gv_d = bp_gd[a * (bp_gy + 1) + b + 1];
                                if gv_n != 0 {
                                    rat_mul qn, qd, gv_n, gv_d;
                                    if rok == false {
                                        ok = false;
                                    } else {
                                        local ti = a + qi;
                                        local tj = b + qj;
                                        local idx = ti * (ay + 1) + tj + 1;
                                        rat_add bp_rn[idx], bp_rd[idx], -rn, rd;
                                        if rok == false {
                                            ok = false;
                                        } else {
                                            bp_rn[idx] = rn;
                                            bp_rd[idx] = rd;
                                        }
                                    }
                                }
                                b++;
                            }
                            a++;
                        }
                    }
                    steps++;
                }
            }
        }
        if ok == false or done_zero == false {
            bp_ok = false;
        }
    }
}

# ---------- lcm and quotient output ----------

var bp_hx = 0;
var bp_hy = 0;
list bp_hn;
list bp_hd;

proc bp_q_mul {
    bp_hx = bp_ax + bp_bx;
    bp_hy = bp_ay + bp_by;
    delete bp_hn;
    delete bp_hd;
    local len = (bp_hx + 1) * (bp_hy + 1);
    local i = 1;
    until i > len {
        add 0 to bp_hn;
        add 1 to bp_hd;
        i++;
    }
    local ia = 0;
    until ia > bp_ax {
        local ja = 0;
        until ja > bp_ay {
            local an = bp_an[ia * (bp_ay + 1) + ja + 1];
            local ad = bp_ad[ia * (bp_ay + 1) + ja + 1];
            if an != 0 {
                local ib = 0;
                until ib > bp_bx {
                    local jb = 0;
                    until jb > bp_by {
                        local bn = bp_bn[ib * (bp_by + 1) + jb + 1];
                        local bd = bp_bd[ib * (bp_by + 1) + jb + 1];
                        if bn != 0 {
                            local hi = ia + ib;
                            local hj = ja + jb;
                            local idx = hi * (bp_hy + 1) + hj + 1;
                            rat_mul an, ad, bn, bd;
                            if rok == false {
                                bp_ok = false;
                            } else {
                                local pn = rn;
                                local pd = rd;
                                rat_add bp_hn[idx], bp_hd[idx], pn, pd;
                                if rok == false {
                                    bp_ok = false;
                                } else {
                                    bp_hn[idx] = rn;
                                    bp_hd[idx] = rd;
                                }
                            }
                        }
                        jb++;
                    }
                    ib++;
                }
            }
            ja++;
        }
        ia++;
    }
}

proc bp_q_monic {
    local gi = -1;
    local gj = -1;
    local i = bp_qx;
    until i < 0 or gi >= 0 {
        local j = bp_qy;
        until j < 0 or gi >= 0 {
            if bp_qn[i * (bp_qy + 1) + j + 1] != 0 {
                gi = i;
                gj = j;
            }
            j--;
        }
        i--;
    }
    if gi >= 0 {
        local lead_n = bp_qn[gi * (bp_qy + 1) + gj + 1];
        local lead_d = bp_qd[gi * (bp_qy + 1) + gj + 1];
        i = 0;
        until i > bp_qx {
            local j = 0;
            until j > bp_qy {
                local idx = i * (bp_qy + 1) + j + 1;
                if bp_qn[idx] != 0 {
                    rat_div bp_qn[idx], bp_qd[idx], lead_n, lead_d;
                    if rok == false {
                        bp_ok = false;
                    } else {
                        bp_qn[idx] = rn;
                        bp_qd[idx] = rd;
                    }
                }
                j++;
            }
            i++;
        }
    }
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

proc bp_common_monomial {
    bp_cmx = 0;
    bp_cmy = 0;
    # min exponents of A
    local mxa = 0;
    local mya = 0;
    local first = true;
    local i = 0;
    until i > bp_ax {
        local j = 0;
        until j > bp_ay {
            if bp_an[i * (bp_ay + 1) + j + 1] != 0 {
                if first {
                    mxa = i; mya = j; first = false;
                } else {
                    if i < mxa { mxa = i; }
                    if j < mya { mya = j; }
                }
            }
            j++;
        }
        i++;
    }
    local mxb = 0;
    local myb = 0;
    first = true;
    i = 0;
    until i > bp_bx {
        local j = 0;
        until j > bp_by {
            if bp_bn[i * (bp_by + 1) + j + 1] != 0 {
                if first {
                    mxb = i; myb = j; first = false;
                } else {
                    if i < mxb { mxb = i; }
                    if j < myb { myb = j; }
                }
            }
            j++;
        }
        i++;
    }
    bp_cmx = mxa;
    if mxb < bp_cmx { bp_cmx = mxb; }
    bp_cmy = mya;
    if myb < bp_cmy { bp_cmy = myb; }
}

proc bp_multiply_missing_monomial {
    local gmx = 1000;
    local gmy = 1000;
    local any = false;
    local i = 0;
    until i > bp_gx {
        local j = 0;
        until j > bp_gy {
            if bp_gn[i * (bp_gy + 1) + j + 1] != 0 {
                if any == false {
                    gmx = i; gmy = j; any = true;
                } else {
                    if i < gmx { gmx = i; }
                    if j < gmy { gmy = j; }
                }
            }
            j++;
        }
        i++;
    }
    local ax = 0;
    local ay = 0;
    if bp_cmx > gmx { ax = bp_cmx - gmx; }
    if bp_cmy > gmy { ay = bp_cmy - gmy; }
    if ax > 0 or ay > 0 {
        local nx = bp_gx + ax;
        local ny = bp_gy + ay;
        delete bp_tn;
        delete bp_td;
        local len = (nx + 1) * (ny + 1);
        i = 1;
        until i > len {
            add 0 to bp_tn;
            add 1 to bp_td;
            i++;
        }
        i = 0;
        until i > bp_gx {
            local j = 0;
            until j > bp_gy {
                local n = bp_gn[i * (bp_gy + 1) + j + 1];
                if n != 0 {
                    local ni = i + ax;
                    local nj = j + ay;
                    bp_tn[ni * (ny + 1) + nj + 1] = n;
                    bp_td[ni * (ny + 1) + nj + 1] = bp_gd[i * (bp_gy + 1) + j + 1];
                }
                j++;
            }
            i++;
        }
        delete bp_gn;
        delete bp_gd;
        i = 1;
        until i > len {
            add bp_tn[i] to bp_gn;
            add bp_td[i] to bp_gd;
            i++;
        }
        bp_gx = nx;
        bp_gy = ny;
    }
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

proc bp_set_g_from_bpy off, len {
    local n = bpy_trim_len($off, $len);
    bp_gx = 0;
    if n <= 0 {
        bp_gy = 0;
        delete bp_gn; delete bp_gd;
        add 1 to bp_gn; add 1 to bp_gd;
    } else {
        bp_gy = n - 1;
        delete bp_gn; delete bp_gd;
        local j = 0;
        until j >= n {
            add bpy_p[$off + j] to bp_gn;
            add 1 to bp_gd;
            j++;
        }
    }
}

proc bp_strip_g_content_x {
    # Extract and divide out content in Z[y] from bp_gn (integer matrix).
    local cg_off = 0;
    local cg_len = 0;
    local i = 0;
    until i > bp_gx {
        bpy_new bp_gy + 1;
        local ro = bpy_res_off;
        local j = 0;
        until j > bp_gy {
            bpy_p[ro + j] = bp_gn[i * (bp_gy + 1) + j + 1];
            j++;
        }
        local rl = bpy_trim_len(ro, bp_gy + 1);
        if rl > 0 {
            if cg_len == 0 {
                bpy_prim ro, rl;
                cg_off = bpy_res_off; cg_len = bpy_res_len;
            } else {
                bpy_gcd cg_off, cg_len, ro, rl;
                cg_off = bpy_res_off; cg_len = bpy_res_len;
            }
        }
        i++;
    }
    if cg_len > 0 and not (cg_len == 1 and bpy_p[cg_off] == 1) {
        local new_gy = bp_gy - (cg_len - 1);
        if new_gy < 0 { new_gy = 0; }
        delete bp_tn;
        local k = 1;
        until k > (bp_gx + 1) * (new_gy + 1) { add 0 to bp_tn; k++; }
        i = 0;
        until i > bp_gx or bp_ok == false {
            bpy_new bp_gy + 1;
            local ro = bpy_res_off;
            local j = 0;
            until j > bp_gy { bpy_p[ro + j] = bp_gn[i * (bp_gy + 1) + j + 1]; j++; }
            local rl = bpy_trim_len(ro, bp_gy + 1);
            if rl > 0 {
                bpy_exact_div ro, rl, cg_off, cg_len;
                if bpy_divok == 0 {
                    bp_ok = false;
                } else {
                    j = 0;
                    until j >= bpy_q_len {
                        bp_tn[i * (new_gy + 1) + j + 1] = bpy_p[bpy_q_off + j];
                        j++;
                    }
                }
            }
            i++;
        }
        if bp_ok {
            bp_gy = new_gy;
            delete bp_gn; delete bp_gd;
            k = 1;
            until k > length(bp_tn) { add bp_tn[k] to bp_gn; add 1 to bp_gd; k++; }
            bp_trim_candidate;
        }
    }
}

proc bp_mul_g_by_bpy off, len {
    local cl = bpy_trim_len($off, $len);
    if cl > 0 and not (cl == 1 and bpy_p[$off] == 1) {
        local new_gy = bp_gy + cl - 1;
        delete bp_tn;
        local k = 1;
        until k > (bp_gx + 1) * (new_gy + 1) { add 0 to bp_tn; k++; }
        local i = 0;
        until i > bp_gx or bp_ok == false {
            bpy_new bp_gy + 1;
            local ro = bpy_res_off;
            local j = 0;
            until j > bp_gy { bpy_p[ro + j] = bp_gn[i * (bp_gy + 1) + j + 1]; j++; }
            local rl = bpy_trim_len(ro, bp_gy + 1);
            if rl > 0 {
                bpy_mul ro, rl, $off, cl;
                if bp_ok {
                    j = 0;
                    until j >= bpy_res_len {
                        bp_tn[i * (new_gy + 1) + j + 1] = bpy_p[bpy_res_off + j];
                        j++;
                    }
                }
            }
            i++;
        }
        if bp_ok {
            bp_gy = new_gy;
            delete bp_gn; delete bp_gd;
            k = 1;
            until k > length(bp_tn) { add bp_tn[k] to bp_gn; add 1 to bp_gd; k++; }
            bp_trim_candidate;
        }
    }
}

proc bp_gcd_q {
    bp_backup_inputs;
    delete bpy_p;
    bp_clear_denoms_one 1;
    bp_clear_denoms_one 2;
    bp_trim_xy 1;
    bp_trim_xy 2;
    if bp_ok == false {
        bp_restore_inputs;
        return 0;
    }
    local a_zero = (bp_ax == 0 and bp_ay == 0 and bp_an[1] == 0);
    local b_zero = (bp_bx == 0 and bp_by == 0 and bp_bn[1] == 0);
    if a_zero and b_zero {
        bp_gx = 0;
        bp_gy = 0;
        delete bp_gn;
        delete bp_gd;
        add 0 to bp_gn;
        add 1 to bp_gd;
        bp_restore_inputs;
        return 0;
    }
    if a_zero or b_zero {
        delete bp_gn;
        delete bp_gd;
        local zi = 1;
        if a_zero {
            bp_gx = bp_bx;
            bp_gy = bp_by;
            until zi > length(bp_bn) {
                add bp_bn[zi] to bp_gn;
                add bp_bd[zi] to bp_gd;
                zi++;
            }
        } else {
            bp_gx = bp_ax;
            bp_gy = bp_ay;
            until zi > length(bp_an) {
                add bp_an[zi] to bp_gn;
                add bp_ad[zi] to bp_gd;
                zi++;
            }
        }
        bp_g_monic;
        bp_restore_inputs;
        return 0;
    }
    # Extract content_x(A) and content_x(B) in Z[y], then divide out to make
    # A and B primitive over Z[y][x].
    local ca_off = 0;
    local ca_len = 0;
    local row = 0;
    until row > bp_ax or bp_ok == false {
        bp_row_to_bpy 1, row;
        if bpy_res_len > 0 {
            if ca_len == 0 {
                bpy_prim bpy_res_off, bpy_res_len;
                ca_off = bpy_res_off; ca_len = bpy_res_len;
            } else {
                bpy_gcd ca_off, ca_len, bpy_res_off, bpy_res_len;
                ca_off = bpy_res_off; ca_len = bpy_res_len;
            }
        }
        row++;
    }
    if bp_ok and ca_len > 0 and not (ca_len == 1 and bpy_p[ca_off] == 1) {
        row = 0;
        until row > bp_ax or bp_ok == false {
            bp_row_to_bpy 1, row;
            if bpy_res_len > 0 {
                bpy_exact_div bpy_res_off, bpy_res_len, ca_off, ca_len;
                if bpy_divok == 0 {
                    bp_ok = false;
                } else {
                    local j = 0;
                    until j > bp_ay {
                        local v = 0;
                        if j < bpy_q_len { v = bpy_p[bpy_q_off + j]; }
                        bp_an[row * (bp_ay + 1) + j + 1] = v;
                        j++;
                    }
                }
            }
            row++;
        }
        bp_trim_xy 1;
    }
    local cb_off = 0;
    local cb_len = 0;
    row = 0;
    until row > bp_bx or bp_ok == false {
        bp_row_to_bpy 2, row;
        if bpy_res_len > 0 {
            if cb_len == 0 {
                bpy_prim bpy_res_off, bpy_res_len;
                cb_off = bpy_res_off; cb_len = bpy_res_len;
            } else {
                bpy_gcd cb_off, cb_len, bpy_res_off, bpy_res_len;
                cb_off = bpy_res_off; cb_len = bpy_res_len;
            }
        }
        row++;
    }
    if bp_ok and cb_len > 0 and not (cb_len == 1 and bpy_p[cb_off] == 1) {
        row = 0;
        until row > bp_bx or bp_ok == false {
            bp_row_to_bpy 2, row;
            if bpy_res_len > 0 {
                bpy_exact_div bpy_res_off, bpy_res_len, cb_off, cb_len;
                if bpy_divok == 0 {
                    bp_ok = false;
                } else {
                    local j = 0;
                    until j > bp_by {
                        local v = 0;
                        if j < bpy_q_len { v = bpy_p[bpy_q_off + j]; }
                        bp_bn[row * (bp_by + 1) + j + 1] = v;
                        j++;
                    }
                }
            }
            row++;
        }
        bp_trim_xy 2;
    }
    if bp_ok == false {
        bp_restore_inputs;
        return 0;
    }
    bpy_gcd ca_off, ca_len, cb_off, cb_len;
    local cg_off = bpy_res_off;
    local cg_len = bpy_res_len;
    if bp_ok == false {
        bp_restore_inputs;
        return 0;
    }
    if bp_ax == 0 or bp_bx == 0 {
        bp_set_g_from_bpy cg_off, cg_len;
        bp_restore_inputs;
        bp_q_div 1;
        if bp_ok { bp_q_div 2; }
        if bp_ok { bp_g_monic; }
        return 0;
    }
    # Gauss-Brown leading coefficient multiplier gamma(y) = gcd(lc_x(A~), lc_x(B~)).
    bp_row_to_bpy 1, bp_ax;
    local la_off = bpy_res_off;
    local la_len = bpy_res_len;
    bp_row_to_bpy 2, bp_bx;
    local lb_off = bpy_res_off;
    local lb_len = bpy_res_len;
    bpy_gcd la_off, la_len, lb_off, lb_len;
    local gamma_off = bpy_res_off;
    local gamma_len = bpy_res_len;
    if bp_ok == false or la_len == 0 or lb_len == 0 or gamma_len == 0 {
        bp_restore_inputs;
        bp_ok = false;
        return 0;
    }
    local min_ay = bp_ay;
    if bp_by < min_ay { min_ay = bp_by; }
    local gamma_deg = gamma_len - 1;
    if gamma_deg < 0 { gamma_deg = 0; }
    bp_dgy = min_ay + gamma_deg;
    local need = bp_ax;
    if bp_bx > need { need = bp_bx; }
    need++;
    bp_save_tilde;
    local crt_m_str = "1";
    local crt_gx = 1000000;
    local crt_gy = 1000000;
    delete bp_crt_vals;
    delete bp_prev_cand;
    local have_prev = 0;
    local small_thresh = 100000;
    local found = 0;
    local triv_one = 0;
    local pi = 1;
    until pi > length(bp_primes) or found == 1 or triv_one == 1 {
        local p = bp_primes[pi];
        local lca_lead = bpy_p[la_off + la_len - 1];
        local lcb_lead = bpy_p[lb_off + lb_len - 1];
        if lca_lead % p != 0 and lcb_lead % p != 0 {
            local mod_ok = 1;
            if bp_ay == 0 and bp_by == 0 {
                delete ug_a; delete ug_b;
                local xi = 0;
                until xi >= need {
                    if xi <= bp_ax { add bp_mod(bp_an[xi + 1], p) to ug_a; } else { add 0 to ug_a; }
                    if xi <= bp_bx { add bp_mod(bp_bn[xi + 1], p) to ug_b; } else { add 0 to ug_b; }
                    xi++;
                }
                ug_gcd_mod need, p;
                local dg = need - 1;
                until dg < 0 or ug_g[dg + 1] != 0 { dg--; }
                if dg == 0 {
                    triv_one = 1;
                    mod_ok = 0;
                } elif dg < 0 {
                    mod_ok = 0;
                } else {
                    local g0 = bp_mod(bpy_p[gamma_off], p);
                    bp_gx = dg;
                    bp_gy = 0;
                    delete bp_gn; delete bp_gd;
                    xi = 0;
                    until xi > dg {
                        add bp_mod(ug_g[xi + 1] * g0, p) to bp_gn;
                        add 1 to bp_gd;
                        xi++;
                    }
                    bp_trim_candidate;
                }
            } else {
                bp_ok = true;
                bp_sample_prime_gb p, need, la_off, la_len, lb_off, lb_len, gamma_off, gamma_len;
                if bp_ok == false {
                    bp_ok = true;
                    mod_ok = 0;
                } elif bp_sdg == 0 {
                    triv_one = 1;
                    mod_ok = 0;
                } else {
                    bp_interpolate need, p;
                    bp_candidate_from_cg p;
                    bp_trim_candidate;
                }
            }
            if mod_ok == 1 and triv_one == 0 {
                local is_smaller = (bp_gx < crt_gx) or (bp_gx == crt_gx and bp_gy < crt_gy);
                local is_equal = (bp_gx == crt_gx and bp_gy == crt_gy);
                if is_smaller {
                    crt_gx = bp_gx;
                    crt_gy = bp_gy;
                    crt_m_str = p & "";
                    have_prev = 0;
                    delete bp_prev_cand;
                    delete bp_crt_vals;
                    local ci = 1;
                    until ci > (crt_gx + 1) * (crt_gy + 1) {
                        add (bp_gn[ci] & "") to bp_crt_vals;
                        ci++;
                    }
                } elif is_equal {
                    local p_str = p & "";
                    bp_bi_modp crt_m_str, p_str;
                    local m_mod_p = bp_bi_modp + 0;
                    bp_inv m_mod_p, p;
                    local inv = bp_inv;
                    local ci = 1;
                    until ci > (crt_gx + 1) * (crt_gy + 1) {
                        bp_bi_modp bp_crt_vals[ci], p_str;
                        local cp = bp_bi_modp + 0;
                        local kk = bp_mod((bp_gn[ci] - cp) * inv, p);
                        bi_mul_str crt_m_str, kk & "";
                        bi_add_str bp_crt_vals[ci], bi_mul_str;
                        bp_crt_vals[ci] = bi_add_str;
                        ci++;
                    }
                    bi_mul_str crt_m_str, p_str;
                    crt_m_str = bi_mul_str;
                }
                if is_smaller or is_equal {
                    bi_div_str crt_m_str, "2";
                    local half_m = bi_div_str;
                    local max_s = MAX_SAFE & "";
                    local min_s = "-" & max_s;
                    delete bp_crt_cand;
                    local fit = 1;
                    local all_small = 1;
                    local ci = 1;
                    local tlen = (crt_gx + 1) * (crt_gy + 1);
                    until ci > tlen or fit == 0 {
                        local vs = bp_crt_vals[ci];
                        if bi_cmp_str(vs, half_m) > 0 {
                            bi_sub_str vs, crt_m_str;
                            vs = bi_sub_str;
                        }
                        if bi_cmp_str(vs, max_s) > 0 or bi_cmp_str(vs, min_s) < 0 {
                            fit = 0;
                        } else {
                            local vnum = vs + 0;
                            if abs(vnum) > small_thresh { all_small = 0; }
                            add vnum to bp_crt_cand;
                        }
                        ci++;
                    }
                    local stable = 0;
                    if fit == 1 {
                        if have_prev == 1 and length(bp_prev_cand) == tlen {
                            stable = 1;
                            ci = 1;
                            until ci > tlen or stable == 0 {
                                if bp_prev_cand[ci] != bp_crt_cand[ci] { stable = 0; }
                                ci++;
                            }
                        } elif is_smaller and all_small == 1 {
                            stable = 1;
                        } elif pi == length(bp_primes) {
                            stable = 1;
                        }
                        delete bp_prev_cand;
                        ci = 1;
                        until ci > tlen { add bp_crt_cand[ci] to bp_prev_cand; ci++; }
                        have_prev = 1;
                    }
                    if fit == 1 and stable == 1 {
                        bp_gx = crt_gx;
                        bp_gy = crt_gy;
                        delete bp_gn; delete bp_gd;
                        ci = 1;
                        until ci > tlen { add bp_crt_cand[ci] to bp_gn; add 1 to bp_gd; ci++; }
                        bp_ok = true;
                        bp_strip_g_content_x;
                        if bp_ok { bp_mul_g_by_bpy cg_off, cg_len; }
                        if bp_ok {
                            bp_restore_inputs;
                            bp_q_div 1;
                            if bp_ok { bp_q_div 2; }
                            if bp_ok and err == "" {
                                bp_g_monic;
                                if bp_ok and err == "" { found = 1; }
                            }
                            if found == 0 {
                                err = "";
                                bp_restore_tilde;
                            }
                        } else {
                            err = "";
                        }
                        bp_ok = true;
                    }
                }
            }
        }
        pi++;
    }
    if triv_one == 1 {
        bp_ok = true;
        bp_set_g_from_bpy cg_off, cg_len;
        bp_restore_inputs;
        bp_q_div 1;
        if bp_ok { bp_q_div 2; }
        if bp_ok { bp_g_monic; }
    } elif found == 0 {
        bp_restore_inputs;
        bp_ok = false;
    }
}

proc bp_h_to_a {
    delete bp_an;
    delete bp_ad;
    local i = 1;
    until i > length(bp_hn) {
        add bp_hn[i] to bp_an;
        add bp_hd[i] to bp_ad;
        i++;
    }
    bp_ax = bp_hx;
    bp_ay = bp_hy;
}

# ---------- fraction cancellation ----------

list frac_facs;
list frac_num;
list frac_den;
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
