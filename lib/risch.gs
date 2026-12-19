# Risch-style rational and transcendental integration engine:
#   1. Hermite-Ostrogradsky reduction (Yun square-free decomposition + Bezout)
#   2. Rothstein-Trager algebraic/logarithmic part (rational + quadratic Q[t] gcd
#      + Lazard-Rioboo-Trager real arctan/ln conversion + Cardano cubic fallback)
#   3. Parallel Risch-Norman integrator for <= 3-layer {exp, ln, tan} towers
#      with bounded multivariate ansatz (<= 36 unknowns) and exact Q RREF solve.

# =========================================================================
# 1. EXACT RATIONAL UNIVARIATE POLYNOMIAL & LINEAR SYSTEM HELPERS
# =========================================================================

var rn_uqn = 0;

proc rn_up_deriv id {
    local d = upoly_deg($id);
    if d <= 0 {
        upoly_new 1;
        rn_up_deriv = upoly_new;
        return 0;
    }
    upoly_new d;
    local r = upoly_new;
    local i = 1;
    until i > d {
        local cn = up_n($id, i);
        local cd = up_d($id, i);
        rat_mul cn, cd, i, 1;
        if rok == false {
            poly_ok = false;
            up_set r, i - 1, 0, 1;
        } else {
            up_set r, i - 1, rn, rd;
        }
        i++;
    }
    upoly_trim r;
    rn_up_deriv = r;
}

proc rn_up_add a, b, sa, sb {
    local da = upoly_deg($a);
    local db = upoly_deg($b);
    local md = da;
    if db > md { md = db; }
    upoly_new md + 1;
    local r = upoly_new;
    local i = 0;
    until i > md {
        local an = 0; local ad = 1;
        local bn = 0; local bd = 1;
        if i <= da { an = up_n($a, i) * $sa; ad = up_d($a, i); }
        if i <= db { bn = up_n($b, i) * $sb; bd = up_d($b, i); }
        rat_add an, ad, bn, bd;
        if rok == false { poly_ok = false; up_set r, i, 0, 1; }
        else { up_set r, i, rn, rd; }
        i++;
    }
    upoly_trim r;
    rn_up_add = r;
}

proc rn_up_mul a, b {
    if upoly_is_zero($a) or upoly_is_zero($b) {
        upoly_new 1;
        rn_up_mul = upoly_new;
        return 0;
    }
    local da = upoly_deg($a);
    local db = upoly_deg($b);
    upoly_new da + db + 1;
    local r = upoly_new;
    local i = 0;
    until i > da {
        local an = up_n($a, i);
        local ad = up_d($a, i);
        if an != 0 {
            local j = 0;
            until j > db {
                local bn = up_n($b, j);
                local bd = up_d($b, j);
                if bn != 0 {
                    rat_mul an, ad, bn, bd;
                    if rok == false { poly_ok = false; }
                    else {
                        local tn = rn; local td = rd;
                        rat_add up_n(r, i + j), up_d(r, i + j), tn, td;
                        if rok == false { poly_ok = false; }
                        else { up_set r, i + j, rn, rd; }
                    }
                }
                j++;
            }
        }
        i++;
    }
    upoly_trim r;
    rn_up_mul = r;
}

var rn_xgcd_g = 0;
var rn_xgcd_u = 0;
var rn_xgcd_v = 0;
var rn_tmp_q = 0;
var rn_tmp_k = 0;

# =========================================================================
# 2. HERMITE-OSTROGRADSKY & ROTHSTEIN-TRAGER FOR Q(x)
# =========================================================================

list rn_sf_id;
list rn_sf_mult;

# Shared exact rational matrix solver:
#   want_det == 1: computes det(nrows x nrows) in rn/rd, returns 1 on ok, 0 on overflow.
#   want_det == 0: RREF solve of nrows x ncols system -> rn_sol_n/d, returns 1 if consistent.
func rn_gauss(nrows, ncols, want_det) {
    if $want_det == 1 {
        local dim = $nrows;
        local detn = 1;
        local detd = 1;
        local k = 0;
        until k >= dim {
            local piv = k;
            until piv >= dim or rn_mat_n[piv * dim + k + 1] != 0 { piv++; }
            if piv >= dim { rn = 0; rd = 1; rok = true; return 1; }
            if piv != k {
                local c = k;
                until c >= dim {
                    local i1 = k * dim + c + 1;
                    local i2 = piv * dim + c + 1;
                    local tn2 = rn_mat_n[i1]; local td2 = rn_mat_d[i1];
                    rn_mat_n[i1] = rn_mat_n[i2]; rn_mat_d[i1] = rn_mat_d[i2];
                    rn_mat_n[i2] = tn2; rn_mat_d[i2] = td2;
                    c++;
                }
                detn = 0 - detn;
            }
            local pn = rn_mat_n[k * dim + k + 1];
            local pd = rn_mat_d[k * dim + k + 1];
            rat_mul detn, detd, pn, pd;
            if rok == false { return 0; }
            detn = rn; detd = rd;
            local row = k + 1;
            until row >= dim {
                local an = rn_mat_n[row * dim + k + 1];
                if an != 0 {
                    rat_div an, rn_mat_d[row * dim + k + 1], pn, pd;
                    if rok == false { return 0; }
                    local fn = rn; local fd = rd;
                    local col = k + 1;
                    until col >= dim {
                        local rkn = rn_mat_n[k * dim + col + 1];
                        if rkn != 0 {
                            rat_mul fn, fd, rkn, rn_mat_d[k * dim + col + 1];
                            if rok == false { return 0; }
                            local ridx = row * dim + col + 1;
                            rat_add rn_mat_n[ridx], rn_mat_d[ridx], 0 - rn, rd;
                            if rok == false { return 0; }
                            rn_mat_n[ridx] = rn; rn_mat_d[ridx] = rd;
                        }
                        col++;
                    }
                }
                row++;
            }
            k++;
        }
        rn = detn; rd = detd; rok = true;
        return 1;
    }
    local pr = 1;
    local c = 1;
    until c > $ncols or pr > $nrows {
        local piv = pr;
        until piv > $nrows or rn_mat_n[(piv - 1) * $ncols + c] != 0 { piv++; }
        if piv <= $nrows {
            if piv != pr {
                local jj = c;
                until jj > $ncols {
                    local i1 = (pr - 1) * $ncols + jj; local i2 = (piv - 1) * $ncols + jj;
                    local tn = rn_mat_n[i1]; local td = rn_mat_d[i1];
                    rn_mat_n[i1] = rn_mat_n[i2]; rn_mat_d[i1] = rn_mat_d[i2];
                    rn_mat_n[i2] = tn; rn_mat_d[i2] = td;
                    jj++;
                }
                local tn2 = rn_rhs_n[pr]; local td2 = rn_rhs_d[pr];
                rn_rhs_n[pr] = rn_rhs_n[piv]; rn_rhs_d[pr] = rn_rhs_d[piv];
                rn_rhs_n[piv] = tn2; rn_rhs_d[piv] = td2;
            }
            local pn = rn_mat_n[(pr - 1) * $ncols + c];
            local pd = rn_mat_d[(pr - 1) * $ncols + c];
            local jj = c;
            until jj > $ncols {
                local idx = (pr - 1) * $ncols + jj;
                if rn_mat_n[idx] != 0 {
                    rat_div rn_mat_n[idx], rn_mat_d[idx], pn, pd;
                    if rok == false { return 0; }
                    rn_mat_n[idx] = rn; rn_mat_d[idx] = rd;
                }
                jj++;
            }
            if rn_rhs_n[pr] != 0 {
                rat_div rn_rhs_n[pr], rn_rhs_d[pr], pn, pd;
                if rok == false { return 0; }
                rn_rhs_n[pr] = rn; rn_rhs_d[pr] = rd;
            }
            local row = 1;
            until row > $nrows {
                if row != pr and rn_mat_n[(row - 1) * $ncols + c] != 0 {
                    local fn = rn_mat_n[(row - 1) * $ncols + c];
                    local fd = rn_mat_d[(row - 1) * $ncols + c];
                    jj = c;
                    until jj > $ncols {
                        local pval_n = rn_mat_n[(pr - 1) * $ncols + jj];
                        if pval_n != 0 {
                            rat_mul fn, fd, pval_n, rn_mat_d[(pr - 1) * $ncols + jj];
                            if rok == false { return 0; }
                            local ridx = (row - 1) * $ncols + jj;
                            rat_add rn_mat_n[ridx], rn_mat_d[ridx], 0 - rn, rd;
                            if rok == false { return 0; }
                            rn_mat_n[ridx] = rn; rn_mat_d[ridx] = rd;
                        }
                        jj++;
                    }
                    if rn_rhs_n[pr] != 0 {
                        rat_mul fn, fd, rn_rhs_n[pr], rn_rhs_d[pr];
                        if rok == false { return 0; }
                        rat_add rn_rhs_n[row], rn_rhs_d[row], 0 - rn, rd;
                        if rok == false { return 0; }
                        rn_rhs_n[row] = rn; rn_rhs_d[row] = rd;
                    }
                }
                row++;
            }
            pr++;
        }
        c++;
    }
    local rk = pr;
    until rk > $nrows {
        if rn_rhs_n[rk] != 0 { return 0; }
        rk++;
    }
    delete rn_sol_n; delete rn_sol_d;
    local j = 1; until j > $ncols { add 0 to rn_sol_n; add 1 to rn_sol_d; j++; }
    local rr = 1;
    until rr >= pr {
        local pc = 1;
        until pc > $ncols or rn_mat_n[(rr - 1) * $ncols + pc] != 0 { pc++; }
        if pc <= $ncols {
            rn_sol_n[pc] = rn_rhs_n[rr];
            rn_sol_d[pc] = rn_rhs_d[rr];
        }
        rr++;
    }
    return 1;
}

# Storage for quadratic extension Q[t]/(t^2 + pt + q) Euclidean GCD (driven by lang/integrate.sl).
list rn_q0n; list rn_q1n;
list rn_ra0n; list rn_ra1n;
list rn_rb0n; list rn_rb1n;
var rn_qp_n = 0; var rn_qq_n = 0;
var rn_t0n = 0; var rn_t1n = 0;
var rn_qmod_g0 = 0;
var rn_qmod_g1 = 0;

list rn_sv_hn; list rn_sv_hd;
list rn_sv_sn; list rn_sv_sd;
var rn_cur_h = 0;
var rn_cur_s = 0;
var rn_cur_sp = 0;
var rn_rat_out = 0;

proc rn_save_hs h_id, s_id {
    delete rn_sv_hn; delete rn_sv_hd;
    delete rn_sv_sn; delete rn_sv_sd;
    local dh = upoly_deg($h_id);
    local i = 0;
    until i > dh {
        add up_n($h_id, i) to rn_sv_hn;
        add up_d($h_id, i) to rn_sv_hd;
        i++;
    }
    local ds = upoly_deg($s_id);
    i = 0;
    until i > ds {
        add up_n($s_id, i) to rn_sv_sn;
        add up_d($s_id, i) to rn_sv_sd;
        i++;
    }
}

proc rn_restore_hs {
    poly_reset;
    local nh = length(rn_sv_hn);
    upoly_new nh;
    rn_cur_h = upoly_new;
    local i = 0;
    until i >= nh {
        up_set rn_cur_h, i, rn_sv_hn[i + 1], rn_sv_hd[i + 1];
        i++;
    }
    upoly_trim rn_cur_h;
    local ns = length(rn_sv_sn);
    upoly_new ns;
    rn_cur_s = upoly_new;
    i = 0;
    until i >= ns {
        up_set rn_cur_s, i, rn_sv_sn[i + 1], rn_sv_sd[i + 1];
        i++;
    }
    upoly_trim rn_cur_s;
    rn_up_deriv rn_cur_s;
    rn_cur_sp = rn_up_deriv;
}

# =========================================================================
# 3. PARALLEL RISCH-NORMAN FOR <= 3-LAYER {exp, ln, tan} TOWERS
# =========================================================================

# Tower elements t_1..t_L (L <= 3); t_0 = x (v).
# rnt_kind[k]: 1=exp(u), 2=ln(u), 3=tan(u)
list rnt_kind;
list rnt_node;
list rnt_sig;
list rnt_arg;

# Compact sparse polynomial pool in vars (t_0, t_1, t_2, t_3):
# monomial exponent tuple packed as e0 + 256*e1 + 65536*e2 + 16777216*e3.
list rmp_start;
list rmp_len;
list rmt_k;
list rmt_n;
list rmt_d;

list rmp_ak; list rmp_an; list rmp_ad;
list rmp_bk; list rmp_bn; list rmp_bd;

var rn_can_n = 0;
var rn_can_d = 0;

proc rmp_reset {
    delete rmp_start;
    delete rmp_len;
    delete rmt_k;
    delete rmt_n;
    delete rmt_d;
}

func rmp_new_zero() {
    add length(rmt_k) + 1 to rmp_start;
    add 0 to rmp_len;
    return length(rmp_start);
}

func rmp_new_const(cn, cd) {
    if $cn == 0 { return rmp_new_zero(); }
    rat_norm $cn, $cd;
    add length(rmt_k) + 1 to rmp_start;
    add 1 to rmp_len;
    add 0 to rmt_k;
    add rn to rmt_n;
    add rd to rmt_d;
    return length(rmp_start);
}

func rmp_new_var(idx) {
    local code = 1;
    local k = 0;
    until k >= $idx { code = code * 256; k++; }
    add length(rmt_k) + 1 to rmp_start;
    add 1 to rmp_len;
    add code to rmt_k;
    add 1 to rmt_n;
    add 1 to rmt_d;
    return length(rmp_start);
}

func rmp_mono_coeff(mk, cn, cd) {
    if $cn == 0 { return rmp_new_zero(); }
    rat_norm $cn, $cd;
    add length(rmt_k) + 1 to rmp_start;
    add 1 to rmp_len;
    add $mk to rmt_k;
    add rn to rmt_n;
    add rd to rmt_d;
    return length(rmp_start);
}

func rmp_is_zero(id) {
    if $id == 0 { return 1; }
    if rmp_len[$id] == 0 { return 1; }
    return 0;
}

func rmp_is_one(id) {
    if $id == 0 or rmp_len[$id] != 1 { return 0; }
    local s = rmp_start[$id];
    if rmt_k[s] == 0 and rmt_n[s] == 1 and rmt_d[s] == 1 { return 1; }
    return 0;
}

func rmp_key_var_deg(code, idx) {
    local c = $code;
    local k = 0;
    until k >= $idx { c = floor(c / 256); k++; }
    return c % 256;
}

func rmp_max_deg(id, idx) {
    local md = -1;
    local s = rmp_start[$id];
    local plen = rmp_len[$id];
    local i = 0;
    until i >= plen {
        local d = rmp_key_var_deg(rmt_k[s + i], $idx);
        if d > md { md = d; }
        i++;
    }
    return md;
}

func rmp_min_deg(id, idx) {
    local plen = rmp_len[$id];
    if plen == 0 { return 0; }
    local md = 999;
    local s = rmp_start[$id];
    local i = 0;
    until i >= plen {
        local d = rmp_key_var_deg(rmt_k[s + i], $idx);
        if d < md { md = d; }
        i++;
    }
    if md == 999 { return 0; }
    return md;
}

func rmp_pack(e0, e1, e2, e3) {
    return $e0 + 256 * $e1 + 65536 * $e2 + 16777216 * $e3;
}

func rmp_add(a, b, sb) {
    local sa = rmp_start[$a]; local la = rmp_len[$a];
    local sbp = rmp_start[$b]; local lb = rmp_len[$b];
    if la == 0 and lb == 0 { return rmp_new_zero(); }
    local out_s = length(rmt_k) + 1;
    local ia = 0; local ib = 0;
    local ok = true;
    until (ia >= la and ib >= lb) or ok == false {
        local ak = 0; local bk = 0;
        if ia < la { ak = rmt_k[sa + ia]; }
        if ib < lb { bk = rmt_k[sbp + ib]; }
        if ia < la and (ib >= lb or ak < bk) {
            add ak to rmt_k; add rmt_n[sa + ia] to rmt_n; add rmt_d[sa + ia] to rmt_d;
            ia++;
        } elif ib < lb and (ia >= la or bk < ak) {
            add bk to rmt_k; add (rmt_n[sbp + ib] * $sb) to rmt_n; add rmt_d[sbp + ib] to rmt_d;
            ib++;
        } else {
            rat_add rmt_n[sa + ia], rmt_d[sa + ia], rmt_n[sbp + ib] * $sb, rmt_d[sbp + ib];
            if rok == false { ok = false; }
            elif rn != 0 {
                add ak to rmt_k; add rn to rmt_n; add rd to rmt_d;
            }
            ia++; ib++;
        }
    }
    if ok == false or length(rmt_k) - out_s + 1 > 300 {
        poly_ok = false;
        return 0;
    }
    add out_s to rmp_start;
    add (length(rmt_k) - out_s + 1) to rmp_len;
    return length(rmp_start);
}

func rmp_mul(a, b) {
    local la = rmp_len[$a];
    local lb = rmp_len[$b];
    if la == 0 or lb == 0 { return rmp_new_zero(); }
    if rmp_is_one($a) == 1 { return $b; }
    if rmp_is_one($b) == 1 { return $a; }
    local sa = rmp_start[$a];
    local sb = rmp_start[$b];
    delete rmp_ak; delete rmp_an; delete rmp_ad;
    local ia = 0;
    until ia >= la {
        local ib = 0;
        local e0a = rmp_key_var_deg(rmt_k[sa + ia], 0);
        local e1a = rmp_key_var_deg(rmt_k[sa + ia], 1);
        local e2a = rmp_key_var_deg(rmt_k[sa + ia], 2);
        local e3a = rmp_key_var_deg(rmt_k[sa + ia], 3);
        until ib >= lb {
            local e0 = e0a + rmp_key_var_deg(rmt_k[sb + ib], 0);
            local e1 = e1a + rmp_key_var_deg(rmt_k[sb + ib], 1);
            local e2 = e2a + rmp_key_var_deg(rmt_k[sb + ib], 2);
            local e3 = e3a + rmp_key_var_deg(rmt_k[sb + ib], 3);
            if e0 > 200 or e1 > 200 or e2 > 200 or e3 > 200 {
                poly_ok = false; return 0;
            }
            rat_mul rmt_n[sa + ia], rmt_d[sa + ia], rmt_n[sb + ib], rmt_d[sb + ib];
            if rok == false { poly_ok = false; return 0; }
            if rn != 0 {
                add rmp_pack(e0, e1, e2, e3) to rmp_ak;
                add rn to rmp_an;
                add rd to rmp_ad;
            }
            ib++;
        }
        ia++;
    }
    if length(rmp_ak) > 400 { poly_ok = false; return 0; }
    # Sort terms by packed key ascending and merge
    local n = length(rmp_ak);
    local i = 2;
    until i > n {
        local kk = rmp_ak[i]; local kn = rmp_an[i]; local kd = rmp_ad[i];
        local j = i;
        until j <= 1 or rmp_ak[j - 1] <= kk {
            rmp_ak[j] = rmp_ak[j - 1]; rmp_an[j] = rmp_an[j - 1]; rmp_ad[j] = rmp_ad[j - 1];
            j--;
        }
        rmp_ak[j] = kk; rmp_an[j] = kn; rmp_ad[j] = kd;
        i++;
    }
    local out_s = length(rmt_k) + 1;
    i = 1;
    until i > n {
        local cur_k = rmp_ak[i];
        local cur_n = rmp_an[i];
        local cur_d = rmp_ad[i];
        local j = i + 1;
        until j > n or rmp_ak[j] != cur_k {
            rat_add cur_n, cur_d, rmp_an[j], rmp_ad[j];
            if rok == false { poly_ok = false; return 0; }
            cur_n = rn; cur_d = rd;
            j++;
        }
        if cur_n != 0 {
            add cur_k to rmt_k; add cur_n to rmt_n; add cur_d to rmt_d;
        }
        i = j;
    }
    add out_s to rmp_start;
    add (length(rmt_k) - out_s + 1) to rmp_len;
    return length(rmp_start);
}

func rmp_pow(a, e) {
    if $e == 0 { return rmp_new_const(1, 1); }
    if $e == 1 { return $a; }
    local res = rmp_new_const(1, 1);
    local base = $a;
    local p = $e;
    until p == 0 {
        if p % 2 == 1 {
            res = rmp_mul(res, base);
            if res == 0 or poly_ok == false { return 0; }
        }
        p = floor(p / 2);
        if p > 0 {
            base = rmp_mul(base, base);
            if base == 0 or poly_ok == false { return 0; }
        }
    }
    return res;
}

# Divide poly a by monomial key mk (assuming every term is divisible by mk)
func rmp_div_mono(a, mk) {
    if $mk == 0 or rmp_is_zero($a) == 1 { return $a; }
    local out_s = length(rmt_k) + 1;
    local s = rmp_start[$a];
    local plen = rmp_len[$a];
    local i = 0;
    until i >= plen {
        add (rmt_k[s + i] - $mk) to rmt_k;
        add rmt_n[s + i] to rmt_n;
        add rmt_d[s + i] to rmt_d;
        i++;
    }
    add out_s to rmp_start;
    add plen to rmp_len;
    return length(rmp_start);
}

func rmp_mul_mono(a, mk, cn, cd) {
    if $cn == 0 or rmp_is_zero($a) == 1 { return rmp_new_zero(); }
    local m = rmp_new_const($cn, $cd);
    rmt_k[rmp_start[m]] = $mk;
    return rmp_mul($a, m);
}

# -------------------------------------------------------------------------
# Exact rational-function support for the tower polynomial pool.
# The rmp pool is multivariate over Q.  GCD/exact division is delegated to
# the existing sparse multivariate polynomial module (lib/poly.gs) so there
# is one tested Euclidean engine instead of a second ad-hoc one.
# -------------------------------------------------------------------------

proc rmp_mp_reset {
    poly_mv_reset;
    pv_add "rnt0";
    pv_add "rnt1";
    pv_add "rnt2";
    pv_add "rnt3";
    delete poly_mono_exp;
    add 0 to poly_mono_exp;
    add 0 to poly_mono_exp;
    add 0 to poly_mono_exp;
    add 0 to poly_mono_exp;
    poly_ok = true;
}

func rmp_to_mp(p) {
    poly_new;
    local pid = poly_new;
    local s = rmp_start[$p];
    local plen = rmp_len[$p];
    local i = 0;
    until i >= plen {
        local k = rmt_k[s + i];
        poly_mono_exp[1] = rmp_key_var_deg(k, 0);
        poly_mono_exp[2] = rmp_key_var_deg(k, 1);
        poly_mono_exp[3] = rmp_key_var_deg(k, 2);
        poly_mono_exp[4] = rmp_key_var_deg(k, 3);
        poly_add_mono pid, rmt_n[s + i], rmt_d[s + i];
        if poly_ok == false { return 0; }
        i++;
    }
    return pid;
}

func rmp_from_mp(pid) {
    local acc = rmp_new_zero();
    local t = 1;
    until t > pt_count {
        if pt_poly[t] == $pid and pt_n[t] != 0 {
            local k = 0;
            local pw = 1;
            local v = 1;
            until v > 4 {
                k = k + pt_exp[(t - 1) * 4 + v] * pw;
                pw = pw * 256;
                v++;
            }
            add length(rmt_k) + 1 to rmp_start;
            add 1 to rmp_len;
            add k to rmt_k;
            add pt_n[t] to rmt_n;
            add pt_d[t] to rmt_d;
            local term = length(rmp_start);
            acc = rmp_add(acc, term, 1);
            if acc == 0 or poly_ok == false { return 0; }
        }
        t++;
    }
    return acc;
}

func rmp_gcd_poly(a, b) {
    if $a == 0 or $b == 0 { return 0; }
    if rmp_is_zero($a) == 1 { return $b; }
    if rmp_is_zero($b) == 1 { return $a; }
    rmp_mp_reset;
    local pa = rmp_to_mp($a);
    if pa == 0 or poly_ok == false { return 0; }
    local pb = rmp_to_mp($b);
    if pb == 0 or poly_ok == false { return 0; }
    poly_gcd pa, pb;
    local g = poly_gcd;
    if g == 0 or poly_ok == false { return 0; }
    return rmp_from_mp(g);
}

func rmp_exact_div_poly(a, b) {
    if $a == 0 or $b == 0 { return 0; }
    if rmp_is_zero($b) == 1 { return 0; }
    if rmp_is_zero($a) == 1 { return rmp_new_zero(); }
    rmp_mp_reset;
    local pa = rmp_to_mp($a);
    if pa == 0 or poly_ok == false { return 0; }
    local pb = rmp_to_mp($b);
    if pb == 0 or poly_ok == false { return 0; }
    poly_div_exact pa, pb;
    local q = poly_div_exact;
    if pdiv_ok == false or q == 0 or poly_ok == false { return 0; }
    return rmp_from_mp(q);
}

func rnt_is_e(n) {
    if $n == 0 { return false; }
    if nd_kind[$n] == K.E { return true; }
    if nd_kind[$n] == K.Var and nd_txt[$n] == "e" { return true; }
    return false;
}

func rnt_find_kernel(n) {
    local k = nd_kind[$n];
    local ktype = 0;
    local u = 0;
    if k == K.Exp { ktype = 1; u = nd_a[$n]; }
    elif k == K.PowE and rnt_is_e(nd_a[$n]) { ktype = 1; u = nd_b[$n]; }
    elif k == K.Ln { ktype = 2; u = nd_a[$n]; }
    elif k == K.Tan { ktype = 3; u = nd_a[$n]; }
    if ktype == 0 { return 0; }
    local sig = (ktype & ":") & nd_sig[u];
    local j = 1;
    until j > length(rnt_sig) {
        if rnt_sig[j] == sig { return j; }
        j++;
    }
    return 0;
}

var rne_out_n = 0;
var rne_out_d = 0;
list rnt_dt_n;
list rnt_dt_d;
var rn_d_out_n = 0;
var rn_d_out_d = 0;

# Partial derivative of polynomial P w.r.t. var idx in 0..L
func rmp_partial(p, idx) {
    if rmp_is_zero($p) == 1 { return rmp_new_zero(); }
    local mul_step = 1;
    local k = 0;
    until k >= $idx { mul_step = mul_step * 256; k++; }
    local out_s = length(rmt_k) + 1;
    local s = rmp_start[$p];
    local plen = rmp_len[$p];
    local i = 0;
    until i >= plen {
        local d = rmp_key_var_deg(rmt_k[s + i], $idx);
        if d > 0 {
            rat_mul rmt_n[s + i], rmt_d[s + i], d, 1;
            if rok == false { poly_ok = false; return 0; }
            if rn != 0 {
                add (rmt_k[s + i] - mul_step) to rmt_k;
                add rn to rmt_n;
                add rd to rmt_d;
            }
        }
        i++;
    }
    add out_s to rmp_start;
    add (length(rmt_k) - out_s + 1) to rmp_len;
    return length(rmp_start);
}

list rn_ans_mk;
list rn_col_n; list rn_col_d;
list rn_row_keys;
list rn_mat_n; list rn_mat_d;
list rn_rhs_n; list rn_rhs_d;
list rn_sol_n; list rn_sol_d;

func rn_add_row_key(kk) {
    local i = 1;
    until i > length(rn_row_keys) {
        if rn_row_keys[i] == $kk { return i; }
        i++;
    }
    add $kk to rn_row_keys;
    return length(rn_row_keys);
}

var rn_f_num = 0;
var rn_f_den = 0;
var im_ca_slot = 0;

# Multiplexed native bridge for lang/integrate.sl (always keeps err == "" on return).
func risch_op(op, a, b, c) {
    local res = 0;
    if $op == 1 {
        if $c == 1 { poly_reset; }
        err = "";
        local ok = solve_prep_single($a, $b);
        if ok != 0 and err == "" { res = 1; }
    } elif $op == 2 {
        if nd_kind[$a] == K.Cmp {
            mk_cmp $b, $c, nd_num[$a];
            res = mk_cmp;
        } else {
            mk_genfunc nd_txt[$a], $b;
            res = mk_genfunc;
        }
    } elif $op == 5 {
        res = ir_load_poly($a, $b, $c);
    } elif $op == 6 {
        if $a == 1 {
            if $b < 0 { res = ir_pdeg; } else { res = ir_pn[$b + 1]; }
        } else {
            if $b < 0 { res = ir_qdeg; } else { res = ir_qn[$b + 1]; }
        }
    } elif $op == 7 {
        res = ild_has_var($a, $b);
    } elif $op == 9 {
        if $a == 0 { res = irr_part_ast; }
        elif $a == 1 { res = length(irr_fac); }
        elif $a == 2 { res = irr_fac[$b]; }
        elif $a == 3 { res = irr_fmult[$b]; }
        elif $a == 4 { res = irr_fdeg[$b]; }
        elif $a == 5 { res = irr_fb[$b]; }
        elif $a == 6 { res = irr_fc[$b]; }
        elif $a == 7 { res = irr_soln[$b]; }
    } elif $op == 10 {
        if $b == -1 { res = upoly_deg($a); }
        elif $b == -2 { if upoly_is_zero($a) { res = 1; } }
        else { mk_num up_n($a, $b), up_d($a, $b); res = mk_num; }
    } elif $op == 11 {
        rn_skip_simp = $a;
    } elif $op == 12 {
        rn_save_hs $a, $b;
        res = 1;
    } elif $op == 13 {
        if $a == 0 { rn_restore_hs; res = 1; }
        elif $a == 1 { res = rn_cur_h; }
        elif $a == 2 { res = rn_cur_s; }
        elif $a == 3 { res = rn_cur_sp; }
        elif $a == 5 { res = rn_qmod_g0; }
        elif $a == 6 { res = rn_qmod_g1; }
        elif $a == 7 { res = rn_rat_out; }
    } elif $op == 14 {
        rn_restore_hs;
        local t0sp = irr_up_scale(rn_cur_sp, nd_num[$a], nd_den[$a]);
        rn_up_add rn_cur_h, t0sp, 1, -1;
        upoly_gcd rn_cur_s, rn_up_add;
        if poly_ok and upoly_deg(upoly_gcd) >= 1 { res = upoly_gcd; }
    } elif $op == 15 {
        if $a == 1 { delete rn_ra0n; delete rn_ra1n; delete rn_rb0n; delete rn_rb1n; res = 1; }
        elif $a == 2 { add $b to rn_ra0n; add $c to rn_ra1n; res = 1; }
        elif $a == 3 { add $b to rn_rb0n; add $c to rn_rb1n; res = 1; }
        elif $a == 4 { if $b == 1 { res = length(rn_ra0n); } else { res = length(rn_rb0n); } }
        elif $a == 5 {
            if $b == 1 { res = rn_ra0n[$c]; }
            elif $b == 2 { res = rn_ra1n[$c]; }
            elif $b == 3 { res = rn_rb0n[$c]; }
            else { res = rn_rb1n[$c]; }
        } elif $a == 6 { rn_ra0n[$b] = $c; res = 1; }
        elif $a == 7 { rn_ra1n[$b] = $c; res = 1; }
        elif $a == 8 {
            delete rn_q0n; delete rn_q1n;
            local kk = 1; until kk > length(rn_ra0n) { add rn_ra0n[kk] to rn_q0n; add rn_ra1n[kk] to rn_q1n; kk++; }
            delete rn_ra0n; delete rn_ra1n;
            kk = 1; until kk > length(rn_rb0n) { add rn_rb0n[kk] to rn_ra0n; add rn_rb1n[kk] to rn_ra1n; kk++; }
            delete rn_rb0n; delete rn_rb1n;
            kk = 1; until kk > length(rn_q0n) { add rn_q0n[kk] to rn_rb0n; add rn_q1n[kk] to rn_rb1n; kk++; }
            res = 1;
        } elif $a == 9 { rn_qmod_g0 = $b; rn_qmod_g1 = $c; res = 1; }
        elif $a == 10 { rn_qp_n = $b; rn_qq_n = $c; res = 1; }
        elif $a == 11 { if $b == 1 { res = rn_qp_n; } else { res = rn_qq_n; } }
        elif $a == 12 { rn_t0n = $b; rn_t1n = $c; res = 1; }
        else { if $b == 1 { res = rn_t0n; } else { res = rn_t1n; } }
    } elif $op == 19 {
        if $a == 1 { res = rnt_kind[$b]; }
        elif $a == 2 { res = rnt_node[$b]; }
        elif $a == 3 { res = length(rn_ans_mk); }
        elif $a == 4 { res = rn_ans_mk[$b]; }
        elif $a == 5 {
            if rn_sol_n[$b] != 0 { mk_num rn_sol_n[$b], rn_sol_d[$b]; res = mk_num; }
        } elif $a == 6 {
            res = rmp_key_var_deg($b, $c);
        } elif $a == 7 {
            local acc7 = rmp_new_zero();
            local jj7 = 1;
            until jj7 > length(rn_ans_mk) {
                if rn_sol_n[jj7] != 0 {
                    local mm7 = rmp_mono_coeff(rn_ans_mk[jj7], rn_sol_n[jj7], rn_sol_d[jj7]);
                    acc7 = rmp_add(acc7, mm7, 1);
                    if acc7 == 0 { res = 0; jj7 = length(rn_ans_mk) + 2; }
                }
                jj7 = jj7 + 1;
            }
            if acc7 != 0 { res = acc7; }
        }
    } elif $op == 20 {
        if $a == 1 { im_ca_slot = $b; res = $b; }
        elif $a == 2 {
            if im_ca_slot != 0 { res = im_ca_slot; } else { mk_num 1, 1; res = mk_num; }
        } elif $a == 3 { res = im_ca_slot; }
    } elif $op == 22 {
        if norm_ident($a) == norm_ident($b) { res = 1; }
    } elif $op == 23 {
        if $b != 0 and $c != 0 and nd_kind[$b] == K.Num and nd_kind[$c] == K.Num {
            if $a == 1 { rat_add nd_num[$b], nd_den[$b], nd_num[$c], nd_den[$c]; }
            elif $a == 2 { rat_add nd_num[$b], nd_den[$b], 0 - nd_num[$c], nd_den[$c]; }
            elif $a == 3 { rat_mul nd_num[$b], nd_den[$b], nd_num[$c], nd_den[$c]; }
            elif $a == 4 { rat_div nd_num[$b], nd_den[$b], nd_num[$c], nd_den[$c]; }
            if rok and err == "" { mk_num rn, rd; res = mk_num; }
        }
    } elif $op == 24 {
        if $a == 1 { mk_pow $b, $c; if err == "" { res = mk_pow; } }
        elif $a == 2 { mk_pow_expr $b, $c; if err == "" { res = mk_pow_expr; } }
        elif $a == 3 { mk_mul $b, $c; if err == "" { res = mk_mul; } }
        elif $a == 4 { mk_add $b, $c; if err == "" { res = mk_add; } }
    } elif $op == 25 {
        if $a == 1 { delete ild_cand; res = 1; }
        elif $a == 2 { ild_add $b; res = 1; }
        elif $a == 3 { res = length(ild_cand); }
        else { res = ild_cand[$b]; }
    } elif $op == 26 {
        if $a == 1 { upoly_copy $b; res = upoly_copy; }
        elif $a == 2 { upoly_new $b; res = upoly_new; }
        elif $a == 3 { up_set $b, $c, 1, 1; res = 1; }
        elif $a == 4 { upoly_trim $b; res = 1; }
        elif $a == 5 { rn_up_deriv $b; res = rn_up_deriv; }
        elif $a == 6 { rn_up_mul $b, $c; if poly_ok { res = rn_up_mul; } }
        elif $a == 7 { rn_up_add $b, $c, 1, 1; if poly_ok { res = rn_up_add; } }
        elif $a == 8 { rn_up_add $b, $c, 1, -1; if poly_ok { res = rn_up_add; } }
        elif $a == 9 { upoly_gcd $b, $c; if poly_ok { res = upoly_gcd; } }
        elif $a == 10 { upoly_exact_quot $b, $c; if poly_ok { res = upoly_exact_quot; } }
        elif $a == 11 { upoly_monic $b; if poly_ok { res = upoly_monic; } }
        elif $a == 12 { res = irr_up_divrem($b, $c); if poly_ok == false { res = 0; } }
        elif $a == 13 { res = irr_divrem; }
        elif $a == 14 { res = irr_up_pow($b, $c); }
        elif $a == 15 { res = irr_up_scale($b, $c, 1); }
        elif $a == 16 { res = irr_up_scale($b, nd_num[$c], nd_den[$c]); }
        elif $a == 17 { res = irr_up_scale($b, nd_den[$c], nd_num[$c]); }
        elif $a == 19 { if poly_ok { res = 1; } }
        elif $a == 20 { poly_ok = true; res = 1; }
        else { poly_reset; poly_ok = true; res = 1; }
    } elif $op == 27 {
        if $a == 1 { delete rn_sf_id; delete rn_sf_mult; res = 1; }
        elif $a == 2 { add $b to rn_sf_id; add $c to rn_sf_mult; res = 1; }
        elif $a == 3 { res = length(rn_sf_id); }
        elif $a == 4 { res = rn_sf_id[$b]; }
        elif $a == 5 { res = rn_sf_mult[$b]; }
        elif $a == 6 { rn_sf_mult[$b] = $c; res = 1; }
        elif $a == 7 {
            upoly_new ir_pdeg + 1; local pid = upoly_new;
            local lq = ir_qn[ir_qdeg + 1]; local qln = nd_num[lq]; local qld = nd_den[lq];
            local k = 0; local ok = 1;
            until k > ir_pdeg or ok == 0 {
                local cc = ir_pn[k + 1];
                if nd_kind[cc] != K.Num { ok = 0; }
                else {
                    rat_div nd_num[cc] * qld, nd_den[cc] * qln, 1, 1;
                    if rok == false { ok = 0; } else { up_set pid, k, rn, rd; }
                }
                k++;
            }
            if ok == 1 { upoly_trim pid; res = pid; }
        } elif $a == 8 {
            local lq2 = ir_qn[ir_qdeg + 1];
            local q0 = irr_build_q_up();
            if q0 != 0 {
                local qm = irr_up_scale(q0, nd_den[lq2], nd_num[lq2]);
                if qm != 0 { upoly_trim qm; res = qm; }
            }
        } elif $a == 9 { rn_rat_out = $b; res = 1; }
        elif $a == 10 { rn_cur_h = $b; rn_cur_s = $c; res = 1; }
        elif $a == 11 { upoly_new 2; up_set upoly_new, 0, $b, 1; up_set upoly_new, 1, 1, 1; res = upoly_new; }
        else { upoly_new 1; up_set upoly_new, 0, 1, 1; res = upoly_new; }
    } elif $op == 28 {
        if $a == 1 {
            delete rn_mat_n; delete rn_mat_d; delete rn_rhs_n; delete rn_rhs_d;
            local tot = $b * $c; local ii = 1;
            until ii > tot { add 0 to rn_mat_n; add 1 to rn_mat_d; ii++; }
            ii = 1; until ii > $b { add 0 to rn_rhs_n; add 1 to rn_rhs_d; ii++; }
            res = 1;
        } elif $a == 2 { rn_mat_n[$b] = nd_num[$c]; rn_mat_d[$b] = nd_den[$c]; res = 1; }
        elif $a == 3 { rn_rhs_n[$b] = nd_num[$c]; rn_rhs_d[$b] = nd_den[$c]; res = 1; }
        elif $a == 4 { if rn_gauss($b, $c, 1) == 1 { mk_num rn, rd; res = mk_num; } }
        elif $a == 5 { res = rn_gauss($b, $c, 0); }
        elif $a == 6 { rn_tmp_q = $b; res = 1; }
        else { up_set $b, $c, nd_num[rn_tmp_q], nd_den[rn_tmp_q]; res = 1; }
    } elif $op == 29 {
        if $a == 1 { rmp_reset; delete rnt_kind; delete rnt_node; delete rnt_sig; delete rnt_arg; poly_ok = true; res = 1; }
        elif $a == 2 { if rnt_is_e($b) { res = 1; } }
        elif $a == 3 {
            local uu = nd_a[$c];
            if $b == 1 and nd_kind[$c] == K.PowE { uu = nd_b[$c]; }
            local sg = ($b & ":") & nd_sig[uu];
            local seen = false; local jj = 1;
            until jj > length(rnt_sig) or seen { if rnt_sig[jj] == sg { seen = true; } jj++; }
            if seen { res = 1; }
            elif length(rnt_kind) < 3 {
                add $b to rnt_kind; add $c to rnt_node; add sg to rnt_sig; add uu to rnt_arg; res = 1;
            }
        } elif $a == 4 { res = length(rnt_kind); }
        elif $a == 5 { res = rnt_find_kernel($b); }
        elif $a == 6 { res = rnt_arg[$b]; }
        elif $a == 7 { res = rmp_new_var($b); }
        elif $a == 8 { res = rmp_new_const($b, $c); }
        elif $a == 9 { res = rmp_new_zero(); }
        elif $a == 10 { res = rmp_mul($b, $c); }
        elif $a == 11 { res = rmp_add($b, $c, 1); }
        elif $a == 12 { res = rmp_add($b, $c, -1); }
        elif $a == 13 { res = rmp_pow($b, $c); }
        elif $a == 14 { res = rmp_partial($b, $c); }
        elif $a == 15 { res = rmp_is_zero($b); }
        else { res = rmp_is_one($b); }
    } elif $op == 30 {
        if $a == 1 { res = rmp_max_deg($b, $c); }
        elif $a == 2 { res = rmp_min_deg($b, $c); }
        elif $a == 3 { res = rmp_div_mono($b, $c); }
        elif $a == 4 { res = rmp_len[$b]; }
        elif $a == 5 { res = rmt_k[rmp_start[$b] + $c]; }
        elif $a == 6 { local idx = rmp_start[$b] + $c; mk_num rmt_n[idx], rmt_d[idx]; res = mk_num; }
        elif $a == 7 { local p = rmp_new_const(1, 1); rmt_k[rmp_start[p]] = $b; res = p; }
        elif $a == 8 { local idx2 = rmp_start[$c]; res = rmp_mul_mono($b, rn_tmp_k - rmt_k[idx2], rmt_d[idx2], rmt_n[idx2]); }
        elif $a == 9 { rn_tmp_k = $b; res = 1; }
        elif $a == 10 { delete rnt_dt_n; delete rnt_dt_d; add rmp_new_const(1, 1) to rnt_dt_n; add rmp_new_const(1, 1) to rnt_dt_d; res = 1; }
        elif $a == 11 { add $b to rnt_dt_n; add $c to rnt_dt_d; res = 1; }
        elif $a == 12 { res = rnt_dt_n[$b + 1]; }
        elif $a == 13 { res = rnt_dt_d[$b + 1]; }
        elif $a == 14 { delete rn_ans_mk; delete rn_col_n; delete rn_col_d; delete rn_row_keys; res = 1; }
        elif $a == 15 { add $b to rn_ans_mk; res = 1; }
        elif $a == 16 { add $b to rn_col_n; add $c to rn_col_d; res = 1; }
        elif $a == 17 { res = rn_col_n[$b]; }
        elif $a == 18 { res = rn_col_d[$b]; }
        elif $a == 19 { rn_col_n[$b] = $c; res = 1; }
        elif $a == 20 { res = rn_add_row_key($b); }
        elif $a == 21 { res = length(rn_row_keys); }
        elif $a == 22 { rn_f_num = $b; rn_f_den = $c; res = 1; }
        else { if $b == 1 { res = rn_f_num; } else { res = rn_f_den; } }
    } elif $op == 31 {
        if $a == 1 { rne_out_n = $b; rne_out_d = $c; res = 1; }
        elif $a == 2 { res = rne_out_n; }
        elif $a == 3 { res = rne_out_d; }
        elif $a == 4 { rn_d_out_n = $b; rn_d_out_d = $c; res = 1; }
        elif $a == 5 { res = rn_d_out_n; }
        elif $a == 6 { res = rn_d_out_d; }
        elif $a == 7 { rn_xgcd_g = $b; rn_xgcd_u = $c; res = 1; }
        elif $a == 8 { res = rn_xgcd_g; }
        else { res = rn_xgcd_u; }
    } elif $op == 32 {
        if $a == 1 { delete irr_fac; delete irr_fmult; delete irr_fdeg; delete irr_fid; delete irr_fb; delete irr_fc; res = 1; }
        elif $a == 2 {
            local sg3 = nd_sig[$b]; local ii3 = 1;
            until ii3 > length(irr_fac) or res != 0 {
                if nd_sig[irr_fac[ii3]] == sg3 { irr_fmult[ii3] = irr_fmult[ii3] + 1; res = ii3; }
                ii3++;
            }
        } elif $a == 3 { add $b to irr_fac; add 1 to irr_fmult; add $c to irr_fdeg; res = length(irr_fac); }
        elif $a == 4 { add $b to irr_fid; res = 1; }
        elif $a == 5 { add $b to irr_fb; add $c to irr_fc; res = 1; }
        elif $a == 6 { res = irr_fid[$b]; }
        elif $a == 7 { delete irr_src; res = 1; }
        elif $a == 8 { add $b to irr_src; res = 1; }
        elif $a == 9 { res = irr_src[$b]; }
        elif $a == 10 { delete irr_ac; delete irr_bc; delete irr_qc; res = 1; }
        elif $a == 11 { add $b to irr_ac; res = 1; }
        elif $a == 12 { add $b to irr_bc; res = 1; }
        elif $a == 13 { add $b to irr_qc; res = 1; }
        elif $a == 14 { res = irr_ac[$b]; }
        elif $a == 15 { res = irr_bc[$b]; }
        elif $a == 16 { res = irr_qc[$b]; }
        elif $a == 17 { irr_ac[$b] = $c; res = 1; }
        elif $a == 18 { irr_qc[$b] = $c; res = 1; }
        elif $a == 19 { res = length(irr_qc); }
        else { irr_part_ast = $b; irr_part_ok = $c; res = 1; }
    } elif $op == 33 {
        if $a == 1 { delete irr_colid; delete irr_colx; delete irr_colfi; delete irr_colk; res = 1; }
        elif $a == 2 { add $b to irr_colid; add $c to irr_colx; res = length(irr_colid); }
        elif $a == 3 { add $b to irr_colfi; add $c to irr_colk; res = 1; }
        elif $a == 4 { res = irr_colid[$b]; }
        elif $a == 5 { res = irr_colx[$b]; }
        elif $a == 6 {
            irr_cols = $b; irr_rows = $c;
            delete irr_matn; delete irr_matd; delete irr_rhs;
            local tot3 = $b * $c; local ii4 = 1;
            until ii4 > tot3 { add 0 to irr_matn; add 1 to irr_matd; ii4++; }
            ii4 = 1; until ii4 > $c { add irr_src[ii4] to irr_rhs; ii4++; }
            res = 1;
        } elif $a == 7 { irr_matn[$b] = nd_num[$c]; irr_matd[$b] = nd_den[$c]; res = 1; }
        elif $a == 8 { mk_num irr_matn[$b], irr_matd[$b]; res = mk_num; }
        elif $a == 9 { res = irr_matn[$b]; }
        elif $a == 10 { res = irr_rhs[$b]; }
        elif $a == 11 { irr_rhs[$b] = $c; res = 1; }
        elif $a == 12 { delete irr_soln; local ii5 = 1; until ii5 > $b { add irr_rhs[ii5] to irr_soln; ii5++; } res = 1; }
        elif $a == 13 { res = irr_build_q_up(); }
        elif $a == 14 { irf_num = $b; irf_den = $c; res = 1; }
        else { if $b == 1 { res = irf_num; } else { res = irf_den; } }
    } elif $op == 34 {
        if $a == 1 {
            if $b == 0 or $c == 0 { res = 0; }
            else {
                local g1 = rmp_gcd_poly($b, $c);
                if g1 == 0 { res = 0; }
                else {
                    local nq1 = rmp_exact_div_poly($b, g1);
                    local dq1 = rmp_exact_div_poly($c, g1);
                    if nq1 == 0 or dq1 == 0 { res = 0; }
                    else { rn_can_n = nq1; rn_can_d = dq1; res = 1; }
                }
            }
        } elif $a == 2 { res = rn_can_n; }
        elif $a == 3 { res = rn_can_d; }
        elif $a == 4 { res = rmp_gcd_poly($b, $c); }
        elif $a == 5 { res = rmp_exact_div_poly($b, $c); }
        elif $a == 6 {
            local g6 = rmp_gcd_poly($b, $c);
            if g6 == 0 { res = 0; }
            else {
                local q6 = rmp_exact_div_poly($c, g6);
                if q6 == 0 { res = 0; }
                else { res = rmp_mul($b, q6); }
            }
        }
    }
    if err != "" {
        err = "";
        return 0;
    }
    return res;
}
