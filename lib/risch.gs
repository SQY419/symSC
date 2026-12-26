# Risch-style rational and transcendental integration engine:
#   1. Hermite-Ostrogradsky reduction (Yun square-free decomposition + Bezout)
#   2. Rothstein-Trager algebraic/logarithmic part (rational + quadratic Q[t] gcd
#      + Lazard-Rioboo-Trager real arctan/ln conversion + Cardano cubic fallback)
#   3. Parallel Risch-Norman integrator for <= 3-layer {exp, ln, tan} towers
#      with bounded multivariate ansatz (<= 36 unknowns) and exact Q RREF solve.

# =========================================================================
# 1. EXACT RATIONAL UNIVARIATE POLYNOMIAL & LINEAR SYSTEM HELPERS
# =========================================================================

var rn_add_sa = 1;
var rn_add_sb = 1;
var rn_add_idx = 0;
var rn_add_j = 0;
var rn_add_r = 0;
var rn_add_ad = 1;
var rn_add_bd = 1;

proc rn_up_deriv id {
    local se = err;
    rn_up_deriv = vm_ineq(14, $id, 0);
    err = se;
}

proc rn_up_add a, b, sa, sb {
    local se = err;
    rn_add_sa = $sa;
    rn_add_sb = $sb;
    rn_up_add = vm_ineq(15, $a, $b);
    err = se;
}

proc rn_up_mul a, b {
    local se = err;
    rn_up_mul = vm_ineq(16, $a, $b);
    err = se;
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
var rn_fn = 0;
var rn_fd = 1;
var rn_detn = 1;
var rn_detd = 1;

func rn_gauss(nrows, ncols, want_det) {
    return vm_alg_run(28, $nrows, $ncols, $want_det);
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
    local se = err;
    local dmy = vm_ineq(17, $h_id, $s_id);
    err = se;
}

proc rn_restore_hs {
    local se = err;
    local dmy = vm_ineq(18, 0, 0);
    err = se;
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
    local se = err;
    local r = vm_ineq(19, $id, $idx);
    err = se;
    return r;
}

func rmp_min_deg(id, idx) {
    local se = err;
    local r = vm_ineq(20, $id, $idx);
    err = se;
    return r;
}

func rmp_pack(e0, e1, e2, e3) {
    return $e0 + 256 * $e1 + 65536 * $e2 + 16777216 * $e3;
}

func rmp_add(a, b, sb) {
    return vm_alg_run(29, $a, $b, $sb);
}

func rmp_mul(a, b) {
    return vm_alg_run(30, $a, $b, 0);
}

func rmp_pow(a, e) {
    return vm_alg_run(31, $a, $e, 0);
}

func rmp_div_mono(a, mk) {
    local se = err;
    local r = vm_ineq(21, $a, $mk);
    err = se;
    return r;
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

func rmp_gcd_poly(a, b) {
    local se = err;
    local r = vm_ineq(22, $a, $b);
    err = se;
    return r;
}

func rmp_exact_div_poly(a, b) {
    local se = err;
    local r = vm_ineq(27, $a, $b);
    err = se;
    return r;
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

func rmp_partial(p, idx) {
    local se = err;
    local r = vm_ineq(28, $p, $idx);
    err = se;
    return r;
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
    if $op == 1 {
        if $c == 1 { poly_reset; }
        err = "";
        local ok = solve_prep_single($a, $b);
        if ok != 0 and err == "" { return 1; }
        err = "";
        return 0;
    } elif $op == 2 {
        if nd_kind[$a] == K.Cmp {
            mk_cmp $b, $c, nd_num[$a];
            if err != "" { err = ""; return 0; }
            return mk_cmp;
        }
        mk_genfunc nd_txt[$a], $b;
        if err != "" { err = ""; return 0; }
        return mk_genfunc;
    } elif $op == 5 {
        local r5 = ir_load_poly($a, $b, $c);
        if err != "" { err = ""; return 0; }
        return r5;
    } elif $op == 6 {
        if $a == 1 {
            if $b < 0 { return ir_pdeg; }
            return ir_pn[$b + 1];
        }
        if $b < 0 { return ir_qdeg; }
        return ir_qn[$b + 1];
    } elif $op == 7 {
        local r7 = ild_has_var($a, $b);
        if err != "" { err = ""; return 0; }
        return r7;
    } elif $op == 9 {
        if $a == 0 { return irr_part_ast; }
        elif $a == 1 { return length(irr_fac); }
        elif $a == 2 { return irr_fac[$b]; }
        elif $a == 3 { return irr_fmult[$b]; }
        elif $a == 4 { return irr_fdeg[$b]; }
        elif $a == 5 { return irr_fb[$b]; }
        elif $a == 6 { return irr_fc[$b]; }
        elif $a == 7 { return irr_soln[$b]; }
        return 0;
    } elif $op == 10 {
        if $b == -1 { return upoly_deg($a); }
        elif $b == -2 { if upoly_is_zero($a) { return 1; } return 0; }
        mk_num up_n($a, $b), up_d($a, $b);
        if err != "" { err = ""; return 0; }
        return mk_num;
    } elif $op == 11 {
        rn_skip_simp = $a;
        return 0;
    } elif $op == 12 {
        rn_save_hs $a, $b;
        return 1;
    } elif $op == 13 {
        if $a == 0 { rn_restore_hs; return 1; }
        elif $a == 1 { return rn_cur_h; }
        elif $a == 2 { return rn_cur_s; }
        elif $a == 3 { return rn_cur_sp; }
        elif $a == 5 { return rn_qmod_g0; }
        elif $a == 6 { return rn_qmod_g1; }
        elif $a == 7 { return rn_rat_out; }
        return 0;
    } elif $op == 14 {
        rn_restore_hs;
        local t0sp = irr_up_scale(rn_cur_sp, nd_num[$a], nd_den[$a]);
        rn_up_add rn_cur_h, t0sp, 1, -1;
        upoly_gcd rn_cur_s, rn_up_add;
        if err != "" { err = ""; return 0; }
        if poly_ok and upoly_deg(upoly_gcd) >= 1 { return upoly_gcd; }
        return 0;
    } elif $op == 15 {
        if $a == 1 { delete rn_ra0n; delete rn_ra1n; delete rn_rb0n; delete rn_rb1n; return 1; }
        elif $a == 2 { add $b to rn_ra0n; add $c to rn_ra1n; return 1; }
        elif $a == 3 { add $b to rn_rb0n; add $c to rn_rb1n; return 1; }
        elif $a == 4 { if $b == 1 { return length(rn_ra0n); } return length(rn_rb0n); }
        elif $a == 5 {
            if $b == 1 { return rn_ra0n[$c]; }
            elif $b == 2 { return rn_ra1n[$c]; }
            elif $b == 3 { return rn_rb0n[$c]; }
            return rn_rb1n[$c];
        } elif $a == 6 { rn_ra0n[$b] = $c; return 1; }
        elif $a == 7 { rn_ra1n[$b] = $c; return 1; }
        elif $a == 8 {
            delete rn_q0n; delete rn_q1n;
            local kk = 1; until kk > length(rn_ra0n) { add rn_ra0n[kk] to rn_q0n; add rn_ra1n[kk] to rn_q1n; kk++; }
            delete rn_ra0n; delete rn_ra1n;
            kk = 1; until kk > length(rn_rb0n) { add rn_rb0n[kk] to rn_ra0n; add rn_rb1n[kk] to rn_ra1n; kk++; }
            delete rn_rb0n; delete rn_rb1n;
            kk = 1; until kk > length(rn_q0n) { add rn_q0n[kk] to rn_rb0n; add rn_q1n[kk] to rn_rb1n; kk++; }
            return 1;
        } elif $a == 9 { rn_qmod_g0 = $b; rn_qmod_g1 = $c; return 1; }
        elif $a == 10 { rn_qp_n = $b; rn_qq_n = $c; return 1; }
        elif $a == 11 { if $b == 1 { return rn_qp_n; } return rn_qq_n; }
        elif $a == 12 { rn_t0n = $b; rn_t1n = $c; return 1; }
        if $b == 1 { return rn_t0n; }
        return rn_t1n;
    } elif $op == 19 {
        if $a == 1 { return rnt_kind[$b]; }
        elif $a == 2 { return rnt_node[$b]; }
        elif $a == 3 { return length(rn_ans_mk); }
        elif $a == 4 { return rn_ans_mk[$b]; }
        elif $a == 5 {
            if rn_sol_n[$b] != 0 {
                mk_num rn_sol_n[$b], rn_sol_d[$b];
                if err != "" { err = ""; return 0; }
                return mk_num;
            }
            return 0;
        } elif $a == 6 {
            return rmp_key_var_deg($b, $c);
        } elif $a == 7 {
            local acc7 = rmp_new_zero();
            local jj7 = 1;
            until jj7 > length(rn_ans_mk) {
                if rn_sol_n[jj7] != 0 {
                    local mm7 = rmp_mono_coeff(rn_ans_mk[jj7], rn_sol_n[jj7], rn_sol_d[jj7]);
                    acc7 = rmp_add(acc7, mm7, 1);
                    if acc7 == 0 { err = ""; return 0; }
                }
                jj7 = jj7 + 1;
            }
            err = "";
            return acc7;
        }
        return 0;
    } elif $op == 20 {
        if $a == 1 { im_ca_slot = $b; return $b; }
        elif $a == 2 {
            if im_ca_slot != 0 { return im_ca_slot; }
            mk_num 1, 1;
            if err != "" { err = ""; return 0; }
            return mk_num;
        } elif $a == 3 { return im_ca_slot; }
        return 0;
    } elif $op == 22 {
        if norm_ident($a) == norm_ident($b) { return 1; }
        return 0;
    } elif $op == 23 {
        if $b != 0 and $c != 0 and nd_kind[$b] == K.Num and nd_kind[$c] == K.Num {
            if $a == 1 { rat_add nd_num[$b], nd_den[$b], nd_num[$c], nd_den[$c]; }
            elif $a == 2 { rat_add nd_num[$b], nd_den[$b], 0 - nd_num[$c], nd_den[$c]; }
            elif $a == 3 { rat_mul nd_num[$b], nd_den[$b], nd_num[$c], nd_den[$c]; }
            elif $a == 4 { rat_div nd_num[$b], nd_den[$b], nd_num[$c], nd_den[$c]; }
            if rok and err == "" {
                mk_num rn, rd;
                if err == "" { return mk_num; }
            }
        }
        err = "";
        return 0;
    } elif $op == 24 {
        if $a == 1 { mk_pow $b, $c; if err == "" { return mk_pow; } }
        elif $a == 2 { mk_pow_expr $b, $c; if err == "" { return mk_pow_expr; } }
        elif $a == 3 { mk_mul $b, $c; if err == "" { return mk_mul; } }
        elif $a == 4 { mk_add $b, $c; if err == "" { return mk_add; } }
        err = "";
        return 0;
    } elif $op == 25 {
        if $a == 1 { delete ild_cand; return 1; }
        elif $a == 2 { ild_add $b; return 1; }
        elif $a == 3 { return length(ild_cand); }
        return ild_cand[$b];
    } elif $op == 26 {
        local r26 = 0;
        if $a == 1 { upoly_copy $b; r26 = upoly_copy; }
        elif $a == 2 { upoly_new $b; r26 = upoly_new; }
        elif $a == 3 { up_set $b, $c, 1, 1; r26 = 1; }
        elif $a == 4 { upoly_trim $b; r26 = 1; }
        elif $a == 5 { rn_up_deriv $b; r26 = rn_up_deriv; }
        elif $a == 6 { rn_up_mul $b, $c; if poly_ok { r26 = rn_up_mul; } }
        elif $a == 7 { rn_up_add $b, $c, 1, 1; if poly_ok { r26 = rn_up_add; } }
        elif $a == 8 { rn_up_add $b, $c, 1, -1; if poly_ok { r26 = rn_up_add; } }
        elif $a == 9 { upoly_gcd $b, $c; if poly_ok { r26 = upoly_gcd; } }
        elif $a == 10 { upoly_exact_quot $b, $c; if poly_ok { r26 = upoly_exact_quot; } }
        elif $a == 11 { upoly_monic $b; if poly_ok { r26 = upoly_monic; } }
        elif $a == 12 { r26 = irr_up_divrem($b, $c); if poly_ok == false { r26 = 0; } }
        elif $a == 13 { r26 = irr_divrem; }
        elif $a == 14 { r26 = irr_up_pow($b, $c); }
        elif $a == 15 { r26 = irr_up_scale($b, $c, 1); }
        elif $a == 16 { r26 = irr_up_scale($b, nd_num[$c], nd_den[$c]); }
        elif $a == 17 { r26 = irr_up_scale($b, nd_den[$c], nd_num[$c]); }
        elif $a == 19 { if poly_ok { r26 = 1; } }
        elif $a == 20 { poly_ok = true; r26 = 1; }
        else { poly_reset; poly_ok = true; r26 = 1; }
        if err != "" { err = ""; return 0; }
        return r26;
    } elif $op == 27 {
        if $a == 1 { delete rn_sf_id; delete rn_sf_mult; return 1; }
        elif $a == 2 { add $b to rn_sf_id; add $c to rn_sf_mult; return 1; }
        elif $a == 3 { return length(rn_sf_id); }
        elif $a == 4 { return rn_sf_id[$b]; }
        elif $a == 5 { return rn_sf_mult[$b]; }
        elif $a == 6 { rn_sf_mult[$b] = $c; return 1; }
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
            if err != "" { err = ""; return 0; }
            if ok == 1 { upoly_trim pid; return pid; }
            return 0;
        } elif $a == 8 {
            local lq2 = ir_qn[ir_qdeg + 1];
            local q0 = irr_build_q_up();
            if q0 != 0 {
                local qm = irr_up_scale(q0, nd_den[lq2], nd_num[lq2]);
                if err != "" { err = ""; return 0; }
                if qm != 0 { upoly_trim qm; return qm; }
            }
            err = "";
            return 0;
        } elif $a == 9 { rn_rat_out = $b; return 1; }
        elif $a == 10 { rn_cur_h = $b; rn_cur_s = $c; return 1; }
        elif $a == 11 { upoly_new 2; up_set upoly_new, 0, $b, 1; up_set upoly_new, 1, 1, 1; err = ""; return upoly_new; }
        upoly_new 1; up_set upoly_new, 0, 1, 1; err = ""; return upoly_new;
    } elif $op == 28 {
        if $a == 1 {
            delete rn_mat_n; delete rn_mat_d; delete rn_rhs_n; delete rn_rhs_d;
            local tot = $b * $c; local ii = 1;
            until ii > tot { add 0 to rn_mat_n; add 1 to rn_mat_d; ii++; }
            ii = 1; until ii > $b { add 0 to rn_rhs_n; add 1 to rn_rhs_d; ii++; }
            return 1;
        } elif $a == 2 { rn_mat_n[$b] = nd_num[$c]; rn_mat_d[$b] = nd_den[$c]; return 1; }
        elif $a == 3 { rn_rhs_n[$b] = nd_num[$c]; rn_rhs_d[$b] = nd_den[$c]; return 1; }
        elif $a == 4 {
            local gr4 = rn_gauss($b, $c, 1);
            err = "";
            if gr4 == 1 { mk_num rn, rd; if err != "" { err = ""; return 0; } return mk_num; }
            return 0;
        }
        elif $a == 5 { local gr5 = rn_gauss($b, $c, 0); err = ""; return gr5; }
        elif $a == 6 { rn_tmp_q = $b; return 1; }
        up_set $b, $c, nd_num[rn_tmp_q], nd_den[rn_tmp_q];
        return 1;
    } elif $op == 29 {
        if $a == 1 { rmp_reset; delete rnt_kind; delete rnt_node; delete rnt_sig; delete rnt_arg; poly_ok = true; return 1; }
        elif $a == 2 { if rnt_is_e($b) { return 1; } return 0; }
        elif $a == 3 {
            local uu = nd_a[$c];
            if $b == 1 and nd_kind[$c] == K.PowE { uu = nd_b[$c]; }
            local sg = ($b & ":") & nd_sig[uu];
            local seen = false; local jj = 1;
            until jj > length(rnt_sig) or seen { if rnt_sig[jj] == sg { seen = true; } jj++; }
            if seen { return 1; }
            if length(rnt_kind) < 3 {
                add $b to rnt_kind; add $c to rnt_node; add sg to rnt_sig; add uu to rnt_arg;
                return 1;
            }
            return 0;
        } elif $a == 4 { return length(rnt_kind); }
        elif $a == 5 { return rnt_find_kernel($b); }
        elif $a == 6 { return rnt_arg[$b]; }
        elif $a == 7 { local r29v = rmp_new_var($b); err = ""; return r29v; }
        elif $a == 8 { local r29c = rmp_new_const($b, $c); err = ""; return r29c; }
        elif $a == 9 { return rmp_new_zero(); }
        elif $a == 10 { local r10 = rmp_mul($b, $c); err = ""; return r10; }
        elif $a == 11 { local r11 = rmp_add($b, $c, 1); err = ""; return r11; }
        elif $a == 12 { local r12 = rmp_add($b, $c, -1); err = ""; return r12; }
        elif $a == 13 { local r13 = rmp_pow($b, $c); err = ""; return r13; }
        elif $a == 14 { local r14 = rmp_partial($b, $c); err = ""; return r14; }
        elif $a == 15 { return rmp_is_zero($b); }
        return rmp_is_one($b);
    } elif $op == 30 {
        if $a == 1 { return rmp_max_deg($b, $c); }
        elif $a == 2 { return rmp_min_deg($b, $c); }
        elif $a == 3 { local r30d = rmp_div_mono($b, $c); err = ""; return r30d; }
        elif $a == 4 { return rmp_len[$b]; }
        elif $a == 5 { return rmt_k[rmp_start[$b] + $c]; }
        elif $a == 6 { local idx = rmp_start[$b] + $c; mk_num rmt_n[idx], rmt_d[idx]; if err != "" { err = ""; return 0; } return mk_num; }
        elif $a == 7 { local p = rmp_new_const(1, 1); rmt_k[rmp_start[p]] = $b; err = ""; return p; }
        elif $a == 8 { local idx2 = rmp_start[$c]; local r8 = rmp_mul_mono($b, rn_tmp_k - rmt_k[idx2], rmt_d[idx2], rmt_n[idx2]); err = ""; return r8; }
        elif $a == 9 { rn_tmp_k = $b; return 1; }
        elif $a == 10 { delete rnt_dt_n; delete rnt_dt_d; add rmp_new_const(1, 1) to rnt_dt_n; add rmp_new_const(1, 1) to rnt_dt_d; err = ""; return 1; }
        elif $a == 11 { add $b to rnt_dt_n; add $c to rnt_dt_d; return 1; }
        elif $a == 12 { return rnt_dt_n[$b + 1]; }
        elif $a == 13 { return rnt_dt_d[$b + 1]; }
        elif $a == 14 { delete rn_ans_mk; delete rn_col_n; delete rn_col_d; delete rn_row_keys; return 1; }
        elif $a == 15 { add $b to rn_ans_mk; return 1; }
        elif $a == 16 { add $b to rn_col_n; add $c to rn_col_d; return 1; }
        elif $a == 17 { return rn_col_n[$b]; }
        elif $a == 18 { return rn_col_d[$b]; }
        elif $a == 19 { rn_col_n[$b] = $c; return 1; }
        elif $a == 20 { return rn_add_row_key($b); }
        elif $a == 21 { return length(rn_row_keys); }
        elif $a == 22 { rn_f_num = $b; rn_f_den = $c; return 1; }
        if $b == 1 { return rn_f_num; }
        return rn_f_den;
    } elif $op == 31 {
        if $a == 1 { rne_out_n = $b; rne_out_d = $c; return 1; }
        elif $a == 2 { return rne_out_n; }
        elif $a == 3 { return rne_out_d; }
        elif $a == 4 { rn_d_out_n = $b; rn_d_out_d = $c; return 1; }
        elif $a == 5 { return rn_d_out_n; }
        elif $a == 6 { return rn_d_out_d; }
        elif $a == 7 { rn_xgcd_g = $b; rn_xgcd_u = $c; return 1; }
        elif $a == 8 { return rn_xgcd_g; }
        return rn_xgcd_u;
    } elif $op == 32 {
        if $a == 1 { delete irr_fac; delete irr_fmult; delete irr_fdeg; delete irr_fid; delete irr_fb; delete irr_fc; return 1; }
        elif $a == 2 {
            local sg3 = nd_sig[$b]; local ii3 = 1;
            until ii3 > length(irr_fac) {
                if nd_sig[irr_fac[ii3]] == sg3 { irr_fmult[ii3] = irr_fmult[ii3] + 1; return ii3; }
                ii3++;
            }
            return 0;
        } elif $a == 3 { add $b to irr_fac; add 1 to irr_fmult; add $c to irr_fdeg; return length(irr_fac); }
        elif $a == 4 { add $b to irr_fid; return 1; }
        elif $a == 5 { add $b to irr_fb; add $c to irr_fc; return 1; }
        elif $a == 6 { return irr_fid[$b]; }
        elif $a == 7 { delete irr_src; return 1; }
        elif $a == 8 { add $b to irr_src; return 1; }
        elif $a == 9 { return irr_src[$b]; }
        elif $a == 10 { delete irr_ac; delete irr_bc; delete irr_qc; return 1; }
        elif $a == 11 { add $b to irr_ac; return 1; }
        elif $a == 12 { add $b to irr_bc; return 1; }
        elif $a == 13 { add $b to irr_qc; return 1; }
        elif $a == 14 { return irr_ac[$b]; }
        elif $a == 15 { return irr_bc[$b]; }
        elif $a == 16 { return irr_qc[$b]; }
        elif $a == 17 { irr_ac[$b] = $c; return 1; }
        elif $a == 18 { irr_qc[$b] = $c; return 1; }
        elif $a == 19 { return length(irr_qc); }
        irr_part_ast = $b; irr_part_ok = $c; return 1;
    } elif $op == 33 {
        if $a == 1 { delete irr_colid; delete irr_colx; delete irr_colfi; delete irr_colk; return 1; }
        elif $a == 2 { add $b to irr_colid; add $c to irr_colx; return length(irr_colid); }
        elif $a == 3 { add $b to irr_colfi; add $c to irr_colk; return 1; }
        elif $a == 4 { return irr_colid[$b]; }
        elif $a == 5 { return irr_colx[$b]; }
        elif $a == 6 {
            irr_cols = $b; irr_rows = $c;
            delete irr_matn; delete irr_matd; delete irr_rhs;
            local tot3 = $b * $c; local ii4 = 1;
            until ii4 > tot3 { add 0 to irr_matn; add 1 to irr_matd; ii4++; }
            ii4 = 1; until ii4 > $c { add irr_src[ii4] to irr_rhs; ii4++; }
            return 1;
        } elif $a == 7 { irr_matn[$b] = nd_num[$c]; irr_matd[$b] = nd_den[$c]; return 1; }
        elif $a == 8 { mk_num irr_matn[$b], irr_matd[$b]; if err != "" { err = ""; return 0; } return mk_num; }
        elif $a == 9 { return irr_matn[$b]; }
        elif $a == 10 { return irr_rhs[$b]; }
        elif $a == 11 { irr_rhs[$b] = $c; return 1; }
        elif $a == 12 { delete irr_soln; local ii5 = 1; until ii5 > $b { add irr_rhs[ii5] to irr_soln; ii5++; } return 1; }
        elif $a == 13 { local rq33 = irr_build_q_up(); if err != "" { err = ""; return 0; } return rq33; }
        elif $a == 14 { irf_num = $b; irf_den = $c; return 1; }
        if $b == 1 { return irf_num; }
        return irf_den;
    } elif $op == 34 {
        if $a == 1 {
            if $b == 0 or $c == 0 { return 0; }
            local g1 = rmp_gcd_poly($b, $c);
            if g1 == 0 { err = ""; return 0; }
            local nq1 = rmp_exact_div_poly($b, g1);
            local dq1 = rmp_exact_div_poly($c, g1);
            err = "";
            if nq1 == 0 or dq1 == 0 { return 0; }
            rn_can_n = nq1; rn_can_d = dq1; return 1;
        }
        if $a == 2 { return rn_can_n; }
        if $a == 3 { return rn_can_d; }
        if $a == 4 { local g4 = rmp_gcd_poly($b, $c); err = ""; return g4; }
        if $a == 5 { local q5 = rmp_exact_div_poly($b, $c); err = ""; return q5; }
        if $a == 6 {
            local g6 = rmp_gcd_poly($b, $c);
            if g6 == 0 { err = ""; return 0; }
            local q6 = rmp_exact_div_poly($c, g6);
            if q6 == 0 { err = ""; return 0; }
            local m6 = rmp_mul($b, q6);
            err = "";
            return m6;
        }
        return 0;
    } elif $op == 35 {
        if $a == 1 { if rn_mat_n[$b] != 0 { return 1; } return 0; }
        if $a == 2 {
            local tn35 = rn_mat_n[$b]; local td35 = rn_mat_d[$b];
            rn_mat_n[$b] = rn_mat_n[$c]; rn_mat_d[$b] = rn_mat_d[$c];
            rn_mat_n[$c] = tn35; rn_mat_d[$c] = td35;
            return 1;
        }
        if $a == 3 {
            local rn35 = rn_rhs_n[$b]; local rd35 = rn_rhs_d[$b];
            rn_rhs_n[$b] = rn_rhs_n[$c]; rn_rhs_d[$b] = rn_rhs_d[$c];
            rn_rhs_n[$c] = rn35; rn_rhs_d[$c] = rd35;
            return 1;
        }
        if $a == 4 {
            if $c == 0 { rn_detn = 1; rn_detd = 1; return 1; }
            if $c == 1 { rn_detn = 0 - rn_detn; return 1; }
            if $c == 2 {
                rat_mul rn_detn, rn_detd, rn_mat_n[$b], rn_mat_d[$b];
                if not rok { return 0; }
                rn_detn = rn; rn_detd = rd;
                return 1;
            }
            if $c == 3 { rn = 0; rd = 1; rok = true; return 1; }
            rn = rn_detn; rd = rn_detd; rok = true; return 1;
        }
        if $a == 5 {
            if $c == 0 { rn_fn = rn_mat_n[$b]; rn_fd = rn_mat_d[$b]; return 1; }
            rat_div rn_mat_n[$b], rn_mat_d[$b], rn_mat_n[$c], rn_mat_d[$c];
            if not rok { return 0; }
            rn_fn = rn; rn_fd = rd;
            return 1;
        }
        if $a == 6 {
            if rn_mat_n[$c] == 0 { return 1; }
            rat_mul rn_fn, rn_fd, rn_mat_n[$c], rn_mat_d[$c];
            if not rok { return 0; }
            rat_add rn_mat_n[$b], rn_mat_d[$b], 0 - rn, rd;
            if not rok { return 0; }
            rn_mat_n[$b] = rn; rn_mat_d[$b] = rd;
            return 1;
        }
        if $a == 7 {
            if rn_mat_n[$b] == 0 { return 1; }
            rat_div rn_mat_n[$b], rn_mat_d[$b], rn_fn, rn_fd;
            if not rok { return 0; }
            rn_mat_n[$b] = rn; rn_mat_d[$b] = rd;
            return 1;
        }
        if $a == 8 {
            if $c == 0 {
                if rn_rhs_n[$b] == 0 { return 1; }
                rat_div rn_rhs_n[$b], rn_rhs_d[$b], rn_fn, rn_fd;
                if not rok { return 0; }
                rn_rhs_n[$b] = rn; rn_rhs_d[$b] = rd;
                return 1;
            }
            if $c < 0 { if rn_rhs_n[$b] != 0 { return 1; } return 0; }
            if rn_rhs_n[$c] == 0 { return 1; }
            rat_mul rn_fn, rn_fd, rn_rhs_n[$c], rn_rhs_d[$c];
            if not rok { return 0; }
            rat_add rn_rhs_n[$b], rn_rhs_d[$b], 0 - rn, rd;
            if not rok { return 0; }
            rn_rhs_n[$b] = rn; rn_rhs_d[$b] = rd;
            return 1;
        }
        if $a == 9 {
            delete rn_sol_n; delete rn_sol_d;
            local j9 = 1; until j9 > $b { add 0 to rn_sol_n; add 1 to rn_sol_d; j9++; }
            return 1;
        }
        rn_sol_n[$b] = rn_rhs_n[$c]; rn_sol_d[$b] = rn_rhs_d[$c];
        return 1;
    } elif $op == 36 {
        if $a == 1 {
            if $c == 0 { return rmp_start[$b]; }
            if $c == 1 { return rmp_len[$b]; }
            if $c == 2 { return length(rmt_k) + 1; }
            if $c == 3 { poly_ok = false; return 0; }
            if $c == 4 { if poly_ok { return 1; } return 0; }
            if $c == 5 { return rmp_is_one($b); }
            if $c == 6 { return rmp_new_zero(); }
            return rmp_new_const(1, 1);
        }
        if $a == 2 { return rmt_k[$b]; }
        if $a == 3 {
            local cnt3 = length(rmt_k) - $b + 1;
            if cnt3 > 300 { poly_ok = false; return 0; }
            if cnt3 <= 0 { return rmp_new_zero(); }
            add $b to rmp_start;
            add cnt3 to rmp_len;
            return length(rmp_start);
        }
        if $a == 4 {
            add rmt_k[$b] to rmt_k;
            add (rmt_n[$b] * $c) to rmt_n;
            add rmt_d[$b] to rmt_d;
            return 1;
        }
        if $a == 5 {
            local ib5 = $c; local sb5 = 1;
            if ib5 < 0 { ib5 = 0 - ib5; sb5 = -1; }
            rat_add rmt_n[$b], rmt_d[$b], rmt_n[ib5] * sb5, rmt_d[ib5];
            if not rok { poly_ok = false; return 0; }
            if rn != 0 {
                add rmt_k[$b] to rmt_k; add rn to rmt_n; add rd to rmt_d;
            }
            return 1;
        }
        if $a == 6 {
            if $b == 0 { delete rmp_ak; delete rmp_an; delete rmp_ad; return 1; }
            return length(rmp_ak);
        }
        if $a == 7 {
            local ka7 = rmt_k[$b]; local kb7 = rmt_k[$c];
            local e0 = rmp_key_var_deg(ka7, 0) + rmp_key_var_deg(kb7, 0);
            local e1 = rmp_key_var_deg(ka7, 1) + rmp_key_var_deg(kb7, 1);
            local e2 = rmp_key_var_deg(ka7, 2) + rmp_key_var_deg(kb7, 2);
            local e3 = rmp_key_var_deg(ka7, 3) + rmp_key_var_deg(kb7, 3);
            if e0 > 200 or e1 > 200 or e2 > 200 or e3 > 200 { poly_ok = false; return 0; }
            rat_mul rmt_n[$b], rmt_d[$b], rmt_n[$c], rmt_d[$c];
            if not rok { poly_ok = false; return 0; }
            if rn != 0 {
                add rmp_pack(e0, e1, e2, e3) to rmp_ak;
                add rn to rmp_an; add rd to rmp_ad;
                if length(rmp_ak) > 400 { poly_ok = false; return 0; }
            }
            return 1;
        }
        if $a == 8 {
            if $c == 0 { return rmp_ak[$b]; }
            local tk = rmp_ak[$b]; local tn8 = rmp_an[$b]; local td8 = rmp_ad[$b];
            rmp_ak[$b] = rmp_ak[$c]; rmp_an[$b] = rmp_an[$c]; rmp_ad[$b] = rmp_ad[$c];
            rmp_ak[$c] = tk; rmp_an[$c] = tn8; rmp_ad[$c] = td8;
            return 1;
        }
        if $a == 9 {
            if $c == 0 { rn_fn = rmp_an[$b]; rn_fd = rmp_ad[$b]; return 1; }
            rat_add rn_fn, rn_fd, rmp_an[$b], rmp_ad[$b];
            if not rok { poly_ok = false; return 0; }
            rn_fn = rn; rn_fd = rd;
            return 1;
        }
        if rn_fn != 0 {
            add rmp_ak[$b] to rmt_k; add rn_fn to rmt_n; add rn_fd to rmt_d;
        }
        return 1;
    } elif $op == 37 {
        if $a == 1 { up_set $b, $c, rn, rd; return 1; }
        elif $a == 2 { up_set $b, $c, 0, 1; poly_ok = false; return 0; }
        elif $a == 3 { if $c == 0 { return up_n($b, rn_add_idx); } return up_d($b, rn_add_idx); }
        elif $a == 4 { rn_add_idx = $b; if $c == 1 { return rn_add_sa; } if $c == 2 { return rn_add_sb; } return 1; }
        elif $a == 5 { rat_mul up_n($b, $c), up_d($b, $c), $c, 1; if rok { return 1; } return 0; }
        elif $a == 6 { rat_add $b, rn_add_ad, $c, rn_add_bd; if rok { return 1; } return 0; }
        elif $a == 7 { rn_add_ad = $b; rn_add_bd = $c; return 1; }
        elif $a == 8 {
            rat_mul up_n($b, rn_add_idx), up_d($b, rn_add_idx), up_n($c, rn_add_j), up_d($c, rn_add_j);
            if not rok { poly_ok = false; return 0; }
            local tn37 = rn; local td37 = rd;
            rat_add up_n(rn_add_r, rn_add_idx + rn_add_j), up_d(rn_add_r, rn_add_idx + rn_add_j), tn37, td37;
            if not rok { poly_ok = false; return 0; }
            up_set rn_add_r, rn_add_idx + rn_add_j, rn, rd;
            return 1;
        } elif $a == 9 { rn_add_r = $b; rn_add_j = $c; return 1; }
        elif $a == 10 {
            if $b == 1 { delete rn_sv_hn; delete rn_sv_hd; delete rn_sv_sn; delete rn_sv_sd; return 1; }
            if $b == 2 { add up_n($c, rn_add_idx) to rn_sv_hn; add up_d($c, rn_add_idx) to rn_sv_hd; return 1; }
            if $b == 3 { add up_n($c, rn_add_idx) to rn_sv_sn; add up_d($c, rn_add_idx) to rn_sv_sd; return 1; }
            if $b == 4 { if $c == 0 { return length(rn_sv_hn); } return length(rn_sv_sn); }
            if $b == 5 { up_set $c, rn_add_idx, rn_sv_hn[rn_add_idx + 1], rn_sv_hd[rn_add_idx + 1]; return 1; }
            if $b == 6 { up_set $c, rn_add_idx, rn_sv_sn[rn_add_idx + 1], rn_sv_sd[rn_add_idx + 1]; return 1; }
            rn_cur_sp = $c; return 1;
        } elif $a == 11 {
            if $b == 1 { add (rmt_k[$c] - rn_add_j) to rmt_k; add rmt_n[$c] to rmt_n; add rmt_d[$c] to rmt_d; return 1; }
            if $b == 2 { add $c to rmp_start; add (length(rmt_k) - $c + 1) to rmp_len; return length(rmp_start); }
            rat_mul rmt_n[$c], rmt_d[$c], rn_add_idx, 1;
            if not rok { poly_ok = false; return 0; }
            if rn != 0 { add (rmt_k[$c] - rn_add_j) to rmt_k; add rn to rmt_n; add rd to rmt_d; }
            return 1;
        } elif $a == 12 {
            if $b == 1 { rmp_mp_reset; return 1; }
            if $b == 2 { poly_new; return poly_new; }
            if $b == 3 {
                local k12 = rmt_k[$c];
                poly_mono_exp[1] = rmp_key_var_deg(k12, 0);
                poly_mono_exp[2] = rmp_key_var_deg(k12, 1);
                poly_mono_exp[3] = rmp_key_var_deg(k12, 2);
                poly_mono_exp[4] = rmp_key_var_deg(k12, 3);
                poly_add_mono rn_add_r, rmt_n[$c], rmt_d[$c];
                if poly_ok { return 1; }
                return 0;
            }
            if $b == 4 {
                if $c == 0 { poly_gcd rn_add_idx, rn_add_j; if poly_ok { return poly_gcd; } return 0; }
                poly_div_exact rn_add_idx, rn_add_j;
                if pdiv_ok and poly_ok { return poly_div_exact; }
                return 0;
            }
            if $b == 5 { return pt_count; }
            if pt_poly[$c] != rn_add_r or pt_n[$c] == 0 { return 0; }
            local base12 = ($c - 1) * 4;
            local k12b = pt_exp[base12 + 1] + 256 * pt_exp[base12 + 2] + 65536 * pt_exp[base12 + 3] + 16777216 * pt_exp[base12 + 4];
            add length(rmt_k) + 1 to rmp_start; add 1 to rmp_len;
            add k12b to rmt_k; add pt_n[$c] to rmt_n; add pt_d[$c] to rmt_d;
            return length(rmp_start);
        }
        return 0;
    }
    err = "";
    return 0;
}
