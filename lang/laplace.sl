# Forward and Inverse Laplace Transform engine for symSC (Task 5).
# Supports polynomials, half-integer powers, exponentials, trig/hyperbolic,
# frequency shift, frequency differentiation, partial fractions, repeated
# linear & repeated quadratic poles, and symbolic parameter systems.

native sp_op(op, a, b, c);
native la_op(op, a, b, c);
native as_op(op, a, b, c);

fn sl_lp_div(a, b) {
    return sp_op(11, mkmul(a, mkpow(b, -1)), 0, 0);
}

fn sl_lp_exp(u) {
    if (iszero(u)) { return mknum(1, 1); }
    return mkpowexpr(mkvar("e"), u);
}

# Extract u from e^u (returns 0 if node is not base-e exponential)
fn sl_lp_get_exp_arg(n) {
    let k = nk(n);
    if (k == K_EXP) { return na(n); }
    if (k == K_POWE && nk(na(n)) == K_E) { return nb(n); }
    return 0;
}

# Extract positive integer exponent n >= 1 from t or t^n (0 if not t^n)
fn sl_lp_get_t_pow(n, tv) {
    if (isvar(n, tv) == 1) { return 1; }
    if (nk(n) == K_POW && isvar(na(n), tv) == 1 && nden(n) == 1 && nnum(n) >= 1 && nnum(n) <= 20) {
        return nnum(n);
    }
    if (nk(n) == K_POWE && isvar(na(n), tv) == 1 && nk(nb(n)) == K_NUM && nden(nb(n)) == 1 && nnum(nb(n)) >= 1 && nnum(nb(n)) <= 20) {
        return nnum(nb(n));
    }
    return 0;
}

# Extract odd numerator m >= -1 of half-integer power t^(m/2) (returns -999 if not)
fn sl_lp_get_half_pow(n, tv) {
    if (nk(n) == K_SQRT && isvar(na(n), tv) == 1) { return 1; }
    if (nk(n) == K_POW && nden(n) == 1 && nk(na(n)) == K_SQRT && isvar(na(na(n)), tv) == 1) {
        let e = nnum(n);
        if (e >= -1 && e <= 41) { return e; }
    }
    if (nk(n) == K_POWE && isvar(na(n), tv) == 1 && nk(nb(n)) == K_NUM && nden(nb(n)) == 2) {
        let m = nnum(nb(n));
        if (m >= -1 && m <= 41) { return m; }
    }
    return -999;
}

# Flatten a multiplicative tree into a K.List of atomic factors
fn sl_lp_mul_collect(n) {
    if (nk(n) == K_MUL) {
        let l1 = sl_lp_mul_collect(na(n));
        let l2 = sl_lp_mul_collect(nb(n));
        let c1 = la_op(15, 4, l1, 0);
        let c2 = la_op(15, 4, l2, 0);
        la_op(15, 1, 0, 0);
        let i = 1;
        while (i <= c1) {
            la_op(15, 2, la_op(15, 5, l1, i), 0);
            i = i + 1;
        }
        i = 1;
        while (i <= c2) {
            la_op(15, 2, la_op(15, 5, l2, i), 0);
            i = i + 1;
        }
        return la_op(15, 3, 0, 0);
    }
    la_op(15, 1, 0, 0);
    la_op(15, 2, n, 0);
    return la_op(15, 3, 0, 0);
}

fn sl_lp_prod_skip(flist, skip_idx) {
    let cnt = la_op(15, 4, flist, 0);
    let prod = mknum(1, 1);
    let i = 1;
    while (i <= cnt) {
        if (i != skip_idx) {
            prod = mkmul(prod, la_op(15, 5, flist, i));
        }
        i = i + 1;
    }
    return prod;
}

fn sl_lp_fwd_core(g, tv, sv, depth) {
    if (depth > 8) { return 0; }
    let sv_node = mkvar(sv);
    if (sp_op(9, g, tv, 0) == 1) {
        return sl_lp_div(g, sv_node);
    }
    let tp = sl_lp_get_t_pow(g, tv);
    if (tp >= 1) {
        let fn_val = sp_op(1, 7, mknum(tp, 1), 0);
        return sl_lp_div(fn_val, mkpow(sv_node, tp + 1));
    }
    let hp = sl_lp_get_half_pow(g, tv);
    if (hp >= -1) {
        let gval = sp_op(1, 8, mknum(hp + 2, 2), 0);
        let spow = mkpowexpr(sv_node, mknum(0 - (hp + 2), 2));
        return sp_op(11, mkmul(gval, spow), 0, 0);
    }
    let eu = sl_lp_get_exp_arg(g);
    if (eu != 0) {
        if (sp_op(5, eu, tv, -1) == 1) {
            let a = sp_op(5, eu, tv, 1);
            let b = sp_op(5, eu, tv, 0);
            return sl_lp_div(sl_lp_exp(b), mkadd(sv_node, mkneg(a)));
        }
    }
    let k = nk(g);
    if (k == K_SIN || k == K_COS) {
        let u = na(g);
        if (sp_op(5, u, tv, -1) == 1) {
            let w = sp_op(5, u, tv, 1);
            let phi = sp_op(5, u, tv, 0);
            let den = mkadd(mkpow(sv_node, 2), mkpow(w, 2));
            if (iszero(phi)) {
                if (k == K_SIN) { return sl_lp_div(w, den); }
                return sl_lp_div(sv_node, den);
            }
            let cphi = integ_func(K_COS, phi);
            let sphi = integ_func(K_SIN, phi);
            if (k == K_SIN) {
                return sl_lp_div(mkadd(mkmul(w, cphi), mkmul(sv_node, sphi)), den);
            }
            return sl_lp_div(mkadd(mkmul(sv_node, cphi), mkneg(mkmul(w, sphi))), den);
        }
    }
    if (k == K_UNKNOWN) {
        let nm = ntxt(g);
        if (nm == "sinh" || nm == "cosh") {
            let u = na(g);
            if (sp_op(5, u, tv, -1) == 1) {
                let a = sp_op(5, u, tv, 1);
                let b = sp_op(5, u, tv, 0);
                let den = mkadd(mkpow(sv_node, 2), mkneg(mkpow(a, 2)));
                if (iszero(b)) {
                    if (nm == "sinh") { return sl_lp_div(a, den); }
                    return sl_lp_div(sv_node, den);
                }
                let cb = sp_op(1, 2, b, 0);
                let sb = sp_op(1, 1, b, 0);
                if (nm == "sinh") {
                    return sl_lp_div(mkadd(mkmul(a, cb), mkmul(sv_node, sb)), den);
                }
                return sl_lp_div(mkadd(mkmul(sv_node, cb), mkmul(a, sb)), den);
            }
        }
    }
    if (k == K_MUL) {
        let flist = sl_lp_mul_collect(g);
        let cnt = la_op(15, 4, flist, 0);
        # 1. Separate constant factors
        let c_prod = mknum(1, 1);
        let t_prod = mknum(1, 1);
        let has_c = 0;
        let i = 1;
        while (i <= cnt) {
            let fi = la_op(15, 5, flist, i);
            if (sp_op(9, fi, tv, 0) == 1) {
                c_prod = mkmul(c_prod, fi);
                has_c = 1;
            } else {
                t_prod = mkmul(t_prod, fi);
            }
            i = i + 1;
        }
        if (has_c == 1) {
            let sub_l = sl_lp_fwd(t_prod, tv, sv, depth + 1);
            if (sub_l == 0) { return 0; }
            return sp_op(11, mkmul(c_prod, sub_l), 0, 0);
        }
        # 2. First Shifting Theorem: e^(a*t + b) * h(t)
        i = 1;
        while (i <= cnt) {
            let fi = la_op(15, 5, flist, i);
            let arg = sl_lp_get_exp_arg(fi);
            if (arg != 0 && sp_op(5, arg, tv, -1) == 1) {
                let a = sp_op(5, arg, tv, 1);
                let b = sp_op(5, arg, tv, 0);
                let rem = sl_lp_prod_skip(flist, i);
                let H = sl_lp_fwd(rem, tv, sv, depth + 1);
                if (H != 0) {
                    let shifted = sp_op(3, H, sv, mkadd(sv_node, mkneg(a)));
                    return sp_op(11, mkmul(sl_lp_exp(b), shifted), 0, 0);
                }
            }
            i = i + 1;
        }
        # 3. Half-integer power product t^k * sqrt(t) -> t^(k + 1/2)
        let tot_half = 0;
        let all_tpow = 1;
        i = 1;
        while (i <= cnt && all_tpow == 1) {
            let fi = la_op(15, 5, flist, i);
            let tp_i = sl_lp_get_t_pow(fi, tv);
            if (tp_i >= 1) {
                tot_half = tot_half + 2 * tp_i;
            } else {
                let hp_i = sl_lp_get_half_pow(fi, tv);
                if (hp_i >= -1) {
                    tot_half = tot_half + hp_i;
                } else {
                    all_tpow = 0;
                }
            }
            i = i + 1;
        }
        if (all_tpow == 1 && tot_half >= -1 && tot_half % 2 != 0) {
            let gval = sp_op(1, 8, mknum(tot_half + 2, 2), 0);
            let spow = mkpowexpr(sv_node, mknum(0 - (tot_half + 2), 2));
            return sp_op(11, mkmul(gval, spow), 0, 0);
        }
        # 4. Frequency Differentiation Theorem: t^n * h(t) -> (-1)^n * d^n/ds^n H(s)
        i = 1;
        while (i <= cnt) {
            let fi = la_op(15, 5, flist, i);
            let n_pow = sl_lp_get_t_pow(fi, tv);
            if (n_pow >= 1 && n_pow <= 12) {
                let rem = sl_lp_prod_skip(flist, i);
                let H = sl_lp_fwd(rem, tv, sv, depth + 1);
                if (H != 0) {
                    let dH = sp_op(2, H, sv, n_pow);
                    if (n_pow % 2 == 1) {
                        dH = mkneg(dH);
                    }
                    return sp_op(11, dH, 0, 0);
                }
            }
            i = i + 1;
        }
    }
    # 5. Expand products/powers of sums such as (t + 1)^2 or (e^t - 1)^2
    if (k == K_MUL || (k == K_POW && nden(g) == 1 && nnum(g) >= 2 && nnum(g) <= 8)) {
        let ex = sp_op(10, g, 0, 0);
        if (ex != 0 && ex != g && nk(ex) == K_ADD) {
            return sl_lp_fwd(ex, tv, sv, depth + 1);
        }
    }
    return 0;
}

fn sl_lp_fwd(f, tv, sv, depth) {
    if (depth > 8) { return 0; }
    if (iszero(f)) { return mknum(0, 1); }
    if (nk(f) == K_ADD) {
        let la = sl_lp_fwd(na(f), tv, sv, depth + 1);
        if (la == 0) { return 0; }
        let lb = sl_lp_fwd(nb(f), tv, sv, depth + 1);
        if (lb == 0) { return 0; }
        return sp_op(11, mkadd(la, lb), 0, 0);
    }
    return sl_lp_fwd_core(f, tv, sv, depth);
}

# ---- Inverse Laplace Transform L^{-1}{F(s)}(t) ----------------------------

# Inverse Laplace of P(s) / (s - r)^k where deg_s(P) < k (k >= 1).
fn sl_lp_inv_lin_pow(P, r, k, tv, sv) {
    let tnode = mkvar(tv);
    let dp = sp_op(5, P, sv, -1);
    if (dp < 0) { return 0; }
    let max_j = dp;
    if (max_j >= k) { max_j = k - 1; }
    let sum = mknum(0, 1);
    let cur_d = P;
    let j = 0;
    while (j <= max_j) {
        let pj = cur_d;
        if (j > 0 || dp > 0) {
            pj = sp_op(3, cur_d, sv, r);
        }
        if (sp_op(12, pj, 0, 0) == 0) {
            let jf = sp_op(1, 7, mknum(j, 1), 0);
            let mf = sp_op(1, 7, mknum(k - 1 - j, 1), 0);
            let coef = sl_lp_div(pj, mkmul(jf, mf));
            let tpow = mknum(1, 1);
            if (k - 1 - j == 1) {
                tpow = tnode;
            } else {
                if (k - 1 - j > 1) {
                    tpow = mkpow(tnode, k - 1 - j);
                }
            }
            sum = mkadd(sum, mkmul(coef, tpow));
        }
        if (j < max_j) {
            cur_d = sp_op(2, cur_d, sv, 1);
        }
        j = j + 1;
    }
    if (sp_op(12, r, 0, 0) == 0) {
        sum = mkmul(sum, sl_lp_exp(mkmul(r, tnode)));
    }
    return sp_op(11, sum, 0, 0);
}

# Inverse Laplace of (alpha * s + beta) / ((s - r)^2 + delta_c)^k (k >= 1, delta_c != 0).
fn sl_lp_inv_quad_term(alpha, beta, r, delta_c, k, tv) {
    let tnode = mkvar(tv);
    let A = alpha;
    let B = sp_op(11, mkadd(beta, mkmul(alpha, r)), 0, 0);
    let sg = sign(delta_c);
    let is_hyp = 0;
    if (sg == -1 || sg == 3) {
        is_hyp = 1;
    } else {
        if (as_op(4, delta_c, mknum(0, 1), 0) == -1) {
            is_hyp = 1;
        }
    }
    let I_cur = 0;
    let J_cur = 0;
    if (is_hyp == 0) {
        let w = sp_op(7, delta_c, 0, 0);
        let wt = mkmul(w, tnode);
        I_cur = sl_lp_div(integ_func(K_SIN, wt), w);
        J_cur = integ_func(K_COS, wt);
        let m = 2;
        while (m <= k) {
            let J_next = sl_lp_div(mkmul(tnode, I_cur), mknum(2 * (m - 1), 1));
            let num_I = mkadd(mkmul(mknum(2 * m - 3, 1), I_cur), mkneg(mkmul(tnode, J_cur)));
            let I_next = sl_lp_div(num_I, mkmul(mknum(2 * (m - 1), 1), delta_c));
            I_cur = I_next;
            J_cur = J_next;
            m = m + 1;
        }
    } else {
        let pos_d = sp_op(11, mkneg(delta_c), 0, 0);
        let a = sp_op(7, pos_d, 0, 0);
        let at = mkmul(a, tnode);
        I_cur = sl_lp_div(sp_op(1, 1, at, 0), a);
        J_cur = sp_op(1, 2, at, 0);
        let m = 2;
        while (m <= k) {
            let J_next = sl_lp_div(mkmul(tnode, I_cur), mknum(2 * (m - 1), 1));
            let num_I = mkadd(mkmul(tnode, J_cur), mkneg(mkmul(mknum(2 * m - 3, 1), I_cur)));
            let I_next = sl_lp_div(num_I, mkmul(mknum(2 * (m - 1), 1), pos_d));
            I_cur = I_next;
            J_cur = J_next;
            m = m + 1;
        }
    }
    let comb = mkadd(mkmul(A, J_cur), mkmul(B, I_cur));
    if (sp_op(12, r, 0, 0) == 0) {
        comb = mkmul(sl_lp_exp(mkmul(r, tnode)), comb);
    }
    return sp_op(11, comb, 0, 0);
}

# Polynomial quotient or remainder on dividing P(s) by monic Q0(s) = s^2 + b*s + c.
# which == 0 returns quotient Q(s), which == 1 returns remainder (alpha*s + beta).
fn sl_lp_divmod_monic_quad(P, b, c, sv, which) {
    let snode = mkvar(sv);
    let q0 = mkadd(mkpow(snode, 2), mkadd(mkmul(b, snode), c));
    let rem = sp_op(10, P, 0, 0);
    let quot = mknum(0, 1);
    let deg = sp_op(5, rem, sv, -1);
    let guard = 0;
    while (deg >= 2 && guard <= 24) {
        let lc = sp_op(5, rem, sv, deg);
        if (sp_op(12, lc, 0, 0) == 1) {
            guard = 99;
        } else {
            let spow = mknum(1, 1);
            if (deg - 2 == 1) {
                spow = snode;
            } else {
                if (deg - 2 > 1) {
                    spow = mkpow(snode, deg - 2);
                }
            }
            let qterm = mkmul(lc, spow);
            quot = mkadd(quot, qterm);
            rem = sp_op(10, mkadd(rem, mkneg(mkmul(qterm, q0))), 0, 0);
            deg = sp_op(5, rem, sv, -1);
            guard = guard + 1;
        }
    }
    if (which == 0) { return sp_op(11, quot, 0, 0); }
    return sp_op(11, rem, 0, 0);
}

# Inverse Laplace of P(s) / (a2*s^2 + a1*s + a0)^k where deg(P) < 2*k.
fn sl_lp_inv_quad_pow(P, a2, a1, a0, k, tv, sv) {
    let scale = mkpow(a2, 0 - k);
    let P_mon = sp_op(10, mkmul(P, scale), 0, 0);
    let b = sl_lp_div(a1, a2);
    let c = sl_lp_div(a0, a2);
    let r = sp_op(11, mkmul(mknum(-1, 2), b), 0, 0);
    let delta_c = sp_op(11, mkadd(c, mkmul(mknum(-1, 4), mkpow(b, 2))), 0, 0);
    if (sp_op(12, delta_c, 0, 0) == 1) {
        return sl_lp_inv_lin_pow(P_mon, r, 2 * k, tv, sv);
    }
    # Check if real quadratic factors into two distinct simple rational/symbolic linear roots
    # ONLY when k == 1 and delta_c < 0? No: cosh/sinh output is ALREADY cleaner and exact for k >= 1!
    # Wait: for partial fractions like 1/(s^2 - 1), cosh/sinh gives sinh(t), which equals 1/2*e^t - 1/2*e^(-t)!
    let cur_P = P_mon;
    let m = k;
    let total = mknum(0, 1);
    while (m >= 1) {
        let rem = cur_P;
        if (m > 1) {
            rem = sl_lp_divmod_monic_quad(cur_P, b, c, sv, 1);
            cur_P = sl_lp_divmod_monic_quad(cur_P, b, c, sv, 0);
        }
        let alpha = sp_op(5, rem, sv, 1);
        let beta = sp_op(5, rem, sv, 0);
        if (sp_op(12, alpha, 0, 0) == 0 || sp_op(12, beta, 0, 0) == 0) {
            let term = sl_lp_inv_quad_term(alpha, beta, r, delta_c, m, tv);
            total = mkadd(total, term);
        }
        m = m - 1;
    }
    return sp_op(11, total, 0, 0);
}

# Check if Q(s) is a single prime-power c * (linear)^k or c * (quadratic)^k.
# If so, invert P(s) / Q(s) directly; otherwise return 0.
fn sl_lp_try_prime_pow(P, Q, tv, sv) {
    let dd = sp_op(5, Q, sv, -1);
    if (dd == 1) {
        let a1 = sp_op(5, Q, sv, 1);
        let a0 = sp_op(5, Q, sv, 0);
        let r = sl_lp_div(mkneg(a0), a1);
        return sl_lp_inv_lin_pow(sl_lp_div(P, a1), r, 1, tv, sv);
    }
    if (dd == 2) {
        let a2 = sp_op(5, Q, sv, 2);
        let a1 = sp_op(5, Q, sv, 1);
        let a0 = sp_op(5, Q, sv, 0);
        return sl_lp_inv_quad_pow(P, a2, a1, a0, 1, tv, sv);
    }
    let fq = sp_op(6, Q, sv, 0);
    let flist = sl_lp_mul_collect(fq);
    let cnt = la_op(15, 4, flist, 0);
    let c_fac = mknum(1, 1);
    let base_poly = 0;
    let base_exp = 0;
    let s_fac_cnt = 0;
    let i = 1;
    while (i <= cnt) {
        let fi = la_op(15, 5, flist, i);
        if (sp_op(9, fi, sv, 0) == 1) {
            c_fac = mkmul(c_fac, fi);
        } else {
            s_fac_cnt = s_fac_cnt + 1;
            if (nk(fi) == K_POW && nden(fi) == 1 && nnum(fi) >= 1) {
                base_poly = na(fi);
                base_exp = nnum(fi);
            } else {
                base_poly = fi;
                base_exp = 1;
            }
        }
        i = i + 1;
    }
    if (s_fac_cnt == 1 && base_poly != 0) {
        let bd = sp_op(5, base_poly, sv, -1);
        let P_scaled = sl_lp_div(P, c_fac);
        if (bd == 1) {
            let a1 = sp_op(5, base_poly, sv, 1);
            let a0 = sp_op(5, base_poly, sv, 0);
            let r = sl_lp_div(mkneg(a0), a1);
            let P_mon = mkmul(P_scaled, mkpow(a1, 0 - base_exp));
            return sl_lp_inv_lin_pow(P_mon, r, base_exp, tv, sv);
        }
        if (bd == 2) {
            let a2 = sp_op(5, base_poly, sv, 2);
            let a1 = sp_op(5, base_poly, sv, 1);
            let a0 = sp_op(5, base_poly, sv, 0);
            return sl_lp_inv_quad_pow(P_scaled, a2, a1, a0, base_exp, tv, sv);
        }
    }
    return 0;
}

# Symbolic Bezout partial-fraction split: P / (D1 * D2) = A / D1 + B / D2
# for coprime D1, D2 with deg(D1) + deg(D2) <= 10.
fn sl_lp_bezout_split(P, D1, D2, tv, sv, depth) {
    let d1 = sp_op(5, D1, sv, -1);
    let d2 = sp_op(5, D2, sv, -1);
    if (d1 < 1 || d2 < 1 || d1 + d2 > 10) {
        return 0;
    }
    let d = d1 + d2;
    la_op(11, d, d + 1, 0);
    let m = 0;
    while (m < d) {
        let r = m + 1;
        let j = 0;
        while (j < d1) {
            let deg2 = m - j;
            if (deg2 >= 0 && deg2 <= d2) {
                la_op(5, r, j + 1, sp_op(5, D2, sv, deg2));
            }
            j = j + 1;
        }
        j = 0;
        while (j < d2) {
            let deg1 = m - j;
            if (deg1 >= 0 && deg1 <= d1) {
                la_op(5, r, d1 + j + 1, sp_op(5, D1, sv, deg1));
            }
            j = j + 1;
        }
        la_op(5, r, d + 1, sp_op(5, P, sv, m));
        m = m + 1;
    }
    let rk = sl_la_gj_elim(d, d);
    if (rk < d) {
        la_op(2, 0, 0, 0);
        return 0;
    }
    let snode = mkvar(sv);
    let A = mknum(0, 1);
    let j = 0;
    while (j < d1) {
        let uj = la_op(4, j + 1, d + 1, 0);
        if (sp_op(12, uj, 0, 0) == 0) {
            if (j == 0) { A = mkadd(A, uj); }
            else {
                if (j == 1) { A = mkadd(A, mkmul(uj, snode)); }
                else { A = mkadd(A, mkmul(uj, mkpow(snode, j))); }
            }
        }
        j = j + 1;
    }
    let B = mknum(0, 1);
    j = 0;
    while (j < d2) {
        let vj = la_op(4, d1 + j + 1, d + 1, 0);
        if (sp_op(12, vj, 0, 0) == 0) {
            if (j == 0) { B = mkadd(B, vj); }
            else {
                if (j == 1) { B = mkadd(B, mkmul(vj, snode)); }
                else { B = mkadd(B, mkmul(vj, mkpow(snode, j))); }
            }
        }
        j = j + 1;
    }
    la_op(2, 0, 0, 0);
    let t1 = mknum(0, 1);
    if (sp_op(12, A, 0, 0) == 0) {
        t1 = sl_lp_inv_rat(sp_op(11, A, 0, 0), D1, tv, sv, depth + 1);
        if (t1 == 0) { return 0; }
    }
    let t2 = mknum(0, 1);
    if (sp_op(12, B, 0, 0) == 0) {
        t2 = sl_lp_inv_rat(sp_op(11, B, 0, 0), D2, tv, sv, depth + 1);
        if (t2 == 0) { return 0; }
    }
    return sp_op(11, mkadd(t1, t2), 0, 0);
}

fn sl_lp_inv_sum_terms(expr, tv, sv, depth) {
    if (nk(expr) == K_ADD) {
        let r1 = sl_lp_inv_sum_terms(na(expr), tv, sv, depth);
        if (r1 == 0) { return 0; }
        let r2 = sl_lp_inv_sum_terms(nb(expr), tv, sv, depth);
        if (r2 == 0) { return 0; }
        return sp_op(11, mkadd(r1, r2), 0, 0);
    }
    let num = sp_op(4, expr, sv, 0);
    let den = sp_op(4, expr, sv, 1);
    if (sp_op(12, num, 0, 0) == 1) { return mknum(0, 1); }
    let pp = sl_lp_try_prime_pow(num, den, tv, sv);
    if (pp != 0) { return pp; }
    return sl_lp_inv_rat(num, den, tv, sv, depth + 1);
}

fn sl_lp_inv_rat(P, Q, tv, sv, depth) {
    if (depth > 8) { return 0; }
    if (sp_op(12, P, 0, 0) == 1) { return mknum(0, 1); }

    # 1. Try built-in Q[s] partial fraction decomposition first unless Q is pure a2*s^2 + a0 (cosh/sinh)
    if (depth == 0) {
        let qd = sl_sp_poly_deg(Q, sv);
        let pure_quad = 0;
        if (qd == 2 && sp_op(12, sl_sp_poly_coeff(Q, sv, 1), 0, 0) == 1) {
            pure_quad = 1;
        }
        if (qd >= 2 && pure_quad == 0) {
            let rat_expr = sl_lp_div(P, Q);
            let ap = alg_main(5, rat_expr, sv, 0);
            la_op(21, 0, 0, 0);
            if (ap != 0 && nk(ap) == K_ADD) {
                let ap_res = sl_lp_inv_sum_terms(ap, tv, sv, depth + 1);
                if (ap_res != 0) { return ap_res; }
            }
        }
    }
    let pp = sl_lp_try_prime_pow(P, Q, tv, sv);
    if (pp != 0) { return pp; }

    # 2. Factor Q(s) into coprime factors D1(s) * D2(s) and split via symbolic Bezout matrix
    let fq = sp_op(6, Q, sv, 0);
    let flist = sl_lp_mul_collect(fq);
    let cnt = la_op(15, 4, flist, 0);
    let c_fac = mknum(1, 1);
    let d1_poly = 0;
    let d2_poly = mknum(1, 1);
    let s_cnt = 0;
    let i = 1;
    while (i <= cnt) {
        let fi = la_op(15, 5, flist, i);
        if (sp_op(9, fi, sv, 0) == 1) {
            c_fac = mkmul(c_fac, fi);
        } else {
            s_cnt = s_cnt + 1;
            if (s_cnt == 1) {
                d1_poly = fi;
            } else {
                d2_poly = mkmul(d2_poly, fi);
            }
        }
        i = i + 1;
    }
    if (s_cnt >= 2 && d1_poly != 0) {
        let P_scaled = sl_lp_div(P, c_fac);
        return sl_lp_bezout_split(P_scaled, d1_poly, d2_poly, tv, sv, depth);
    }

    # 3. Unfactored symbolic polynomial of degree >= 3: try extracting a root via solve_univariate
    let rlist = solve_univariate(Q, sv);
    la_op(21, 0, 0, 0);
    if (rlist != 0 && la_op(15, 4, rlist, 0) >= 1) {
        let r0 = la_op(15, 5, rlist, 1);
        let snode = mkvar(sv);
        let lin = mkadd(snode, mkneg(r0));
        let k_mult = 0;
        let q_rem = Q;
        let div_ok = 1;
        while (div_ok == 1) {
            let v_at = sp_op(3, q_rem, sv, r0);
            if (sp_op(12, v_at, 0, 0) == 1) {
                q_rem = sp_op(10, integ_div(q_rem, lin), 0, 0);
                if (q_rem == 0) {
                    div_ok = 0;
                } else {
                    k_mult = k_mult + 1;
                }
            } else {
                div_ok = 0;
            }
        }
        if (k_mult >= 1 && q_rem != 0) {
            let d_rem = sp_op(5, q_rem, sv, -1);
            let lin_pow = mkpow(lin, k_mult);
            if (d_rem == 0) {
                let c0 = sp_op(5, q_rem, sv, 0);
                return sl_lp_inv_lin_pow(sl_lp_div(P, c0), r0, k_mult, tv, sv);
            }
            if (d_rem >= 1) {
                return sl_lp_bezout_split(P, lin_pow, q_rem, tv, sv, depth);
            }
        }
    }
    return 0;
}

# Invert c * s^(-m/2) (odd positive integer m >= 1) -> c * t^(m/2 - 1) / Gamma(m/2).
fn sl_lp_inv_nonrat_term(term, tv, sv) {
    let flist = sl_lp_mul_collect(term);
    let cnt = la_op(15, 4, flist, 0);
    let c_prod = mknum(1, 1);
    let tot_neg_half = 0;
    let i = 1;
    while (i <= cnt) {
        let fi = la_op(15, 5, flist, i);
        if (sp_op(9, fi, sv, 0) == 1) {
            c_prod = mkmul(c_prod, fi);
        } else {
            if (isvar(fi, sv) == 1) {
                tot_neg_half = tot_neg_half - 2;
            } else {
                if (nk(fi) == K_POW && isvar(na(fi), sv) == 1 && nden(fi) == 1) {
                    tot_neg_half = tot_neg_half - 2 * nnum(fi);
                } else {
                    if (nk(fi) == K_SQRT && isvar(na(fi), sv) == 1) {
                        tot_neg_half = tot_neg_half - 1;
                    } else {
                        if (nk(fi) == K_POW && nk(na(fi)) == K_SQRT && isvar(na(na(fi)), sv) == 1 && nden(fi) == 1) {
                            tot_neg_half = tot_neg_half - nnum(fi);
                        } else {
                            if (nk(fi) == K_POWE && isvar(na(fi), sv) == 1 && nk(nb(fi)) == K_NUM && nden(nb(fi)) == 2) {
                                tot_neg_half = tot_neg_half - nnum(nb(fi));
                            } else {
                                return 0;
                            }
                        }
                    }
                }
            }
        }
        i = i + 1;
    }
    if (tot_neg_half <= 0) {
        return sp_op(8, 2, 0, 0);
    }
    if (tot_neg_half % 2 == 0) {
        let k_int = tot_neg_half / 2;
        let fn_val = sp_op(1, 7, mknum(k_int - 1, 1), 0);
        let tpow = mknum(1, 1);
        if (k_int - 1 == 1) { tpow = mkvar(tv); }
        else { if (k_int - 1 > 1) { tpow = mkpow(mkvar(tv), k_int - 1); } }
        return sl_lp_div(mkmul(c_prod, tpow), fn_val);
    }
    let gval = sp_op(1, 8, mknum(tot_neg_half, 2), 0);
    let tpow_h = mkpowexpr(mkvar(tv), mknum(tot_neg_half - 2, 2));
    return sl_lp_div(mkmul(c_prod, tpow_h), gval);
}

fn sl_lp_split_inv_sum(expr, sv, want_rat) {
    if (nk(expr) == K_ADD) {
        let a = sl_lp_split_inv_sum(na(expr), sv, want_rat);
        let b = sl_lp_split_inv_sum(nb(expr), sv, want_rat);
        return mkadd(a, b);
    }
    let is_r = as_op(10, expr, sv, 0);
    if (want_rat == 1) {
        if (is_r == 1) { return expr; }
        return mknum(0, 1);
    }
    if (is_r == 0) { return expr; }
    return mknum(0, 1);
}

fn sl_lp_inv_nonrat_sum(expr, tv, sv) {
    if (iszero(expr)) { return mknum(0, 1); }
    if (nk(expr) == K_ADD) {
        let r1 = sl_lp_inv_nonrat_sum(na(expr), tv, sv);
        if (r1 == 0) { return 0; }
        let r2 = sl_lp_inv_nonrat_sum(nb(expr), tv, sv);
        if (r2 == 0) { return 0; }
        return sp_op(11, mkadd(r1, r2), 0, 0);
    }
    return sl_lp_inv_nonrat_term(expr, tv, sv);
}

fn sl_lp_inv(F, tv, sv) {
    if (sp_op(12, F, 0, 0) == 1) {
        return mknum(0, 1);
    }
    let F_rat = sl_lp_split_inv_sum(F, sv, 1);
    let F_nrat = sl_lp_split_inv_sum(F, sv, 0);
    let out = mknum(0, 1);

    if (sp_op(12, F_rat, 0, 0) == 0 || iszero(F_nrat)) {
        let num = sp_op(4, F_rat, sv, 0);
        let den = sp_op(4, F_rat, sv, 1);
        if (sp_op(12, num, 0, 0) == 0) {
            let dn = sp_op(5, num, sv, -1);
            let dd = sp_op(5, den, sv, -1);
            if (dn < 0 || dd < 0) {
                return sp_op(8, 3, 0, 0);
            }
            if (dd == 0 || dn >= dd) {
                return sp_op(8, 2, 0, 0);
            }
            let r_part = sl_lp_inv_rat(num, den, tv, sv, 0);
            if (r_part == 0) {
                return sp_op(8, 3, 0, 0);
            }
            out = mkadd(out, r_part);
        }
    }
    if (iszero(F_nrat) == 0) {
        let nr_part = sl_lp_inv_nonrat_sum(F_nrat, tv, sv);
        if (nr_part == 0) {
            return sp_op(8, 3, 0, 0);
        }
        out = mkadd(out, nr_part);
    }
    return sp_op(11, out, 0, 0);
}

# ---- Shared Bytecode Helpers for Polynomial/Rational/Special Functions ----

fn sl_sp_split_rat(expr, vname, want_den) {
    let cur = sp_op(14, expr, 0, 0);
    let flist = sl_lp_mul_collect(cur);
    let cnt = la_op(15, 4, flist, 0);
    let num = 0;
    let den = 0;
    let i = 1;
    while (i <= cnt) {
        let f = la_op(15, 5, flist, i);
        let fk = nk(f);
        if (fk == K_POW && nden(f) == 1 && nnum(f) < 0) {
            let df = mkpow(na(f), 0 - nnum(f));
            if (den == 0) { den = df; } else { den = mkmul(den, df); }
        } else {
            if (fk == K_POWE && nk(nb(f)) == K_NUM && nnum(nb(f)) < 0) {
                let df2 = mkpowexpr(na(f), mknum(0 - nnum(nb(f)), nden(nb(f))));
                if (den == 0) { den = df2; } else { den = mkmul(den, df2); }
            } else {
                if (fk == K_NUM && nden(f) > 1) {
                    if (nnum(f) != 1) {
                        let nf = mknum(nnum(f), 1);
                        if (num == 0) { num = nf; } else { num = mkmul(num, nf); }
                    }
                    let df3 = mknum(nden(f), 1);
                    if (den == 0) { den = df3; } else { den = mkmul(den, df3); }
                } else {
                    if (num == 0) { num = f; } else { num = mkmul(num, f); }
                }
            }
        }
        i = i + 1;
    }
    if (num == 0) { num = mknum(1, 1); }
    if (den == 0) { den = mknum(1, 1); }
    if (want_den == 1) { return den; }
    return num;
}

fn sl_sp_term_deg(t, vname) {
    let k = nk(t);
    if (k == K_MUL) {
        let da = sl_sp_term_deg(na(t), vname);
        if (da < 0) { return -1; }
        let db = sl_sp_term_deg(nb(t), vname);
        if (db < 0) { return -1; }
        return da + db;
    }
    if (isvar(t, vname) == 1) { return 1; }
    if (k == K_POW && nden(t) == 1 && nnum(t) >= 0 && isvar(na(t), vname) == 1) {
        return nnum(t);
    }
    if (sp_op(9, t, vname, 0) == 1) { return 0; }
    return -1;
}

fn sl_sp_term_coef(t, vname) {
    let k = nk(t);
    if (k == K_MUL) {
        return mkmul(sl_sp_term_coef(na(t), vname), sl_sp_term_coef(nb(t), vname));
    }
    if (isvar(t, vname) == 1) { return mknum(1, 1); }
    if (k == K_POW && nden(t) == 1 && nnum(t) >= 0 && isvar(na(t), vname) == 1) {
        return mknum(1, 1);
    }
    return t;
}

fn sl_sp_deg_sum(ex, vname) {
    if (nk(ex) == K_ADD) {
        let d1 = sl_sp_deg_sum(na(ex), vname);
        if (d1 < 0) { return -1; }
        let d2 = sl_sp_deg_sum(nb(ex), vname);
        if (d2 < 0) { return -1; }
        if (d2 > d1) { return d2; }
        return d1;
    }
    return sl_sp_term_deg(ex, vname);
}

fn sl_sp_poly_deg(e, vname) {
    if (e == 0) { return -1; }
    let ex = sp_op(10, e, 0, 0);
    if (iszero(ex)) { return 0; }
    return sl_sp_deg_sum(ex, vname);
}

fn sl_sp_coef_sum(ex, vname, deg) {
    if (nk(ex) == K_ADD) {
        return mkadd(sl_sp_coef_sum(na(ex), vname, deg), sl_sp_coef_sum(nb(ex), vname, deg));
    }
    if (sl_sp_term_deg(ex, vname) == deg) {
        return sl_sp_term_coef(ex, vname);
    }
    return mknum(0, 1);
}

fn sl_sp_poly_coeff(e, vname, deg) {
    if (e == 0) { return 0; }
    let ex = sp_op(10, e, 0, 0);
    if (iszero(ex)) { return mknum(0, 1); }
    return sp_op(11, sl_sp_coef_sum(ex, vname, deg), 0, 0);
}

fn sl_she_flags(x) {
    if (x == 0) { return 0; }
    let k = nk(x);
    if (k == K_EXP) { return 2; }
    if (k == K_POWE) {
        let f = 0;
        if (nk(na(x)) == K_E) { f = 2; }
        let fa = sl_she_flags(na(x));
        let fb = sl_she_flags(nb(x));
        if (fa == 3 || fb == 3 || (fa + fb >= 3) || (f == 2 && (fa == 1 || fb == 1))) { return 3; }
        if (fa > f) { f = fa; }
        if (fb > f) { f = fb; }
        return f;
    }
    if (k == K_UNKNOWN) {
        let tag = sp_op(14, x, 2, 0);
        let fu = sl_she_flags(na(x));
        if (tag >= 1 && tag <= 3) {
            if (fu >= 2) { return 3; }
            return 1;
        }
        return fu;
    }
    if (k == K_ADD || k == K_MUL) {
        let fa = sl_she_flags(na(x));
        let fb = sl_she_flags(nb(x));
        if (fa == 3 || fb == 3 || (fa == 1 && fb == 2) || (fa == 2 && fb == 1)) { return 3; }
        if (fa > fb) { return fa; }
        return fb;
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN) {
        return sl_she_flags(na(x));
    }
    return 0;
}

fn sl_she_rw(n) {
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_she_rw(na(n)), sl_she_rw(nb(n))); }
    if (k == K_MUL) { return mkmul(sl_she_rw(na(n)), sl_she_rw(nb(n))); }
    if (k == K_POW) { return mkpow(sl_she_rw(na(n)), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_she_rw(na(n)), sl_she_rw(nb(n))); }
    if (k == K_UNKNOWN) {
        let u = sl_she_rw(na(n));
        let tag = sp_op(14, n, 2, 0);
        if (tag >= 1 && tag <= 3) {
            let ee = mkvar("e");
            let ep = mkpowexpr(ee, u);
            let em = mkpowexpr(ee, mkneg(u));
            if (tag == 1) { return mkmul(mknum(1, 2), mkadd(ep, mkneg(em))); }
            if (tag == 2) { return mkmul(mknum(1, 2), mkadd(ep, em)); }
            return mkmul(mkadd(ep, mkneg(em)), mkpow(mkadd(ep, em), -1));
        }
        return sp_op(13, n, u, 0);
    }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN) {
        return sp_op(13, n, sl_she_rw(na(n)), 0);
    }
    return n;
}

fn sl_sp_hyp_exp_simp(root, allow_any) {
    if (root == 0 || nk(root) != K_ADD) { return 0; }
    let fl = sl_she_flags(root);
    if (fl == 0) { return 0; }
    if (allow_any == 0 && fl != 3) { return 0; }
    return sp_op(14, sl_she_rw(root), 1, 0);
}

fn sl_rms_base(f) {
    if (nk(f) == K_POW && nden(f) == 1) { return na(f); }
    return f;
}

fn sl_rms_exp(f) {
    if (nk(f) == K_POW && nden(f) == 1) { return nnum(f); }
    return 1;
}

fn sl_rms_pow(b, e) {
    if (e == 0) { return mknum(1, 1); }
    if (e == 1) { return b; }
    return mkpow(b, e);
}

fn sl_sp_rule_mul(node) {
    let flist = sl_lp_mul_collect(node);
    let n = la_op(15, 4, flist, 0);
    let hit_i = 0;
    let hit_j = 0;
    let new_i = 0;
    let new_j = 0;
    let extra = 0;
    let i = 1;
    while (i <= n && hit_i == 0) {
        let fi = la_op(15, 5, flist, i);
        let bi = sl_rms_base(fi);
        let ei = sl_rms_exp(fi);
        let ti = sp_op(14, bi, 2, 0);
        if (ei != 0 && ti > 0) {
            let ui = na(bi);
            let j = 1;
            while (j <= n && hit_i == 0) {
                if (j != i) {
                    let fj = la_op(15, 5, flist, j);
                    let bj = sl_rms_base(fj);
                    let ej = sl_rms_exp(fj);
                    let tj = sp_op(14, bj, 2, 0);
                    if (ej != 0 && tj > 0) {
                        let uj = na(bj);
                        if (ti == 7 && ei > 0 && tj == 7 && ej < 0) {
                            let d = mkadd(ui, mkneg(uj));
                            if (nk(d) == K_NUM && nden(d) == 1) {
                                let sh = nnum(d);
                                if (sh >= 1 && sh <= 8) {
                                    let prod = mknum(1, 1);
                                    let k = 1;
                                    while (k <= sh) {
                                        prod = mkmul(prod, mkadd(uj, mknum(k, 1)));
                                        k = k + 1;
                                    }
                                    hit_i = i; hit_j = j;
                                    new_i = sl_rms_pow(bi, ei - 1);
                                    new_j = sl_rms_pow(bj, ej + 1);
                                    extra = prod;
                                } else {
                                    if (sh <= -1 && sh >= -8) {
                                        let ash = 0 - sh;
                                        let prod = mknum(1, 1);
                                        let k = 1;
                                        while (k <= ash) {
                                            prod = mkmul(prod, mkadd(ui, mknum(k, 1)));
                                            k = k + 1;
                                        }
                                        hit_i = i; hit_j = j;
                                        new_i = sl_rms_pow(bi, ei - 1);
                                        new_j = sl_rms_pow(bj, ej + 1);
                                        extra = mkpow(prod, -1);
                                    }
                                }
                            }
                        } else {
                            if (same(ui, uj) == 1) {
                                if (ti == 1 && ei > 0 && tj == 2 && ej < 0) {
                                    let m = ei;
                                    if (0 - ej < m) { m = 0 - ej; }
                                    hit_i = i; hit_j = j;
                                    new_i = sl_rms_pow(bi, ei - m);
                                    new_j = sl_rms_pow(bj, ej + m);
                                    extra = sl_rms_pow(sp_op(1, 3, ui, 0), m);
                                } else {
                                    if (ti == 3 && ei > 0 && tj == 2 && ej > 0) {
                                        let m = ei;
                                        if (ej < m) { m = ej; }
                                        hit_i = i; hit_j = j;
                                        new_i = sl_rms_pow(bi, ei - m);
                                        new_j = sl_rms_pow(bj, ej - m);
                                        extra = sl_rms_pow(sp_op(1, 1, ui, 0), m);
                                    } else {
                                        if (ti == 1 && ei > 0 && tj == 3 && ej < 0) {
                                            let m = ei;
                                            if (0 - ej < m) { m = 0 - ej; }
                                            hit_i = i; hit_j = j;
                                            new_i = sl_rms_pow(bi, ei - m);
                                            new_j = sl_rms_pow(bj, ej + m);
                                            extra = sl_rms_pow(sp_op(1, 2, ui, 0), m);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                j = j + 1;
            }
        }
        i = i + 1;
    }
    if (hit_i == 0) { return 0; }
    let out = extra;
    i = 1;
    while (i <= n) {
        let cur_f = la_op(15, 5, flist, i);
        if (i == hit_i) { cur_f = new_i; }
        if (i == hit_j) { cur_f = new_j; }
        if (isone(cur_f) == 0) {
            out = mkmul(out, cur_f);
        }
        i = i + 1;
    }
    return out;
}

fn sl_sfc_collect(x, want_int) {
    if (nk(x) == K_ADD) {
        return mkadd(sl_sfc_collect(na(x), want_int), sl_sfc_collect(nb(x), want_int));
    }
    let is_i = sp_op(14, x, 4, 0);
    if (want_int == 1) {
        if (is_i >= 1) { return x; }
        return mknum(0, 1);
    }
    if (is_i == 0) { return x; }
    return mknum(0, 1);
}

fn sl_sfc_has_int(x) {
    if (nk(x) == K_ADD) {
        if (sl_sfc_has_int(na(x)) == 1) { return 1; }
        return sl_sfc_has_int(nb(x));
    }
    if (sp_op(14, x, 4, 0) >= 1) { return 1; }
    return 0;
}

fn sl_sp_floor_ceil_add(u, is_ceil) {
    if (nk(u) != K_ADD || sl_sfc_has_int(u) == 0) { return 0; }
    let isum = sl_sfc_collect(u, 1);
    let rsum = sl_sfc_collect(u, 0);
    if (iszero(rsum)) { return isum; }
    let fc = sp_op(14, rsum, 5, is_ceil);
    if (fc != 0) { return mkadd(isum, fc); }
    return mkadd(isum, sp_op(13, 0, rsum, is_ceil + 1));
}

fn sl_as_parity(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ADD) {
        let pa = sl_as_parity(na(n));
        if (pa == 0) { return 0; }
        let pb = sl_as_parity(nb(n));
        if (pb == 0) { return 0; }
        if ((pa == 2 && pb == 2) || (pa == 3 && pb == 3)) { return 2; }
        if ((pa == 2 && pb == 3) || (pa == 3 && pb == 2)) { return 3; }
        return 1;
    }
    if (k == K_MUL) {
        let pa = sl_as_parity(na(n));
        if (pa == 0) { return 0; }
        let pb = sl_as_parity(nb(n));
        if (pb == 0) { return 0; }
        if (pa == 2 || pb == 2) { return 2; }
        if (pa == 3 && pb == 3) { return 3; }
        return 1;
    }
    if (k == K_POW && nden(n) == 1 && nnum(n) >= 0) {
        if (nnum(n) == 0) { return 3; }
        return sl_as_parity(na(n));
    }
    return sp_op(14, n, 6, 0);
}

fn sl_as_pi_mult(arg) {
    if (arg == 0) { return 0; }
    if (nk(arg) == K_PI) { return 3; }
    if (nk(arg) != K_MUL) { return 0; }
    let flist = sl_lp_mul_collect(arg);
    let cnt = la_op(15, 4, flist, 0);
    let pi_cnt = 0;
    let p = 3;
    let has_f = 0;
    let i = 1;
    while (i <= cnt) {
        let fi = la_op(15, 5, flist, i);
        if (nk(fi) == K_PI) {
            pi_cnt = pi_cnt + 1;
        } else {
            let pi2 = sl_as_parity(fi);
            if (pi2 == 0) { return 0; }
            has_f = 1;
            if (p == 2 || pi2 == 2) { p = 2; }
            else { if (p == 3 && pi2 == 3) { p = 3; } else { p = 1; } }
        }
        i = i + 1;
    }
    if (pi_cnt != 1 || has_f == 0) { return 0; }
    return p;
}

fn sl_as_is_real(n) {
    if (n == 0) { return 1; }
    let k = nk(n);
    if (k == K_I || k == K_UN) { return 0; }
    if (k == K_VAR) { return sp_op(14, n, 7, 0); }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        if (sl_as_is_real(na(n)) == 0) { return 0; }
        return sl_as_is_real(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN || k == K_SGN || k == K_APPROX) {
        return sl_as_is_real(na(n));
    }
    return 1;
}

fn sl_as_find_var(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_VAR && sp_op(14, n, 8, 0) == 0) { return n; }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        let v1 = sl_as_find_var(na(n));
        if (v1 == -1) { return -1; }
        let v2 = sl_as_find_var(nb(n));
        if (v2 == -1) { return -1; }
        if (v1 == 0) { return v2; }
        if (v2 == 0 || same(v1, v2) == 1) { return v1; }
        return -1;
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN || k == K_SGN) {
        return sl_as_find_var(na(n));
    }
    return 0;
}

fn sl_as_apply_cmp(cn) {
    if (cn == 0) { return as_op(13, 3, 0, 0); }
    let k = nk(cn);
    if (k == K_BOOL) {
        if (nnum(cn) == 0) { return as_op(13, 4, 0, 0); }
        return 1;
    }
    if (k != K_CMP) { return as_op(13, 3, 0, 0); }
    let op = nnum(cn);
    if (op == 6) {
        if (sl_as_apply_cmp(na(cn)) == 0) { return 0; }
        return sl_as_apply_cmp(nb(cn));
    }
    let lhs = na(cn);
    let rhs = nb(cn);
    let diff = sp_op(10, mkadd(lhs, mkneg(rhs)), 0, 0);
    let vn = sl_as_find_var(diff);
    if (vn == -1) { return as_op(13, 3, 0, 0); }
    if (vn == 0) { return as_op(15, lhs, rhs, op); }
    let vnm = ntxt(vn);
    if (sl_sp_poly_deg(diff, vnm) != 1) { return as_op(13, 3, 0, 0); }
    let c1 = sl_sp_poly_coeff(diff, vnm, 1);
    let c0 = sl_sp_poly_coeff(diff, vnm, 0);
    return as_op(16, vnm, op + 10 * sp_op(14, c1, 9, c0), sl_lp_div(mkneg(c0), c1));
}

fn laplace_main(op, f, tv, sv) {
    if (op == 1) {
        let res = sl_lp_fwd(f, tv, sv, 0);
        if (res == 0) { return sp_op(8, 1, 0, 0); }
        return res;
    }
    if (op == 2) { return sl_lp_inv(f, tv, sv); }
    if (op == 3) { return sl_sp_split_rat(f, tv, sv); }
    if (op == 4) {
        if (sv == -2) {
            let num = sl_sp_split_rat(f, tv, 0);
            let den = sl_sp_split_rat(f, tv, 1);
            if (sl_sp_poly_deg(num, tv) < 0 || sl_sp_poly_deg(den, tv) < 0) { return 0; }
            return 1;
        }
        if (sv < 0) { return sl_sp_poly_deg(f, tv); }
        return sl_sp_poly_coeff(f, tv, sv);
    }
    if (op == 5) { return sl_sp_hyp_exp_simp(f, tv); }
    if (op == 6) { return sl_sp_rule_mul(f); }
    if (op == 7) { return sl_sp_floor_ceil_add(f, sv); }
    if (op == 8) { return sl_as_parity(f); }
    if (op == 9) { return sl_as_pi_mult(f); }
    if (op == 10) { return sl_as_is_real(f); }
    if (op == 11) { return sl_as_apply_cmp(f); }
    return 0;
}
