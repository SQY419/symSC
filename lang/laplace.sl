# Forward and Inverse Laplace Transform engine for symSC (Task 5).
# Supports polynomials, half-integer powers, exponentials, trig/hyperbolic,
# frequency shift, frequency differentiation, partial fractions, repeated
# linear & repeated quadratic poles, and symbolic parameter systems.

native sp_op(op, a, b, c);
native la_op(op, a, b, c);
native as_op(op, a, b, c);
native alg_op(op, a, b, c);
native is_zero_strong(e);
native nt_node(s);
native nt_add(a, b);
native nt_mul(a, b);
native nt_div(a, b);
native nt_mod(a, b);
native nt_cmp(a, b);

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
    if (nk(n) == K_SQRT) {
        let p0 = sl_lp_get_t_pow(na(n), tv);
        if (p0 >= 1 && p0 % 2 == 1 && p0 <= 41) { return p0; }
    }
    if (nk(n) == K_POW && nden(n) == 1 && nk(na(n)) == K_SQRT) {
        let p1 = sl_lp_get_t_pow(na(na(n)), tv);
        let e = nnum(n);
        if (p1 >= 1 && e != 0) {
            let m1 = p1 * e;
            if (m1 >= -1 && m1 % 2 != 0 && m1 <= 41) { return m1; }
        }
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
    if (k == K_ABS) {
        let au = na(g);
        if (sl_lp_get_t_pow(au, tv) >= 1 || sl_lp_get_half_pow(au, tv) >= -1) {
            return sl_lp_fwd_core(au, tv, sv, depth + 1);
        }
    }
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
        if (ex != 0 && same(ex, g) == 0 && nk(ex) == K_ADD) {
            return sl_lp_fwd(ex, tv, sv, depth + 1);
        }
    }
    if (depth <= 4) {
        let ht = sl_lp_scan_ht(g);
        if (ht == 1 || ht == 3) {
            let p2e = sl_she_rw(g);
            if (p2e != 0) {
                let p2x = sp_op(10, p2e, 0, 0);
                if (p2x != 0) { p2e = p2x; }
                let p2c = alg_main(66, p2e, 0, 0);
                if (p2c != 0) { p2e = p2c; }
                if (same(p2e, g) == 0) {
                    let rh = sl_lp_fwd(p2e, tv, sv, depth + 1);
                    if (rh != 0) { return rh; }
                }
            }
        }
        if (ht >= 2) {
            let tl = alg_main(2, g, 2, 0);
            if (tl != 0) {
                let tlx = sp_op(10, tl, 0, 0);
                if (tlx != 0) { tl = tlx; }
                if (same(tl, g) == 0) {
                    let rt = sl_lp_fwd(tl, tv, sv, depth + 1);
                    if (rt != 0) { return rt; }
                }
            }
        }
    }
    return 0;
}

fn sl_lp_scan_ht(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_UNKNOWN) {
        let nm = ntxt(n);
        if (nm == "sinh" || nm == "cosh") {
            let s1 = sl_lp_scan_ht(na(n));
            if (s1 >= 2) { return 3; }
            return 1;
        }
    }
    if (k == K_SIN || k == K_COS) {
        let s2 = sl_lp_scan_ht(na(n));
        if (s2 == 1 || s2 == 3) { return 3; }
        return 2;
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        let a = sl_lp_scan_ht(na(n));
        let b = sl_lp_scan_ht(nb(n));
        if (a == 3 || b == 3 || (a == 1 && b == 2) || (a == 2 && b == 1)) { return 3; }
        if (a > b) { return a; }
        return b;
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN) {
        return sl_lp_scan_ht(na(n));
    }
    return 0;
}

fn sl_lp_strip_abs_t(n, tv) {
    if (n == 0 || sp_op(9, n, tv, 0) == 1) { return n; }
    let k = nk(n);
    if (k == K_ABS) {
        let au = sl_lp_strip_abs_t(na(n), tv);
        if (sl_lp_get_t_pow(au, tv) >= 1 || sl_lp_get_half_pow(au, tv) >= -1) {
            return au;
        }
        return alg_op(1, K_ABS, au, 0);
    }
    if (k == K_ADD) { return mkadd(sl_lp_strip_abs_t(na(n), tv), sl_lp_strip_abs_t(nb(n), tv)); }
    if (k == K_MUL) { return mkmul(sl_lp_strip_abs_t(na(n), tv), sl_lp_strip_abs_t(nb(n), tv)); }
    if (k == K_POW) { return mkpow(sl_lp_strip_abs_t(na(n), tv), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_lp_strip_abs_t(na(n), tv), sl_lp_strip_abs_t(nb(n), tv)); }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN) { return alg_op(1, k, sl_lp_strip_abs_t(na(n), tv), 0); }
    if (k == K_UNKNOWN) { return sp_op(13, n, sl_lp_strip_abs_t(na(n), tv), 0); }
    if (k == K_PSI) { return sp_op(13, n, sl_lp_strip_abs_t(na(n), tv), sl_lp_strip_abs_t(nb(n), tv)); }
    return n;
}

fn sl_lp_fwd(f, tv, sv, depth) {
    if (depth > 8) { return 0; }
    if (depth == 0) {
        let st = sl_lp_strip_abs_t(f, tv);
        if (same(st, f) == 0) { f = sp_op(11, st, 0, 0); }
    }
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
        if (is_zero_strong(pj) == 0) {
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
    if (is_zero_strong(r) == 0) {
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
    let hyp_root = 0;
    if (sg == -1 || sg == 3) {
        is_hyp = 1;
    } else {
        if (as_op(4, delta_c, mknum(0, 1), 0) == -1) {
            is_hyp = 1;
        } else {
            let nd_ex = sp_op(10, mkneg(delta_c), 0, 0);
            let sq_p = alg_main(6, nd_ex, 0, 0);
            if (sq_p != 0 && is_zero_strong(sq_p) == 0) {
                is_hyp = 1;
                hyp_root = sq_p;
            }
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
        let a = hyp_root;
        if (a == 0) { a = sp_op(7, pos_d, 0, 0); }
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
    if (is_zero_strong(r) == 0) {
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
        if (is_zero_strong(lc) == 1) {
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
    if (is_zero_strong(delta_c) == 1) {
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
        if (is_zero_strong(alpha) == 0 || is_zero_strong(beta) == 0) {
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
        let fq2 = sp_op(6, Q, sv, 0);
        if (nk(fq2) == K_MUL) {
            let fl2 = sl_lp_mul_collect(fq2);
            let cnt2 = la_op(15, 4, fl2, 0);
            let lcnt = 0;
            let k2 = 1;
            while (k2 <= cnt2) {
                let f2 = la_op(15, 5, fl2, k2);
                if (sp_op(9, f2, sv, 0) == 0 && sp_op(5, f2, sv, -1) == 1) {
                    lcnt = lcnt + 1;
                }
                k2 = k2 + 1;
            }
            if (lcnt >= 2) { return 0; }
        }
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
        if (is_zero_strong(uj) == 0) {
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
        if (is_zero_strong(vj) == 0) {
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
    if (is_zero_strong(A) == 0) {
        t1 = sl_lp_inv_rat(sp_op(11, A, 0, 0), D1, tv, sv, depth + 1);
        if (t1 == 0) { return 0; }
    }
    let t2 = mknum(0, 1);
    if (is_zero_strong(B) == 0) {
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
    if (is_zero_strong(num) == 1) { return mknum(0, 1); }
    let pp = sl_lp_try_prime_pow(num, den, tv, sv);
    if (pp != 0) { return pp; }
    return sl_lp_inv_rat(num, den, tv, sv, depth + 1);
}

fn sl_lp_inv_rat(P, Q, tv, sv, depth) {
    if (depth > 8) { return 0; }
    if (is_zero_strong(P) == 1) { return mknum(0, 1); }

    # 1. Try built-in Q[s] partial fraction decomposition first unless Q is pure a2*s^2 + a0 (cosh/sinh)
    if (depth == 0) {
        let qd = sl_sp_poly_deg(Q, sv);
        let pure_quad = 0;
        if (qd == 2 && is_zero_strong(sl_sp_poly_coeff(Q, sv, 1)) == 1) {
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

    if (sl_sp_poly_deg(Q, sv) == 3) {
        let gc3 = sl_sp_poly_coeff(Q, sv, 3);
        let gc2 = sl_sp_poly_coeff(Q, sv, 2);
        let gc1 = sl_sp_poly_coeff(Q, sv, 1);
        let gc0 = sl_sp_poly_coeff(Q, sv, 0);
        if (is_zero_strong(gc3) == 0 && is_zero_strong(gc1) == 0 && is_zero_strong(mkadd(mkmul(gc3, gc0), mkneg(mkmul(gc2, gc1)))) == 1) {
            let snode3 = mkvar(sv);
            let gd1 = mkadd(mkmul(gc3, snode3), gc2);
            let gd2 = mkadd(mkpow(snode3, 2), sl_lp_div(gc1, gc3));
            let gsp = sl_lp_bezout_split(P, gd1, gd2, tv, sv, depth);
            if (gsp != 0) { return gsp; }
        }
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
            if (is_zero_strong(v_at) == 1) {
                q_rem = sl_lp_exact_pdiv(q_rem, lin, sv);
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

fn sl_lp_lin_base_half(fi, sv) {
    let base = 0;
    let hmul = 0;
    let fk = nk(fi);
    if (fk == K_SQRT) {
        base = na(fi); hmul = -1;
    } else {
        if (fk == K_POW && nden(fi) == 1) {
            if (nk(na(fi)) == K_SQRT) {
                base = na(na(fi)); hmul = 0 - nnum(fi);
            } else {
                if (nk(na(fi)) == K_POWE && nk(nb(na(fi))) == K_NUM && nden(nb(na(fi))) == 2) {
                    base = na(na(fi)); hmul = 0 - nnum(fi) * nnum(nb(na(fi)));
                } else {
                    base = na(fi); hmul = 0 - 2 * nnum(fi);
                }
            }
        } else {
            if (fk == K_POWE && nk(nb(fi)) == K_NUM && nden(nb(fi)) == 2) {
                base = na(fi); hmul = 0 - nnum(nb(fi));
            } else {
                base = fi; hmul = -2;
            }
        }
    }
    if (base == 0 || sp_op(5, base, sv, -1) != 1) { return 0; }
    sp_op(17, 8, 2, base);
    return hmul;
}

# Invert c * (a1*s + a0)^(-m/2) -> c * a1^(-m/2) * e^(-(a0/a1)*t) * t^(m/2 - 1) / Gamma(m/2).
fn sl_lp_inv_nonrat_term(term, tv, sv) {
    let flist = sl_lp_mul_collect(term);
    let cnt = la_op(15, 4, flist, 0);
    let c_prod = mknum(1, 1);
    let tot_neg_half = 0;
    let has_sh = 0;
    let sh_r = mknum(0, 1);
    let i = 1;
    while (i <= cnt) {
        let fi = la_op(15, 5, flist, i);
        if (sp_op(9, fi, sv, 0) == 1) {
            c_prod = mkmul(c_prod, fi);
        } else {
            let hm = sl_lp_lin_base_half(fi, sv);
            if (hm == 0) { return 0; }
            let lb = as_op(18, 23, 0, 0);
            let bnode = na(fi);
            if (isvar(fi, sv) == 1) { bnode = fi; }
            else {
                if (nk(fi) == K_POW && (nk(na(fi)) == K_SQRT || nk(na(fi)) == K_POWE)) { bnode = na(na(fi)); }
            }
            let a1 = sp_op(5, bnode, sv, 1);
            let a0 = sp_op(5, bnode, sv, 0);
            if (a1 == 0 || is_zero_strong(a1) == 1) { return 0; }
            let r_cur = sl_lp_div(mkneg(a0), a1);
            if (has_sh == 0) {
                has_sh = 1;
                sh_r = r_cur;
            } else {
                if (is_zero_strong(mkadd(sh_r, mkneg(r_cur))) == 0) {
                    return 0;
                }
            }
            if (isone(a1) == 0) {
                c_prod = mkmul(c_prod, mkpowexpr(a1, mknum(0 - hm, 2)));
            }
            tot_neg_half = tot_neg_half + hm;
        }
        i = i + 1;
    }
    if (tot_neg_half <= 0) {
        return sp_op(8, 2, 0, 0);
    }
    let res_t = 0;
    if (tot_neg_half % 2 == 0) {
        let k_int = tot_neg_half / 2;
        let fn_val = sp_op(1, 7, mknum(k_int - 1, 1), 0);
        let tpow = mknum(1, 1);
        if (k_int - 1 == 1) { tpow = mkvar(tv); }
        else { if (k_int - 1 > 1) { tpow = mkpow(mkvar(tv), k_int - 1); } }
        res_t = sl_lp_div(mkmul(c_prod, tpow), fn_val);
    } else {
        let gval = sp_op(1, 8, mknum(tot_neg_half, 2), 0);
        let tpow_h = mkpowexpr(mkvar(tv), mknum(tot_neg_half - 2, 2));
        res_t = sl_lp_div(mkmul(c_prod, tpow_h), gval);
    }
    if (has_sh == 1 && is_zero_strong(sh_r) == 0) {
        res_t = sp_op(11, mkmul(sl_lp_exp(mkmul(sh_r, mkvar(tv))), res_t), 0, 0);
    }
    return res_t;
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

fn sl_lp_exact_pdiv(P, Q, sv) {
    let dQ = sl_sp_poly_deg(Q, sv);
    if (dQ < 0) { return 0; }
    if (dQ == 0) { return sl_lp_div(P, Q); }
    let lcQ = sl_sp_poly_coeff(Q, sv, dQ);
    if (is_zero_strong(lcQ) == 1) { return 0; }
    let rem = sp_op(10, P, 0, 0);
    let quot = mknum(0, 1);
    let step = 0;
    while (step <= 12) {
        if (is_zero_strong(rem) == 1) { return sp_op(11, quot, 0, 0); }
        let dR = sl_sp_poly_deg(rem, sv);
        if (dR < dQ) { return 0; }
        let lcR = sl_sp_poly_coeff(rem, sv, dR);
        let ct = sl_lp_div(lcR, lcQ);
        let term = ct;
        if (dR - dQ == 1) { term = mkmul(ct, mkvar(sv)); }
        else { if (dR - dQ > 1) { term = mkmul(ct, mkpow(mkvar(sv), dR - dQ)); } }
        quot = mkadd(quot, term);
        let raw_rem = sp_op(10, mkadd(rem, mkneg(mkmul(term, Q))), 0, 0);
        let clean_rem = mknum(0, 1);
        let di = 0;
        while (di < dR) {
            let ci_r = sp_op(11, sl_sp_poly_coeff(raw_rem, sv, di), 0, 0);
            if (is_zero_strong(ci_r) == 0) {
                let mt = ci_r;
                if (di == 1) { mt = mkmul(ci_r, mkvar(sv)); }
                else { if (di > 1) { mt = mkmul(ci_r, mkpow(mkvar(sv), di)); } }
                clean_rem = mkadd(clean_rem, mt);
            }
            di = di + 1;
        }
        rem = clean_rem;
        step = step + 1;
    }
    return 0;
}

fn sl_lp_pre_split_inv(F, sv, depth) {
    if (depth > 2 || nk(F) == K_ADD || as_op(10, F, sv, 0) == 1) {
        return F;
    }
    let flist = sl_lp_mul_collect(F);
    let cnt = la_op(15, 4, flist, 0);
    let num_p = mknum(1, 1);
    let den_rat = mknum(1, 1);
    let den_rad = mknum(1, 1);
    let has_den = 0;
    let i = 1;
    while (i <= cnt) {
        let f = la_op(15, 5, flist, i);
        let fk = nk(f);
        if (fk == K_POW && nden(f) == 1 && nnum(f) < 0) {
            has_den = 1;
            let pexp = nnum(f);
            if (nk(na(f)) == K_MUL) {
                let sfl = sl_lp_mul_collect(na(f));
                let scnt = la_op(15, 4, sfl, 0);
                let si = 1;
                while (si <= scnt) {
                    let sf = mkpow(la_op(15, 5, sfl, si), pexp);
                    if (as_op(10, sf, sv, 0) == 1) { den_rat = mkmul(den_rat, sf); }
                    else { den_rad = mkmul(den_rad, sf); }
                    si = si + 1;
                }
            } else {
                if (as_op(10, f, sv, 0) == 1) { den_rat = mkmul(den_rat, f); }
                else { den_rad = mkmul(den_rad, f); }
            }
        } else {
            if (fk == K_POWE && nk(nb(f)) == K_NUM && nnum(nb(f)) < 0) {
                has_den = 1;
                if (as_op(10, f, sv, 0) == 1) { den_rat = mkmul(den_rat, f); }
                else { den_rad = mkmul(den_rad, f); }
            } else {
                num_p = mkmul(num_p, f);
            }
        }
        i = i + 1;
    }
    if (has_den == 0) {
        return F;
    }
    let den_inv = mkmul(den_rat, den_rad);
    let num_ex = sp_op(10, num_p, 0, 0);
    if (nk(num_ex) != K_ADD) {
        return F;
    }
    let tlist = sl_lp_add_collect(num_ex);
    let tcnt = la_op(15, 4, tlist, 0);
    if (tcnt < 2) {
        return F;
    }
    let sum_rat = mknum(0, 1);
    let sum_rad = mknum(0, 1);
    let has_rat = 0;
    let has_rad = 0;
    let j = 1;
    while (j <= tcnt) {
        let tj = la_op(15, 5, tlist, j);
        if (as_op(10, tj, sv, 0) == 1) {
            sum_rat = mkadd(sum_rat, tj);
            has_rat = 1;
        } else {
            sum_rad = mkadd(sum_rad, tj);
            has_rad = 1;
        }
        j = j + 1;
    }
    if (has_rat == 1 && has_rad == 1) {
        let dr_num = sl_sp_split_rat(den_rat, sv, 0);
        let dr_den = sl_sp_split_rat(den_rat, sv, 1);
        let p1_rat = sl_lp_exact_pdiv(mkmul(sum_rat, dr_num), dr_den, sv);
        if (p1_rat == 0) {
            p1_rat = sp_op(14, mkmul(sum_rat, den_rat), 1, 0);
        }
        let p1 = sp_op(11, sp_op(14, mkmul(p1_rat, den_rad), 1, 0), 0, 0);
        let p2_rad = sp_op(14, mkmul(sum_rad, den_rad), 1, 0);
        let p2 = sp_op(11, sp_op(14, mkmul(p2_rad, den_rat), 1, 0), 0, 0);
        return mkadd(sl_lp_pre_split_inv(p1, sv, depth + 1), sl_lp_pre_split_inv(p2, sv, depth + 1));
    }
    let acc = 0;
    j = 1;
    while (j <= tcnt) {
        let ti = la_op(15, 5, tlist, j);
        let qi = sp_op(11, sp_op(14, mkmul(ti, den_inv), 1, 0), 0, 0);
        if (acc == 0) { acc = qi; } else { acc = mkadd(acc, qi); }
        j = j + 1;
    }
    if (acc == 0) { return F; }
    return acc;
}

fn sl_lp_inv(F, tv, sv) {
    if (is_zero_strong(F) == 1) {
        return mknum(0, 1);
    }
    let F_sp = sl_lp_pre_split_inv(F, sv, 0);
    let F_rat = sl_lp_split_inv_sum(F_sp, sv, 1);
    let F_nrat = sl_lp_split_inv_sum(F_sp, sv, 0);
    let out = mknum(0, 1);

    if (is_zero_strong(F_rat) == 0 || iszero(F_nrat)) {
        let num = sp_op(4, F_rat, sv, 0);
        let den = sp_op(4, F_rat, sv, 1);
        if (is_zero_strong(num) == 0) {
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

fn sl_igcd_pos(a, b) {
    let x = a; if (x < 0) { x = 0 - x; }
    let y = b; if (y < 0) { y = 0 - y; }
    while (y != 0) { let t = x % y; x = y; y = t; }
    if (x == 0) { return 1; }
    return x;
}

fn sl_log_term_den(t) {
    let k = nk(t);
    if (k == K_LN) {
        let a = na(t);
        if (nk(a) == K_NUM && nnum(a) > 0) { return 1; }
        return 0;
    }
    if (k == K_MUL) {
        let c = 0; let l = 0;
        if (nk(na(t)) == K_NUM && nk(nb(t)) == K_LN) { c = na(t); l = nb(t); }
        if (nk(nb(t)) == K_NUM && nk(na(t)) == K_LN) { c = nb(t); l = na(t); }
        if (c != 0 && nk(na(l)) == K_NUM && nnum(na(l)) > 0) { return nden(c); }
    }
    return 0;
}

fn sl_log_sum_lcm(n, l) {
    if (nk(n) == K_ADD) {
        let l1 = sl_log_sum_lcm(na(n), l);
        if (l1 <= 0 || l1 > 60) { return 0; }
        return sl_log_sum_lcm(nb(n), l1);
    }
    let d = sl_log_term_den(n);
    if (d <= 0) { return 0; }
    let nl = (l / sl_igcd_pos(l, d)) * d;
    if (nl > 60) { return 0; }
    return nl;
}

fn sl_log_sum_prod(n, q) {
    if (nk(n) == K_ADD) {
        let p1 = sl_log_sum_prod(na(n), q);
        if (p1 == 0) { return 0; }
        let p2 = sl_log_sum_prod(nb(n), q);
        if (p2 == 0) { return 0; }
        return mkmul(p1, p2);
    }
    if (nk(n) == K_LN) { return mkpow(na(n), q); }
    let c = na(n); let l = nb(n);
    if (nk(c) != K_NUM) { c = nb(n); l = na(n); }
    let exp = nnum(c) * (q / nden(c));
    if (exp > 60 || exp < -60) { return 0; }
    return mkpow(na(l), exp);
}

fn sl_sp_hyp_exp_simp(root, allow_any) {
    if (root == 0 || nk(root) != K_ADD) { return 0; }
    let ql = sl_log_sum_lcm(root, 1);
    if (ql > 0) {
        let pr = sl_log_sum_prod(root, ql);
        if (pr != 0 && isone(pr) == 1) { return mknum(0, 1); }
    }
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

# Expand sign*s with nested additions flattened and numeric coefficients
# distributed.  mkneg alone turns -(a-k-1) into -1*(a-k-1), so mkadd cannot
# combine it with (a-k); the factorial cancellation below needs the expanded
# difference (for example (a-k)!/(a-k-1)!).
fn sl_sp_signed_terms(n, s) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ADD) {
        return mkadd(sl_sp_signed_terms(na(n), s), sl_sp_signed_terms(nb(n), s));
    }
    if (k == K_MUL) {
        let ka = nk(na(n));
        let kb = nk(nb(n));
        if (ka == K_NUM) { return sl_sp_scaled_terms(na(n), nb(n), s); }
        if (kb == K_NUM) { return sl_sp_scaled_terms(nb(n), na(n), s); }
    }
    if (s == 1) { return n; }
    return mkneg(n);
}

fn sl_sp_scaled_terms(c, n, s) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ADD) {
        return mkadd(sl_sp_scaled_terms(c, na(n), s), sl_sp_scaled_terms(c, nb(n), s));
    }
    if (k == K_MUL) {
        let ka = nk(na(n));
        let kb = nk(nb(n));
        if (ka == K_NUM) { return sl_sp_scaled_terms(mkmul(c, na(n)), nb(n), s); }
        if (kb == K_NUM) { return sl_sp_scaled_terms(mkmul(c, nb(n)), na(n), s); }
    }
    if (s == 1) { return mkmul(c, n); }
    return mkmul(mkneg(c), n);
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
                            let d = mkadd(sl_sp_signed_terms(ui, 1), sl_sp_signed_terms(uj, 0 - 1));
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
    # Cancel a factorial against a matching linear argument factor, so that
    # factorial factors reduce together with polynomial factors:
    #   u!/u = (u-1)!,   u/u! = 1/(u-1)!.
    if (hit_i == 0) {
        let mi = 1;
        while (mi <= n && hit_i == 0) {
            let mfi = la_op(15, 5, flist, mi);
            let mbi = sl_rms_base(mfi);
            let mei = sl_rms_exp(mfi);
            if (mei == 1 || mei == 0 - 1) {
                if (sp_op(14, mbi, 2, 0) == 7) {
                    let mui = na(mbi);
                    if (iszero(mui) != 1) {
                        let mj = 1;
                        while (mj <= n && hit_i == 0) {
                            if (mj != mi) {
                                let mfj = la_op(15, 5, flist, mj);
                                let mbj = sl_rms_base(mfj);
                                let mej = sl_rms_exp(mfj);
                                if (mej == 1 || mej == 0 - 1) {
                                    if (same(mui, mbj) == 1) {
                                        if (mei == 1 && mej == 0 - 1) {
                                            let fm = sp_op(1, 7, mkadd(mui, mknum(-1, 1)), 0);
                                            if (fm != 0) {
                                                hit_i = mi; hit_j = mj;
                                                new_i = fm; new_j = sl_rms_pow(mbj, 0);
                                                extra = mknum(1, 1);
                                            }
                                        } else {
                                            if (mei == 0 - 1 && mej == 1) {
                                                let fm2 = sp_op(1, 7, mkadd(mui, mknum(-1, 1)), 0);
                                                if (fm2 != 0) {
                                                    hit_i = mi; hit_j = mj;
                                                    new_i = sl_rms_pow(fm2, 0 - 1); new_j = sl_rms_pow(mbj, 0);
                                                    extra = mknum(1, 1);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            mj = mj + 1;
                        }
                    }
                }
            }
            mi = mi + 1;
        }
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
    if (k == K_UNKNOWN) {
        let fnm = ntxt(n);
        let u = na(n);
        if (fnm == "factorial") {
            if (sl_as_parity(u) == 0) { return 0; }
            let s0 = sl_as_lin_off_sgn(u, 0, 1);
            if (s0 != 0 && s0 != 1 && s0 != 2) { return 0; }
            let s2 = sl_as_lin_off_sgn(u, -2, 1);
            if (s2 == 0 || s2 == 1 || s2 == 2) { return 2; }
            return 1;
        }
        if (fnm == "floor" || fnm == "ceil") {
            if (as_op(14, u, 0, 0) == 0 && sl_as_is_real(u) == 1) { return 1; }
            return 0;
        }
        return 0;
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
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_PSI) {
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
    if (nk(lhs) == K_UN || nk(rhs) == K_UN) { return as_op(13, 3, 0, 0); }
    let diff = sp_op(10, mkadd(lhs, mkneg(rhs)), 0, 0);
    let vn = sl_as_find_var(diff);
    if (vn == -1) { return as_op(13, 3, 0, 0); }
    if (vn == 0) { return as_op(15, lhs, rhs, op); }
    let vnm = ntxt(vn);
    if (sl_sp_poly_deg(diff, vnm) != 1) { return as_op(13, 3, 0, 0); }
    let c1 = sl_sp_poly_coeff(diff, vnm, 1);
    let c0 = sl_sp_poly_coeff(diff, vnm, 0);
    if (as_op(18, 22, c1, 0) == 0 || as_op(18, 22, c0, 0) == 0) { return as_op(13, 3, 0, 0); }
    return as_op(16, vnm, op + 10 * sp_op(14, c1, 9, c0), sl_lp_div(mkneg(c0), c1));
}

fn sl_sp_fact_int(n) {
    let acc = "1";
    let chunk = 1;
    let i = 2;
    while (i <= n) {
        if (chunk <= 100000000000000 / i) {
            chunk = chunk * i;
        } else {
            acc = nt_mul(acc, alg_op(63, 8, chunk, 0));
            chunk = i;
        }
        i = i + 1;
    }
    if (chunk > 1) {
        acc = nt_mul(acc, alg_op(63, 8, chunk, 0));
    }
    return nt_node(acc);
}

fn sl_sp_gamma_half(m) {
    let sqpi = mksqrt(mkvar("pi"));
    if (m == 1) { return sqpi; }
    let odd_p = "1";
    let pow2_p = "1";
    let k = (m - 1) / 2;
    if (m < 1) { k = (1 - m) / 2; }
    let j = 1;
    while (j <= k) {
        odd_p = nt_mul(odd_p, alg_op(63, 8, 2 * j - 1, 0));
        pow2_p = nt_mul(pow2_p, "2");
        j = j + 1;
    }
    let num_s = odd_p;
    let den_s = pow2_p;
    if (m < 1) {
        num_s = pow2_p;
        den_s = odd_p;
        if (k % 2 == 1) { num_s = alg_op(63, 13, num_s, 4); }
    }
    let cf = mkmul(nt_node(num_s), mkpow(nt_node(den_s), -1));
    return mkmul(cf, sqpi);
}

fn sl_sp_floor_ceil_rat(ns, ds, is_ceil) {
    let nn = alg_op(63, 13, ns, 1);
    let dd = alg_op(63, 13, ds, 1);
    if (nt_cmp(nn, "0") == 0) { return mknum(0, 1); }
    let neg = 0;
    if (alg_op(63, 13, nn, 2) == 1) {
        neg = 1;
        nn = alg_op(63, 12, nn, 2);
    }
    if (alg_op(63, 13, dd, 2) == 1) {
        if (neg == 1) { neg = 0; } else { neg = 1; }
        dd = alg_op(63, 12, dd, 2);
    }
    let q = nt_div(nn, dd);
    let r = nt_mod(nn, dd);
    let out_s = q;
    if (neg == 0) {
        if (is_ceil == 1 && nt_cmp(r, "0") != 0) {
            out_s = nt_add(q, "1");
        }
    } else {
        if (is_ceil == 0 && nt_cmp(r, "0") != 0) {
            out_s = alg_op(63, 13, nt_add(q, "1"), 4);
        } else {
            if (nt_cmp(q, "0") == 0) { out_s = "0"; }
            else { out_s = alg_op(63, 13, q, 4); }
        }
    }
    return nt_node(out_s);
}

# ---- Definite Integral AST Walkers, Symmetry & One-Sided Limits -----------

fn sl_has_unk_cont(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_UNKNOWN && sp_op(15, 3, na(n), 0) == 1) { return 1; }
    if (sp_op(15, 3, n, 0) == 1) {
        let cnt = la_op(15, 4, n, 0);
        let j = 1;
        while (j <= cnt) {
            if (sl_has_unk_cont(la_op(15, 5, n, j)) == 1) { return 1; }
            j = j + 1;
        }
        return 0;
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        if (sl_has_unk_cont(na(n)) == 1) { return 1; }
        return sl_has_unk_cont(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN || k == K_SGN || k == K_APPROX) {
        return sl_has_unk_cont(na(n));
    }
    return 0;
}

fn sl_defint_only_var(n, vname) {
    if (n == 0) { return 1; }
    let k = nk(n);
    if (k == K_VAR) {
        if (isvar(n, vname) == 1) { return 1; }
        return 0;
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        if (sl_defint_only_var(na(n), vname) == 0) { return 0; }
        return sl_defint_only_var(nb(n), vname);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN || k == K_SGN) {
        return sl_defint_only_var(na(n), vname);
    }
    return 1;
}

fn sl_defint_has_trig(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_SIN || k == K_COS || k == K_TAN) { return 1; }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        if (sl_defint_has_trig(na(n)) == 1) { return 1; }
        return sl_defint_has_trig(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN || k == K_SGN) {
        return sl_defint_has_trig(na(n));
    }
    return 0;
}

fn sl_defint_bad_sub(n) {
    if (n == 0) { return 1; }
    let k = nk(n);
    if (k == K_UN || k == K_INF) { return 1; }
    if (k == K_POWE && iszero(na(n)) == 1) { return 1; }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        if (sl_defint_bad_sub(na(n)) == 1) { return 1; }
        return sl_defint_bad_sub(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        return sl_defint_bad_sub(na(n));
    }
    return 0;
}

fn sl_defint_bad_node(n, allow_top) {
    if (n == 0) { return 1; }
    if (allow_top == 1) {
        let k = nk(n);
        if (k == K_UN || k == K_INF) { return 0; }
    }
    return sl_defint_bad_sub(n);
}

fn sl_has_unk_zero_pow(n, vname) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_POWE) {
        let ba = na(n);
        let ex = nb(n);
        if (sp_op(9, ba, vname, 0) == 0 && sp_op(15, 4, ex, 0) == 0) {
            let sg = sign(ex);
            let cmp = as_op(4, ex, mknum(0, 1), 0);
            if (sg != 1 && cmp != 1) { return 1; }
        }
        if (sl_has_unk_zero_pow(ba, vname) == 1) { return 1; }
        return sl_has_unk_zero_pow(ex, vname);
    }
    if (k == K_ADD || k == K_MUL) {
        if (sl_has_unk_zero_pow(na(n), vname) == 1) { return 1; }
        return sl_has_unk_zero_pow(nb(n), vname);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        return sl_has_unk_zero_pow(na(n), vname);
    }
    return 0;
}

fn sl_has_step_fn(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_SGN) { return 1; }
    if (k == K_UNKNOWN) {
        let nm = ntxt(n);
        if (nm == "floor" || nm == "ceil") { return 1; }
        return sl_has_step_fn(na(n));
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        if (sl_has_step_fn(na(n)) == 1) { return 1; }
        return sl_has_step_fn(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN)) {
        return sl_has_step_fn(na(n));
    }
    return 0;
}

fn sl_defint_globally_smooth(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_NUM || k == K_FLOAT || k == K_BIG || k == K_BIGFLOAT || k == K_PI || k == K_E || k == K_EULERGAMMA || k == K_VAR) {
        return 1;
    }
    if (k == K_I || k == K_UN || k == K_INF || k == K_TAN) {
        return 0;
    }
    if (sp_op(15, 3, n, 0) == 1) { return 0; }
    if (k == K_ADD || k == K_MUL) {
        if (sl_defint_globally_smooth(na(n)) == 0) { return 0; }
        return sl_defint_globally_smooth(nb(n));
    }
    if (k == K_SIN || k == K_COS || k == K_EXP || k == K_ATAN) {
        return sl_defint_globally_smooth(na(n));
    }
    if (k == K_SQRT) {
        if (sl_defint_globally_smooth(na(n)) == 0) { return 0; }
        let sg = sign(na(n));
        if (sg == 1 || sg == 2 || sg == 0) { return 1; }
        return 0;
    }
    if (k == K_LN || k == K_LOG) {
        if (sl_defint_globally_smooth(na(n)) == 0) { return 0; }
        if (sign(na(n)) == 1) { return 1; }
        return 0;
    }
    if (k == K_POW) {
        if (sl_defint_globally_smooth(na(n)) == 0) { return 0; }
        if (nden(n) != 1) { return 0; }
        if (nnum(n) > 0) { return 1; }
        let s1 = sign(na(n));
        if (s1 == 1 || s1 == -1) { return 1; }
        return 0;
    }
    if (k == K_POWE) {
        let ba = na(n);
        let ex = nb(n);
        if (sl_defint_globally_smooth(ba) == 0 || sl_defint_globally_smooth(ex) == 0) { return 0; }
        if (nk(ba) == K_E || sign(ba) == 1) { return 1; }
        if ((sign(ba) == 2 || sign(ba) == 0) && nk(ex) == K_NUM && nnum(ex) > 0) {
            return 1;
        }
        return 0;
    }
    if (k == K_UNKNOWN) {
        let nm = ntxt(n);
        if (nm == "sinh" || nm == "cosh" || nm == "tanh" || nm == "asinh") {
            return sl_defint_globally_smooth(na(n));
        }
        return 0;
    }
    return 0;
}

fn sl_term_ln_idx(flist) {
    let cnt = la_op(15, 4, flist, 0);
    let hit = 0;
    let i = 1;
    while (i <= cnt) {
        if (nk(la_op(15, 5, flist, i)) == K_LN) {
            if (hit != 0) { return 0; }
            hit = i;
        }
        i = i + 1;
    }
    return hit;
}

fn sl_defint_is_odd_on(f, vname, sum_ab) {
    if (f == 0 || sum_ab == 0) { return 0; }
    let mirror_x = sp_op(11, mkadd(sum_ab, mkneg(mkvar(vname))), 0, 0);
    let fm = sp_op(3, f, vname, mirror_x);
    if (fm == 0 || sl_defint_bad_sub(fm) == 1) { return 0; }
    let s = mkadd(f, fm);
    if (is_zero_strong(s) == 1) { return 1; }
    let s1 = sp_op(11, s, 0, 0);
    if (is_zero_strong(s1) == 1) { return 1; }
    if (sl_defint_has_trig(s1) == 1) {
        let s2 = sp_op(15, 2, s1, 0);
        if (s2 != 0 && is_zero_strong(s2) == 1) { return 1; }
    }
    let sh = sl_sp_hyp_exp_simp(s1, 1);
    if (sh != 0 && is_zero_strong(sh) == 1) { return 1; }
    # Check logarithmic reciprocal-odd identity: C*ln(A) + C*ln(B) == 0 when A*B == 1
    let fl1 = sl_lp_mul_collect(f);
    let idx1 = sl_term_ln_idx(fl1);
    if (idx1 > 0) {
        let fl2 = sl_lp_mul_collect(fm);
        let idx2 = sl_term_ln_idx(fl2);
        if (idx2 > 0) {
            let c1 = sl_lp_prod_skip(fl1, idx1);
            let c2 = sl_lp_prod_skip(fl2, idx2);
            let cdiff = sp_op(11, mkadd(c1, mkneg(c2)), 0, 0);
            if (sl_defint_has_trig(cdiff) == 1) { cdiff = sp_op(15, 2, cdiff, 0); }
            if (is_zero_strong(cdiff) == 1) {
                let a1 = na(la_op(15, 5, fl1, idx1));
                let a2 = na(la_op(15, 5, fl2, idx2));
                if (nk(a1) == K_ABS && nk(a2) == K_ABS) {
                    let pabs = sp_op(11, mkmul(na(a1), na(a2)), 0, 0);
                    if (sl_defint_has_trig(pabs) == 1) { pabs = sp_op(15, 2, pabs, 0); }
                    if (is_zero_strong(mkadd(pabs, mknum(-1, 1))) == 1 || is_zero_strong(mkadd(pabs, mknum(1, 1))) == 1) {
                        return 1;
                    }
                } else {
                    let prod = sp_op(11, mkmul(a1, a2), 0, 0);
                    if (sl_defint_has_trig(prod) == 1) { prod = sp_op(15, 2, prod, 0); }
                    if (is_zero_strong(mkadd(prod, mknum(-1, 1))) == 1) {
                        return 1;
                    }
                }
            }
        }
    }
    return 0;
}

fn sl_rw_tan(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_TAN) {
        let u = sl_rw_tan(na(n));
        return mkmul(integ_func(K_SIN, u), mkpow(integ_func(K_COS, u), -1));
    }
    if (k == K_ADD) { return mkadd(sl_rw_tan(na(n)), sl_rw_tan(nb(n))); }
    if (k == K_MUL) { return mkmul(sl_rw_tan(na(n)), sl_rw_tan(nb(n))); }
    if (k == K_POW) { return mkpow(sl_rw_tan(na(n)), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_rw_tan(na(n)), sl_rw_tan(nb(n))); }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        return sp_op(13, n, sl_rw_tan(na(n)), 0);
    }
    return n;
}

fn sl_lp_add_collect(n) {
    if (nk(n) == K_ADD) {
        let l1 = sl_lp_add_collect(na(n));
        let l2 = sl_lp_add_collect(nb(n));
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

fn sl_merge_add_logs(e, tv) {
    if (nk(e) != K_ADD) { return 0; }
    let tlist = sl_lp_add_collect(e);
    let cnt = la_op(15, 4, tlist, 0);
    let hit_i = 0;
    let hit_j = 0;
    let merged = 0;
    let i = 1;
    while (i <= cnt && hit_i == 0) {
        let ti = la_op(15, 5, tlist, i);
        let fl_i = sl_lp_mul_collect(ti);
        let idx_i = sl_term_ln_idx(fl_i);
        if (idx_i > 0) {
            let arg_i = na(la_op(15, 5, fl_i, idx_i));
            let ci = sl_lp_prod_skip(fl_i, idx_i);
            if (sp_op(9, arg_i, tv, 0) == 0 && sp_op(9, ci, tv, 0) == 1) {
                let j = i + 1;
                while (j <= cnt && hit_i == 0) {
                    let tj = la_op(15, 5, tlist, j);
                    let fl_j = sl_lp_mul_collect(tj);
                    let idx_j = sl_term_ln_idx(fl_j);
                    if (idx_j > 0) {
                        let arg_j = na(la_op(15, 5, fl_j, idx_j));
                        let cj = sl_lp_prod_skip(fl_j, idx_j);
                        if (sp_op(9, arg_j, tv, 0) == 0 && sp_op(9, cj, tv, 0) == 1) {
                            let rat = sl_lp_div(ci, cj);
                            if (nk(rat) == K_NUM && nnum(rat) < 0) {
                                let p = 0 - nnum(rat);
                                let q = nden(rat);
                                if (p >= 1 && p <= 6 && q >= 1 && q <= 6) {
                                    if (p == 1 && q == 1 && nk(arg_i) == K_ABS && nk(arg_j) == K_ABS) {
                                        let q_abs = integ_abs(sl_lp_div(na(arg_j), na(arg_i)));
                                        merged = mkmul(cj, mkln(q_abs));
                                        hit_i = i;
                                        hit_j = j;
                                    } else {
                                        let pos_i = 0;
                                        let pos_j = 0;
                                        if (nk(arg_i) == K_ABS || sign(arg_i) == 1) { pos_i = 1; }
                                        else {
                                            let inv_i = sp_op(15, 1, mkpow(arg_i, -1), tv);
                                            if (inv_i != 0 && nk(inv_i) == K_INF && nnum(inv_i) > 0) { pos_i = 1; }
                                        }
                                        if (nk(arg_j) == K_ABS || sign(arg_j) == 1) { pos_j = 1; }
                                        else {
                                            let inv_j = sp_op(15, 1, mkpow(arg_j, -1), tv);
                                            if (inv_j != 0 && nk(inv_j) == K_INF && nnum(inv_j) > 0) { pos_j = 1; }
                                        }
                                        if (pos_i == 1 && pos_j == 1) {
                                            let comb = sp_op(11, mkmul(mkpow(arg_j, q), mkpow(arg_i, 0 - p)), 0, 0);
                                            if (sl_defint_has_trig(comb) == 1) { comb = sp_op(15, 2, comb, 0); }
                                            merged = mkmul(sl_lp_div(cj, mknum(q, 1)), mkln(comb));
                                            hit_i = i;
                                            hit_j = j;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    j = j + 1;
                }
            }
        }
        i = i + 1;
    }
    if (hit_i == 0) { return 0; }
    let out = merged;
    let k = 1;
    while (k <= cnt) {
        if (k != hit_i && k != hit_j) {
            out = mkadd(out, la_op(15, 5, tlist, k));
        }
        k = k + 1;
    }
    return out;
}

fn sl_defint_lim_inf(e, tv, depth) {
    if (e == 0 || depth > 6) { return 0; }
    let k0 = nk(e);
    if (k0 == K_INF || k0 == K_UN) { return e; }
    if (sp_op(9, e, tv, 0) == 1) { return e; }

    # Pass 1: Direct infinity-limit pipeline (limit_inf_expr -> Gruntz -> Laurent)
    let r1 = sp_op(15, 1, e, tv);
    if (r1 != 0 && sl_defint_bad_node(r1, 1) == 0 && sp_op(9, r1, tv, 0) == 1) {
        return r1;
    }

    # Pass 2: Expand trig shifts (e.g. cos(pi/2 - 1/t) -> sin(1/t)) & combine fractions
    let cur = e;
    if (sl_defint_has_trig(cur) == 1 || nk(cur) == K_ADD) {
        let e2 = sp_op(15, 2, sl_rw_tan(cur), 0);
        if (e2 != 0 && same(e2, cur) == 0) {
            let r2 = sp_op(15, 1, e2, tv);
            if (r2 != 0 && sl_defint_bad_node(r2, 1) == 0 && sp_op(9, r2, tv, 0) == 1) {
                return r2;
            }
            cur = e2;
        }
    }

    # Pass 3: Structural decomposition for singular antiderivative compositions
    let k = nk(cur);
    if (k == K_ABS) {
        let lu = sl_defint_lim_inf(na(cur), tv, depth + 1);
        if (lu == 0 || nk(lu) == K_UN) { return lu; }
        if (nk(lu) == K_INF) { return mkinf(1); }
        return integ_abs(lu);
    }
    if (k == K_LN || k == K_LOG) {
        let u = na(cur);
        if (nk(u) == K_ABS) {
            let w = na(u);
            if (is_zero_strong(w) == 1) { return sp_op(15, 5, 0, 0); }
            let lw = sl_defint_lim_inf(w, tv, depth + 1);
            if (lw == 0 || nk(lw) == K_UN) { return lw; }
            if (nk(lw) == K_INF) { return mkinf(1); }
            if (is_zero_strong(lw) == 1) { return mkinf(-1); }
            let rl = mkln(integ_abs(lw));
            if (k == K_LOG) { rl = sl_lp_div(rl, mkln(mknum(10, 1))); }
            return rl;
        }
        if (is_zero_strong(u) == 1) { return sp_op(15, 5, 0, 0); }
        let lu = sl_defint_lim_inf(u, tv, depth + 1);
        if (lu == 0 || nk(lu) == K_UN) { return lu; }
        if (nk(lu) == K_INF) {
            if (nnum(lu) > 0) { return mkinf(1); }
            return 0;
        }
        if (is_zero_strong(lu) == 1) {
            if (sign(u) == 1) { return mkinf(-1); }
            let inv_u = sl_defint_lim_inf(mkpow(u, -1), tv, depth + 1);
            if (inv_u != 0 && nk(inv_u) == K_INF && nnum(inv_u) > 0) {
                return mkinf(-1);
            }
            return 0;
        }
        if (sl_eval_sgn(lu) == 1) {
            let rl2 = mkln(lu);
            if (k == K_LOG) { rl2 = sl_lp_div(rl2, mkln(mknum(10, 1))); }
            return rl2;
        }
        return 0;
    }
    if (k == K_ATAN) {
        let lu = sl_defint_lim_inf(na(cur), tv, depth + 1);
        if (lu == 0 || nk(lu) == K_UN) { return lu; }
        if (nk(lu) == K_INF) { return mkmul(mknum(nnum(lu), 2), const_pi()); }
        return integ_func(K_ATAN, lu);
    }
    let u_exp = sl_lp_get_exp_arg(cur);
    if (u_exp != 0) {
        let lu = sl_defint_lim_inf(u_exp, tv, depth + 1);
        if (lu == 0 || nk(lu) == K_UN) { return lu; }
        if (nk(lu) == K_INF) {
            if (nnum(lu) > 0) { return mkinf(1); }
            return mknum(0, 1);
        }
        return sl_lp_exp(lu);
    }
    if (k == K_POW && nden(cur) == 1) {
        let m = nnum(cur);
        let lu = sl_defint_lim_inf(na(cur), tv, depth + 1);
        if (lu == 0 || nk(lu) == K_UN) { return lu; }
        if (m > 0) { return mkpow(lu, m); }
        if (m < 0) {
            if (nk(lu) == K_INF) { return mknum(0, 1); }
            if (is_zero_strong(lu) == 0) { return mkpow(lu, m); }
            if (m % 2 == 0 && is_zero_strong(na(cur)) == 0) { return mkinf(1); }
        }
        return 0;
    }
    if (k == K_MUL) {
        let flist = sl_lp_mul_collect(cur);
        let cnt = la_op(15, 4, flist, 0);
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
            let lt = sl_defint_lim_inf(t_prod, tv, depth + 1);
            if (lt == 0 || nk(lt) == K_UN) { return lt; }
            if (nk(lt) == K_INF) {
                let cs = sl_eval_sgn(c_prod);
                if (cs == 1) { return lt; }
                if (cs == -1) { return mkneg(lt); }
                return 0;
            }
            return sp_op(11, mkmul(c_prod, lt), 0, 0);
        }
    }
    if (k == K_ADD) {
        let em = sl_merge_add_logs(cur, tv);
        if (em != 0) {
            return sl_defint_lim_inf(em, tv, depth + 1);
        }
        let la = sl_defint_lim_inf(na(cur), tv, depth + 1);
        if (la == 0) { return 0; }
        let lb = sl_defint_lim_inf(nb(cur), tv, depth + 1);
        if (lb == 0) { return 0; }
        if (nk(la) == K_UN || nk(lb) == K_UN) { return sp_op(15, 5, 0, 0); }
        if (nk(la) == K_INF && nk(lb) == K_INF && nnum(la) != nnum(lb)) {
            return 0;
        }
        return sp_op(11, mkadd(la, lb), 0, 0);
    }
    return 0;
}

fn sl_expand_args(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_expand_args(na(n)), sl_expand_args(nb(n))); }
    if (k == K_MUL) { return mkmul(sl_expand_args(na(n)), sl_expand_args(nb(n))); }
    if (k == K_POW) { return mkpow(sp_op(10, sl_expand_args(na(n)), 0, 0), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sp_op(10, sl_expand_args(na(n)), 0, 0), sl_expand_args(nb(n))); }
    if (k == K_SQRT || k == K_LN || k == K_LOG || k == K_ABS) {
        return sp_op(13, n, sp_op(10, sl_expand_args(na(n)), 0, 0), 0);
    }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        return sp_op(13, n, sl_expand_args(na(n)), 0);
    }
    return n;
}

fn sl_defint_one_sided_lim(F, vname, bnode, dir) {
    if (F == 0 || bnode == 0) { return 0; }
    if (sl_has_unk_zero_pow(F, vname) == 1) { return 0; }
    let tvar = "__dflim";
    sp_op(15, 6, 1, 0);
    let p = 1;
    let out = 0;
    while (p <= 2 && out == 0) {
        let t_inv = mkpow(mkvar(tvar), 0 - p);
        if (dir < 0) { t_inv = mkneg(t_inv); }
        let Ft = sp_op(3, F, vname, mkadd(bnode, t_inv));
        if (Ft != 0) {
            let lr = sl_defint_lim_inf(Ft, tvar, 0);
            if (lr == 0 || sl_defint_bad_node(lr, 1) == 1 || sp_op(9, lr, tvar, 0) == 0) {
                let Ft2 = sl_expand_args(Ft);
                if (Ft2 != 0 && same(Ft2, Ft) == 0) {
                    lr = sl_defint_lim_inf(Ft2, tvar, 0);
                }
            }
            if (lr != 0 && sl_defint_bad_node(lr, 1) == 0 && sp_op(9, lr, tvar, 0) == 1) {
                out = lr;
            }
        }
        p = p + 1;
    }
    sp_op(15, 6, 0, 0);
    return out;
}

fn sl_defint_l1_check(f, vname, bnode, dir) {
    if (f == 0 || bnode == 0) { return 0; }
    if (sl_has_unk_zero_pow(f, vname) == 1) { return 0; }
    let tvar = "__dflim";
    sp_op(15, 6, 1, 0);
    let tnode = mkvar(tvar);
    let t_inv = mkpow(tnode, -4);
    if (dir < 0) { t_inv = mkneg(t_inv); }
    let ft = sp_op(3, f, vname, mkadd(bnode, t_inv));
    let ok = 0;
    if (ft != 0) {
        let ft2 = sl_expand_args(ft);
        if (ft2 != 0) { ft = ft2; }
        let damp = mkpow(tnode, -3);
        let test_e = sp_op(11, mkmul(damp, ft), 0, 0);
        let lr = sl_defint_lim_inf(test_e, tvar, 0);
        if (lr != 0 && nk(lr) != K_INF && nk(lr) != K_UN && is_zero_strong(lr) == 1) {
            ok = 1;
        }
    }
    sp_op(15, 6, 0, 0);
    return ok;
}

fn sl_sys_has_float(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_FLOAT) { return 1; }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_PSI) {
        if (sl_sys_has_float(na(n)) == 1) { return 1; }
        return sl_sys_has_float(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        return sl_sys_has_float(na(n));
    }
    return 0;
}

fn sl_sx_count_var(n, vname) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_VAR) {
        if (isvar(n, vname) == 1) { return 1; }
        return 0;
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP || k == K_PSI) {
        return sl_sx_count_var(na(n), vname) + sl_sx_count_var(nb(n), vname);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX || k == K_UNKNOWN) {
        return sl_sx_count_var(na(n), vname);
    }
    return 0;
}

fn sl_sx_find_kind(n, kind) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == kind) { return n; }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP || k == K_PSI) {
        let r1 = sl_sx_find_kind(na(n), kind);
        if (r1 != 0) { return r1; }
        return sl_sx_find_kind(nb(n), kind);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX || k == K_UNKNOWN) {
        return sl_sx_find_kind(na(n), kind);
    }
    return 0;
}

fn sl_sx_su_deg(f, suname) {
    let k = nk(f);
    if (k == K_VAR) {
        if (isvar(f, suname) == 1) { return 1; }
        return 0;
    }
    if (k == K_POW) {
        let b = na(f);
        if (isvar(b, suname) == 1 && nden(f) == 1) { return nnum(f); }
    }
    if (k == K_POWE) {
        let b2 = na(f);
        let e2 = nb(f);
        if (isvar(b2, suname) == 1 && nk(e2) == K_NUM && nden(e2) == 1) { return nnum(e2); }
    }
    if (sl_sx_count_var(f, suname) > 0) { return -1; }
    return 0;
}

fn sl_sx_linear_u(ru, suname) {
    sp_op(15, 7, 0, 0);
    if (ru == 0) { return 0; }
    let tlist = sl_lp_add_collect(ru);
    let tcnt = la_op(15, 4, tlist, 0);
    let alpha = 0;
    let beta = 0;
    let ok = 1;
    let i = 1;
    while (i <= tcnt && ok == 1) {
        let t = la_op(15, 5, tlist, i);
        let flist = sl_lp_mul_collect(t);
        let fcnt = la_op(15, 4, flist, 0);
        let sudeg = 0;
        let coef = mknum(1, 1);
        let j = 1;
        while (j <= fcnt && ok == 1) {
            let f = la_op(15, 5, flist, j);
            let d = sl_sx_su_deg(f, suname);
            if (d < 0) {
                ok = 0;
            } else {
                if (d == 0) {
                    coef = mkmul(coef, f);
                } else {
                    sudeg = sudeg + d;
                    if (sudeg > 1) { ok = 0; }
                }
            }
            j = j + 1;
        }
        if (ok == 1) {
            if (sudeg == 0) {
                if (beta == 0) { beta = t; } else { beta = mkadd(beta, t); }
            } else {
                if (alpha == 0) { alpha = coef; } else { alpha = mkadd(alpha, coef); }
            }
        }
        i = i + 1;
    }
    if (ok == 1 && alpha != 0 && iszero(alpha) == 0) {
        sp_op(15, 7, alpha, beta);
        return 1;
    }
    return 0;
}

fn sl_strip_pos_pow(n) {
    let x = n;
    let go = 1;
    while (go == 1 && x != 0) {
        let k = nk(x);
        if (k == K_POW && nnum(x) > 0 && nden(x) == 1) {
            x = na(x);
        } else {
            if (k == K_SQRT || k == K_ABS) {
                x = na(x);
            } else {
                go = 0;
            }
        }
    }
    return x;
}

fn sl_dc_walk(n, vname, pass) {
    if (n == 0) { return 0; }
    if (sp_op(15, 8, 0, n) == 1) { return 0; }
    let k = nk(n);
    if (k == K_POW && nnum(n) < 0) {
        let base = sl_strip_pos_pow(na(n));
        if (sp_op(9, base, vname, 0) == 0) {
            sp_op(15, 8, 1, base);
            if (nk(base) == K_COS) { sp_op(15, 8, 4, na(base)); }
            else { if (nk(base) == K_SIN) { sp_op(15, 8, 5, na(base)); } }
            if (sl_defint_has_trig(base) == 1) { sp_op(15, 8, 6, base); }
        }
    } else {
        if (k == K_POWE) {
            let base2 = sl_strip_pos_pow(na(n));
            let expo = nb(n);
            if (sp_op(9, base2, vname, 0) == 0 && sp_op(9, expo, vname, 0) == 1) {
                if (sign(expo) == -1) {
                    sp_op(15, 8, 1, base2);
                }
            }
        } else {
            if ((k == K_LN || k == K_LOG) && pass == 1) {
                if (sp_op(9, na(n), vname, 0) == 0) {
                    sp_op(15, 8, 2, na(n));
                }
            } else {
                if (k == K_TAN) {
                    if (sp_op(9, na(n), vname, 0) == 0) {
                        sp_op(15, 8, 3, na(n));
                    }
                } else {
                    if (k == K_SGN && pass == 2) {
                        let sb = sl_strip_pos_pow(na(n));
                        if (sp_op(9, sb, vname, 0) == 0) {
                            sp_op(15, 8, 1, sb);
                        }
                    }
                }
            }
        }
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_PSI) {
        sl_dc_walk(na(n), vname, pass);
        sl_dc_walk(nb(n), vname, pass);
    } else {
        if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN || k == K_SGN) {
            sl_dc_walk(na(n), vname, pass);
        }
    }
    return 1;
}

fn sl_sx_pvars_walk(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_VAR) {
        sp_op(15, 9, 1, n);
        return 0;
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP || k == K_PSI) {
        sl_sx_pvars_walk(na(n));
        sl_sx_pvars_walk(nb(n));
        return 0;
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX || k == K_UNKNOWN) {
        sl_sx_pvars_walk(na(n));
    }
    return 0;
}

fn sl_apart_canon(n) {
    if (n == 0 || nk(n) != K_ADD) { return n; }
    let tlist = sl_lp_add_collect(n);
    let cnt = la_op(15, 4, tlist, 0);
    if (cnt <= 0) { return n; }
    let acc = la_op(15, 5, tlist, 1);
    let i = 2;
    while (i <= cnt) {
        acc = mkadd(acc, la_op(15, 5, tlist, i));
        i = i + 1;
    }
    return acc;
}

fn sl_diff_mono_nth(root, v, n) {
    if (nk(root) != K_POW || isvar(na(root), v) == 0) { return 0; }
    let m = nnum(root);
    if (m < 0) { return 0; }
    if (n == 0) { return root; }
    if (n > m) { return mknum(0, 1); }
    let coeff = "1";
    let k = 0;
    while (k < n) {
        coeff = nt_mul(coeff, alg_op(63, 8, m - k, 0));
        k = k + 1;
    }
    let cn = nt_node(coeff);
    let e = m - n;
    if (e == 0) { return cn; }
    return mkmul(cn, mkpow(mkvar(v), e));
}

fn sl_diff_exp_poly(root, v, n) {
    if (nk(root) != K_MUL) { return 0; }
    let flist = sl_lp_mul_collect(root);
    let fcnt = la_op(15, 4, flist, 0);
    let e_node = 0;
    let p_node = 0;
    let i = 1;
    while (i <= fcnt) {
        let x = la_op(15, 5, flist, i);
        if (nk(x) == K_POWE && nk(na(x)) == K_E && isvar(nb(x), v) == 1) {
            if (e_node != 0) { return 0; }
            e_node = x;
        } else {
            if (p_node == 0) { p_node = x; } else { p_node = mkmul(p_node, x); }
        }
        i = i + 1;
    }
    if (e_node == 0) { return 0; }
    if (p_node == 0) { p_node = mknum(1, 1); }
    let d0 = p_node;
    let d1 = 0; let d2 = 0; let d3 = 0; let d4 = 0;
    let d5 = 0; let d6 = 0; let d7 = 0; let d8 = 0;
    let cur = d0;
    let len = 1;
    let k = 1;
    while (k <= 8) {
        let d = sp_op(15, 10, cur, v);
        if (d == 0) { return 0; }
        len = len + 1;
        if (k == 1) { d1 = d; }
        if (k == 2) { d2 = d; }
        if (k == 3) { d3 = d; }
        if (k == 4) { d4 = d; }
        if (k == 5) { d5 = d; }
        if (k == 6) { d6 = d; }
        if (k == 7) { d7 = d; }
        if (k == 8) { d8 = d; }
        cur = d;
        if (iszero(d) == 1) { k = 9; } else { k = k + 1; }
    }
    let deg = len;
    let trimming = 1;
    while (deg > 1 && trimming == 1) {
        let dj = d0;
        if (deg == 2) { dj = d1; }
        if (deg == 3) { dj = d2; }
        if (deg == 4) { dj = d3; }
        if (deg == 5) { dj = d4; }
        if (deg == 6) { dj = d5; }
        if (deg == 7) { dj = d6; }
        if (deg == 8) { dj = d7; }
        if (deg == 9) { dj = d8; }
        if (iszero(dj) == 1) { deg = deg - 1; } else { trimming = 0; }
    }
    if (deg > 8) { return 0; }
    let total = 0;
    let c = 1;
    let j = 0;
    while (j <= deg - 1) {
        let dj2 = d0;
        if (j == 1) { dj2 = d1; }
        if (j == 2) { dj2 = d2; }
        if (j == 3) { dj2 = d3; }
        if (j == 4) { dj2 = d4; }
        if (j == 5) { dj2 = d5; }
        if (j == 6) { dj2 = d6; }
        if (j == 7) { dj2 = d7; }
        if (iszero(dj2) == 0) {
            if (c > 999999999999999) { return 0; }
            let term = mkmul(mknum(c, 1), dj2);
            if (total == 0) { total = term; } else { total = mkadd(total, term); }
        }
        j = j + 1;
        if (j < deg) {
            let num = c * (n - j + 1);
            if (num > 999999999999999 || num < -999999999999999 || num % j != 0) { return 0; }
            c = num / j;
        }
    }
    if (total == 0) { return mknum(0, 1); }
    return mkmul(mkpowexpr(mkvar("e"), mkvar(v)), total);
}

fn laplace_main(op, f, tv, sv) {
    if (op == 1) {
        if (sp_op(9, f, sv, 0) == 0) {
            solve_err("laplace 的变量无效");
            return 0;
        }
        let res = sl_lp_fwd(f, tv, sv, 0);
        if (res == 0) { return sp_op(8, 1, 0, 0); }
        return res;
    }
    if (op == 2) {
        if (sp_op(9, f, tv, 0) == 0) {
            solve_err("ilaplace 的变量无效");
            return 0;
        }
        return sl_lp_inv(f, tv, sv);
    }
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
    if (op == 12) { return sl_sp_fact_int(f); }
    if (op == 13) { return sl_sp_gamma_half(f); }
    if (op == 14) { return sl_sp_floor_ceil_rat(f, tv, sv); }
    if (op == 15) {
        if (tv == 1) { return sl_has_unk_cont(f); }
        if (tv == 2) { return sl_defint_only_var(f, sv); }
        if (tv == 3) { return sl_defint_has_trig(f); }
        if (tv == 4) { return sl_defint_bad_node(f, sv); }
        if (tv == 5) { return sl_has_unk_zero_pow(f, sv); }
        if (tv == 6) { return sl_has_step_fn(f); }
        if (tv == 7) { return sl_sys_has_float(f); }
        if (tv == 8) { return sl_apart_canon(f); }
        return 0;
    }
    if (op == 16) { return sl_defint_globally_smooth(f); }
    if (op == 17) { return sl_defint_is_odd_on(f, tv, sv); }
    if (op == 18) { return sl_defint_one_sided_lim(f, tv, sv, 1); }
    if (op == 19) { return sl_defint_one_sided_lim(f, tv, sv, -1); }
    if (op == 20) { return sl_defint_l1_check(f, tv, sv, 1); }
    if (op == 21) { return sl_defint_l1_check(f, tv, sv, -1); }
    if (op == 22) { return sl_sx_count_var(f, tv); }
    if (op == 23) { return sl_sx_find_kind(f, tv); }
    if (op == 24) { return sl_sx_linear_u(f, tv); }
    if (op == 25) {
        if (f != 0) { sl_dc_walk(f, tv, 1); }
        if (sv != 0) { sl_dc_walk(sv, tv, 2); }
        return 1;
    }
    if (op == 26) {
        sp_op(15, 9, 0, 0);
        sl_sx_pvars_walk(f);
        return sp_op(15, 9, 2, 0);
    }
    if (op == 27) { return sl_diff_mono_nth(f, tv, sv); }
    if (op == 28) { return sl_diff_exp_poly(f, tv, sv); }
    if (op == 29) { return sl_collect_raw_powe(f, tv); }
    if (op == 30) { return sl_as_lin_off_sgn(f, tv, sv); }
    return 0;
}

fn sl_collect_raw_powe(n, only_den) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_POWE || k == K_POW) {
        let ua = as_op(19, 1, na(n), 0);
        let ub = 0;
        if (k == K_POW) { ub = mknum(nnum(n), 1); }
        else { ub = as_op(19, 1, nb(n), 0); }
        if (ua != 0 && ub != 0) {
            let add_den = 0;
            let ek = nk(ub);
            if ((ek == K_NUM || ek == K_FLOAT) && nnum(ub) <= 0) { add_den = 1; }
            else {
                if (as_op(14, ub, 0, 0) == 0) {
                    let sb0 = sign(ub);
                    if (sb0 == 0 || sb0 == -1 || sb0 == 3) { add_den = 1; }
                }
            }
            if (add_den == 1) { as_op(19, 2, ua, 0); }
            if (only_den == 0 && ek == K_NUM && (nden(ub) % 2) == 0) {
                if (nnum(ub) > 0) {
                    as_op(3, 0, 4, 0);
                    as_op(19, 3, ua, mknum(0, 1));
                } else {
                    as_op(3, 0, 1, 0);
                    as_op(19, 3, ua, mknum(0, 1));
                }
            }
        }
        sl_collect_raw_powe(na(n), only_den);
        if (k == K_POWE) { return sl_collect_raw_powe(nb(n), only_den); }
        return 0;
    }
    if (k == K_TAN) {
        let ut = as_op(19, 1, na(n), 0);
        if (ut != 0) { as_op(19, 2, integ_func(K_COS, ut), 0); }
        return sl_collect_raw_powe(na(n), only_den);
    }
    if (only_den == 0) {
        if (k == K_SQRT) {
            let us = as_op(19, 1, na(n), 0);
            if (us != 0) { as_op(3, 0, 4, 0); as_op(19, 3, us, mknum(0, 1)); }
            return sl_collect_raw_powe(na(n), 0);
        }
        if (k == K_LN || k == K_LOG) {
            let ul = as_op(19, 1, na(n), 0);
            if (ul != 0) { as_op(3, 0, 1, 0); as_op(19, 3, ul, mknum(0, 1)); }
            return sl_collect_raw_powe(na(n), 0);
        }
        if (k == K_ASIN || k == K_ACOS) {
            let ui = as_op(19, 1, na(n), 0);
            if (ui != 0) {
                as_op(3, 0, 4, 0); as_op(19, 3, ui, mknum(-1, 1));
                as_op(3, 0, 3, 0); as_op(19, 3, ui, mknum(1, 1));
            }
            return sl_collect_raw_powe(na(n), 0);
        }
        if (k == K_UNKNOWN) {
            let fnm = ntxt(n);
            let uu = as_op(19, 1, na(n), 0);
            if (uu != 0) {
                if (fnm == "acosh") {
                    as_op(3, 0, 4, 0); as_op(19, 3, uu, mknum(1, 1));
                }
                if (fnm == "atanh") {
                    as_op(3, 0, 1, 0); as_op(19, 3, uu, mknum(-1, 1));
                    as_op(3, 0, 0, 0); as_op(19, 3, uu, mknum(1, 1));
                }
            }
            return sl_collect_raw_powe(na(n), 0);
        }
    }
    if (k == K_ADD || k == K_MUL || k == K_CMP || k == K_PSI) {
        sl_collect_raw_powe(na(n), only_den);
        return sl_collect_raw_powe(nb(n), only_den);
    }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN || k == K_APPROX || k == K_SGN) {
        return sl_collect_raw_powe(na(n), only_den);
    }
    return 0;
}

fn sl_cmp_nodes_exact(a, b) {
    if (a == 0 || b == 0) { return 99; }
    let r2 = sl_mk_cmp(a, b, 2);
    if (r2 != 0 && nk(r2) == K_BOOL && nnum(r2) == 1) { return 0; }
    let r0 = sl_mk_cmp(a, b, 0);
    if (r0 != 0 && nk(r0) == K_BOOL && nnum(r0) == 1) { return -1; }
    let r1 = sl_mk_cmp(a, b, 1);
    if (r1 != 0 && nk(r1) == K_BOOL && nnum(r1) == 1) { return 1; }
    return 99;
}

fn sl_as_lin_off_sgn(root, off_n, off_d) {
    let tlist = sl_lp_add_collect(root);
    let tcnt = la_op(15, 4, tlist, 0);
    if (tcnt > 12) { return 4; }
    let has_lo = 1; let has_hi = 1;
    let lo_open = 0; let hi_open = 0;
    let saw_var = 0;
    let lo_nd = mknum(off_n, off_d);
    let hi_nd = lo_nd;
    let z0 = mknum(0, 1);
    let i = 1;
    while (i <= tcnt) {
        let cur = la_op(15, 5, tlist, i);
        if (as_op(18, 22, cur, 0) == 1) {
            if (has_lo == 1) { lo_nd = mkadd(lo_nd, cur); }
            if (has_hi == 1) { hi_nd = mkadd(hi_nd, cur); }
        } else {
            let coeff = mknum(1, 1);
            let vnd = 0;
            let tk = nk(cur);
            if (tk == K_VAR && sp_op(14, cur, 8, 0) == 0) {
                vnd = cur;
            } else {
                if (tk == K_MUL) {
                    let flist = sl_lp_mul_collect(cur);
                    let fcnt = la_op(15, 4, flist, 0);
                    let fi = 1;
                    while (fi <= fcnt) {
                        let fac = la_op(15, 5, flist, fi);
                        if (nk(fac) == K_VAR && sp_op(14, fac, 8, 0) == 0) {
                            if (vnd != 0) { return 4; }
                            vnd = fac;
                        } else {
                            if (as_op(18, 22, fac, 0) == 1) {
                                coeff = mkmul(coeff, fac);
                            } else {
                                return 4;
                            }
                        }
                        fi = fi + 1;
                    }
                } else { return 4; }
            }
            if (vnd == 0) { return 4; }
            let idx = as_op(17, 0, vnd, 0);
            if (idx == 0) { return 4; }
            let c_simp = sp_op(10, coeff, 0, 0);
            if (c_simp != 0) { coeff = c_simp; }
            let csgn = sl_cmp_nodes_exact(coeff, z0);
            if (csgn == 99) { return 4; }
            if (csgn != 0) {
                saw_var = 1;
                let ls = 2 * idx - 1; let hs = ls + 1;
                if (csgn < 0) { let tmp = ls; ls = hs; hs = tmp; }
                if (has_lo == 1) {
                    if (as_op(17, 1, ls, 0) == 0) { has_lo = 0; }
                    else {
                        if (as_op(17, 2, ls, 0) == 1) { lo_open = 1; }
                        let bnd1 = as_op(18, 23, ls, 0);
                        if (bnd1 == 0) { has_lo = 0; }
                        else { lo_nd = mkadd(lo_nd, mkmul(coeff, bnd1)); }
                    }
                }
                if (has_hi == 1) {
                    if (as_op(17, 1, hs, 0) == 0) { has_hi = 0; }
                    else {
                        if (as_op(17, 2, hs, 0) == 1) { hi_open = 1; }
                        let bnd2 = as_op(18, 23, hs, 0);
                        if (bnd2 == 0) { has_hi = 0; }
                        else { hi_nd = mkadd(hi_nd, mkmul(coeff, bnd2)); }
                    }
                }
            }
        }
        i = i + 1;
    }
    if (saw_var == 0) { return 4; }
    let clo = 99;
    let chi = 99;
    if (has_lo == 1) {
        let l_simp = sp_op(10, lo_nd, 0, 0);
        if (l_simp != 0) { lo_nd = l_simp; }
        clo = sl_cmp_nodes_exact(lo_nd, z0);
        if (clo == 1 || (clo == 0 && lo_open == 1)) { return 1; }
    }
    if (has_hi == 1) {
        let h_simp = sp_op(10, hi_nd, 0, 0);
        if (h_simp != 0) { hi_nd = h_simp; }
        chi = sl_cmp_nodes_exact(hi_nd, z0);
        if (chi == -1 || (chi == 0 && hi_open == 1)) { return -1; }
    }
    if (has_lo == 1 && clo == 0 && lo_open == 0) {
        if (has_hi == 1 && chi == 0 && hi_open == 0) { return 0; }
        return 2;
    }
    if (has_hi == 1 && chi == 0 && hi_open == 0) { return 3; }
    return 4;
}
