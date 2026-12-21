# Taylor / asymptotic / Laurent series and limit orchestration on the symSC VM.

native nk(e);
native na(e);
native nb(e);
native nnum(e);
native nden(e);
native ntxt(e);
native isinf(e);
native mkinf(s);
native sign(e);
native isvar(e, v);
native hasx(e);
native iszero(e);
native mknum(n, d);
native mkbig(s);
native nt_mul(a, b);
native nt_cmp(a, b);
native nt_dec(e);
native mkvar(v);
native mkadd(a, b);
native mkmul(a, b);
native mkpow(a, b);
native mkpowexpr(a, b);
native mkneg(a);
native series_diff(e, v);
native series_at(e, v, point);
native series_simp(e);
native series_subst(e, v, value);
native series_coeff(c, fact);
native series_simp_full(e);
native vm_node_budget(n0, lim);
native ser_op(op, a, b, c);

# ---- AST scanners & structural rewrites ---------------------------------

fn sl_ser_has_exp(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_EXP || (k == K_POWE && nk(na(n)) == K_E)) { return 1; }
    if (k == K_UNKNOWN) {
        let sc = ser_op(3, 11, n, 0);
        if (sc >= 1 && sc <= 3) { return 1; }
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        if (sl_ser_has_exp(na(n)) == 1) { return 1; }
        return sl_ser_has_exp(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN) {
        return sl_ser_has_exp(na(n));
    }
    return 0;
}

fn sl_se_linear_ok(ex, v) {
    let k = nk(ex);
    if (k == K_VAR && ntxt(ex) == v) { return 1; }
    if (k == K_MUL) {
        let a = na(ex);
        let b = nb(ex);
        if (nk(a) == K_NUM && nk(b) == K_VAR && ntxt(b) == v) { return 1; }
        if (nk(b) == K_NUM && nk(a) == K_VAR && ntxt(a) == v) { return 1; }
    }
    return 0;
}

fn sl_se_linear_coef(ex, v) {
    if (nk(ex) == K_VAR) { return 1; }
    let a = na(ex);
    let b = nb(ex);
    if (nk(a) == K_NUM && nk(b) == K_VAR && ntxt(b) == v) {
        return nnum(a) / nden(a);
    }
    return nnum(b) / nden(b);
}

fn sl_ser_exp_rw(n, tv, v) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_ser_exp_rw(na(n), tv, v), sl_ser_exp_rw(nb(n), tv, v)); }
    if (k == K_MUL) { return mkmul(sl_ser_exp_rw(na(n), tv, v), sl_ser_exp_rw(nb(n), tv, v)); }
    if (k == K_POW) { return mkpow(sl_ser_exp_rw(na(n), tv, v), nnum(n)); }
    if (k == K_POWE) {
        let e = nb(n);
        if (nk(na(n)) == K_E && sl_se_linear_ok(e, v) == 1) {
            return mkpow(tv, 0 - sl_se_linear_coef(e, v));
        }
        return mkpowexpr(sl_ser_exp_rw(na(n), tv, v), sl_ser_exp_rw(e, tv, v));
    }
    if (k == K_EXP) {
        let a = na(n);
        if (sl_se_linear_ok(a, v) == 1) {
            return mkpow(tv, 0 - sl_se_linear_coef(a, v));
        }
        return ser_op(4, 9, K_EXP, sl_ser_exp_rw(a, tv, v));
    }
    if (k >= K_SIN && k <= K_ATAN) { return ser_op(4, 9, k, sl_ser_exp_rw(na(n), tv, v)); }
    if (k == K_UNKNOWN) {
        let sc = ser_op(3, 11, n, 0);
        if (sc >= 1 && sc <= 3) {
            let u = na(n);
            let ep = sl_ser_exp_rw(ser_op(4, 9, K_EXP, u), tv, v);
            let em = sl_ser_exp_rw(ser_op(4, 9, K_EXP, mkneg(u)), tv, v);
            if (sc == 1) {
                return mkmul(mknum(1, 2), mkadd(ep, mkneg(em)));
            }
            if (sc == 2) {
                return mkmul(mknum(1, 2), mkadd(ep, em));
            }
            if (sl_se_linear_ok(u, v) == 1) {
                let c = sl_se_linear_coef(u, v);
                if (c > 0 && c == alg_op(64, 8, 8, c)) {
                    let t2 = mkpow(tv, 2 * c);
                    return mkmul(mkadd(mknum(1, 1), mkneg(t2)), mkpow(mkadd(mknum(1, 1), t2), -1));
                }
                if (c < 0 && c == alg_op(64, 8, 8, c)) {
                    let t2n = mkpow(tv, 0 - 2 * c);
                    return mkmul(mkadd(t2n, mknum(-1, 1)), mkpow(mkadd(mknum(1, 1), t2n), -1));
                }
            }
            return mkmul(mkadd(ep, mkneg(em)), mkpow(mkadd(ep, em), -1));
        }
        return ser_op(4, 10, n, sl_ser_exp_rw(na(n), tv, v));
    }
    return n;
}

fn sl_lim_zero(n) {
    if (n != 0 && nk(n) == K_NUM && nnum(n) == 0) { return 1; }
    return 0;
}

fn sl_lim_has_undef(n) {
    if (n == 0) { return 1; }
    let k = nk(n);
    if (k == K_UN || k == K_INF) { return 1; }
    if (k == K_UNKNOWN && ser_op(3, 11, n, 0) == 0) { return 1; }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        if (sl_lim_has_undef(na(n)) == 1) { return 1; }
        return sl_lim_has_undef(nb(n));
    }
    if (k == K_POW || k == K_SQRT || k == K_ABS || k == K_EXP || k == K_LN || k == K_LOG || k == K_SGN || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN) {
        return sl_lim_has_undef(na(n));
    }
    return 0;
}

fn sl_lim_is_real_arg(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_UNKNOWN) {
        let sc = ser_op(3, 11, n, 0);
        if (sc >= 1 && sc <= 4) { return sl_lim_is_real_arg(na(n)); }
        return 0;
    }
    if (k == K_I || k == K_UN || k == K_INF || k == K_LN || k == K_LOG || k == K_SQRT || k == K_TAN || k == K_ASIN || k == K_ACOS) {
        return 0;
    }
    if (k == K_ADD || k == K_MUL) {
        if (sl_lim_is_real_arg(na(n)) == 0) { return 0; }
        return sl_lim_is_real_arg(nb(n));
    }
    if (k == K_POW) {
        if (nden(n) != 1) { return 0; }
        return sl_lim_is_real_arg(na(n));
    }
    if (k == K_POWE) {
        let eb = nb(n);
        if (nk(eb) == K_NUM && nden(eb) == 1) { return sl_lim_is_real_arg(na(n)); }
        return 0;
    }
    if (k == K_SIN || k == K_COS || k == K_ATAN || k == K_ABS || k == K_SGN) {
        return sl_lim_is_real_arg(na(n));
    }
    return 1;
}

fn sl_lim_is_bounded_real(n, v) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_UNKNOWN) {
        if (ser_op(3, 11, n, 0) == 3) { return sl_lim_is_real_arg(na(n)); }
        return 0;
    }
    if (k == K_I || k == K_UN || k == K_INF) { return 0; }
    if (k == K_SIN || k == K_COS || k == K_ATAN) { return sl_lim_is_real_arg(na(n)); }
    if (k == K_ADD || k == K_MUL) {
        if (sl_lim_is_bounded_real(na(n), v) == 0) { return 0; }
        return sl_lim_is_bounded_real(nb(n), v);
    }
    if (k == K_POW) {
        if (nden(n) == 1 && nnum(n) >= 0) { return sl_lim_is_bounded_real(na(n), v); }
        return 0;
    }
    if (k == K_ABS || k == K_SGN) { return sl_lim_is_bounded_real(na(n), v); }
    if (k == K_VAR) {
        if (ntxt(n) == v) { return 0; }
        return 1;
    }
    if (k == K_NUM || k == K_BIG || k == K_FLOAT || k == K_BIGFLOAT || k == K_PI || k == K_E || k == K_EULERGAMMA) { return 1; }
    return 0;
}

fn sl_lim_has_fc(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_UNKNOWN && ser_op(3, 12, n, 0) == 1) { return 1; }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP || k == K_PSI) {
        if (sl_lim_has_fc(na(n)) == 1) { return 1; }
        return sl_lim_has_fc(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN || k == K_SGN) {
        return sl_lim_has_fc(na(n));
    }
    return 0;
}

fn sl_lim_has_sgn(n) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_SGN) { return 1; }
    if (k == K_UNKNOWN && ser_op(3, 10, n, 0) == 1) { return 1; }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP) {
        if (sl_lim_has_sgn(na(n)) == 1) { return 1; }
        return sl_lim_has_sgn(nb(n));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN) {
        return sl_lim_has_sgn(na(n));
    }
    return 0;
}

fn sl_lim_split_tan(n) {
    let k = nk(n);
    if (k == K_TAN) {
        let u = sl_lim_split_tan(na(n));
        let sn = ser_op(4, 9, K_SIN, u);
        let cs = ser_op(4, 9, K_COS, u);
        return mkmul(sn, mkpow(cs, -1));
    }
    if (k == K_ADD) { return mkadd(sl_lim_split_tan(na(n)), sl_lim_split_tan(nb(n))); }
    if (k == K_MUL) { return mkmul(sl_lim_split_tan(na(n)), sl_lim_split_tan(nb(n))); }
    if (k == K_POW) { return mkpow(sl_lim_split_tan(na(n)), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_lim_split_tan(na(n)), sl_lim_split_tan(nb(n))); }
    if (k == K_EXP || k == K_LN || k == K_SQRT || k == K_ABS || (k >= K_SIN && k <= K_ATAN)) {
        return ser_op(4, 9, k, sl_lim_split_tan(na(n)));
    }
    if (k == K_UNKNOWN) { return ser_op(4, 10, n, sl_lim_split_tan(na(n))); }
    return n;
}

fn sl_inf_atan_inv(e, v) {
    if (nk(e) == K_POW && nk(na(e)) == K_VAR && ntxt(na(e)) == v && nnum(e) == -1) {
        return mknum(1, 1);
    }
    if (nk(e) == K_MUL) {
        let a = na(e);
        let b = nb(e);
        if (nk(b) == K_POW && nk(na(b)) == K_VAR && ntxt(na(b)) == v && nnum(b) == -1) { return a; }
        if (nk(a) == K_POW && nk(na(a)) == K_VAR && ntxt(na(a)) == v && nnum(a) == -1) { return b; }
    }
    return 0;
}

fn sl_inf_atan_scale(e, v) {
    if (nk(e) == K_VAR && ntxt(e) == v) { return mknum(1, 1); }
    if (nk(e) == K_MUL) {
        let a = na(e);
        let b = nb(e);
        if (nk(b) == K_VAR && ntxt(b) == v) { return a; }
        if (nk(a) == K_VAR && ntxt(a) == v) { return b; }
    }
    return 0;
}

fn sl_lim_inf_atan_rw(n, v) {
    let k = nk(n);
    if (k == K_ATAN) {
        let arg = na(n);
        let cinv = sl_inf_atan_inv(arg, v);
        if (cinv != 0) {
            return mkmul(cinv, mkpow(mkvar(v), -1));
        }
        let cl = sl_inf_atan_scale(arg, v);
        if (cl != 0) {
            let sc = sign(cl);
            let pi2 = mkmul(mkvar("pi"), mknum(1, 2));
            if (sc < 0) { pi2 = mkneg(pi2); }
            let invcx = mkpow(mkmul(cl, mkvar(v)), -1);
            return mkadd(pi2, mkneg(invcx));
        }
        return ser_op(4, 9, K_ATAN, sl_lim_inf_atan_rw(arg, v));
    }
    if (k == K_ADD) { return mkadd(sl_lim_inf_atan_rw(na(n), v), sl_lim_inf_atan_rw(nb(n), v)); }
    if (k == K_MUL) { return mkmul(sl_lim_inf_atan_rw(na(n), v), sl_lim_inf_atan_rw(nb(n), v)); }
    if (k == K_POW) { return mkpow(sl_lim_inf_atan_rw(na(n), v), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_lim_inf_atan_rw(na(n), v), sl_lim_inf_atan_rw(nb(n), v)); }
    if (k == K_EXP || k == K_LN || k == K_SQRT || k == K_ABS || (k >= K_SIN && k <= K_ATAN)) {
        return ser_op(4, 9, k, sl_lim_inf_atan_rw(na(n), v));
    }
    if (k == K_UNKNOWN) { return ser_op(4, 10, n, sl_lim_inf_atan_rw(na(n), v)); }
    return n;
}

# ---- structural power-series engine (PS) --------------------------------

fn sl_ser_comp_rec(n, v) {
    let k = nk(n);
    if (k == K_VAR) {
        if (ntxt(n) == v) { return 3; }
        return 0;
    }
    if (k == K_ADD) {
        let ra = sl_ser_comp_rec(na(n), v);
        let rb = sl_ser_comp_rec(nb(n), v);
        let ha = ra % 2;
        let la = ((ra - ha) / 2) % 2;
        let ca = (ra - ha - 2 * la) / 4;
        let hb = rb % 2;
        let lb = ((rb - hb) / 2) % 2;
        let cb = (rb - hb - 2 * lb) / 4;
        let h = 0; if (ha == 1 || hb == 1) { h = 1; }
        let li = 0; if (la == 1 && lb == 1) { li = 1; }
        let cp = 0; if (ca == 1 || cb == 1) { cp = 1; }
        return h + 2 * li + 4 * cp;
    }
    if (k == K_MUL) {
        let ra = sl_ser_comp_rec(na(n), v);
        let rb = sl_ser_comp_rec(nb(n), v);
        let ha = ra % 2;
        let la = ((ra - ha) / 2) % 2;
        let ca = (ra - ha - 2 * la) / 4;
        let hb = rb % 2;
        let lb = ((rb - hb) / 2) % 2;
        let cb = (rb - hb - 2 * lb) / 4;
        let h = 0; if (ha == 1 || hb == 1) { h = 1; }
        let li = 0; if ((la == 1 && hb == 0) || (ha == 0 && lb == 1)) { li = 1; }
        let cp = 0; if (ca == 1 || cb == 1) { cp = 1; }
        return h + 2 * li + 4 * cp;
    }
    if (k == K_POW) {
        let ra = sl_ser_comp_rec(na(n), v);
        let ha = ra % 2;
        let la = ((ra - ha) / 2) % 2;
        let ca = (ra - ha - 2 * la) / 4;
        let li = 0;
        if (ha == 0) { li = 1; } else {
            if (nnum(n) == 1 && nden(n) == 1 && la == 1) { li = 1; }
        }
        return ha + 2 * li + 4 * ca;
    }
    if (k == K_POWE) {
        let ra = sl_ser_comp_rec(na(n), v);
        let rb = sl_ser_comp_rec(nb(n), v);
        let ha = ra % 2;
        let la = ((ra - ha) / 2) % 2;
        let ca = (ra - ha - 2 * la) / 4;
        let hb = rb % 2;
        let lb = ((rb - hb) / 2) % 2;
        let cb = (rb - hb - 2 * lb) / 4;
        let h = 0; if (ha == 1 || hb == 1) { h = 1; }
        let li = 0; if (ha == 0 && hb == 0) { li = 1; }
        let cp = 0; if (ca == 1 || cb == 1 || ha == 1 || (hb == 1 && lb == 0)) { cp = 1; }
        return h + 2 * li + 4 * cp;
    }
    if (k == K_SQRT || k == K_EXP || k == K_LN || (k >= K_SIN && k <= K_ATAN) || (k == K_UNKNOWN && ser_op(3, 11, n, 0) >= 1 && ser_op(3, 11, n, 0) <= 6)) {
        let ra = sl_ser_comp_rec(na(n), v);
        let ha = ra % 2;
        let la = ((ra - ha) / 2) % 2;
        let ca = (ra - ha - 2 * la) / 4;
        let li = 0; if (ha == 0) { li = 1; }
        let cp = ca; if (ha == 1 && la == 0) { cp = 1; }
        return ha + 2 * li + 4 * cp;
    }
    return 0;
}

fn sl_ser_composed(e, v) {
    let r = sl_ser_comp_rec(e, v);
    if (r >= 4) { return 1; }
    return 0;
}

fn sl_ps_shift(n) {
    let k = nk(n);
    if (k == K_POW && nnum(n) < 0 && nden(n) == 1) {
        return 0 - nnum(n);
    }
    if (k == K_SQRT) { return 4 + sl_ps_shift(na(n)); }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        return sl_ps_shift(na(n)) + sl_ps_shift(nb(n));
    }
    if (k == K_POW || k == K_EXP || k == K_LN || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN) {
        return sl_ps_shift(na(n));
    }
    return 0;
}

fn sl_ps_add2(a, b, dst) {
    let oa = ser_op(7, 9, 1, a);
    let la = ser_op(7, 9, 2, a);
    let ob = ser_op(7, 9, 1, b);
    let lb = ser_op(7, 9, 2, b);
    let prec = ser_op(7, 9, 3, a);
    let pb = ser_op(7, 9, 3, b);
    if (pb < prec) { prec = pb; }
    let lo = oa;
    if (ob < lo) { lo = ob; }
    let hi = oa + la;
    let eb = ob + lb;
    if (eb > hi) { hi = eb; }
    if (lo >= prec) {
        ser_op(7, 7, dst, 0);
        ser_op(8, 1, prec, 1);
        ser_op(8, 8, dst, prec);
        ser_op(8, 4, dst, 0);
        return 1;
    }
    if (hi > prec) { hi = prec; }
    let len = hi - lo;
    if (len < 1) { len = 1; }
    ser_op(7, 7, dst, 0);
    ser_op(8, 1, lo, len);
    ser_op(8, 8, dst, prec);
    let pz = ser_op(8, 9, 2, 0);
    let i = 0;
    while (i < len) {
        let e = lo + i;
        let sum = pz;
        if (e >= oa) {
            let ia = e - oa;
            if (ia < la) {
                let va = ser_op(8, 3, a, ia);
                if (iszero(va) == 0) { sum = va; }
            }
        }
        if (e >= ob) {
            let ib = e - ob;
            if (ib < lb) {
                let vb = ser_op(8, 3, b, ib);
                if (iszero(vb) == 0) {
                    sum = ser_op(9, 1, sum, vb);
                }
            }
        }
        if (sum == 0) { return 0; }
        ser_op(7, 7, dst, 0);
        ser_op(8, 2, i, sum);
        i = i + 1;
    }
    ser_op(8, 4, dst, 0);
    return 1;
}

fn sl_ps_mul2(a, b, dst) {
    let oa = ser_op(7, 9, 1, a);
    let la = ser_op(7, 9, 2, a);
    let pa = ser_op(7, 9, 3, a);
    let ob = ser_op(7, 9, 1, b);
    let lb = ser_op(7, 9, 2, b);
    let pb = ser_op(7, 9, 3, b);
    let off = oa + ob;
    let prec = oa + pb;
    let p2 = ob + pa;
    if (p2 < prec) { prec = p2; }
    let cap1 = ser_op(8, 9, 1, 0) + 1;
    if (prec > cap1) { prec = cap1; }
    if (off >= prec) {
        ser_op(7, 7, dst, 0);
        ser_op(8, 1, prec, 1);
        ser_op(8, 8, dst, prec);
        ser_op(8, 4, dst, 0);
        return 1;
    }
    let len = la + lb - 1;
    if (off + len > prec) { len = prec - off; }
    if (len < 1) { len = 1; }
    ser_op(7, 7, dst, 0);
    ser_op(8, 1, off, len);
    ser_op(8, 8, dst, prec);
    let pz = ser_op(8, 9, 2, 0);
    let k = 0;
    while (k < len) {
        let sum = pz;
        let i = 0;
        while (i < la) {
            let j = k - i;
            if (j >= 0 && j < lb) {
                let va = ser_op(8, 3, a, i);
                if (iszero(va) == 0) {
                    let vb = ser_op(8, 3, b, j);
                    if (iszero(vb) == 0) {
                        let pr = ser_op(9, 2, va, vb);
                        if (pr == 0) { return 0; }
                        sum = ser_op(9, 1, sum, pr);
                        if (sum == 0) { return 0; }
                    }
                }
            }
            i = i + 1;
        }
        ser_op(7, 7, dst, 0);
        ser_op(8, 2, k, sum);
        k = k + 1;
    }
    ser_op(8, 4, dst, 0);
    return 1;
}

fn sl_ps_inv(s, dst) {
    let o = ser_op(7, 9, 1, s);
    let l = ser_op(7, 9, 2, s);
    let ms = ser_op(7, 9, 3, s);
    if (o >= ms) {
        ser_op(8, 9, 4, 0);
        return 0;
    }
    let c0 = ser_op(8, 3, s, 0);
    if (iszero(c0) == 1) { return 0; }
    let rel = ms - o;
    let off = 0 - o;
    let prec = off + rel;
    let top = ser_op(8, 9, 1, 0) + 1;
    if (prec > top) {
        prec = top;
        rel = prec - off;
    }
    if (off >= prec || rel <= 0) {
        ser_op(7, 7, dst, 0);
        ser_op(8, 1, prec, 1);
        ser_op(8, 8, dst, prec);
        ser_op(8, 4, dst, 0);
        return 1;
    }
    let len = rel;
    ser_op(7, 7, dst, 0);
    ser_op(8, 1, off, len);
    ser_op(8, 8, dst, prec);
    let inv0 = ser_op(9, 3, c0, 0);
    if (inv0 == 0) { return 0; }
    ser_op(8, 2, 0, inv0);
    let pz = ser_op(8, 9, 2, 0);
    let k = 1;
    while (k < len) {
        let acc = pz;
        let j = 1;
        while (j <= k) {
            let cj = pz;
            if (j < l) { cj = ser_op(8, 3, s, j); }
            let dj = ser_op(8, 3, dst, k - j);
            if (iszero(cj) == 0 && iszero(dj) == 0) {
                let pr = ser_op(9, 2, cj, dj);
                if (pr == 0) { return 0; }
                acc = ser_op(9, 1, acc, pr);
                if (acc == 0) { return 0; }
            }
            j = j + 1;
        }
        let t = ser_op(9, 2, acc, inv0);
        if (t == 0) { return 0; }
        let nt = ser_op(9, 4, t, 0);
        if (nt == 0) { return 0; }
        ser_op(7, 7, dst, 0);
        ser_op(8, 2, k, nt);
        k = k + 1;
    }
    ser_op(8, 4, dst, 0);
    return 1;
}

fn sl_ps_pow(s, e, dst) {
    let pone = ser_op(8, 9, 3, 0);
    if (e == 0) {
        ser_op(8, 6, pone, dst);
        return 1;
    }
    if (e < 0) {
        let t = ser_op(7, 1, 0, 0);
        if (sl_ps_inv(s, t) == 0) { return 0; }
        return sl_ps_pow(t, 0 - e, dst);
    }
    let base = ser_op(7, 1, 0, 0);
    ser_op(8, 5, s, base);
    let acc = ser_op(7, 1, 0, 0);
    ser_op(8, 6, pone, acc);
    let ex = e;
    while (ex > 0) {
        if (ex % 2 == 1) {
            let t2 = ser_op(7, 1, 0, 0);
            if (sl_ps_mul2(acc, base, t2) == 0) { return 0; }
            ser_op(8, 5, t2, acc);
        }
        ex = (ex - (ex % 2)) / 2;
        if (ex > 0) {
            let t3 = ser_op(7, 1, 0, 0);
            if (sl_ps_mul2(base, base, t3) == 0) { return 0; }
            ser_op(8, 5, t3, base);
        }
    }
    ser_op(8, 5, acc, dst);
    return 1;
}

fn sl_ps_outer(kind, a0, n) {
    ser_op(8, 10, 0, 0);
    let z = mkvar("__psz");
    let f = ser_op(4, 9, kind, z);
    let fact = mknum(1, 1);
    let j = 0;
    while (j <= n) {
        if (j > 0) {
            fact = mkmul(fact, mknum(j, 1));
        }
        let raw = series_at(f, "__psz", a0);
        if (raw == 0) { return 0; }
        let c = raw;
        if (j > 0) {
            let cc = ser_op(9, 5, raw, fact);
            if (cc != 0) { c = cc; } else { c = mkmul(raw, mkpow(fact, -1)); }
        }
        ser_op(8, 11, c, 0);
        if (j < n) {
            let d = series_diff(f, "__psz");
            if (d == 0) { return 0; }
            f = d;
        }
        j = j + 1;
    }
    return 1;
}

fn sl_ps_compose(kind, g, dst) {
    let og = ser_op(7, 9, 1, g);
    if (og < 0) { return 0; }
    let pg = ser_op(7, 9, 3, g);
    let cap = ser_op(8, 9, 1, 0);
    if (og >= pg) {
        if (pg <= cap) {
            ser_op(8, 9, 4, 0);
            return 0;
        }
        og = pg;
    }
    let a0 = ser_op(8, 9, 2, 0);
    if (og == 0) { a0 = ser_op(8, 3, g, 0); }
    let h = ser_op(7, 1, 0, 0);
    ser_op(8, 5, g, h);
    if (og == 0) {
        let gl = ser_op(7, 9, 2, g);
        ser_op(7, 7, h, 0);
        ser_op(8, 1, 0, gl);
        ser_op(8, 8, h, pg);
        ser_op(8, 7, h, og);
        let zi = 1;
        while (zi < gl) {
            ser_op(8, 2, zi, ser_op(8, 3, g, zi));
            zi = zi + 1;
        }
        ser_op(8, 4, h, 0);
    }
    let oh = ser_op(7, 9, 1, h);
    let ph = ser_op(7, 9, 3, h);
    if (oh == 0) { return 0; }
    if (oh >= ph && ph <= cap) {
        ser_op(8, 9, 4, 0);
        return 0;
    }
    if (oh >= ph) {
        if (sl_ps_outer(kind, a0, 0) == 0) { return 0; }
        ser_op(8, 6, ser_op(8, 12, 1, 0), dst);
        return 1;
    }
    let max_j = ((ph - 1) - ((ph - 1) % oh)) / oh;
    if (max_j > cap) { max_j = cap; }
    if (sl_ps_outer(kind, a0, max_j) == 0) { return 0; }
    let acc = ser_op(7, 1, 0, 0);
    ser_op(8, 6, ser_op(8, 12, max_j + 1, 0), acc);
    let j = max_j - 1;
    while (j >= 0) {
        let t = ser_op(7, 1, 0, 0);
        if (sl_ps_mul2(acc, h, t) == 0) { return 0; }
        let c = ser_op(8, 12, j + 1, 0);
        if (iszero(c) == 0) {
            let tc = ser_op(7, 1, 0, 0);
            ser_op(8, 6, c, tc);
            let t2 = ser_op(7, 1, 0, 0);
            if (sl_ps_add2(t, tc, t2) == 0) { return 0; }
            ser_op(8, 5, t2, t);
        }
        ser_op(8, 5, t, acc);
        j = j - 1;
    }
    ser_op(8, 5, acc, dst);
    return 1;
}

fn sl_ps_sqrt_slot(sa, dst) {
    let og = ser_op(7, 9, 1, sa);
    let psa = ser_op(7, 9, 3, sa);
    if (og >= psa) {
        ser_op(8, 9, 4, 0);
        return 0;
    }
    if (og % 2 != 0) { return 0; }
    let sh = og / 2;
    let ash = sh;
    if (ash < 0) { ash = 0 - ash; }
    let odd_abs = 0;
    if (sh != 0 && ash % 2 == 1) {
        odd_abs = 1;
        if (ser_op(7, 9, 6, 0) == 0) {
            ser_op(8, 9, 5, 0);
            return 0;
        }
    }
    let t = ser_op(7, 1, 0, 0);
    ser_op(8, 5, sa, t);
    ser_op(8, 7, t, 0);
    let cap1 = ser_op(8, 9, 1, 0) + 1;
    let pt = psa - og;
    if (pt > cap1) { pt = cap1; }
    ser_op(8, 8, t, pt);
    let r = ser_op(7, 1, 0, 0);
    if (sl_ps_compose(K_SQRT, t, r) == 0) { return 0; }
    let ro = ser_op(7, 9, 1, r);
    if (odd_abs == 1 && ser_op(7, 9, 6, 0) == -1) {
        let rl = ser_op(7, 9, 2, r);
        ser_op(7, 7, dst, 0);
        ser_op(8, 1, ro + sh, rl);
        let qi = 0;
        while (qi < rl) {
            let nv = ser_op(9, 4, ser_op(8, 3, r, qi), 0);
            if (nv == 0) { return 0; }
            ser_op(7, 7, dst, 0);
            ser_op(8, 2, qi, nv);
            qi = qi + 1;
        }
    } else {
        ser_op(8, 5, r, dst);
        ser_op(8, 7, dst, ro + sh);
    }
    let pn = ser_op(7, 9, 3, r) + sh;
    if (pn > cap1) { pn = cap1; }
    ser_op(8, 8, dst, pn);
    return 1;
}

fn sl_ps_eval_node(n, v) {
    let k = nk(n);
    if (k == K_NUM || k == K_BIG || k == K_FLOAT || k == K_PI || k == K_E || k == K_EULERGAMMA || k == K_BIGFLOAT) {
        let dst = ser_op(7, 1, 0, 0);
        ser_op(7, 12, dst, n);
        return dst;
    }
    if (k == K_VAR) {
        let dst = ser_op(7, 1, 0, 0);
        if (ntxt(n) == v) {
            ser_op(7, 13, dst, 0);
        } else {
            ser_op(7, 12, dst, n);
        }
        return dst;
    }
    if (k == K_ADD) {
        let sa = sl_ps_eval_node(na(n), v);
        if (sa == 0) { return 0; }
        let sb = sl_ps_eval_node(nb(n), v);
        if (sb == 0) { return 0; }
        let dst = ser_op(7, 1, 0, 0);
        if (sl_ps_add2(sa, sb, dst) == 0) { return 0; }
        return dst;
    }
    if (k == K_MUL) {
        let sa = sl_ps_eval_node(na(n), v);
        if (sa == 0) { return 0; }
        let sb = sl_ps_eval_node(nb(n), v);
        if (sb == 0) { return 0; }
        let dst = ser_op(7, 1, 0, 0);
        if (sl_ps_mul2(sa, sb, dst) == 0) { return 0; }
        return dst;
    }
    if (k == K_POW) {
        if (nden(n) != 1) { return 0; }
        let sa = sl_ps_eval_node(na(n), v);
        if (sa == 0) { return 0; }
        let dst = ser_op(7, 1, 0, 0);
        if (sl_ps_pow(sa, nnum(n), dst) == 0) { return 0; }
        return dst;
    }
    if (k == K_POWE) {
        let sa = sl_ps_eval_node(na(n), v);
        if (sa == 0) { return 0; }
        let e4 = nb(n);
        if (ser_op(7, 8, e4, 0) == 0) {
            if (nk(e4) == K_NUM && nden(e4) == 1) {
                let dst = ser_op(7, 1, 0, 0);
                if (sl_ps_pow(sa, nnum(e4), dst) == 0) { return 0; }
                return dst;
            }
            return 0;
        }
        let se = sl_ps_eval_node(e4, v);
        if (se == 0) { return 0; }
        let l4 = ser_op(7, 1, 0, 0);
        if (sl_ps_compose(K_LN, sa, l4) == 0) { return 0; }
        let m4 = ser_op(7, 1, 0, 0);
        if (sl_ps_mul2(se, l4, m4) == 0) { return 0; }
        let dst = ser_op(7, 1, 0, 0);
        if (sl_ps_compose(K_EXP, m4, dst) == 0) { return 0; }
        return dst;
    }
    if (k == K_SQRT) {
        let sa = sl_ps_eval_node(na(n), v);
        if (sa == 0) { return 0; }
        let dst = ser_op(7, 1, 0, 0);
        if (sl_ps_sqrt_slot(sa, dst) == 0) { return 0; }
        return dst;
    }
    if (k == K_EXP || k == K_LN || (k >= K_SIN && k <= K_ATAN)) {
        let a6 = na(n);
        if (ser_op(7, 8, a6, 0) == 0) {
            let dst = ser_op(7, 1, 0, 0);
            ser_op(7, 11, dst, n);
            return dst;
        }
        let sa = sl_ps_eval_node(a6, v);
        if (sa == 0) { return 0; }
        let dst = ser_op(7, 1, 0, 0);
        if (sl_ps_compose(k, sa, dst) == 0) { return 0; }
        return dst;
    }
    if (k == K_UNKNOWN) {
        let sc = ser_op(3, 11, n, 0);
        let a7 = na(n);
        if (sc > 0 && ser_op(7, 8, a7, 0) == 0) {
            let dst = ser_op(7, 1, 0, 0);
            ser_op(7, 11, dst, n);
            return dst;
        }
        if (sc >= 1 && sc <= 6) {
            let sa = sl_ps_eval_node(a7, v);
            if (sa == 0) { return 0; }
            let dst = ser_op(7, 1, 0, 0);
            if (sl_ps_compose(0 - sc, sa, dst) == 0) { return 0; }
            return dst;
        }
    }
    return 0;
}

fn sl_ps_solve(e, v, pt, order) {
    ser_op(5, 1, pt, 0);
    ser_op(7, 0, order, v);
    return sl_ps_eval_node(e, v);
}

fn sl_ps_build(slot, v, pt, out_cap) {
    let o = ser_op(7, 9, 1, slot);
    let l = ser_op(7, 9, 2, slot);
    let prec = ser_op(7, 9, 3, slot);
    let u = mkadd(mkvar(v), mkneg(pt));
    ser_op(7, 7, slot, 0);
    let acc = 0;
    let i = 0;
    while (i < l) {
        let c = ser_op(7, 9, 4, i);
        let e = o + i;
        if (iszero(c) == 0 && e <= out_cap && e < prec) {
            let term = c;
            if (e != 0) { term = mkmul(c, mkpow(u, e)); }
            if (acc == 0) { acc = term; } else { acc = mkadd(acc, term); }
        }
        i = i + 1;
    }
    if (acc == 0) { acc = mknum(0, 1); }
    return acc;
}

fn sl_ser_ps(e, v, pt, order) {
    let lim = ser_op(3, 8, 0, 0) * 3 / 4;
    if (order > 12 || order < 0 || ser_op(3, 9, 0, 0) > lim) { return 0; }
    let cap = order + sl_ps_shift(e);
    if (cap < order) { cap = order; }
    if (cap > 24) { cap = 24; }
    if (v == "__tser") { ser_op(7, 9, 5, 1); } else { ser_op(7, 9, 5, 0); }
    let slot = 0;
    let tries = 0;
    while (tries < 3 && slot == 0) {
        let sl = sl_ps_solve(e, v, pt, cap);
        if (sl != 0 && ser_op(7, 9, 3, sl) > order) {
            slot = sl;
        } else {
            if (ser_op(7, 9, 7, 0) == 1) {
                tries = 3;
            } else {
                let need = ser_op(7, 9, 8, 0);
                if ((need == 1 || (sl != 0 && ser_op(7, 9, 3, sl) <= order)) && cap < 24) {
                    cap = cap * 2;
                    if (cap > 24) { cap = 24; }
                    tries = tries + 1;
                } else {
                    tries = 3;
                }
            }
        }
    }
    if (slot == 0) { return 0; }
    let r = sl_ps_build(slot, v, pt, order);
    if (r == 0) { return 0; }
    let sr = ser_op(3, 3, r, 0);
    if (sr != 0) { r = sr; }
    return r;
}

fn sl_ps_limit_side(e, v, pt, side) {
    ser_op(7, 9, 9, 0);
    ser_op(7, 9, 11, 0);
    let cap = sl_ps_shift(e) + 2;
    if (cap < 2) { cap = 2; }
    if (cap > 8) { cap = 8; }
    let tries = 0;
    let slot = 0;
    while (tries < 4 && slot == 0) {
        ser_op(7, 9, 5, side);
        let sl = sl_ps_solve(e, v, pt, cap);
        if (sl != 0 && ser_op(7, 9, 1, sl) < ser_op(7, 9, 3, sl)) {
            slot = sl;
        } else {
            if (ser_op(7, 9, 7, 0) == 1) {
                tries = 4;
            } else {
                let need = ser_op(7, 9, 8, 0);
                if ((need == 1 || (sl != 0 && ser_op(7, 9, 1, sl) >= ser_op(7, 9, 3, sl))) && cap < 24) {
                    if (cap < 8) { cap = 8; }
                    else {
                        cap = cap + 8;
                        if (cap > 24) { cap = 24; }
                    }
                    tries = tries + 1;
                } else {
                    tries = 4;
                }
            }
        }
    }
    ser_op(7, 9, 5, 0);
    if (slot == 0) { return 0; }
    let o = ser_op(7, 9, 1, slot);
    if (o > 0) {
        let z = mknum(0, 1);
        ser_op(7, 9, 11, z);
        ser_op(7, 9, 9, 1);
        return z;
    }
    ser_op(7, 7, slot, 0);
    let c = ser_op(7, 9, 4, 0);
    if (o < 0) {
        let k = 0 - o;
        if (k % 2 == 1 && side == 0) {
            ser_op(90, 2, 0, 0);
            return 0;
        }
        let sg = ser_op(4, 4, c, 0);
        if (sg == 0) { return 0; }
        if (k % 2 == 1 && side == -1) { sg = 0 - sg; }
        let infn = mkinf(sg);
        ser_op(7, 9, 11, infn);
        ser_op(7, 9, 9, 1);
        return infn;
    }
    let sc = ser_op(3, 3, c, 0);
    if (sc != 0) { c = sc; }
    ser_op(7, 9, 11, c);
    ser_op(7, 9, 9, 1);
    return c;
}

fn sl_ps_limit(e, v, pt) {
    ser_op(7, 9, 9, 0);
    ser_op(7, 9, 11, 0);
    if (e == 0) { return 0; }
    let v0 = sl_ps_limit_side(e, v, pt, 0);
    if (ser_op(7, 9, 10, 0) == 1) { return v0; }
    if (ser_op(7, 9, 7, 0) == 1) {
        let vp = sl_ps_limit_side(e, v, pt, 1);
        let okp = ser_op(7, 9, 10, 0);
        let vn = sl_ps_limit_side(e, v, pt, -1);
        let okn = ser_op(7, 9, 10, 0);
        ser_op(7, 9, 9, 0);
        ser_op(7, 9, 11, 0);
        if (okp == 1 && okn == 1) {
            if (nk(vp) == K_INF || nk(vn) == K_INF) {
                if (nk(vp) == K_INF && nk(vn) == K_INF && nnum(vp) == nnum(vn)) {
                    ser_op(7, 9, 11, vp);
                    ser_op(7, 9, 9, 1);
                    return vp;
                }
            } else {
                let d = ser_op(3, 3, mkadd(vp, mkneg(vn)), 0);
                if (d != 0 && iszero(d)) {
                    ser_op(7, 9, 11, vp);
                    ser_op(7, 9, 9, 1);
                    return vp;
                }
            }
        }
        ser_op(90, 2, 0, 0);
        return 0;
    }
    return 0;
}

# ---- quotient (Laurent) series ------------------------------------------

fn sl_ser_quot(e, v, pt, ord) {
    let norm = e;
    let cf = ser_op(3, 2, e, 0);
    if (cf != 0) { norm = cf; }
    if (ser_op(3, 7, 0, 0) == 1) { return 0; }
    if (ser_op(1, norm, 0, 0) == 0) { return 0; }
    let num = ser_op(2, 1, 0, 0);
    let den = ser_op(2, 2, 0, 0);
    let qmax = ord + 8;
    ser_op(5, 1, pt, 0);
    ser_op(6, 2, qmax, 2);
    if (ser_op(6, 1, den, v) == 0) { return 0; }
    let qlen = ser_op(6, 3, 2, 0);
    if (qlen == 0) { return 0; }
    let m = 0;
    let mi = 1;
    while (mi <= qlen && iszero(ser_op(6, 4, 2, mi)) == 1) {
        m = m + 1;
        mi = mi + 1;
    }
    if (mi > qlen) {
        qmax = ord + 16;
        if (qmax > 28) { qmax = 28; }
        ser_op(6, 2, qmax, 2);
        if (ser_op(6, 1, den, v) == 0) { return 0; }
        qlen = ser_op(6, 3, 2, 0);
        if (qlen == 0) { return 0; }
        m = 0;
        mi = 1;
        while (mi <= qlen && iszero(ser_op(6, 4, 2, mi)) == 1) {
            m = m + 1;
            mi = mi + 1;
        }
    }
    if (mi > qlen || m > 16) { return 0; }
    ser_op(6, 2, ord + m, 1);
    if (ser_op(6, 1, num, v) == 0) { return 0; }
    let plen = ser_op(6, 3, 1, 0);
    if (plen == 0) { return 0; }
    let n = 0;
    let ni = 1;
    while (ni <= plen && iszero(ser_op(6, 4, 1, ni)) == 1) {
        n = n + 1;
        ni = ni + 1;
    }
    if (ni > plen) { return mknum(0, 1); }
    let need_q = ord + 2 * m - n;
    if (need_q > qmax) {
        if (need_q > 36) { return 0; }
        ser_op(6, 2, need_q, 2);
        if (ser_op(6, 1, den, v) == 0 || ser_op(6, 3, 2, 0) <= need_q) { return 0; }
    }
    let t = mkadd(mkvar(v), mkneg(pt));
    if (t == 0) { return 0; }
    ser_op(6, 5, 1, 0);
    let D = ord - n + m;
    let i = 0;
    while (i <= D) {
        let acc = ser_op(6, 5, 3, n + i);
        if (acc == 0) { return 0; }
        let j = 1;
        while (j <= i) {
            let qj = ser_op(6, 5, 4, m + j);
            if (qj == 0) { return 0; }
            let cj = ser_op(6, 4, 3, i - j + 1);
            acc = mkadd(acc, mkneg(mkmul(qj, cj)));
            if (acc == 0) { return 0; }
            j = j + 1;
        }
        let q0 = ser_op(6, 5, 4, m);
        if (q0 == 0) { return 0; }
        let c = mkmul(acc, mkpow(q0, -1));
        if (c == 0) { return 0; }
        let sc = ser_op(3, 3, c, 0);
        if (sc != 0) { c = sc; }
        if (ser_op(3, 7, 0, 0) == 1) { return 0; }
        ser_op(6, 5, 2, c);
        i = i + 1;
    }
    let out = 0;
    i = 0;
    while (i <= D) {
        let c2 = ser_op(6, 4, 3, i + 1);
        if (c2 == 0) { return 0; }
        if (iszero(c2) == 0) {
            let ex = n - m + i;
            let term = c2;
            if (ex != 0) { term = mkmul(term, mkpow(t, ex)); }
            if (out == 0) { out = term; } else { out = mkadd(out, term); }
            if (out == 0) { return 0; }
        }
        i = i + 1;
    }
    if (out == 0) { return 0; }
    let so = ser_op(3, 3, out, 0);
    if (so != 0) { out = so; }
    if (ser_op(3, 7, 0, 0) == 1) { return 0; }
    return out;
}

# ---- limit orchestration ------------------------------------------------

fn sl_lim_norm(e) {
    if (e == 0) { return 0; }
    if (nk(e) == K_MUL && ser_op(1, e, 0, 0) > 0) {
        let num = ser_op(2, 1, 0, 0);
        let den = ser_op(2, 2, 0, 0);
        let r1 = ser_op(3, 1, num, 0);
        if (r1 != 0) { num = r1; }
        if (ser_op(3, 7, 0, 0) == 1) { return 0; }
        let r2 = ser_op(3, 2, num, 0);
        if (r2 != 0) { num = r2; }
        if (ser_op(3, 7, 0, 0) == 1) { return 0; }
        let r3 = ser_op(3, 3, num, 0);
        if (r3 != 0) { num = r3; }
        if (ser_op(3, 7, 0, 0) == 1) { return 0; }
        let d1 = ser_op(3, 2, den, 0);
        if (d1 != 0) { den = d1; }
        if (ser_op(3, 7, 0, 0) == 1) { return 0; }
        let d2 = ser_op(3, 3, den, 0);
        if (d2 != 0) { den = d2; }
        if (ser_op(3, 7, 0, 0) == 1) { return 0; }
        let inv = mkpow(den, -1);
        if (inv == 0) { return e; }
        let m = mkmul(num, inv);
        if (m == 0) { return e; }
        return m;
    }
    let cur = e;
    let r = ser_op(3, 1, cur, 0);
    if (r != 0) { cur = r; }
    if (ser_op(3, 7, 0, 0) == 1) { return 0; }
    r = ser_op(3, 2, cur, 0);
    if (r != 0) { cur = r; }
    if (ser_op(3, 7, 0, 0) == 1) { return 0; }
    r = ser_op(3, 4, cur, 0);
    if (r != 0) { cur = r; }
    if (ser_op(3, 7, 0, 0) == 1) { return 0; }
    r = ser_op(3, 3, cur, 0);
    if (r != 0) { cur = r; }
    if (ser_op(3, 7, 0, 0) == 1) { return 0; }
    return cur;
}

fn sl_ser_inf_limit(e, v) {
    ser_op(4, 5, 3, 0);
    if (ser_op(3, 7, 0, 0) == 1) { return 0; }
    let tv = mkvar("__tinf");
    let e2 = series_subst(e, v, mkpow(tv, -1));
    if (e2 == 0) { return 0; }
    e2 = series_simp(e2);
    if (e2 == 0) { return 0; }
    let ne = sl_lim_norm(e2);
    if (ne == 0) { return 0; }
    ser_op(1, ne, 0, 0);
    let num = ser_op(2, 1, 0, 0);
    let den = ser_op(2, 2, 0, 0);
    let z = mknum(0, 1);
    ser_op(5, 1, z, 0);
    ser_op(6, 2, 8, 2);
    if (ser_op(6, 1, den, "__tinf") == 0) { return 0; }
    let qlen = ser_op(6, 3, 2, 0);
    if (qlen == 0) { return 0; }
    let m = 0;
    let mi = 1;
    while (mi <= qlen && iszero(ser_op(6, 4, 2, mi)) == 1) {
        m = m + 1;
        mi = mi + 1;
    }
    if (mi > qlen) { return 0; }
    ser_op(6, 2, m, 1);
    if (ser_op(6, 1, num, "__tinf") == 0) { return 0; }
    let plen = ser_op(6, 3, 1, 0);
    if (plen == 0) { return 0; }
    let n = 0;
    let ni = 1;
    while (ni <= plen && iszero(ser_op(6, 4, 1, ni)) == 1) {
        n = n + 1;
        ni = ni + 1;
    }
    if (ni > plen || n > m) {
        ser_op(4, 5, 2, 0);
        return mknum(0, 1);
    }
    let pn = ser_op(6, 4, 1, ni);
    let qm = ser_op(6, 4, 2, mi);
    let r = mkmul(pn, mkpow(qm, -1));
    let sr = ser_op(3, 3, r, 0);
    if (sr != 0) { r = sr; }
    if (r == 0 || nk(r) == K_UN) { return 0; }
    if (n < m) {
        let sg = ser_op(4, 4, r, 0);
        if (sg == 0) { return 0; }
        ser_op(4, 5, 2, 0);
        return mkinf(sg);
    }
    ser_op(4, 5, 2, 0);
    return r;
}

fn sl_lim_series_ratio(num, den, v, pt) {
    let f = num;
    let g = den;
    let k = 0;
    ser_op(5, 4, 0, 0);
    ser_op(5, 1, pt, 0);
    while (k <= 10) {
        let nv = ser_op(4, 1, f, v);
        let dv = ser_op(4, 1, g, v);
        if (nv == 0 || dv == 0 || sl_lim_has_undef(nv) == 1 || sl_lim_has_undef(dv) == 1) {
            return 0;
        }
        if (sl_lim_zero(nv) == 1 && sl_lim_zero(dv) == 1) {
            f = ser_op(3, 5, f, v);
            if (f == 0) { return 0; }
            g = ser_op(3, 5, g, v);
            if (g == 0) { return 0; }
            k = k + 1;
        } else {
            if (sl_lim_zero(nv) == 1) {
                ser_op(5, 4, 1, 0);
                return mknum(0, 1);
            }
            if (sl_lim_zero(dv) == 1) { return 0; }
            let q = ser_op(3, 3, mkmul(nv, mkpow(dv, -1)), 0);
            if (q != 0) {
                ser_op(5, 4, 1, 0);
                return q;
            }
            return 0;
        }
    }
    return 0;
}

fn sl_lim_zero_info(g, v, pt) {
    let cur = g;
    let zo = 0;
    let zc = 0;
    let found = 0;
    ser_op(5, 1, pt, 0);
    while (zo <= 8 && found == 0) {
        let val = ser_op(4, 1, cur, v);
        if (val == 0) {
            ser_op(5, 2, 0, 0);
            return 0;
        }
        if (sl_lim_zero(val) == 0) {
            zc = val;
            found = 1;
        } else {
            cur = ser_op(3, 5, cur, v);
            if (cur == 0) {
                ser_op(5, 2, 0, 0);
                return 0;
            }
            zo = zo + 1;
        }
    }
    if (found == 0) { zo = 0; }
    ser_op(5, 2, zo, zc);
    return zo;
}

fn sl_lim_sq_count(x) {
    if (nk(x) == K_MUL) { return sl_lim_sq_count(na(x)) + sl_lim_sq_count(nb(x)); }
    return 1;
}

fn sl_lim_sq_nth(x, target, base) {
    if (nk(x) == K_MUL) {
        let lc = sl_lim_sq_count(na(x));
        if (target <= base + lc) { return sl_lim_sq_nth(na(x), target, base); }
        return sl_lim_sq_nth(nb(x), target, base + lc);
    }
    return x;
}

fn sl_lim_try_squeeze(e, v, pt) {
    if (nk(e) != K_MUL || ser_op(4, 6, 0, 0) >= 2) { return 0; }
    let nf = sl_lim_sq_count(e);
    if (nf < 2) { return 0; }
    let i = 1;
    while (i <= nf) {
        let ok_rest = 1;
        let j = 1;
        while (j <= nf && ok_rest == 1) {
            if (j != i) {
                if (sl_lim_is_bounded_real(sl_lim_sq_nth(e, j, 0), v) == 0) {
                    ok_rest = 0;
                }
            }
            j = j + 1;
        }
        if (ok_rest == 1) {
            let fi = sl_lim_sq_nth(e, i, 0);
            ser_op(4, 6, 1, 0);
            ser_op(5, 1, pt, 0);
            let fv = ser_op(4, 1, fi, v);
            ser_op(4, 6, 2, 0);
            if (fv != 0 && sl_lim_zero(fv) == 1) {
                return mknum(0, 1);
            }
        }
        i = i + 1;
    }
    return 0;
}

fn sl_lim_inf_raw_body(e, v) {
    let r = ser_op(4, 2, e, v);
    if (r != 0) { return r; }
    if (nk(e) == K_POWE) {
        let base = na(e);
        let ex = nb(e);
        if (nk(ex) == K_VAR && ntxt(ex) == v && nk(base) == K_ADD) {
            let one = 0;
            let term = 0;
            if (nk(na(base)) == K_NUM && nnum(na(base)) == 1) {
                one = na(base);
                term = nb(base);
            } else {
                if (nk(nb(base)) == K_NUM && nnum(nb(base)) == 1) {
                    one = nb(base);
                    term = na(base);
                }
            }
            if (one != 0) {
                let c = 0;
                if (nk(term) == K_POW && nk(na(term)) == K_VAR && ntxt(na(term)) == v && nnum(term) == -1) {
                    c = mknum(1, 1);
                } else {
                    if (nk(term) == K_MUL) {
                        let f1 = na(term);
                        let f2 = nb(term);
                        if (nk(f1) == K_POW && nk(na(f1)) == K_VAR && ntxt(na(f1)) == v && nnum(f1) == -1) { c = f2; }
                        else {
                            if (nk(f2) == K_POW && nk(na(f2)) == K_VAR && ntxt(na(f2)) == v && nnum(f2) == -1) { c = f1; }
                        }
                    }
                }
                if (c != 0) {
                    let sr = ser_op(3, 3, mkpowexpr(mkvar("e"), c), 0);
                    if (sr != 0) { return sr; }
                }
            }
        }
    }
    return 0;
}

fn sl_lim_inf_raw(e, v) {
    let re = sl_lim_inf_atan_rw(e, v);
    if (re != 0) {
        let e1 = ser_op(3, 1, re, 0);
        if (e1 != 0) { re = e1; }
        let e2 = ser_op(3, 3, re, 0);
        if (e2 != 0) { re = e2; }
    }
    if (re != 0 && ser_op(4, 8, re, e) == 1) {
        return sl_lim_inf_raw(re, v);
    }
    return sl_lim_inf_raw_body(e, v);
}

fn sl_lim_pow_indet(e, v, pt, at_inf) {
    if (nk(e) != K_POWE) { return 0; }
    let base = na(e);
    let ex = nb(e);
    let lb = 0;
    if (at_inf == 1) { lb = sl_lim_inf_raw(base, v); }
    else { lb = sl_lim_expr_raw(base, v, pt); }
    if (lb == 0 || nk(lb) != K_NUM || nnum(lb) != 1 || nden(lb) != 1) { return 0; }
    let u = mkadd(base, mknum(-1, 1));
    let prod0 = sl_lim_split_tan(mkmul(u, ex));
    let prod = sl_lim_norm(prod0);
    let lv = 0;
    if (at_inf == 1) { lv = sl_lim_inf_raw(prod, v); }
    else { lv = sl_lim_expr_raw(prod, v, pt); }
    if (lv == 0) { return 0; }
    if (nk(lv) == K_INF) {
        ser_op(4, 5, 1, 0);
        if (nnum(lv) > 0) { return mkinf(1); }
        return mknum(0, 1);
    }
    let r = ser_op(3, 6, mkpowexpr(mkvar("e"), lv), 0);
    ser_op(4, 5, 1, 0);
    return r;
}

fn sl_lim_inf_expr(e, v) {
    ser_op(4, 5, 0, 0);
    let ne = sl_lim_norm(e);
    let pr = sl_lim_pow_indet(ne, v, 0, 1);
    if (pr != 0) { return pr; }
    return sl_lim_inf_raw(ne, v);
}

fn sl_lim_try_inv_sides(e, v, pt) {
    if (ser_op(4, 6, 0, 0) > 0) { return 0; }
    ser_op(4, 6, 1, 0);
    let saved_lv = ser_op(4, 7, "__tsub", 0);
    let inv = mkpow(mkvar("__tsub"), -1);
    let er = series_subst(e, v, mkadd(pt, inv));
    let el = series_subst(e, v, mkadd(pt, mkneg(inv)));
    let rr = 0;
    let rl = 0;
    if (er != 0 && el != 0) {
        rr = sl_lim_inf_expr(er, "__tsub");
        if (rr == 0) { rr = ser_op(4, 3, er, "__tsub"); }
        if (rr == 0) {
            let sr1 = sl_ser_inf_limit(er, "__tsub");
            if (ser_op(4, 5, 5, 0) == 1) { rr = sr1; }
        }
        rl = sl_lim_inf_expr(el, "__tsub");
        if (rl == 0) { rl = ser_op(4, 3, el, "__tsub"); }
        if (rl == 0) {
            let sr2 = sl_ser_inf_limit(el, "__tsub");
            if (ser_op(4, 5, 5, 0) == 1) { rl = sr2; }
        }
    }
    ser_op(4, 7, saved_lv, 0);
    ser_op(4, 6, 2, 0);
    if (rr == 0 || rl == 0 || sl_lim_has_undef(rr) == 1 || sl_lim_has_undef(rl) == 1) {
        if (rr != 0 && rl != 0 && nk(rr) == K_INF && nk(rl) == K_INF) {
            if (nnum(rr) == nnum(rl)) {
                ser_op(4, 5, 1, 0);
                return rr;
            }
            if (sl_lim_has_fc(e) == 1) {
                ser_op(4, 5, 1, 0);
                return sp_op(19, 1, 0, 0);
            }
            ser_op(90, 2, 0, 0);
            return 0;
        }
        return 0;
    }
    let df = ser_op(3, 3, mkadd(rr, mkneg(rl)), 0);
    if (df != 0 && sl_lim_zero(df) == 1) {
        ser_op(4, 5, 1, 0);
        return rr;
    }
    if (sl_lim_has_fc(e) == 1) {
        ser_op(4, 5, 1, 0);
        return sp_op(19, 1, 0, 0);
    }
    ser_op(90, 2, 0, 0);
    return 0;
}

fn sl_lim_expr_raw(e, v, pt) {
    ser_op(4, 5, 0, 0);
    if (ser_op(1, e, 0, 0) == 0) {
        if (sl_lim_has_sgn(e) == 0) {
            ser_op(5, 1, pt, 0);
            let ev = ser_op(4, 1, e, v);
            if (ev != 0 && sl_lim_has_undef(ev) == 0) {
                ser_op(4, 5, 1, 0);
                return ev;
            }
        }
        if (ser_op(3, 7, 0, 0) == 1) { return 0; }
        let sq = sl_lim_try_squeeze(e, v, pt);
        if (sq != 0) {
            ser_op(4, 5, 1, 0);
            return sq;
        }
        let sv = sl_lim_try_inv_sides(e, v, pt);
        if (ser_op(4, 5, 4, 0) == 1) { return sv; }
        ser_op(90, 1, 0, 0);
        return 0;
    }
    let num = ser_op(2, 1, 0, 0);
    let den = ser_op(2, 2, 0, 0);
    let cd = ser_op(3, 2, den, 0);
    if (cd != 0) { den = cd; }
    if (ser_op(3, 7, 0, 0) == 1) { return 0; }
    if (ser_op(1, den, 0, 0) > 0) {
        let den_num = ser_op(2, 1, 0, 0);
        let den_den = ser_op(2, 2, 0, 0);
        let nm = mkmul(num, den_den);
        if (nm != 0) { num = nm; }
        den = den_num;
    }
    if (sl_lim_has_sgn(num) == 1 || sl_lim_has_sgn(den) == 1) {
        let sv_fc = sl_lim_try_inv_sides(e, v, pt);
        if (ser_op(4, 5, 4, 0) == 1) { return sv_fc; }
        ser_op(90, 3, 0, 0);
        return 0;
    }
    let sr = sl_lim_series_ratio(num, den, v, pt);
    if (ser_op(5, 5, 0, 0) == 1) {
        ser_op(4, 5, 1, 0);
        return sr;
    }
    if (ser_op(3, 7, 0, 0) == 1) { return 0; }
    let k = 0;
    let done = 0;
    let out = 0;
    let hard_err = 0;
    while (k <= 6 && done == 0 && hard_err == 0) {
        ser_op(5, 1, pt, 0);
        let nv = ser_op(4, 1, num, v);
        let dv = ser_op(4, 1, den, v);
        if (nv == 0 || dv == 0 || sl_lim_has_undef(nv) == 1 || sl_lim_has_undef(dv) == 1) {
            hard_err = 3;
        } else {
            if (sl_lim_zero(dv) == 1) {
                if (sl_lim_zero(nv) == 1) {
                    num = ser_op(3, 5, num, v);
                    if (num == 0) { k = 7; }
                    else {
                        den = ser_op(3, 5, den, v);
                        if (den == 0) { k = 7; }
                    }
                    k = k + 1;
                } else {
                    let zo = sl_lim_zero_info(den, v, pt);
                    if (zo > 0) {
                        if (zo % 2 == 1) {
                            hard_err = 2;
                        } else {
                            let sg = ser_op(4, 4, ser_op(5, 3, 2, 0), 0);
                            let sn = ser_op(4, 4, nv, 0);
                            if ((sg == 1 || sg == -1) && (sn == 1 || sn == -1)) {
                                out = mkinf(sg * sn);
                                ser_op(4, 5, 1, 0);
                                done = 1;
                            } else {
                                hard_err = 4;
                            }
                        }
                    } else {
                        hard_err = 5;
                    }
                }
            } else {
                if (sl_lim_zero(nv) == 1) {
                    out = mknum(0, 1);
                    ser_op(4, 5, 1, 0);
                    done = 1;
                } else {
                    let q = ser_op(3, 3, mkmul(nv, mkpow(dv, -1)), 0);
                    if (q != 0) {
                        out = q;
                        ser_op(4, 5, 1, 0);
                        done = 1;
                    } else {
                        k = 7;
                    }
                }
            }
        }
    }
    if (done == 1) { return out; }
    if (ser_op(3, 7, 0, 0) == 1) { return 0; }
    if (hard_err != 0) {
        let pv = sl_ps_limit(e, v, pt);
        if (ser_op(7, 9, 10, 0) == 1) {
            ser_op(4, 5, 1, 0);
            return pv;
        }
        ser_op(90, hard_err, 0, 0);
        return 0;
    }
    let pv2 = sl_ps_limit(e, v, pt);
    if (ser_op(7, 9, 10, 0) == 1) {
        ser_op(4, 5, 1, 0);
        return pv2;
    }
    ser_op(90, 4, 0, 0);
    return 0;
}

fn sl_lim_expr_old(e, v, pt) {
    ser_op(4, 5, 0, 0);
    let ne = sl_lim_norm(e);
    let pr = sl_lim_pow_indet(ne, v, pt, 0);
    if (pr != 0) { return pr; }
    return sl_lim_expr_raw(ne, v, pt);
}

fn sl_lim_expr(e, v, pt) {
    ser_op(4, 5, 0, 0);
    if (sl_ser_composed(e, v) == 1) {
        let pv = sl_ps_limit(e, v, pt);
        if (ser_op(7, 9, 10, 0) == 1) {
            ser_op(4, 5, 1, 0);
            return pv;
        }
        return sl_lim_expr_old(e, v, pt);
    }
    return sl_lim_expr_old(e, v, pt);
}

fn series_aux(op, a, b, c) {
    if (op == 1) { return sl_lim_expr(a, b, c); }
    if (op == 2) { return sl_lim_inf_expr(a, b); }
    if (op == 3) { return sl_ser_inf_limit(a, b); }
    return 0;
}

# ---- Taylor / asymptotic series entry -----------------------------------

fn taylor(f, v, point, order) {
    let t = mkadd(mkvar(v), mkneg(point));
    let sum = mknum(0, 1);
    let fact = "1";
    let t_n0 = vm_node_budget(0, 0);
    let k = 0;
    while (k <= order) {
        if (k > 0) {
            f = series_diff(f, v);
            if (f == 0 || vm_node_budget(t_n0, 6000) == 1) {
                return 0;
            }
        }
        let c = series_at(f, v, point);
        if (c == 0) {
            return 0;
        }
        if (iszero(c) == 0) {
            if (fact != "1") {
                let reduced = series_coeff(c, fact);
                if (reduced != 0) {
                    c = reduced;
                } else {
                    let fn = 0;
                    if (nt_cmp(fact, "9007199254740991") <= 0) {
                        fn = mknum(fact + 0, 1);
                    } else {
                        fn = mkbig(fact);
                    }
                    c = mkmul(c, mkpow(fn, -1));
                }
            }
            let term = c;
            if (k > 0) {
                term = mkmul(c, mkpow(t, k));
            }
            term = series_simp_full(term);
            if (term == 0 || vm_node_budget(t_n0, 6000) == 1) {
                return 0;
            }
            sum = mkadd(sum, term);
        }
        if (k < order) {
            fact = nt_mul(fact, nt_dec(mknum(k + 1, 1)));
        }
        k = k + 1;
    }
    return series_simp(sum);
}

fn series_point(f, v, point, order) {
    if (sl_ser_composed(f, v) == 1) {
        let ps = sl_ser_ps(f, v, point, order);
        if (ps != 0) {
            return ps;
        }
    }
    let s = taylor(f, v, point, order);
    if (s != 0) {
        return s;
    }
    return sl_ser_quot(f, v, point, order);
}

fn series_min_tpow(e, tname) {
    let k = nk(e);
    if (k == K_POW) {
        if (isvar(na(e), tname) == 1 && nnum(e) < 0) {
            return nnum(e);
        }
        return 0;
    }
    if (k == K_ADD || k == K_MUL) {
        let ma = series_min_tpow(na(e), tname);
        let mb = series_min_tpow(nb(e), tname);
        if (ma < mb) { return ma; }
        return mb;
    }
    return 0;
}

fn series_dist_t(mul_t, e) {
    if (nk(e) == K_ADD) {
        return mkadd(series_dist_t(mul_t, na(e)), series_dist_t(mul_t, nb(e)));
    }
    let r = series_simp(mkmul(mul_t, e));
    if (r != 0) { return r; }
    return mkmul(mul_t, e);
}

fn series_fix_neg_pow(e, tv, tname) {
    let k = nk(e);
    if (k == K_POW && nnum(e) < 0) {
        let inner = series_fix_neg_pow(na(e), tv, tname);
        let mp = series_min_tpow(inner, tname);
        if (mp < 0) {
            let ppos = 0 - mp;
            let mul_t = mkpow(tv, ppos);
            let scaled = series_simp(series_dist_t(mul_t, inner));
            if (scaled != 0) {
                let nexp = 0 - nnum(e);
                let num = mkpow(tv, ppos * nexp);
                let den = mkpow(scaled, nnum(e));
                return mkmul(num, den);
            }
        }
        return mkpow(inner, nnum(e));
    }
    if (k == K_ADD) {
        return mkadd(series_fix_neg_pow(na(e), tv, tname), series_fix_neg_pow(nb(e), tv, tname));
    }
    if (k == K_MUL) {
        return mkmul(series_fix_neg_pow(na(e), tv, tname), series_fix_neg_pow(nb(e), tv, tname));
    }
    return e;
}

fn series_at_inf(e, v, order) {
    let tv = mkvar("__tser");
    let z = mknum(0, 1);
    let inv = mkpow(tv, -1);
    if (sl_ser_has_exp(e) == 1) {
        let ex0 = sl_ser_exp_rw(e, tv, v);
        if (ex0 != 0 && hasx(ex0) == 0) {
            ex0 = series_fix_neg_pow(ex0, tv, "__tser");
            ex0 = series_simp(ex0);
            if (ex0 != 0) {
                let sbe = series_point(ex0, "__tser", z, order);
                if (sbe != 0) {
                    let tb0 = mkpowexpr(mkvar("e"), mkneg(mkvar(v)));
                    let out0 = series_subst(sbe, "__tser", tb0);
                    if (out0 != 0) {
                        let r0 = series_simp(out0);
                        if (r0 != 0) {
                            return r0;
                        }
                    }
                }
            }
        }
    }
    let e1 = series_subst(e, v, inv);
    if (e1 != 0) {
        e1 = series_simp(e1);
        if (e1 != 0) {
            let sb1 = series_point(e1, "__tser", z, order);
            if (sb1 != 0) {
                let out1 = series_subst(sb1, "__tser", mkpow(mkvar(v), -1));
                if (out1 != 0) {
                    let r1 = series_simp(out1);
                    if (r1 != 0) {
                        return r1;
                    }
                }
            }
        }
    }
    return 0;
}

fn series(e, v, point, order) {
    if (isinf(point) == 1) {
        if (sign(point) < 0) {
            let e_neg = series_subst(e, v, mkneg(mkvar(v)));
            if (e_neg == 0) {
                return 0;
            }
            let res = series_at_inf(e_neg, v, order);
            if (res == 0) {
                return 0;
            }
            let back = series_subst(res, v, mkneg(mkvar(v)));
            if (back == 0) {
                return 0;
            }
            return series_simp(back);
        }
        return series_at_inf(e, v, order);
    }
    return series_point(e, v, point, order);
}
