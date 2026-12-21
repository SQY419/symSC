# Gruntz-style pilot: dominant-term / log-transform engine for x -> +oo.
# This is deliberately written in the .sl language and runs on lib/vm.gs.

native lim_expand_simp(e);

fn lim_sgn(e) {
    let s = sign(e);
    if (s == 4) {
        if (nk(e) == K_LN) {
            let u = na(e);
            if (nk(u) == K_NUM) {
                if (nnum(u) > nden(u)) { return 1; }
                if (nnum(u) < nden(u)) { return -1; }
                return 0;
            }
        }
        if (hasx(e) == 0) {
            let cs = sp_op(20, 2, e, 5);
            if (cs == 1 || cs == -1 || cs == 0) { return cs; }
        }
    }
    return s;
}

fn isneg(e) {
    if (nk(e) == K_NUM) {
        if (nnum(e) < 0) { return 1; }
        return 0;
    }
    if (nk(e) == K_MUL) {
        if (nk(na(e)) == K_NUM && nnum(na(e)) < 0) { return 1; }
        if (nk(nb(e)) == K_NUM && nnum(nb(e)) < 0) { return 1; }
    }
    return 0;
}

fn negrank(r) {
    if (r >= 3) { return -3; }
    if (r >= 1 && r < 2) { return -1; }
    if (r == 0) { return 0; }
    return -2;
}

fn rank(e) {
    let k = nk(e);
    if (hasx(e) == 0) { return 0; }
    if (k == K_VAR) { return 2; }
    if (k == K_LN || k == K_LOG) { return 1 + rank(na(e)) / 100; }
    if (k == K_EXP) {
        let u = na(e);
        if (hasx(u) == 0) { return 0; }
        let ru = rank(u);
        let su = asym_sign(u, 0);
        if (ru >= 2 && su != 0) { return 3 * su; }
        if (su != 0) { return 2 * su; }
        return 0;
    }
    if (k == K_POWE) {
        let b = na(e);
        let ex = nb(e);
        if (hasx(ex) == 1) {
            if (hasx(b) == 0) {
                if (is_zero_strong(mkadd(b, mknum(-1, 1))) == 1) { return 0; }
                if (lim_sgn(b) != 1) { return 0; }
                let lb = lim_sgn(mkadd(b, mknum(-1, 1)));
                let su = asym_sign(ex, 0);
                if (lb == 1 || lb == -1) {
                    if (su != 0) {
                        if (rank(ex) >= 2) { return 3 * lb * su; }
                        return 2 * lb * su;
                    }
                }
                return 0;
            }
            if (isneg(ex) == 1) { return -3; }
            if (rank(ex) >= 2) { return 3; }
            return 2;
        }
        if (nk(ex) == K_NUM && nnum(ex) < 0) {
            return negrank(rank(b));
        }
        return rank(b);
    }
    if (k == K_POW) {
        if (nnum(e) < 0) { return negrank(rank(na(e))); }
        return rank(na(e));
    }
    if (k == K_SQRT) { return rank(na(e)); }
    if (k == K_ADD) {
        let ra = rank(na(e));
        let rb = rank(nb(e));
        if (ra > rb) { return ra; }
        return rb;
    }
    if (k == K_MUL) {
        let ra = rank(na(e));
        let rb = rank(nb(e));
        if (ra == 0) { return rb; }
        if (rb == 0) { return ra; }
        if (ra > 0 && rb > 0) {
            if (ra > rb) { return ra; }
            return rb;
        }
        if (ra < 0 && rb < 0) {
            if (ra < rb) { return ra; }
            return rb;
        }
        if (ra > 0 && rb < 0) {
            let nb = 0 - rb;
            if (ra > nb) { return ra; }
            if (nb > ra) { return rb; }
            return 0;
        }
        if (ra < 0 && rb > 0) {
            let na2 = 0 - ra;
            if (na2 > rb) { return ra; }
            if (rb > na2) { return rb; }
            return 0;
        }
        return 0;
    }
    return 0;
}

fn pdeg(e) {
    let k = nk(e);
    if (k == K_POW) { return nnum(e); }
    if (k == K_VAR) { return 1; }
    if (k == K_MUL) { return pdeg(na(e)) + pdeg(nb(e)); }
    if (k == K_SQRT) { return pdeg(na(e)) / 2; }
    if (hasx(e) == 0) { return 0; }
    return 999;
}

fn lim_hyp_rw(e) {
    if (e == 0 || hasx(e) == 0) { return e; }
    let k = nk(e);
    if (k == K_ADD) { return mkadd(lim_hyp_rw(na(e)), lim_hyp_rw(nb(e))); }
    if (k == K_MUL) { return mkmul(lim_hyp_rw(na(e)), lim_hyp_rw(nb(e))); }
    if (k == K_POW) { return mkpow(lim_hyp_rw(na(e)), nnum(e)); }
    if (k == K_POWE) { return mkpowexpr(lim_hyp_rw(na(e)), lim_hyp_rw(nb(e))); }
    if (k == K_EXP) { return mkexp(lim_hyp_rw(na(e))); }
    if (k == K_LN) { return mkln(lim_hyp_rw(na(e))); }
    if (k == K_SQRT) { return mksqrt(lim_hyp_rw(na(e))); }
    if (k == K_PSI) {
        let u_p = lim_hyp_rw(na(e));
        let n_p = nb(e);
        if (hasx(n_p) == 0 && nk(n_p) == K_NUM && nden(n_p) == 1 && nnum(n_p) >= 0) {
            let ord_p = nnum(n_p);
            if (hasx(u_p) == 1 && rank(u_p) > 0 && asym_sign(u_p, 0) == 1) {
                if (ord_p == 0) {
                    return mkadd(mkln(u_p), mkmul(mknum(-1, 2), mkpow(u_p, -1)));
                }
                if (ord_p <= 20) {
                    let sg_p = 1;
                    if (ord_p % 2 == 0) { sg_p = -1; }
                    let fc_p = mkbig(sl_fact_str(ord_p - 1));
                    return mkmul(mknum(sg_p, 1), mkmul(fc_p, mkpow(u_p, 0 - ord_p)));
                }
            }
        }
        return sp_op(13, e, u_p, lim_hyp_rw(n_p));
    }
    if (k == K_UNKNOWN) {
        let nm = ntxt(e);
        let u = lim_hyp_rw(na(e));
        let ev = mkvar("e");
        if (nm == "sinh") {
            return mkmul(mknum(1, 2), mkadd(mkpowexpr(ev, u), mkneg(mkpowexpr(ev, mkneg(u)))));
        }
        if (nm == "cosh") {
            return mkmul(mknum(1, 2), mkadd(mkpowexpr(ev, u), mkpowexpr(ev, mkneg(u))));
        }
        if (nm == "tanh") {
            let eu = mkpowexpr(ev, u);
            let enu = mkpowexpr(ev, mkneg(u));
            return div(mkadd(eu, mkneg(enu)), mkadd(eu, enu));
        }
        if (nm == "asinh") {
            if (asym_sign(u, 0) == -1) {
                return mkneg(mkln(mkadd(mkneg(u), mksqrt(mkadd(mkpow(u, 2), mknum(1, 1))))));
            }
            return mkln(mkadd(u, mksqrt(mkadd(mkpow(u, 2), mknum(1, 1)))));
        }
        if (nm == "acosh") {
            if (asym_sign(u, 0) == -1) {
                return sp_op(13, e, u, 0);
            }
            return mkln(mkadd(u, mksqrt(mkadd(mkpow(u, 2), mknum(-1, 1)))));
        }
        if (nm == "atanh") {
            return mkmul(mknum(1, 2), mkln(div(mkadd(mknum(1, 1), u), mkadd(mknum(1, 1), mkneg(u)))));
        }
        return sp_op(13, e, u, 0);
    }
    return e;
}

fn lim(e) {
    return limd(lim_hyp_rw(e), 0);
}

fn limd(e, d) {
    if (d > 30) { return 0; }
    let s = e;
    if (hasexplog(e) == 0) {
        s = simp(e);
        if (s == 0) { return 0; }
    }
    e = s;
    if (hasx(e) == 0) { return e; }
    let r = alg(e);
    if (r != 0) { return r; }
    let k = nk(e);
    if (k == K_ADD) { return lim_add(e, d); }
    if (k == K_MUL) { return lim_mul(e, d); }
    if (k == K_POW) { return lim_pow(e, d); }
    if (k == K_POWE) { return lim_powe(e, d); }
    if (k == K_EXP) { return lim_exp(e, d); }
    if (k == K_LN) { return lim_ln(e, d); }
    if (k == K_SQRT) { return lim_sqrt(e, d); }
    if (k == K_SGN) {
        let sa = asym_sign(na(e), d + 1);
        if (sa == 1 || sa == -1) { return mknum(sa, 1); }
        return 0;
    }
    if (k == K_UNKNOWN && (ntxt(e) == "floor" || ntxt(e) == "ceil")) {
        let is_c = 0;
        if (ntxt(e) == "ceil") { is_c = 1; }
        let uf = na(e);
        let lu = limd(uf, d + 1);
        if (lu == 0) { return 0; }
        if (isinf(lu) == 1) { return lu; }
        if (hasx(lu) == 1) { return 0; }
        let fc_lu = sp_op(14, lu, 5, is_c);
        if (fc_lu == 0) { return 0; }
        if (is_zero_strong(mkadd(lu, mkneg(fc_lu))) == 0) {
            return fc_lu;
        }
        let delta = maybe_simp(mkadd(uf, mkneg(fc_lu)));
        if (hasx(delta) == 0 && is_zero_strong(delta) == 1) {
            return fc_lu;
        }
        let sd = asym_sign(delta, d + 1);
        if (sd != 1 && sd != -1) { return 0; }
        if (is_c == 0) {
            if (sd == 1) { return fc_lu; }
            return mkadd(fc_lu, mknum(-1, 1));
        }
        if (sd == -1) { return fc_lu; }
        return mkadd(fc_lu, mknum(1, 1));
    }
    return 0;
}

fn neg_log_arg(e) {
    if (nk(e) == K_MUL) {
        let a = na(e);
        let b = nb(e);
        if (nk(a) == K_NUM && nnum(a) == -1 && nden(a) == 1 && nk(b) == K_LN) { return na(b); }
        if (nk(b) == K_NUM && nnum(b) == -1 && nden(b) == 1 && nk(a) == K_LN) { return na(a); }
    }
    return 0;
}

fn log_combine(e) {
    let k = nk(e);
    if (k == K_ADD) {
        let a = log_combine(na(e));
        let b = log_combine(nb(e));
        if (nk(a) == K_LN) {
            let u = neg_log_arg(b);
            if (u != 0) { return mkln(div(na(a), u)); }
        }
        if (nk(b) == K_LN) {
            let u2 = neg_log_arg(a);
            if (u2 != 0) { return mkln(div(na(b), u2)); }
        }
        return mkadd(a, b);
    }
    if (k == K_MUL) {
        return mkmul(log_combine(na(e)), log_combine(nb(e)));
    }
    return e;
}

fn neg_inner(e) {
    if (nk(e) == K_NUM) {
        if (nnum(e) < 0) {
            return mknum(0 - nnum(e), nden(e));
        }
        return 0;
    }
    if (nk(e) == K_MUL) {
        let a = na(e);
        let b = nb(e);
        if (nk(a) == K_NUM && nnum(a) == -1 && nden(a) == 1) { return b; }
        if (nk(b) == K_NUM && nnum(b) == -1 && nden(b) == 1) { return a; }
    }
    return 0;
}

fn sqrt_neg_term(e) {
    if (nk(e) == K_MUL) {
        let a = na(e);
        let b = nb(e);
        if (nk(a) == K_NUM && nnum(a) < 0) {
            let ca = mknum(0 - nnum(a), nden(a));
            if (nk(b) == K_SQRT) {
                return mkmul(ca, b);
            }
            if (nk(b) == K_MUL && (nk(na(b)) == K_SQRT || nk(nb(b)) == K_SQRT)) {
                return mkmul(ca, b);
            }
        }
        if (nk(b) == K_NUM && nnum(b) < 0) {
            let cb = mknum(0 - nnum(b), nden(b));
            if (nk(a) == K_SQRT) {
                return mkmul(cb, a);
            }
            if (nk(a) == K_MUL && (nk(na(a)) == K_SQRT || nk(nb(a)) == K_SQRT)) {
                return mkmul(cb, a);
            }
        }
    }
    return 0;
}

fn has_sqrt_factor(e) {
    if (nk(e) == K_SQRT) { return 1; }
    if (nk(e) == K_MUL) {
        if (nk(na(e)) == K_SQRT || nk(nb(e)) == K_SQRT) { return 1; }
        if (nk(na(e)) == K_MUL && (nk(na(na(e))) == K_SQRT || nk(nb(na(e))) == K_SQRT)) { return 1; }
        if (nk(nb(e)) == K_MUL && (nk(na(nb(e))) == K_SQRT || nk(nb(nb(e))) == K_SQRT)) { return 1; }
    }
    return 0;
}

fn sqrt_combine(e) {
    if (nk(e) != K_ADD) { return e; }
    let a = na(e);
    let b = nb(e);
    if (nk(a) == K_SQRT) {
        let bb = neg_inner(b);
        if (bb != 0) {
            return div(mkadd(na(a), mkneg(mkpow(bb, 2))), mkadd(a, bb));
        }
    }
    if (nk(b) == K_SQRT) {
        let aa = neg_inner(a);
        if (aa != 0) {
            return div(mkadd(na(b), mkneg(mkpow(aa, 2))), mkadd(b, aa));
        }
    }
    if (has_sqrt_factor(a) == 1) {
        let bb2 = neg_inner(b);
        if (bb2 != 0) {
            let sq_a = maybe_simp(mkpow(a, 2));
            return div(mkadd(sq_a, mkneg(mkpow(bb2, 2))), mkadd(a, bb2));
        }
    }
    if (has_sqrt_factor(b) == 1) {
        let aa2 = neg_inner(a);
        if (aa2 != 0) {
            let sq_b = maybe_simp(mkpow(b, 2));
            return div(mkadd(sq_b, mkneg(mkpow(aa2, 2))), mkadd(b, aa2));
        }
    }
    let nb_pos = sqrt_neg_term(b);
    if (nb_pos != 0) {
        let sq_nb = maybe_simp(mkpow(nb_pos, 2));
        return div(mkadd(mkpow(a, 2), mkneg(sq_nb)), mkadd(a, nb_pos));
    }
    let na_pos = sqrt_neg_term(a);
    if (na_pos != 0) {
        let sq_na = maybe_simp(mkpow(na_pos, 2));
        return div(mkadd(mkpow(b, 2), mkneg(sq_na)), mkadd(b, na_pos));
    }
    return e;
}

fn lim_add(e, d) {
    let se = sqrt_combine(e);
    if (same(se, e) == 0) {
        return limd(se, d + 1);
    }
    let ce = log_combine(e);
    if (same(ce, e) == 0) {
        return limd(ce, d + 1);
    }
    let a = na(e);
    let b = nb(e);
    if (nk(a) == K_MUL) {
        let a1 = na(a);
        let a2 = nb(a);
        if (nk(a1) == K_ADD || nk(a2) == K_ADD) {
            return limd(mkadd(dist(a1, a2), b), d + 1);
        }
    }
    if (nk(b) == K_MUL) {
        let b1 = na(b);
        let b2 = nb(b);
        if (nk(b1) == K_ADD || nk(b2) == K_ADD) {
            return limd(mkadd(a, dist(b1, b2)), d + 1);
        }
    }
    let la = limd(a, d + 1);
    let lb = limd(b, d + 1);
    if (la == 0 || lb == 0) { return 0; }
    if (isinf(la) == 0 && isinf(lb) == 0) {
        return maybe_simp(mkadd(la, lb));
    }
    if (isinf(la) == 1 && isinf(lb) == 0) { return la; }
    if (isinf(lb) == 1 && isinf(la) == 0) { return lb; }
    let ra = rank(a);
    let rb = rank(b);
    if (ra != 0 && rb != 0) {
        if (ra > rb) { return la; }
        if (ra < rb) { return lb; }
    }
    let c = cmp(a, b, d + 1);
    if (c > 0) { return la; }
    if (c < 0) { return lb; }
    if (iszero(la) == 1 && isinf(lb) == 1 && nk(a) == K_LN) {
        let u = small_arg(na(a));
        let ls = ln1p(u, 6);
        return limd(mkmul(ls, b), d + 1);
    }
    if (iszero(lb) == 1 && isinf(la) == 1 && nk(b) == K_LN) {
        let u2 = small_arg(na(b));
        let ls2 = ln1p(u2, 6);
        return limd(mkmul(a, ls2), d + 1);
    }
    if (isinf(la) == 1 && isinf(lb) == 1) {
        if (lim_sgn(la) == lim_sgn(lb)) { return la; }
        # Indeterminate oo - oo: check log-asymptotic cancellation A - B = B*(exp(ln(A)-ln(B)) - 1)
        let sa = asym_sign(a, d + 1);
        let sb = asym_sign(b, d + 1);
        if (sa * sb == -1) {
            let pa = a;
            if (sa < 0) { pa = maybe_simp(mkneg(a)); }
            let pb = b;
            if (sb < 0) { pb = maybe_simp(mkneg(b)); }
            let lna = ln_asym_d(pa, d + 1);
            let lnb = ln_asym_d(pb, d + 1);
            if (lna != 0 && lnb != 0) {
                let delta = lim_expand_simp(mkadd(lna, mkneg(lnb)));
                let ld = limd(delta, d + 1);
                if (ld != 0 && iszero(ld) == 1) {
                    let base_p = pb;
                    if (rank(pa) != 0 && rank(pb) == 0) { base_p = pa; }
                    else {
                        if (hasexplog(pa) == 0 && hasexplog(pb) == 1) { base_p = pa; }
                    }
                    let prod = lim_expand_simp(mkmul(base_p, delta));
                    let res = limd(prod, d + 1);
                    if (res != 0) {
                        if (sa < 0) { return maybe_simp(mkneg(res)); }
                        return res;
                    }
                }
            }
        }
        return 0;
    }
    return la;
}

fn lim_log_lead(e, d) {
    let k = nk(e);
    if (k == K_LN) {
        let la = ln_asym_d(na(e), d + 1);
        if (la != 0) { return la; }
        return e;
    }
    if (k == K_POW) {
        return mkpow(lim_log_lead(na(e), d), nnum(e));
    }
    if (k == K_MUL) {
        return mkmul(lim_log_lead(na(e), d), lim_log_lead(nb(e), d));
    }
    return e;
}

fn lzi(z, g, d) {
    let rz = rank(z);
    let rg = rank(g);
    if (rz == 0 || rg == 0) { return lim_log(z, g, d); }
    if (rz == -2) {
        if (rg < 2) { return mknum(0, 1); }
        if (rg == 2) {
            let s = pdeg(z) + pdeg(g);
            if (s > 0) { return mkinf(1); }
            if (s < 0) { return mknum(0, 1); }
            return lim_log(z, g, d);
        }
        return mkinf(1);
    }
    if (rz == -3) {
        if (rg >= 3) { return lim_log(z, g, d); }
        return mknum(0, 1);
    }
    if (rz == -1) {
        if (rg >= 2) { return mkinf(1); }
        if (rg >= 1) {
            let zl = lim_log_lead(z, d + 1);
            let gl = lim_log_lead(g, d + 1);
            if (same(zl, z) == 0 || same(gl, g) == 0) {
                return limd(maybe_simp(mkmul(zl, gl)), d + 1);
            }
            let rzp = rank(maybe_simp(mkpow(z, -1)));
            if (rzp > 0) {
                if (rg < rzp) { return mknum(0, 1); }
                if (rg > rzp) { return mkinf(1); }
            }
            return 0;
        }
        return mknum(0, 1);
    }
    if (rz > 0) { return lim_log(z, g, d); }
    if (rg > rz) { return mkinf(1); }
    if (rg < rz) { return mknum(0, 1); }
    return lim_log(z, g, d);
}

fn small_arg(base) {
    if (nk(base) == K_MUL) {
        let a = na(base);
        let b = nb(base);
        if (nk(b) == K_POW && nnum(b) == -1) {
            return div(mkadd(a, mkneg(na(b))), na(b));
        }
        if (nk(a) == K_POW && nnum(a) == -1) {
            return div(mkadd(b, mkneg(na(a))), na(a));
        }
    }
    return mkadd(base, mknum(-1, 1));
}

fn combine_add_deep(e) {
    let k = nk(e);
    if (k == K_ADD) {
        let s = sqrt_combine(e);
        if (same(s, e) == 0) { return s; }
        let c = log_combine(e);
        if (same(c, e) == 0) { return c; }
        return e;
    }
    if (k == K_MUL) {
        let a = na(e);
        let b = nb(e);
        if (hasx(a) == 0 && (nk(b) == K_ADD || nk(b) == K_MUL)) {
            let cb = combine_add_deep(b);
            if (same(cb, b) == 0) { return mkmul(a, cb); }
        }
        if (hasx(b) == 0 && (nk(a) == K_ADD || nk(a) == K_MUL)) {
            let ca = combine_add_deep(a);
            if (same(ca, a) == 0) { return mkmul(ca, b); }
        }
    }
    return e;
}

fn lim_mul(e, d) {
    let a = na(e);
    let b = nb(e);
    if (nk(a) == K_LN) {
        let lbase = limd(na(a), 0);
        if (isone(lbase) == 1) {
            let la1 = ln1p(small_arg(na(a)), 6);
            return limd(mkmul(la1, b), d + 1);
        }
    }
    if (nk(b) == K_LN) {
        let lbase2 = limd(na(b), 0);
        if (isone(lbase2) == 1) {
            let lb1 = ln1p(small_arg(na(b)), 6);
            return limd(mkmul(a, lb1), d + 1);
        }
    }
    let ca_deep = combine_add_deep(a);
    if (same(ca_deep, a) == 0) { return limd(mkmul(ca_deep, b), d + 1); }
    let cb_deep = combine_add_deep(b);
    if (same(cb_deep, b) == 0) { return limd(mkmul(a, cb_deep), d + 1); }
    if (nk(a) == K_ADD || nk(b) == K_ADD) {
        return limd(dist(a, b), d + 1);
    }
    if (nk(a) == K_MUL && nk(na(a)) == K_NUM && nnum(na(a)) == -1 && nden(na(a)) == 1) {
        if (nk(b) == K_NUM && nnum(b) == -1 && nden(b) == 1) {
            return limd(nb(a), d + 1);
        }
        let rneg1 = limd(mkmul(nb(a), b), d + 1);
        if (rneg1 == 0) { return 0; }
        return maybe_simp(mkneg(rneg1));
    }
    if (nk(b) == K_MUL && nk(na(b)) == K_NUM && nnum(na(b)) == -1 && nden(na(b)) == 1) {
        if (nk(a) == K_NUM && nnum(a) == -1 && nden(a) == 1) {
            return limd(nb(b), d + 1);
        }
        let rneg2 = limd(mkmul(a, nb(b)), d + 1);
        if (rneg2 == 0) { return 0; }
        return maybe_simp(mkneg(rneg2));
    }
    if (nk(a) == K_POWE && nk(b) == K_POWE) {
        let ab = na(a);
        let bb = na(b);
        let ea = nb(a);
        let eb = nb(b);
        if (hasx(ab) == 0 && hasx(bb) == 0) {
            if (same(ea, eb) == 1) {
                let q1 = mkpowexpr(mkmul(ab, bb), ea);
                return lim_powe(q1, d + 1);
            }
            if (same(ea, mkneg(eb)) == 1) {
                let q2 = mkpowexpr(mkmul(ab, mkpow(bb, -1)), ea);
                return lim_powe(q2, d + 1);
            }
        }
    }
    if (nk(a) == K_POWE && nk(b) == K_POW && nnum(b) == -1 && nk(na(b)) == K_POWE) {
        let b0 = na(b);
        if (same(nb(a), nb(b0)) == 1) {
            let q = mkpowexpr(mkmul(na(a), mkpow(na(b0), -1)), nb(a));
            return lim_powe(q, d + 1);
        }
    }
    if (nk(b) == K_POWE && nk(a) == K_POW && nnum(a) == -1 && nk(na(a)) == K_POWE) {
        let a0 = na(a);
        if (same(nb(b), nb(a0)) == 1) {
            let q = mkpowexpr(mkmul(na(b), mkpow(na(a0), -1)), nb(b));
            return lim_powe(q, d + 1);
        }
    }
    let la = limd(a, d + 1);
    let lb = limd(b, d + 1);
    if (la == 0 || lb == 0) { return 0; }
    if (isinf(la) == 0 && isinf(lb) == 0) {
        return maybe_simp(mkmul(la, lb));
    }
    if (isinf(la) == 1 && isinf(lb) == 1) {
        let ra = rank(a);
        let rb = rank(b);
        if (ra != 0 && rb != 0) {
            if (ra > rb) { return la; }
            if (rb > ra) { return lb; }
        }
        return lim_log(a, b, d);
    }
    if (isinf(la) == 1 && iszero(lb) == 1) { return lzi(b, a, d); }
    if (isinf(lb) == 1 && iszero(la) == 1) { return lzi(a, b, d); }
    if (isinf(la) == 1) {
        let sa = lim_sgn(la);
        let sb = lim_sgn(lb);
        if ((sa == 1 || sa == -1) && (sb == 1 || sb == -1)) { return mkinf(sa * sb); }
        return 0;
    }
    if (isinf(lb) == 1) {
        let sb2 = lim_sgn(lb);
        let sa2 = lim_sgn(la);
        if ((sa2 == 1 || sa2 == -1) && (sb2 == 1 || sb2 == -1)) { return mkinf(sa2 * sb2); }
        return 0;
    }
    return maybe_simp(mkmul(la, lb));
}

fn asym_sign(e, d) {
    if (d > 20) { return 0; }
    let k = nk(e);
    if (hasx(e) == 0) {
        let s0 = lim_sgn(e);
        if (s0 == 1 || s0 == -1) { return s0; }
        return 0;
    }
    if (islimvar(e) == 1) { return 1; }
    if (k == K_EXP || k == K_SQRT) { return 1; }
    if (k == K_MUL) {
        let sa = asym_sign(na(e), d + 1);
        let sb = asym_sign(nb(e), d + 1);
        if (sa != 0 && sb != 0) { return sa * sb; }
        return 0;
    }
    if (k == K_POW) {
        let sa = asym_sign(na(e), d + 1);
        if (sa == 1) { return 1; }
        if (sa == -1 && nden(e) == 1) {
            if (nnum(e) % 2 == 0) { return 1; }
            return -1;
        }
        return 0;
    }
    if (k == K_POWE) {
        let sb = asym_sign(na(e), d + 1);
        if (sb == 1) { return 1; }
        if (sb == -1 && hasx(nb(e)) == 0 && nk(nb(e)) == K_NUM && nden(nb(e)) == 1) {
            if (nnum(nb(e)) % 2 == 0) { return 1; }
            return -1;
        }
        return 0;
    }
    let le = limd(e, d + 1);
    if (le != 0) {
        if (isinf(le) == 1) {
            let si = lim_sgn(le);
            if (si == 1 || si == -1) { return si; }
        }
        if (iszero(le) == 0) {
            let sl = lim_sgn(le);
            if (sl == 1 || sl == -1) { return sl; }
        }
    }
    if (k == K_ADD) {
        let se = sqrt_combine(e);
        if (same(se, e) == 0) {
            return asym_sign(se, d + 1);
        }
        let a = na(e);
        let b = nb(e);
        let dd = dominant(a, b, d + 1);
        let rr = b;
        if (dd == a) { rr = b; } else { rr = a; }
        let u = maybe_simp(div(rr, dd));
        let lu = limd(u, d + 1);
        if (lu != 0 && isinf(lu) == 0) {
            if (iszero(lu) == 1) {
                return asym_sign(dd, d + 1);
            }
            let c1 = maybe_simp(mkadd(mknum(1, 1), lu));
            if (lim_sgn(c1) == 1) {
                return asym_sign(dd, d + 1);
            }
        }
    }
    return 0;
}

fn lim_log(a, b, d) {
    let sa = asym_sign(a, d + 1);
    let sb = asym_sign(b, d + 1);
    if (sa == 0 || sb == 0) { return 0; }
    let pos_a = a;
    if (sa < 0) { pos_a = maybe_simp(mkneg(a)); }
    let pos_b = b;
    if (sb < 0) { pos_b = maybe_simp(mkneg(b)); }
    let la = ln_asym_d(pos_a, d + 1);
    let lb = ln_asym_d(pos_b, d + 1);
    if (la == 0 || lb == 0) { return 0; }
    let sum_ab = lim_expand_simp(mkadd(la, lb));
    let l = limd(sum_ab, d + 1);
    if (l == 0) { return 0; }
    if (isinf(l) == 1) {
        if (lim_sgn(l) > 0) { return mkinf(sa * sb); }
        return mknum(0, 1);
    }
    let mag = exp_node(l);
    if (mag == 0) { return 0; }
    if (sa * sb < 0) { return maybe_simp(mkneg(mag)); }
    return mag;
}

fn lim_pow(e, d) {
    let b = na(e);
    let ex = mknum(nnum(e), nden(e));
    return lim_powc(b, ex, d);
}

fn lim_powc(b, ex, d) {
    let lb = limd(b, d + 1);
    if (lb == 0) { return 0; }
    let r = nnum(ex) / nden(ex);
    if (isinf(lb) == 1) {
        if (r > 0) {
            let sg = lim_sgn(lb);
            if (sg < 0) {
                if (nden(ex) != 1) { return 0; }
                if (nnum(ex) % 2 == 0) { return mkinf(1); }
                return mkinf(-1);
            }
            return mkinf(1);
        }
        return mknum(0, 1);
    }
    if (iszero(lb) == 1) {
        if (r > 0) { return mknum(0, 1); }
        let sb = asym_sign(b, d + 1);
        if (sb == 0) { return 0; }
        if (sb < 0) {
            if (nden(ex) != 1) { return 0; }
            if ((0 - nnum(ex)) % 2 == 0) { return mkinf(1); }
            return mkinf(-1);
        }
        return mkinf(1);
    }
    return maybe_simp(mkpowexpr(lb, ex));
}

fn exp_node(h) {
    if (isnode(h) == 0) { return 0; }
    if (iszero(h) == 1) { return mknum(1, 1); }
    if (isone(h) == 1) { return mkvar("e"); }
    let ev = mkvar("e");
    return maybe_simp(mkpowexpr(ev, h));
}

fn lim_powe(e, d) {
    let b = na(e);
    let ex = nb(e);
    if (is_zero_strong(mkadd(b, mknum(-1, 1))) == 1) {
        return mknum(1, 1);
    }
    if (hasx(ex) == 0 && nk(ex) == K_NUM) {
        return lim_powc(b, ex, d);
    }
    if (hasx(b) == 0) {
        if (lim_sgn(b) != 1) { return 0; }
        let sb1 = lim_sgn(mkadd(b, mknum(-1, 1)));
        if (sb1 != 1 && sb1 != -1) {
            let lex0 = limd(ex, d + 1);
            if (lex0 != 0 && isinf(lex0) == 0) {
                return maybe_simp(mkpowexpr(b, lex0));
            }
            return 0;
        }
    }
    if (nk(b) == K_ADD) {
        let lex = limd(ex, d + 1);
        if (lex != 0 && isinf(lex) == 0) {
            let dd = dominant(na(b), nb(b), d + 1);
            if (hasx(dd) == 1) {
                if (nk(dd) == K_POWE) {
                    let q1 = mkpowexpr(na(dd), mkmul(nb(dd), ex));
                    return limd(q1, d + 1);
                }
                if (nk(dd) == K_EXP) {
                    let q2 = exp_node(mkmul(na(dd), ex));
                    return limd(q2, d + 1);
                }
                let q3 = mkpowexpr(dd, ex);
                return limd(q3, d + 1);
            }
        }
    }
    let lb = ln_asym(b);
    if (lb == 0) { return 0; }
    let h = limd(mkmul(ex, lb), d + 1);
    if (h == 0) { return 0; }
    if (isinf(h) == 1) {
        if (lim_sgn(h) == 1) { return mkinf(1); }
        if (lim_sgn(h) == -1) { return mknum(0, 1); }
        return 0;
    }
    return exp_node(h);
}

fn lim_exp(e, d) {
    let u = na(e);
    let lu = limd(u, d + 1);
    if (lu == 0) { return 0; }
    if (isinf(lu) == 1) {
        if (lim_sgn(lu) == 1) { return mkinf(1); }
        if (lim_sgn(lu) == -1) { return mknum(0, 1); }
        return 0;
    }
    return exp_node(lu);
}

fn lim_ln(e, d) {
    let u = na(e);
    let lu = limd(u, d + 1);
    if (lu == 0) { return 0; }
    if (isinf(lu) == 1) {
        if (lim_sgn(lu) == 1) { return mkinf(1); }
        return 0;
    }
    if (iszero(lu) == 1) {
        if (asym_sign(u, d + 1) == 1) { return mkinf(-1); }
        return 0;
    }
    if (isone(lu) == 1) { return mknum(0, 1); }
    if (lim_sgn(lu) == -1) { return 0; }
    return maybe_simp(mkln(lu));
}

fn lim_sqrt(e, d) {
    let u = na(e);
    let lu = limd(u, d + 1);
    if (lu == 0) { return 0; }
    if (isinf(lu) == 1) {
        if (lim_sgn(lu) == 1) { return mkinf(1); }
        return 0;
    }
    if (iszero(lu) == 1) {
        if (asym_sign(u, d + 1) == 1) { return mknum(0, 1); }
        return 0;
    }
    if (lim_sgn(lu) == -1) { return 0; }
    return maybe_simp(mksqrt(lu));
}

fn cmp(a, b, d) {
    if (d > 20) { return 0; }
    let ra = rank(a);
    let rb = rank(b);
    if (ra != 0 && rb != 0) {
        if (ra > rb) { return 1; }
        if (ra < rb) { return -1; }
    }
    let q0 = div(a, b);
    let q = simp(q0);
    if (q == 0) { q = q0; }
    if (q == 0) { return 0; }
    let l = limd(q, d + 1);
    if (l == 0) { return 0; }
    if (isinf(l) == 1) {
        return 1;
    }
    if (iszero(l) == 1) { return -1; }
    return 0;
}

fn dominant(a, b, d) {
    if (cmp(a, b, d) < 0) { return b; }
    return a;
}

fn ln_asym_d(e, d) {
    if (d > 20) { return 0; }
    let s = e;
    if (hasexplog(e) == 0) {
        s = simp(e);
        if (s == 0) { return 0; }
    }
    e = s;
    if (hasx(e) == 0) {
        if (lim_sgn(e) == 1) { return maybe_simp(mkln(e)); }
        return 0;
    }
    let k = nk(e);
    if (k == K_EXP) { return na(e); }
    if (k == K_POWE) {
        let b = na(e);
        let ex = nb(e);
        if (nk(b) == K_E) { return ex; }
        if (hasx(b) == 0) {
            if (lim_sgn(b) == 1) { return maybe_simp(mkmul(ex, mkln(b))); }
            return 0;
        }
        let lb = ln_asym_d(b, d + 1);
        if (lb == 0) { return 0; }
        return maybe_simp(mkmul(ex, lb));
    }
    if (k == K_POW) {
        let r = mknum(nnum(e), nden(e));
        let la = ln_asym_d(na(e), d + 1);
        if (la == 0) { return 0; }
        return maybe_simp(mkmul(r, la));
    }
    if (k == K_SQRT) {
        let half = mknum(1, 2);
        let la = ln_asym_d(na(e), d + 1);
        if (la == 0) { return 0; }
        return maybe_simp(mkmul(half, la));
    }
    if (k == K_MUL) {
        let ma = na(e);
        let mb = nb(e);
        let sa = asym_sign(ma, d + 1);
        let sb = asym_sign(mb, d + 1);
        if (sa == 0 || sb == 0 || sa * sb < 0) { return 0; }
        if (sa < 0) {
            ma = maybe_simp(mkneg(ma));
            mb = maybe_simp(mkneg(mb));
        }
        let la = ln_asym_d(ma, d + 1);
        let lb = ln_asym_d(mb, d + 1);
        if (la == 0 || lb == 0) { return 0; }
        return maybe_simp(mkadd(la, lb));
    }
    if (k == K_ADD) {
        let se = sqrt_combine(e);
        if (same(se, e) == 0) {
            return ln_asym_d(se, d + 1);
        }
        let ce = log_combine(e);
        if (same(ce, e) == 0) {
            return ln_asym_d(ce, d + 1);
        }
        let a = na(e);
        let b = nb(e);
        let dd = dominant(a, b, d + 1);
        let r = b;
        if (dd == a) { r = b; } else { r = a; }
        let ld = ln_asym_d(dd, d + 1);
        if (ld == 0) { return 0; }
        let u = maybe_simp(div(r, dd));
        let lu = limd(u, d + 1);
        if (lu == 0) { return 0; }
        if (iszero(lu) == 1) {
            let l1 = ln1p(u, 4);
            if (l1 == 0) { return 0; }
            return maybe_simp(mkadd(ld, l1));
        }
        if (isinf(lu) == 1 || lim_sgn(lu) == 4) { return 0; }
        let c1 = maybe_simp(mkadd(mknum(1, 1), lu));
        if (lim_sgn(c1) != 1) { return 0; }
        let v = maybe_simp(div(mkadd(u, mkneg(lu)), c1));
        let lv = limd(v, d + 1);
        if (lv == 0 || iszero(lv) == 0) { return 0; }
        let l1v = ln1p(v, 4);
        if (l1v == 0) { return 0; }
        return maybe_simp(mkadd(ld, mkadd(maybe_simp(mkln(c1)), l1v)));
    }
    if (asym_sign(e, d + 1) != 1) { return 0; }
    return maybe_simp(mkln(e));
}

fn ln_asym(e) {
    return ln_asym_d(e, 0);
}

fn sum_merge(a, b) {
    if (nk(a) == K_ADD) {
        return sum_merge(na(a), sum_merge(nb(a), b));
    }
    if (nk(b) == K_ADD) {
        return sum_merge(b, a);
    }
    return mkadd(a, b);
}

fn sub(a, b) {
    return mkadd(a, mkneg(b));
}

fn div(a, b) {
    return mkmul(a, mkpow(b, -1));
}

fn dist(a, b) {
    if (nk(a) == K_ADD) {
        return mkadd(mkmul(na(a), b), mkmul(nb(a), b));
    }
    if (nk(b) == K_ADD) {
        return mkadd(mkmul(a, na(b)), mkmul(a, nb(b)));
    }
    return mkmul(a, b);
}

fn maybe_simp(e) {
    if (hasexplog(e) == 0) {
        let s = simp(e);
        if (s != 0) { return s; }
    }
    return e;
}
