# Gruntz-style pilot: dominant-term / log-transform engine for x -> +oo.
# This is deliberately written in the .sl language and runs on lib/vm.gs.

fn sgn(e) {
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
        if (isneg(na(e)) == 1) { return -3; }
        return 3;
    }
    if (k == K_POWE) {
        if (hasx(nb(e)) == 1) {
            if (isneg(nb(e)) == 1) { return -3; }
            return 3;
        }
        if (nk(nb(e)) == K_NUM && nnum(nb(e)) < 0) {
            return negrank(rank(na(e)));
        }
        return rank(na(e));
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
    if (k == K_MUL) { return rank(na(e)) + rank(nb(e)); }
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

fn lim(e) {
    return limd(e, 0);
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
    let ra = rank(a);
    let rb = rank(b);
    if (ra > rb) { return la; }
    if (ra < rb) { return lb; }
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
        if (sgn(la) == sgn(lb)) { return la; }
        return 0;
    }
    return la;
}

fn lzi(z, g, d) {
    let rz = rank(z);
    let rg = rank(g);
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
    if (nk(a) == K_ADD) {
        let sa = sqrt_combine(a);
        if (same(sa, a) == 0) { return limd(mkmul(sa, b), d + 1); }
        let ca = log_combine(a);
        if (same(ca, a) == 0) { return limd(mkmul(ca, b), d + 1); }
    }
    if (nk(b) == K_ADD) {
        let sb = sqrt_combine(b);
        if (same(sb, b) == 0) { return limd(mkmul(a, sb), d + 1); }
        let cb = log_combine(b);
        if (same(cb, b) == 0) { return limd(mkmul(a, cb), d + 1); }
    }
    if (nk(a) == K_ADD || nk(b) == K_ADD) {
        return limd(dist(a, b), d + 1);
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
        if (rank(a) > rank(b)) { return la; }
        if (rank(b) > rank(a)) { return lb; }
        return lim_log(a, b, d);
    }
    if (isinf(la) == 1 && iszero(lb) == 1) { return lzi(b, a, d); }
    if (isinf(lb) == 1 && iszero(la) == 1) { return lzi(a, b, d); }
    if (isinf(la) == 1) {
        if (sgn(la) * sgn(lb) > 0) { return mkinf(1); }
        return mkinf(-1);
    }
    if (isinf(lb) == 1) {
        if (sgn(lb) * sgn(la) > 0) { return mkinf(1); }
        return mkinf(-1);
    }
    return maybe_simp(mkmul(la, lb));
}

fn lim_log(a, b, d) {
    let l = limd(mkadd(ln_asym(a), ln_asym(b)), d + 1);
    if (l == 0) { return 0; }
    if (isinf(l) == 1) {
        if (sgn(l) > 0) { return mkinf(1); }
        return mknum(0, 1);
    }
    return exp_node(l);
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
        if (r > 0) { return mkinf(1); }
        return mknum(0, 1);
    }
    if (iszero(lb) == 1) {
        if (r > 0) { return mknum(0, 1); }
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
    if (hasx(ex) == 0 && nk(ex) == K_NUM) {
        return lim_powc(b, ex, d);
    }
    if (nk(b) == K_ADD) {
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
    let h = limd(mkmul(ex, ln_asym(b)), d + 1);
    if (h == 0) { return 0; }
    if (isinf(h) == 1) {
        if (sgn(h) > 0) { return mkinf(1); }
        return mknum(0, 1);
    }
    return exp_node(h);
}

fn lim_exp(e, d) {
    let u = na(e);
    let lu = limd(u, d + 1);
    if (lu == 0) { return 0; }
    if (isinf(lu) == 1) {
        if (sgn(lu) > 0) { return mkinf(1); }
        return mknum(0, 1);
    }
    return exp_node(lu);
}

fn lim_ln(e, d) {
    let u = na(e);
    let lu = limd(u, d + 1);
    if (lu == 0) { return 0; }
    if (isinf(lu) == 1) {
        if (sgn(lu) > 0) { return mkinf(1); }
        return 0;
    }
    if (iszero(lu) == 1) { return mkinf(-1); }
    if (isone(lu) == 1) { return mknum(0, 1); }
    return maybe_simp(mkln(lu));
}

fn lim_sqrt(e, d) {
    let u = na(e);
    let lu = limd(u, d + 1);
    if (lu == 0) { return 0; }
    if (isinf(lu) == 1) {
        if (sgn(lu) > 0) { return mkinf(1); }
        return 0;
    }
    return maybe_simp(mksqrt(lu));
}

fn cmp(a, b, d) {
    if (d > 20) { return 0; }
    let ra = rank(a);
    let rb = rank(b);
    if (ra > rb) { return 1; }
    if (ra < rb) { return -1; }
    let q = maybe_simp(div(a, b));
    if (q == 0) { return 0; }
    let l = limd(q, d + 1);
    if (l == 0) { return 0; }
    if (isinf(l) == 1) {
        if (sgn(l) > 0) { return 1; }
        return -1;
    }
    if (iszero(l) == 1) { return -1; }
    return 0;
}

fn dominant(a, b, d) {
    if (cmp(a, b, d) < 0) { return b; }
    return a;
}

fn ln_asym(e) {
    let s = e;
    if (hasexplog(e) == 0) {
        s = simp(e);
        if (s == 0) { return 0; }
    }
    e = s;
    if (hasx(e) == 0) { return maybe_simp(mkln(e)); }
    let k = nk(e);
    if (k == K_EXP) { return na(e); }
    if (k == K_POWE) {
        let b = na(e);
        let ex = nb(e);
        if (nk(b) == K_E) { return ex; }
        if (hasx(b) == 0) { return maybe_simp(mkmul(ex, mkln(b))); }
        return maybe_simp(mkmul(ex, ln_asym(b)));
    }
    if (k == K_POW) {
        let r = mknum(nnum(e), nden(e));
        return maybe_simp(mkmul(r, ln_asym(na(e))));
    }
    if (k == K_SQRT) {
        let half = mknum(1, 2);
        return maybe_simp(mkmul(half, ln_asym(na(e))));
    }
    if (k == K_MUL) {
        return maybe_simp(mkadd(ln_asym(na(e)), ln_asym(nb(e))));
    }
    if (k == K_ADD) {
        let a = na(e);
        let b = nb(e);
        let dd = dominant(a, b, 0);
        let r = b;
        if (dd == a) { r = b; } else { r = a; }
        let ld = ln_asym(dd);
        if (ld == 0) { return 0; }
        let u = maybe_simp(div(r, dd));
        let l1 = ln1p(u, 4);
        if (l1 == 0) { return ld; }
        return maybe_simp(mkadd(ld, l1));
    }
    return maybe_simp(mkln(e));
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
