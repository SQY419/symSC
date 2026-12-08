# Symbolic summation:
#   - polynomial terms: Faulhaber/Bernoulli
#   - c*P(x)*r^x terms: explicit geometric / arithmetic-geometric formulas

native sym_prep(e, v);
native sym_deg();
native sym_coef(k);
native sym_faul_coef(p, j);
native sym_simp(e);
native isinf(e);
native mkinf(s);
native nk(e);
native na(e);
native nb(e);
native hasx(e);
native isvar(e, v);
native same(a, b);
native mknum(n, d);
native mkvar(v);
native mkadd(a, b);
native mkmul(a, b);
native mkpow(a, b);
native mkpowexpr(a, b);
native sym_pow(a, b);
native mkneg(a);
native iszero(a);
native isone(a);
native isnum(a);
native nden(a);
native nnum(a);

fn power_sum(p, n) {
    let total = mknum(0, 1);
    let j = 0;
    while (j <= p) {
        let c = sym_faul_coef(p, j);
        let term = mkmul(c, sym_pow(n, p + 1 - j));
        total = mkadd(total, term);
        j = j + 1;
    }
    return total;
}

fn sum_to(n) {
    let total = mknum(0, 1);
    let d = sym_deg();
    let k = 0;
    while (k <= d) {
        let c = sym_coef(k);
        if (iszero(c) == 0) {
            total = mkadd(total, mkmul(c, power_sum(k, n)));
        }
        k = k + 1;
    }
    return total;
}

fn poly_sum(e, b, en, v) {
    let ok = sym_prep(e, v);
    if (ok == 0) {
        return 0;
    }
    if (sym_deg() > 16) {
        return 0;
    }
    let se = sum_to(en);
    let bm = mkadd(b, mkneg(mknum(1, 1)));
    let sb = sum_to(bm);
    return mkadd(se, mkneg(sb));
}

fn bpow(base, ex) {
    if (isnum(base) == 1 && isnum(ex) == 1) {
        return sym_pow(base, nnum(ex));
    }
    return mkpowexpr(base, ex);
}

# sum_{k=0}^{n} r^k
fn g0(r, n) {
    let p = bpow(r, mkadd(n, mknum(1, 1)));
    let num = mkadd(p, mkneg(mknum(1, 1)));
    let den = mkadd(r, mkneg(mknum(1, 1)));
    return mkmul(num, mkpow(den, -1));
}

# sum_{k=0}^{n} k*r^k
fn g1(r, n) {
    let one = mknum(1, 1);
    let p1 = bpow(r, mkadd(n, one));
    let p2 = bpow(r, mkadd(n, mknum(2, 1)));
    let t1 = r;
    let t2 = mkmul(mkadd(n, one), p1);
    let t3 = mkmul(n, p2);
    let num = mkadd(mkadd(t1, mkneg(t2)), t3);
    let omr = mkadd(one, mkneg(r));
    let den = mkpow(omr, 2);
    return mkmul(num, mkpow(den, -1));
}

# sum_{k=0}^{n} k^2*r^k
fn g2(r, n) {
    let one = mknum(1, 1);
    let r1 = bpow(r, mkadd(n, one));
    let n1 = mkadd(n, one);
    let n2 = mkmul(n, n);
    let a = mkadd(mkadd(mkmul(mknum(2, 1), n2), mkmul(mknum(2, 1), n)), mkneg(one));
    let inside = mkadd(mkadd(mkmul(n1, n1), mkneg(mkmul(a, r))), mkmul(n2, mkpow(r, 2)));
    let left = mkmul(r, mkadd(one, r));
    let num = mkadd(left, mkneg(mkmul(r1, inside)));
    let omr = mkadd(one, mkneg(r));
    let den = mkpow(omr, 3);
    return mkmul(num, mkpow(den, -1));
}

# sum_{k=0}^{n} (c0 + c1*k + c2*k^2) r^k
fn ag_at(base, n) {
    let d = sym_deg();
    let total = mknum(0, 1);
    let c0 = sym_coef(0);
    if (iszero(c0) == 0) {
        total = mkadd(total, mkmul(c0, g0(base, n)));
    }
    if (d >= 1) {
        let c1 = sym_coef(1);
        if (iszero(c1) == 0) {
            total = mkadd(total, mkmul(c1, g1(base, n)));
        }
    }
    if (d >= 2) {
        let c2 = sym_coef(2);
        if (iszero(c2) == 0) {
            total = mkadd(total, mkmul(c2, g2(base, n)));
        }
    }
    return total;
}


# --- infinite sums --------------------------------------------------------
# sum_{k=b}^{oo} P(k) r^k converges exactly when |r| < 1; the value is the
# endless geometric sum minus its finite head.

fn is_neg_var(ex, v) {
    if (nk(ex) == K_MUL) {
        let a = na(ex);
        let b = nb(ex);
        if (nk(a) == K_NUM && nnum(a) == -1 && isvar(b, v) == 1) { return 1; }
        if (nk(b) == K_NUM && nnum(b) == -1 && isvar(a, v) == 1) { return 1; }
    }
    return 0;
}


# r^x, r^(-x), (r^x)^(-1) -> the per-step ratio r; 0 when not an exponential.
fn exp_ratio(f, v) {
    if (nk(f) == K_POWE) {
        let base = na(f);
        let ex = nb(f);
        if (hasx(base) == 0) {
            if (isvar(ex, v) == 1) { return base; }
            if (is_neg_var(ex, v) == 1) { return mkpow(base, -1); }
        }
        return 0;
    }
    if (nk(f) == K_POW) {
        let inner = na(f);
        if (nnum(f) == -1 && nk(inner) == K_POWE) {
            let base2 = na(inner);
            let ex2 = nb(inner);
            if (hasx(base2) == 0) {
                if (isvar(ex2, v) == 1) { return mkpow(base2, -1); }
                if (is_neg_var(ex2, v) == 1) { return base2; }
            }
        }
    }
    return 0;
}

fn geo_ratio_ok(r) {
    if (isnum(r) == 0) {
        return 0;
    }
    let v = nnum(r) / nden(r);
    if (v < 1 && v > -1) {
        return 1;
    }
    return 0;
}

# sum_{k=0}^{oo} (c0 + c1*k + c2*k^2) r^k
fn geo_inf_at(r) {
    let one = mknum(1, 1);
    let omr = mkadd(one, mkneg(r));
    let d = sym_deg();
    let total = mknum(0, 1);
    let c0 = sym_coef(0);
    if (iszero(c0) == 0) {
        total = mkadd(total, mkmul(c0, mkpow(omr, -1)));
    }
    if (d >= 1) {
        let c1 = sym_coef(1);
        if (iszero(c1) == 0) {
            total = mkadd(total, mkmul(c1, mkmul(r, mkpow(omr, -2))));
        }
    }
    if (d >= 2) {
        let c2 = sym_coef(2);
        if (iszero(c2) == 0) {
            let n2 = mkmul(r, mkadd(one, r));
            total = mkadd(total, mkmul(c2, mkmul(n2, mkpow(omr, -3))));
        }
    }
    return total;
}

fn ag_sum(poly, base, b, en, v) {
    if (isone(base) == 1) {
        return poly_sum(poly, b, en, v);
    }
    let ok = sym_prep(poly, v);
    if (ok == 0) {
        return 0;
    }
    if (sym_deg() > 2) {
        return 0;
    }
    if (isinf(en) == 1) {
        if (geo_ratio_ok(base) == 0) {
            # Numeric ratio r > 1: the terms grow without bound.
            if (isnum(base) == 1 && nnum(base) / nden(base) > 1) {
                return mkinf(1);
            }
            return 0;
        }
        let endless = geo_inf_at(base);
        let bm = mkadd(b, mkneg(mknum(1, 1)));
        let head = ag_at(base, bm);
        return mkadd(endless, mkneg(head));
    }
    if (sym_deg() == 0) {
        let c0 = sym_coef(0);
        let p1 = bpow(base, mkadd(en, mknum(1, 1)));
        let p0 = bpow(base, b);
        let num = mkadd(p1, mkneg(p0));
        let den = mkadd(base, mkneg(mknum(1, 1)));
        return mkmul(c0, mkmul(num, mkpow(den, -1)));
    }
    let se = ag_at(base, en);
    let bm = mkadd(b, mkneg(mknum(1, 1)));
    let sb = ag_at(base, bm);
    return mkadd(se, mkneg(sb));
}

fn geo_sum(e, b, en, v) {
    if (nk(e) == K_POWE || nk(e) == K_POW) {
        let r = exp_ratio(e, v);
        if (r != 0) {
            return ag_sum(mknum(1, 1), r, b, en, v);
        }
        return 0;
    }
    if (nk(e) == K_MUL) {
        if (hasx(na(e)) == 0) {
            let g = geo_sum(nb(e), b, en, v);
            if (g != 0) {
                return mkmul(na(e), g);
            }
            return 0;
        }
        if (hasx(nb(e)) == 0) {
            let g = geo_sum(na(e), b, en, v);
            if (g != 0) {
                return mkmul(nb(e), g);
            }
            return 0;
        }
        let ra = exp_ratio(na(e), v);
        if (ra != 0) {
            return ag_sum(nb(e), ra, b, en, v);
        }
        let rb = exp_ratio(nb(e), v);
        if (rb != 0) {
            return ag_sum(na(e), rb, b, en, v);
        }
    }
    return 0;
}

fn sum_any(e, b, en, v) {
    if (nk(e) == K_ADD) {
        let ra = sum_any(na(e), b, en, v);
        if (ra == 0) {
            return 0;
        }
        let rb = sum_any(nb(e), b, en, v);
        if (rb == 0) {
            return 0;
        }
        return mkadd(ra, rb);
    }
    let p = poly_sum(e, b, en, v);
    if (p != 0) {
        return p;
    }
    return geo_sum(e, b, en, v);
}

fn symsum(e, b, en, v) {
    let r = sum_any(e, b, en, v);
    if (r == 0) {
        return 0;
    }
    if (hasx(r) == 0) {
        return r;
    }
    return sym_simp(r);
}
