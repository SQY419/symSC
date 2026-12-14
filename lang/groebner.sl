# Bounded Buchberger Gröbner basis driver (runs on lib/vm.gs).
# Uses native gb_op(op, a, b) from lib/groebner.gs for primitive polynomial
# arithmetic, packed monomial orderings (lex/grevlex/grlex), and pair pruning.

native gb_op(op, a, b);
native nk(e);
native nnum(e);
native nden(e);
native mknum(n, d);
native mkadd(a, b);
native mkmul(a, b);
native mkpow(a, b);
native mkneg(a);

fn sl_gb_gm_update(t) {
    let lt = gb_op(6, t, 0);
    let qn = gb_op(14, 1, 0);
    let q = 1;
    while (q <= qn) {
        if (gb_op(14, 5, q) == 1) {
            let pi = gb_op(14, 2, q);
            let pj = gb_op(14, 3, q);
            if (gb_op(3, pi, 0) == 0 || gb_op(3, pj, 0) == 0) {
                gb_op(14, 6, q);
            } else {
                let ql = gb_op(14, 4, q);
                if (gb_op(7, ql, lt) == 1) {
                    if (gb_op(8, gb_op(6, pi, 0), lt) != ql && gb_op(8, gb_op(6, pj, 0), lt) != ql) {
                        gb_op(14, 6, q);
                    }
                }
            }
        }
        q = q + 1;
    }
    gb_op(15, 1, 0);
    let i = 1;
    while (i < t) {
        if (gb_op(3, i, 0) == 1) {
            let li = gb_op(6, i, 0);
            gb_op(15, 2, i);
            gb_op(15, 3, gb_op(8, li, lt));
        }
        i = i + 1;
    }
    let nc = gb_op(15, 4, 0);
    let a = 1;
    while (a <= nc) {
        if (gb_op(15, 7, a) == 1) {
            let la = gb_op(15, 6, a);
            let b = 1;
            let keep = 1;
            while (b <= nc && keep == 1) {
                if (b != a && gb_op(15, 7, b) == 1) {
                    let lb = gb_op(15, 6, b);
                    if (gb_op(7, la, lb) == 1) {
                        if (lb != la || b < a) {
                            gb_op(15, 8, a);
                            keep = 0;
                        }
                    }
                }
                b = b + 1;
            }
        }
        a = a + 1;
    }
    a = 1;
    while (a <= nc) {
        if (gb_op(15, 7, a) == 1) {
            let idx = gb_op(15, 5, a);
            if (gb_op(13, gb_op(6, idx, 0), lt) == 0) {
                gb_op(14, 7, idx);
                gb_op(14, 8, t);
                gb_op(14, 9, gb_op(15, 6, a));
            }
        }
        a = a + 1;
    }
    return 1;
}

fn sl_gb_pick_pair() {
    let qn = gb_op(14, 1, 0);
    let best = 0;
    let best_l = 0;
    let q = 1;
    while (q <= qn) {
        if (gb_op(14, 5, q) == 1) {
            let pi = gb_op(14, 2, q);
            let pj = gb_op(14, 3, q);
            if (gb_op(3, pi, 0) == 0 || gb_op(3, pj, 0) == 0) {
                gb_op(14, 6, q);
            } else {
                let ql = gb_op(14, 4, q);
                if (best == 0 || gb_op(9, ql, best_l) < 0) {
                    best = q;
                    best_l = ql;
                }
            }
        }
        q = q + 1;
    }
    if (best == 0) { return 0; }
    gb_op(14, 6, best);
    gb_op(14, 7, gb_op(14, 2, best));
    gb_op(14, 8, gb_op(14, 3, best));
    return 1;
}

fn sl_gb_poly_to_ast(pid) {
    let st = gb_op(18, 1, pid);
    let en = st + gb_op(18, 2, pid) - 1;
    let nvars = gb_op(18, 4, 0);
    let out = 0;
    let k = st;
    while (k <= en) {
        let m = gb_op(18, 3, k);
        let e4 = m % 100;
        let t = (m - e4) / 100;
        let e3 = t % 100;
        t = (t - e3) / 100;
        let e2 = t % 100;
        let e1 = (t - e2) / 100;
        let mono = 0;
        let vi = 1;
        while (vi <= nvars) {
            let ev = e1;
            if (vi == 2) { ev = e2; }
            else { if (vi == 3) { ev = e3; } else { if (vi == 4) { ev = e4; } } }
            if (ev > 0) {
                let fac = gb_op(18, 5, vi);
                if (ev > 1) { fac = mkpow(fac, ev); }
                if (mono == 0) { mono = fac; } else { mono = mkmul(mono, fac); }
            }
            vi = vi + 1;
        }
        let cn = gb_op(19, k, st);
        let term = 0;
        if (mono == 0) {
            term = cn;
        } else {
            if (nk(cn) == K_NUM && nden(cn) == 1 && nnum(cn) == 1) {
                term = mono;
            } else {
                if (nk(cn) == K_NUM && nden(cn) == 1 && nnum(cn) == -1) {
                    term = mkneg(mono);
                } else {
                    term = mkmul(cn, mono);
                }
            }
        }
        if (out == 0) { out = term; } else { out = mkadd(out, term); }
        k = k + 1;
    }
    if (out == 0) { return mknum(0, 1); }
    return out;
}

fn sl_gb_build_result() {
    gb_op(18, 9, 0);
    let has_unit = 0;
    let np = gb_op(1, 0, 0);
    let i = 1;
    while (i <= np) {
        if (gb_op(3, i, 0) == 1) {
            if (gb_op(18, 2, i) == 1 && gb_op(6, i, 0) == 0) {
                has_unit = 1;
            }
            gb_op(18, 10, i);
        }
        i = i + 1;
    }
    if (has_unit == 1) {
        gb_op(18, 6, 0);
        gb_op(18, 7, mknum(1, 1));
        return gb_op(18, 8, 0);
    }
    let n = gb_op(18, 11, 0);
    if (n == 0) {
        gb_op(18, 6, 0);
        gb_op(18, 7, mknum(0, 1));
        return gb_op(18, 8, 0);
    }
    i = 2;
    while (i <= n) {
        let kid = gb_op(18, 12, i);
        let km = gb_op(6, kid, 0);
        let j = i - 1;
        let stop = 0;
        while (j >= 1 && stop == 0) {
            let oj = gb_op(18, 12, j);
            if (gb_op(9, gb_op(6, oj, 0), km) >= 0) {
                stop = 1;
            } else {
                gb_op(14, 7, j + 1);
                gb_op(18, 13, oj);
                j = j - 1;
            }
        }
        gb_op(14, 7, j + 1);
        gb_op(18, 13, kid);
        i = i + 1;
    }
    gb_op(18, 6, 0);
    i = 1;
    while (i <= n) {
        gb_op(18, 7, sl_gb_poly_to_ast(gb_op(18, 12, i)));
        i = i + 1;
    }
    return gb_op(18, 8, 0);
}

fn gb_mark_unit() {
    let n = gb_op(1, 0, 0);
    let i = 1;
    while (i < n) {
        gb_op(10, i, 0);
        i = i + 1;
    }
    return sl_gb_build_result();
}

fn groebner() {
    let n0 = gb_op(1, 0, 0);
    if (n0 <= 0) {
        return sl_gb_build_result();
    }
    # Seed initial critical pairs via Gebauer-Möller update
    let i = 1;
    while (i <= n0) {
        if (i >= 2) {
            sl_gb_gm_update(i);
        }
        i = i + 1;
    }
    # Main Buchberger loop with normal selection & step bound
    let iter = 0;
    let done = 0;
    while (done == 0 && iter < 240) {
        if (gb_op(2, 0, 0) != 0) {
            return 0;
        }
        let has_pair = sl_gb_pick_pair();
        if (has_pair == 0) {
            done = 1;
        } else {
            let r = gb_op(16, 0, 0);
            if (r == -1) {
                return 0;
            }
            if (r == 2) {
                return gb_mark_unit();
            }
            if (r == 1) {
                let nt = gb_op(1, 0, 0);
                sl_gb_gm_update(nt);
            }
            iter = iter + 1;
        }
    }
    if (gb_op(2, 0, 0) != 0) {
        return 0;
    }
    if (done == 0) {
        gb_op(17, 0, 0);
        return 0;
    }
    # Minimalization: remove redundant elements whose LM is divisible by another
    let n = gb_op(1, 0, 0);
    i = 1;
    while (i <= n) {
        if (gb_op(3, i, 0) == 1) {
            let j = 1;
            let drop = 0;
            while (j <= n && drop == 0) {
                if (j != i && gb_op(3, j, 0) == 1) {
                    if (gb_op(5, j, i) == 1) {
                        drop = 1;
                    }
                }
                j = j + 1;
            }
            if (drop == 1) {
                gb_op(10, i, 0);
            }
        }
        i = i + 1;
    }
    # Full interreduction (tail autoreduction) of all surviving minimal basis polys
    i = 1;
    while (i <= n) {
        if (gb_op(3, i, 0) == 1) {
            let tr = gb_op(11, i, 0);
            if (tr == -1) {
                return 0;
            }
        }
        i = i + 1;
    }
    if (gb_op(2, 0, 0) != 0) {
        return 0;
    }
    return sl_gb_build_result();
}
