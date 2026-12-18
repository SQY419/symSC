# Real inequality and inequality-system solver for symSC (Task 4).
# Polynomial, rational (pole-excluding), piecewise abs(...), and systems.

native as_op(op, a, b, c);
native sp_op(op, a, b, c);
native la_op(op, a, b, c);

fn sl_iq_raw_push(lt, ln, lo, ht, hn, ho) {
    as_op(1, 4, lt, ln);
    as_op(1, 5, lo, 0);
    as_op(1, 7, ho, 0);
    as_op(1, 6, ht, hn);
    return 1;
}

fn sl_iq_set_field(frame, idx, field, val) {
    as_op(3, 0, val, 0);
    as_op(3, frame, idx, field);
    return 1;
}

# Append one sorted segment [lt/ln/lo, ht/hn/ho] to the top frame, coalescing
# overlapping or touching intervals (e.g. (-oo, 0) U [0, 3) -> (-oo, 3)).
fn sl_iq_append_merged(frame, lt, ln, lo, ht, hn, ho) {
    let cnt = as_op(1, 3, frame, 0);
    if (cnt == 0) {
        return sl_iq_raw_push(lt, ln, lo, ht, hn, ho);
    }
    let p_ht = as_op(2, frame, cnt, 4);
    let p_hn = as_op(2, frame, cnt, 5);
    let p_ho = as_op(2, frame, cnt, 6);
    let merge = 0;
    if (p_ht == 0 || lt == 0) {
        merge = 1;
    } else {
        let c = as_op(4, p_hn, ln, 0);
        if (c == 99) {
            merge = 0;
        } else {
            if (c > 0) {
                merge = 1;
            } else {
                if (c == 0 && (p_ho == 0 || lo == 0)) {
                    merge = 1;
                }
            }
        }
    }
    if (merge == 0) {
        return sl_iq_raw_push(lt, ln, lo, ht, hn, ho);
    }
    # Update upper bound of segment cnt to max(p_hi, hi)
    if (p_ht == 0) {
        return 1;
    }
    if (ht == 0) {
        sl_iq_set_field(frame, cnt, 4, 0);
        sl_iq_set_field(frame, cnt, 5, 0);
        sl_iq_set_field(frame, cnt, 6, 1);
        return 1;
    }
    let ch = as_op(4, ht * hn, p_hn, 0);
    let ch2 = as_op(4, hn, p_hn, 0);
    if (ch2 > 0) {
        sl_iq_set_field(frame, cnt, 4, 1);
        sl_iq_set_field(frame, cnt, 5, hn);
        sl_iq_set_field(frame, cnt, 6, ho);
    } else {
        if (ch2 == 0 && ho == 0 && p_ho == 1) {
            sl_iq_set_field(frame, cnt, 6, 0);
        }
    }
    return 1;
}

# Return -1 if lower bound of (f1, i1) <= lower bound of (f2, i2), else 1.
fn sl_iq_lo_le(f1, i1, f2, i2) {
    let lt1 = as_op(2, f1, i1, 1);
    let lt2 = as_op(2, f2, i2, 1);
    if (lt1 == 0) { return 1; }
    if (lt2 == 0) { return 0; }
    let ln1 = as_op(2, f1, i1, 2);
    let ln2 = as_op(2, f2, i2, 2);
    let c = as_op(4, ln1, ln2, 0);
    if (c < 0) { return 1; }
    if (c > 0) { return 0; }
    let lo1 = as_op(2, f1, i1, 3);
    let lo2 = as_op(2, f2, i2, 3);
    if (lo1 <= lo2) { return 1; }
    return 0;
}

fn sl_iq_union(f1, f2) {
    let n1 = as_op(1, 3, f1, 0);
    let n2 = as_op(1, 3, f2, 0);
    let fout = as_op(1, 1, 0, 0);
    let i = 1;
    let j = 1;
    while (i <= n1 && j <= n2) {
        if (sl_iq_lo_le(f1, i, f2, j) == 1) {
            sl_iq_append_merged(fout, as_op(2, f1, i, 1), as_op(2, f1, i, 2), as_op(2, f1, i, 3), as_op(2, f1, i, 4), as_op(2, f1, i, 5), as_op(2, f1, i, 6));
            i = i + 1;
        } else {
            sl_iq_append_merged(fout, as_op(2, f2, j, 1), as_op(2, f2, j, 2), as_op(2, f2, j, 3), as_op(2, f2, j, 4), as_op(2, f2, j, 5), as_op(2, f2, j, 6));
            j = j + 1;
        }
    }
    while (i <= n1) {
        sl_iq_append_merged(fout, as_op(2, f1, i, 1), as_op(2, f1, i, 2), as_op(2, f1, i, 3), as_op(2, f1, i, 4), as_op(2, f1, i, 5), as_op(2, f1, i, 6));
        i = i + 1;
    }
    while (j <= n2) {
        sl_iq_append_merged(fout, as_op(2, f2, j, 1), as_op(2, f2, j, 2), as_op(2, f2, j, 3), as_op(2, f2, j, 4), as_op(2, f2, j, 5), as_op(2, f2, j, 6));
        j = j + 1;
    }
    return fout;
}

fn sl_iq_intersect(f1, f2) {
    let n1 = as_op(1, 3, f1, 0);
    let n2 = as_op(1, 3, f2, 0);
    let fout = as_op(1, 1, 0, 0);
    let i = 1;
    let j = 1;
    while (i <= n1 && j <= n2) {
        let lt1 = as_op(2, f1, i, 1);
        let ln1 = as_op(2, f1, i, 2);
        let lo1 = as_op(2, f1, i, 3);
        let ht1 = as_op(2, f1, i, 4);
        let hn1 = as_op(2, f1, i, 5);
        let ho1 = as_op(2, f1, i, 6);

        let lt2 = as_op(2, f2, j, 1);
        let ln2 = as_op(2, f2, j, 2);
        let lo2 = as_op(2, f2, j, 3);
        let ht2 = as_op(2, f2, j, 4);
        let hn2 = as_op(2, f2, j, 5);
        let ho2 = as_op(2, f2, j, 6);

        let lt = lt1;
        let ln = ln1;
        let lo = lo1;
        if (lt1 == 0) {
            lt = lt2; ln = ln2; lo = lo2;
        } else {
            if (lt2 == 1) {
                let cl = as_op(4, ln1, ln2, 0);
                if (cl < 0) {
                    lt = 1; ln = ln2; lo = lo2;
                } else {
                    if (cl == 0 && lo2 == 1) { lo = 1; }
                }
            }
        }

        let ht = ht1;
        let hn = hn1;
        let ho = ho1;
        if (ht1 == 0) {
            ht = ht2; hn = hn2; ho = ho2;
        } else {
            if (ht2 == 1) {
                let ch = as_op(4, hn1, hn2, 0);
                if (ch > 0) {
                    ht = 1; hn = hn2; ho = ho2;
                } else {
                    if (ch == 0 && ho2 == 1) { ho = 1; }
                }
            }
        }

        let valid = 0;
        if (lt == 0 || ht == 0) {
            valid = 1;
        } else {
            let cm = as_op(4, ln, hn, 0);
            if (cm < 0) {
                valid = 1;
            } else {
                if (cm == 0 && lo == 0 && ho == 0) {
                    valid = 1;
                }
            }
        }
        if (valid == 1) {
            sl_iq_append_merged(fout, lt, ln, lo, ht, hn, ho);
        }

        if (ht1 == 0 && ht2 == 0) {
            i = i + 1;
            j = j + 1;
        } else {
            if (ht1 == 0) {
                j = j + 1;
            } else {
                if (ht2 == 0) {
                    i = i + 1;
                } else {
                    let adv = as_op(4, hn1, hn2, 0);
                    if (adv < 0) {
                        i = i + 1;
                    } else {
                        if (adv > 0) {
                            j = j + 1;
                        } else {
                            i = i + 1;
                            j = j + 1;
                        }
                    }
                }
            }
        }
    }
    return fout;
}

fn sl_iq_sign_matches(sg, op) {
    if (sg == 99) { return 0; }
    if (op == 0) {
        if (sg == -1) { return 1; }
        return 0;
    }
    if (op == 1) {
        if (sg == 1) { return 1; }
        return 0;
    }
    if (op == 2 || op == 7) {
        if (sg == 0) { return 1; }
        return 0;
    }
    if (op == 3) {
        if (sg == -1 || sg == 0) { return 1; }
        return 0;
    }
    if (op == 4) {
        if (sg == 1 || sg == 0) { return 1; }
        return 0;
    }
    if (op == 5) {
        if (sg == -1 || sg == 1) { return 1; }
        return 0;
    }
    return 0;
}

fn sl_iq_poly_real_roots(poly, vname) {
    let deg = sp_op(5, poly, vname, -1);
    if (deg < 0) { return 0; }
    if (deg == 0) {
        list_begin();
        return list_end();
    }
    let r = solve_univariate(poly, vname);
    la_op(21, 0, 0, 0);
    if (r != 0) {
        return r;
    }
    let rc = csolve(poly, vname);
    la_op(21, 0, 0, 0);
    if (rc != 0) {
        return rc;
    }
    return 0;
}

fn sl_iq_eval_rat_sign(num, den, vname, pt) {
    let sd = as_op(7, den, vname, pt);
    if (sd == 0 || sd == 99) {
        return 99;
    }
    let sn = as_op(7, num, vname, pt);
    if (sn == 99) {
        return 99;
    }
    return sn * sd;
}

fn sl_iq_find_abs(n, vname) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (k == K_ABS && sp_op(9, na(n), vname, 0) == 0) { return n; }
    if (k == K_ADD || k == K_MUL || k == K_POWE) {
        let r = sl_iq_find_abs(na(n), vname);
        if (r != 0) { return r; }
        return sl_iq_find_abs(nb(n), vname);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        return sl_iq_find_abs(na(n), vname);
    }
    return 0;
}

fn sl_iq_replace(n, target, rep) {
    if (same(n, target) == 1) { return rep; }
    let k = nk(n);
    if (k == K_ADD) { return mkadd(sl_iq_replace(na(n), target, rep), sl_iq_replace(nb(n), target, rep)); }
    if (k == K_MUL) { return mkmul(sl_iq_replace(na(n), target, rep), sl_iq_replace(nb(n), target, rep)); }
    if (k == K_POW) { return mkpow(sl_iq_replace(na(n), target, rep), nnum(n)); }
    if (k == K_POWE) { return mkpowexpr(sl_iq_replace(na(n), target, rep), sl_iq_replace(nb(n), target, rep)); }
    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_UNKNOWN) {
        let u = sl_iq_replace(na(n), target, rep);
        if (u == na(n)) { return n; }
        return sp_op(13, n, u, 0);
    }
    return n;
}

fn sl_iq_solve_diff(diff, op, vname, depth) {
    if (depth > 8) {
        return as_op(13, 1, 0, 0);
    }
    if (as_op(14, diff, 0, 0) == 1) {
        return as_op(13, 2, 0, 0);
    }
    let abs_n = sl_iq_find_abs(diff, vname);
    if (abs_n != 0) {
        let u = na(abs_n);
        let d_pos = solve_simp(sl_iq_replace(diff, abs_n, u));
        let d_neg = solve_simp(sl_iq_replace(diff, abs_n, mkneg(u)));

        let f_dom1 = sl_iq_solve_diff(u, 4, vname, depth + 1);
        if (f_dom1 == 0) { return 0; }
        let f_cnd1 = sl_iq_solve_diff(d_pos, op, vname, depth + 1);
        if (f_cnd1 == 0) { return 0; }
        let f_br1 = sl_iq_intersect(f_dom1, f_cnd1);
        as_op(1, 8, f_dom1, f_br1);

        let f_dom2 = sl_iq_solve_diff(u, 0, vname, depth + 1);
        if (f_dom2 == 0) { return 0; }
        let f_cnd2 = sl_iq_solve_diff(d_neg, op, vname, depth + 1);
        if (f_cnd2 == 0) { return 0; }
        let f_br2 = sl_iq_intersect(f_dom2, f_cnd2);
        as_op(1, 8, f_dom2, f_br2);

        let f_uni = sl_iq_union(f_dom1, f_dom2);
        as_op(1, 8, f_dom1, f_uni);
        return f_dom1;
    }

    if (as_op(10, diff, vname, 0) == 0) {
        return as_op(13, 1, 0, 0);
    }
    let num = as_op(9, diff, vname, 0);
    let den = as_op(9, diff, vname, 1);
    if (sp_op(12, den, 0, 0) == 1) {
        return as_op(1, 1, 0, 0);
    }
    let r_num = sl_iq_poly_real_roots(num, vname);
    if (r_num == 0) {
        return as_op(13, 1, 0, 0);
    }
    let r_den = sl_iq_poly_real_roots(den, vname);
    if (r_den == 0) {
        return as_op(13, 1, 0, 0);
    }
    as_op(5, 1, 0, 0);
    as_op(5, 2, r_num, 0);
    as_op(5, 2, r_den, 0);
    let k = as_op(5, 3, 0, 0);
    let fout = as_op(1, 1, 0, 0);
    if (k == 0) {
        let sg0 = sl_iq_eval_rat_sign(num, den, vname, mknum(0, 1));
        if (sg0 == 99) {
            return as_op(13, 1, 0, 0);
        }
        if (sl_iq_sign_matches(sg0, op) == 1) {
            sl_iq_append_merged(fout, 0, 0, 1, 0, 0, 1);
        }
        return fout;
    }
    # Copy sorted critical points into a temporary K.List so recursive calls cannot clobber iq_roots
    list_begin();
    let idx = 1;
    while (idx <= k) {
        list_add(as_op(5, 4, idx, 0));
        idx = idx + 1;
    }
    let pts = list_end();

    let r1 = sys_list_at(pts, 1);
    let tp_lo = as_op(6, 1, r1, 0);
    let sg_lo = sl_iq_eval_rat_sign(num, den, vname, tp_lo);
    if (sg_lo == 99) {
        return as_op(13, 1, 0, 0);
    }
    if (sl_iq_sign_matches(sg_lo, op) == 1) {
        sl_iq_append_merged(fout, 0, 0, 1, 1, r1, 1);
    }

    let j = 1;
    while (j <= k) {
        let rj = sys_list_at(pts, j);
        let sg_pt = sl_iq_eval_rat_sign(num, den, vname, rj);
        if (sg_pt != 99 && sl_iq_sign_matches(sg_pt, op) == 1) {
            sl_iq_append_merged(fout, 1, rj, 0, 1, rj, 0);
        }
        if (j < k) {
            let rnext = sys_list_at(pts, j + 1);
            let tp_mid = as_op(6, 2, rj, rnext);
            let sg_mid = sl_iq_eval_rat_sign(num, den, vname, tp_mid);
            if (sg_mid == 99) {
                return as_op(13, 1, 0, 0);
            }
            if (sl_iq_sign_matches(sg_mid, op) == 1) {
                sl_iq_append_merged(fout, 1, rj, 1, 1, rnext, 1);
            }
        }
        j = j + 1;
    }

    let rk = sys_list_at(pts, k);
    let tp_hi = as_op(6, 3, rk, 0);
    let sg_hi = sl_iq_eval_rat_sign(num, den, vname, tp_hi);
    if (sg_hi == 99) {
        return as_op(13, 1, 0, 0);
    }
    if (sl_iq_sign_matches(sg_hi, op) == 1) {
        sl_iq_append_merged(fout, 1, rk, 1, 0, 0, 1);
    }
    return fout;
}

fn sl_iq_solve_node(node, vname, depth) {
    let k = nk(node);
    if (k == K_BOOL) {
        let f = as_op(1, 1, 0, 0);
        if (nnum(node) == 1) {
            sl_iq_append_merged(f, 0, 0, 1, 0, 0, 1);
        }
        return f;
    }
    if (k != K_CMP) {
        return as_op(13, 1, 0, 0);
    }
    let op = nnum(node);
    if (op == 6) {
        let fa = sl_iq_solve_node(na(node), vname, depth);
        if (fa == 0) { return 0; }
        let fb = sl_iq_solve_node(nb(node), vname, depth);
        if (fb == 0) { return 0; }
        let fm = sl_iq_intersect(fa, fb);
        as_op(1, 8, fa, fm);
        return fa;
    }
    let lhs = na(node);
    let rhs = nb(node);
    if (as_op(14, lhs, 0, 0) == 1 || as_op(14, rhs, 0, 0) == 1) {
        return as_op(13, 2, 0, 0);
    }
    let diff = solve_simp(mkadd(lhs, mkneg(rhs)));
    return sl_iq_solve_diff(diff, op, vname, depth);
}

fn sl_iq_seg_ast(vname, lt, lnode, lo, ht, hn, ho) {
    if (lt == 0 && ht == 0) { return nt_bool(1); }
    let vn = mkvar(vname);
    if (lt == 1 && ht == 1 && lo == 0 && ho == 0 && as_op(4, lnode, hn, 0) == 0) {
        return as_op(11, vn, lnode, 7);
    }
    if (lt == 1 && ht == 1) {
        let op1 = 3;
        if (lo == 1) { op1 = 0; }
        let op2 = 3;
        if (ho == 1) { op2 = 0; }
        return as_op(11, as_op(11, lnode, vn, op1), as_op(11, vn, hn, op2), 6);
    }
    if (lt == 1) {
        let op = 4;
        if (lo == 1) { op = 1; }
        return as_op(11, vn, lnode, op);
    }
    let op = 3;
    if (ho == 1) { op = 0; }
    return as_op(11, vn, hn, op);
}

fn sl_as_validate(idx) {
    let dom = as_op(18, 3, idx, 0);
    let s = 2 * idx - 1;
    if (dom >= 1) {
        let side = 0;
        while (side <= 1) {
            let sl = s + side;
            if (as_op(17, 1, sl, 0) == 1) {
                let bn = as_op(18, 10, as_op(18, 4, sl, 0), 0);
                if (bn == 0) { return 0; }
                let step_d = 1 - 2 * side;
                let ib = 0;
                let fc_ok = 1;
                if (as_op(17, 2, sl, 0) == 1) {
                    let fc0 = sp_op(14, bn, 5, side);
                    if (fc0 == 0 || as_op(18, 12, fc0, 0) == 0) { fc_ok = 0; }
                    else { ib = mkadd(fc0, mknum(step_d, 1)); }
                } else {
                    ib = sp_op(14, bn, 5, 1 - side);
                    if (ib == 0 || as_op(18, 12, ib, 0) == 0) { fc_ok = 0; }
                }
                if (fc_ok == 1) {
                    let bp = sp_op(14, ib, 4, 0);
                    if ((dom == 2 && bp == 3) || (dom == 3 && bp == 2)) {
                        ib = mkadd(ib, mknum(step_d, 1));
                    }
                    as_op(18, 6, sl, as_op(18, 19, ib, 0));
                    as_op(18, 7, sl, 0);
                }
            }
            side = side + 1;
        }
    }
    let changed = 1;
    while (changed == 1) {
        changed = 0;
        let nlen = as_op(18, 13, idx, 0);
        let wi = 1;
        while (wi <= nlen) {
            let pt = as_op(18, 14, wi, 0);
            let drop = 0;
            if (as_op(17, 1, s, 0) == 1) {
                let cl = as_op(18, 11, pt, as_op(18, 4, s, 0));
                if (cl == -1 || (cl == 0 && as_op(17, 2, s, 0) == 1)) { drop = 1; }
                else {
                    if (cl == 0) { as_op(18, 7, s, 1); drop = 1; changed = 1; }
                }
            }
            if (drop == 0 && as_op(17, 1, s + 1, 0) == 1) {
                let ch = as_op(18, 11, pt, as_op(18, 4, s + 1, 0));
                if (ch == 1 || (ch == 0 && as_op(17, 2, s + 1, 0) == 1)) { drop = 1; }
                else {
                    if (ch == 0) { as_op(18, 7, s + 1, 1); drop = 1; changed = 1; }
                }
            }
            if (drop == 1) { nlen = as_op(18, 15, wi, 0); } else { wi = wi + 1; }
        }
        as_op(18, 16, idx, 0);
        if (changed == 1 && dom >= 1) {
            let side = 0;
            while (side <= 1) {
                let sl = s + side;
                if (as_op(17, 1, sl, 0) == 1 && as_op(17, 2, sl, 0) == 1) {
                    let bn2 = as_op(18, 10, as_op(18, 4, sl, 0), 0);
                    if (as_op(18, 12, bn2, 0) == 1) {
                        let stp = 1;
                        if (dom >= 2) { stp = 2; }
                        if (side == 1) { stp = 0 - stp; }
                        as_op(18, 6, sl, as_op(18, 19, mkadd(bn2, mknum(stp, 1)), 0));
                        as_op(18, 7, sl, 0);
                    }
                }
                side = side + 1;
            }
        }
    }
    if (as_op(17, 1, s, 0) == 1 && as_op(17, 1, s + 1, 0) == 1) {
        let cb = as_op(18, 11, as_op(18, 4, s, 0), as_op(18, 4, s + 1, 0));
        if (cb == 1 || (cb == 0 && (as_op(17, 2, s, 0) == 1 || as_op(17, 2, s + 1, 0) == 1))) {
            return as_op(13, 4, 0, 0);
        }
    }
    as_op(18, 9, idx, 0);
    return 1;
}

fn sl_as_add_bound(nm, bop) {
    let btxt = as_op(18, 20, 0, 0);
    let idx = as_op(18, 8, nm, 0);
    let s = 2 * idx - 1;
    if (bop == 1 || bop == 4 || bop == 0 || bop == 3) {
        let is_hi = 0;
        if (bop == 0 || bop == 3) { is_hi = 1; }
        let sl = s + is_hi;
        let st = 0;
        if (bop == 1 || bop == 0) { st = 1; }
        if (as_op(17, 1, sl, 0) == 0) {
            as_op(18, 5, sl, 1);
            as_op(18, 6, sl, btxt);
            as_op(18, 7, sl, st);
        } else {
            let c = as_op(18, 11, btxt, as_op(18, 4, sl, 0));
            if (c == 99) { return as_op(13, 3, 0, 0); }
            if ((is_hi == 0 && c == 1) || (is_hi == 1 && c == -1)) {
                as_op(18, 6, sl, btxt);
                as_op(18, 7, sl, st);
            } else {
                if (c == 0 && st == 1) { as_op(18, 7, sl, 1); }
            }
        }
        return sl_as_validate(idx);
    }
    if (bop == 2 || bop == 7) {
        if (sl_as_add_bound(nm, 4) == 0) { return 0; }
        if (sl_as_add_bound(nm, 3) == 0) { return 0; }
        let dom = as_op(18, 3, idx, 0);
        if (dom >= 1) {
            let bp = sp_op(14, as_op(18, 10, btxt, 0), 4, 0);
            if (bp == 0 || (dom == 2 && bp != 2) || (dom == 3 && bp != 3)) {
                return as_op(13, 4, 0, 0);
            }
        }
        return 1;
    }
    if (bop == 5) {
        let nlen = as_op(18, 13, idx, 0);
        let dup = 0;
        let k = 1;
        while (k <= nlen && dup == 0) {
            if (as_op(18, 11, as_op(18, 14, k, 0), btxt) == 0) { dup = 1; }
            k = k + 1;
        }
        if (dup == 0) { as_op(18, 17, idx, btxt); }
    }
    return sl_as_validate(idx);
}

fn sl_as_list_node() {
    list_begin();
    let cnt = as_op(18, 1, 0, 0);
    let i = 1;
    while (i <= cnt) {
        let vn = mkvar(as_op(18, 2, i, 0));
        let s = 2 * i - 1;
        let dom = as_op(18, 3, i, 0);
        let bh_lo = as_op(17, 1, s, 0);
        let bh_hi = as_op(17, 1, s + 1, 0);
        let nlen = as_op(18, 13, i, 0);
        if (dom >= 1) {
            list_add(as_op(18, 18, dom, vn));
        } else {
            if (bh_lo == 0 && bh_hi == 0 && nlen == 0) {
                list_add(as_op(18, 18, 0, vn));
            }
        }
        if (bh_lo == 1 && bh_hi == 1) {
            let lnode = as_op(18, 10, as_op(18, 4, s, 0), 0);
            let hnode = as_op(18, 10, as_op(18, 4, s + 1, 0), 0);
            let bs_lo = as_op(17, 2, s, 0);
            let bs_hi = as_op(17, 2, s + 1, 0);
            if (bs_lo == 0 && bs_hi == 0 && as_op(4, lnode, hnode, 0) == 0) {
                list_add(as_op(11, vn, lnode, 2));
            } else {
                let c1 = as_op(11, lnode, vn, 3 - 3 * bs_lo);
                let c2 = as_op(11, vn, hnode, 3 - 3 * bs_hi);
                list_add(as_op(11, c1, c2, 6));
            }
        } else {
            if (bh_lo == 1) {
                list_add(as_op(11, vn, as_op(18, 10, as_op(18, 4, s, 0), 0), 4 - 3 * as_op(17, 2, s, 0)));
            } else {
                if (bh_hi == 1) {
                    list_add(as_op(11, vn, as_op(18, 10, as_op(18, 4, s + 1, 0), 0), 3 - 3 * as_op(17, 2, s + 1, 0)));
                }
            }
        }
        if (nlen > 0) {
            let k = 1;
            while (k <= nlen) {
                list_add(as_op(11, vn, as_op(18, 10, as_op(18, 14, k, 0), 0), 5));
                k = k + 1;
            }
        }
        i = i + 1;
    }
    return list_end();
}

fn ineq_main(op, a, vname) {
    if (op == 2) { return sl_as_validate(a); }
    if (op == 3) { return sl_as_list_node(); }
    if (op == 4) { return sl_as_add_bound(a, vname); }
    let m = as_op(12, 1, 0, 0);
    if (m <= 0) {
        list_begin();
        return list_end();
    }
    let f_acc = sl_iq_solve_node(as_op(12, 2, 1, 0), vname, 0);
    if (f_acc == 0) { return 0; }
    let i = 2;
    while (i <= m) {
        let f_cur = sl_iq_solve_node(as_op(12, 2, i, 0), vname, 0);
        if (f_cur == 0) { return 0; }
        let f_inter = sl_iq_intersect(f_acc, f_cur);
        as_op(1, 8, f_acc, f_inter);
        i = i + 1;
    }
    let cnt = as_op(1, 3, f_acc, 0);
    list_begin();
    let k = 1;
    while (k <= cnt) {
        list_add(sl_iq_seg_ast(vname, as_op(2, f_acc, k, 1), as_op(2, f_acc, k, 2), as_op(2, f_acc, k, 3), as_op(2, f_acc, k, 4), as_op(2, f_acc, k, 5), as_op(2, f_acc, k, 6)));
        k = k + 1;
    }
    let out = list_end();
    as_op(1, 2, 0, 0);
    return out;
}
