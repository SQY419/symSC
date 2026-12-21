# Real inequality and inequality-system solver for symSC (Task 4).
# Polynomial, rational (pole-excluding), piecewise abs(...), and systems.

native as_op(op, a, b, c);
native sp_op(op, a, b, c);
native la_op(op, a, b, c);
native risch_op(op, a, b, c);
native alg_op(op, a, b, c);
native cs_op(op, a, b, c);
native sx_op(op, a, b, c);
native sys_nl_op(op, a, b, c);
native is_zero_strong(e);
native nt_node(s);
native nt_add(a, b);
native nt_mul(a, b);
native nt_div(a, b);
native nt_cmp(a, b);
native nt_len(s);
native const_pi();
native nt_sub(a, b);
native nt_modmul(a, b, m);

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

fn sl_iq_pick_pt(mode, a, b) {
    if (mode == 1 && nk(a) == K_ROOTOF) {
        let m1 = ro_mark();
        let pz1 = nt_modmul(na(a), 0, -14);
        let mt1 = sl_ro_sturm_build(pz1);
        let vi1 = sl_ro_sturm_var_inf(mt1, -1);
        let bnd1 = sl_ro_bound_pow2(mt1, vi1, nden(a));
        let pt1 = nt_modmul(nt_sub("0", bnd1), "1", -18);
        ro_rel(m1);
        return pt1;
    }
    if (mode == 3 && nk(a) == K_ROOTOF) {
        let m3 = ro_mark();
        let pz3 = nt_modmul(na(a), 0, -14);
        let mt3 = sl_ro_sturm_build(pz3);
        let vi3 = sl_ro_sturm_var_inf(mt3, -1);
        let bnd3 = sl_ro_bound_pow2(mt3, vi3, nden(a));
        let pt3 = nt_modmul(bnd3, "1", -18);
        ro_rel(m3);
        return pt3;
    }
    if (mode == 2 && (nk(a) == K_ROOTOF || nk(b) == K_ROOTOF)) {
        let m2 = ro_mark();
        if (nk(a) == K_ROOTOF) {
            let pza = nt_modmul(na(a), 0, -14);
            let mta = sl_ro_sturm_build(pza);
            let via = sl_ro_sturm_var_inf(mta, -1);
            let bnda = sl_ro_bound_pow2(mta, via, nden(a));
            let lna = nt_sub("0", bnda);
            let una = bnda;
            let dena = "1";
            let ka = nnum(a);
            let st = 0;
            while (st < 600) {
                let mna = nt_add(lna, una);
                lna = nt_mul("2", lna);
                una = nt_mul("2", una);
                dena = nt_mul("2", dena);
                if (sl_ro_count_le(mta, via, mna, dena) >= ka) {
                    una = mna;
                } else {
                    lna = mna;
                }
                let cand = nt_modmul(una, dena, -18);
                let c_lt = sl_mk_cmp(cand, b, 0);
                if (c_lt != 0 && nk(c_lt) == K_BOOL && nnum(c_lt) == 1) {
                    ro_rel(m2);
                    return cand;
                }
                st = st + 1;
            }
        } else {
            let pzb = nt_modmul(na(b), 0, -14);
            let mtb = sl_ro_sturm_build(pzb);
            let vib = sl_ro_sturm_var_inf(mtb, -1);
            let bndb = sl_ro_bound_pow2(mtb, vib, nden(b));
            let lnb = nt_sub("0", bndb);
            let unb = bndb;
            let denb = "1";
            let kb = nnum(b);
            let st2 = 0;
            while (st2 < 600) {
                let mnb = nt_add(lnb, unb);
                lnb = nt_mul("2", lnb);
                unb = nt_mul("2", unb);
                denb = nt_mul("2", denb);
                if (sl_ro_count_le(mtb, vib, mnb, denb) >= kb) {
                    unb = mnb;
                } else {
                    lnb = mnb;
                }
                let cand2 = nt_modmul(lnb, denb, -18);
                let c_gt = sl_mk_cmp(a, cand2, 0);
                if (c_gt != 0 && nk(c_gt) == K_BOOL && nnum(c_gt) == 1) {
                    ro_rel(m2);
                    return cand2;
                }
                st2 = st2 + 1;
            }
        }
        ro_rel(m2);
    }
    return as_op(6, mode, a, b);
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

    if (as_op(10, diff, vname, 1) == 0) {
        return as_op(13, 1, 0, 0);
    }
    let num = as_op(9, diff, vname, 0);
    let den = as_op(9, diff, vname, 1);
    if (is_zero_strong(den) == 1) {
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
    as_op(5, 2, r_num, 1);
    as_op(5, 2, r_den, 2);
    if (as_op(5, 7, 0, 0) == 1) {
        return as_op(13, 1, 0, 0);
    }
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
    # Copy sorted critical points and tags into temporary K.Lists so recursive calls cannot clobber iq_roots
    list_begin();
    let idx = 1;
    while (idx <= k) {
        list_add(as_op(5, 4, idx, 0));
        idx = idx + 1;
    }
    let pts = list_end();
    list_begin();
    idx = 1;
    while (idx <= k) {
        list_add(mknum(as_op(5, 6, idx, 0), 1));
        idx = idx + 1;
    }
    let ptags = list_end();

    let r1 = sys_list_at(pts, 1);
    let tp_lo = sl_iq_pick_pt(1, r1, 0);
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
        let tag_j = nnum(sys_list_at(ptags, j));
        let sg_pt = 99;
        if (tag_j == 1) {
            if (as_op(7, den, vname, 0 - rj) == 1) {
                sg_pt = 0;
            }
        }
        if (sg_pt != 99 && sl_iq_sign_matches(sg_pt, op) == 1) {
            sl_iq_append_merged(fout, 1, rj, 0, 1, rj, 0);
        }
        if (j < k) {
            let rnext = sys_list_at(pts, j + 1);
            let tp_mid = sl_iq_pick_pt(2, rj, rnext);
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
    let tp_hi = sl_iq_pick_pt(3, rk, 0);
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
                    let bp = sl_as_parity(ib);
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
        if (cb == 0 && dom >= 1) {
            let bp0 = sl_as_parity(as_op(18, 10, as_op(18, 4, s, 0), 0));
            if (bp0 == 0 || (dom == 2 && bp0 != 2) || (dom == 3 && bp0 != 3)) {
                return as_op(13, 4, 0, 0);
            }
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
        as_op(18, 21, idx, 0);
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
            let bp = sl_as_parity(as_op(18, 10, btxt, 0));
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

fn sl_as_list_node(only_idx) {
    list_begin();
    let cnt = as_op(18, 1, 0, 0);
    let i = 1;
    if (only_idx > 0) {
        i = only_idx;
        if (only_idx < cnt) { cnt = only_idx; }
    }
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
            if (dom == 0 && bh_lo == 0 && bh_hi == 0) {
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

fn sl_ast_unwrap(n, mode, depth) {
    if (n == 0 || sp_op(16, 0, 0, 0) == 1) { return 0; }
    let k = nk(n);
    if (mode == 1 && k == K_UNKNOWN && ntxt(n) == "hold") {
        if (depth > 64) { return sp_op(16, 6, 0, 0); }
        let un = sp_op(16, 1, n, 0);
        if (un == 0 || sp_op(16, 0, 0, 0) == 1) { return 0; }
        return sl_ast_unwrap(un, 1, depth + 1);
    }
    if (mode == 2 && k == K_APPROX) {
        return sp_op(16, 2, n, 0);
    }
    if (k == K_ADD || k == K_MUL || k == K_CMP || k == K_POWE || k == K_PSI) {
        let va = sl_ast_unwrap(na(n), mode, depth);
        if (sp_op(16, 0, 0, 0) == 1) { return 0; }
        let vb = sl_ast_unwrap(nb(n), mode, depth);
        if (sp_op(16, 0, 0, 0) == 1) { return 0; }
        if (va == na(n) && vb == nb(n)) { return n; }
        if (k == K_ADD) { return mkadd(va, vb); }
        if (k == K_MUL) { return mkmul(va, vb); }
        as_op(3, 0, vb, 0);
        return sp_op(16, 4, n, va);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN || k == K_APPROX || k == K_SGN) {
        let vc = sl_ast_unwrap(na(n), mode, depth);
        if (sp_op(16, 0, 0, 0) == 1) { return 0; }
        if (vc == na(n)) { return n; }
        return sp_op(16, 3, n, vc);
    }
    if (k == K_VEC || k == K_LIST) {
        let cnt = la_op(15, 4, n, 0);
        sp_op(16, 5, n, 0);
        let chg = 0;
        let i = 1;
        while (i <= cnt) {
            let ei = la_op(15, 5, n, i);
            let vi = sl_ast_unwrap(ei, mode, depth);
            if (sp_op(16, 0, 0, 0) == 1) { sp_op(16, 7, 0, 0); return 0; }
            if (vi != ei) { chg = 1; }
            la_op(15, 2, vi, 0);
            i = i + 1;
        }
        if (chg == 0) { sp_op(16, 7, 0, 0); return n; }
        return la_op(15, 3, 0, 0);
    }
    return n;
}

fn sl_simp_cmp(n) {
    if (nk(n) != K_CMP) { return la_op(8, n, 0, 0); }
    let op = nnum(n);
    if (op == 6) {
        let ca = sl_simp_cmp(na(n));
        let cb = sl_simp_cmp(nb(n));
        if (nk(ca) == K_BOOL && nnum(ca) == 0) { return ca; }
        if (nk(cb) == K_BOOL && nnum(cb) == 0) { return cb; }
        if (nk(ca) == K_BOOL && nnum(ca) == 1) { return cb; }
        if (nk(cb) == K_BOOL && nnum(cb) == 1) { return ca; }
        return as_op(11, ca, cb, 6);
    }
    let sa = la_op(8, na(n), 0, 0);
    let sb = la_op(8, nb(n), 0, 0);
    as_op(3, 0, sb, 0);
    return sp_op(16, 8, sa, op);
}

fn sl_defint_pole_div(f, F, vname, rv, lfin, hfin, lo, hi) {
    sp_op(17, 3, 1, vname);
    sp_op(17, 8, 0, lo);
    sp_op(17, 8, 1, hi);
    sp_op(17, 8, 2, lfin);
    sp_op(17, 8, 3, hfin);
    if (alg_main(24, f, F, rv) == 1) { return 1; }
    return 0;
}

fn sl_defint_check_poles(f, F, vname, lo_fin, hi_fin, alo, ahi) {
    let lo_v = alo;
    let hi_v = ahi;
    let lfin = lo_fin;
    let hfin = hi_fin;
    if (lfin == 1 && hfin == 1 && lo_v > hi_v) {
        lo_v = ahi;
        hi_v = alo;
    }
    let eps = 1 / 100000000000;
    sp_op(17, 3, 1, vname);
    let total_c = sp_op(17, 5, 0, 0);
    let ci = 1;
    while (ci <= total_c) {
        let roots = sp_op(17, 5, ci, 0);
        if (roots != 0 && nk(roots) == K_LIST) {
            let rcnt = la_op(15, 4, roots, 0);
            let ri = 1;
            while (ri <= rcnt) {
                let rnode = la_op(15, 5, roots, ri);
                if (sp_op(17, 7, rnode, 999999) == 1 && lfin == 1 && hfin == 1) {
                    let kchk = -8;
                    while (kchk <= 8) {
                        as_op(3, 0, 0, 0);
                        let ks = sp_op(17, 7, rnode, kchk);
                        let rv = sp_op(17, 2, ks, 0);
                        if (sp_op(17, 3, 0, 0) == 1 && rv > lo_v + eps && rv < hi_v - eps) {
                            if (sl_defint_pole_div(f, F, vname, rv, lfin, hfin, lo_v, hi_v) == 1) { return 0; }
                        }
                        kchk = kchk + 1;
                    }
                } else {
                    let rv2 = sp_op(17, 2, rnode, 0);
                    if (sp_op(17, 3, 0, 0) == 1) {
                        if ((lfin == 0 || rv2 > lo_v + eps) && (hfin == 0 || rv2 < hi_v - eps)) {
                            if (lfin == 0 || hfin == 0) { return 0; }
                            if (sl_defint_pole_div(f, F, vname, rv2, lfin, hfin, lo_v, hi_v) == 1) { return 0; }
                        }
                    }
                }
                ri = ri + 1;
            }
        }
        ci = ci + 1;
    }
    if (sp_op(17, 5, -1, 0) == 1 && (lfin == 0 || hfin == 0)) { return 0; }
    if (lfin == 1 && hfin == 1) {
        sp_op(17, 3, 1, vname);
        if (alg_main(26, 0, lo_v, hi_v) == 0) { return 0; }
    }
    return 1;
}

fn sl_defint_collect_splits(vname, glo, ghi) {
    sp_op(17, 9, 0, 0);
    sp_op(17, 3, 1, vname);
    let total_c = sp_op(17, 5, 0, 0);
    let eps9 = 1 / 1000000000;
    let ci = 1;
    while (ci <= total_c) {
        let roots = sp_op(17, 5, ci, 1);
        if (roots != 0 && nk(roots) == K_LIST) {
            let rcnt = la_op(15, 4, roots, 0);
            let ri = 1;
            while (ri <= rcnt) {
                let rnode = la_op(15, 5, roots, ri);
                if (sp_op(17, 7, rnode, 999999) == 1) {
                    as_op(3, 0, 0, 0);
                    let ks0 = sp_op(17, 7, rnode, 0);
                    let rv0 = sp_op(17, 2, ks0, 0);
                    let ok0 = sp_op(17, 3, 0, 0);
                    as_op(3, 0, 0, 0);
                    let ks1 = sp_op(17, 7, rnode, 1);
                    let rv1 = sp_op(17, 2, ks1, 0);
                    let ok1 = sp_op(17, 3, 0, 0);
                    let kmin = -8;
                    let kmax = 8;
                    let stp = rv1 - rv0;
                    let astp = stp;
                    if (astp < 0) { astp = 0 - astp; }
                    if (ok0 == 1 && ok1 == 1 && astp > eps9) {
                        let ka = sp_op(17, 13, (glo - rv0) / stp, 0);
                        let kb = sp_op(17, 13, (ghi - rv0) / stp, 0);
                        if (ka <= kb) { kmin = ka - 1; kmax = kb + 1; }
                        else { kmin = kb - 1; kmax = ka + 1; }
                        if (kmax - kmin > 16) { return 0; }
                    }
                    let kchk = kmin;
                    while (kchk <= kmax) {
                        as_op(3, 0, 1, 0);
                        let ks = sp_op(17, 7, rnode, kchk);
                        if (ks != 0) {
                            let rv = sp_op(17, 2, ks, 0);
                            if (sp_op(17, 3, 0, 0) == 1) {
                                sp_op(17, 8, 0, glo);
                                sp_op(17, 8, 1, ghi);
                                if (sp_op(17, 9, ks, rv) > 8) { return 0; }
                            }
                        }
                        kchk = kchk + 1;
                    }
                } else {
                    let rv2 = sp_op(17, 2, rnode, 0);
                    if (sp_op(17, 3, 0, 0) == 1) {
                        sp_op(17, 8, 0, glo);
                        sp_op(17, 8, 1, ghi);
                        if (sp_op(17, 9, rnode, rv2) > 8) { return 0; }
                    }
                }
                ri = ri + 1;
            }
        }
        ci = ci + 1;
    }
    if (sp_op(17, 9, -3, 0) > 0) { return 1; }
    return 0;
}

fn sl_defint_eval_at(F, vname, bnode, dir) {
    if (bnode != 0 && nk(bnode) == K_INF) {
        sp_op(17, 3, 1, vname);
        let lr = sp_op(17, 10, F, nnum(bnode));
        if (lr != 0 && laplace_main(15, lr, 4, 1) == 0) { return lr; }
        return 0;
    }
    let bv = sp_op(17, 2, bnode, 0);
    let b_num = sp_op(17, 3, 0, 0);
    let f_only = laplace_main(15, F, 2, vname);
    let can_sub = 0;
    if (laplace_main(15, F, 6, 0) == 0) { can_sub = 1; }
    sp_op(17, 3, 1, vname);
    if (can_sub == 1 && b_num == 1 && f_only == 1) {
        if (sp_op(17, 4, F, bv) == 0) { can_sub = 0; }
    }
    if (can_sub == 1) {
        let r = sp_op(17, 11, F, bnode);
        if (r != 0) {
            if (b_num == 1 && laplace_main(15, r, 2, vname) == 1) {
                sp_op(17, 3, 1, vname);
                if (sp_op(17, 4, r, 0) == 0) { r = 0; }
            }
            if (r != 0 && laplace_main(15, r, 4, 0) == 0) { return r; }
        }
    }
    if (dir != 0) {
        let lop = 18;
        if (dir < 0) { lop = 19; }
        as_op(3, 0, F, 0);
        sp_op(17, 3, 1, vname);
        let lr2 = sp_op(17, 15, lop, bnode);
        if (lr2 != 0 && laplace_main(15, lr2, 4, 1) == 0) {
            let ok2 = 1;
            if (b_num == 1 && nk(lr2) != K_INF && nk(lr2) != K_UN && laplace_main(15, lr2, 2, vname) == 1) {
                sp_op(17, 3, 1, vname);
                if (sp_op(17, 4, lr2, 0) == 0) { ok2 = 0; }
            }
            if (ok2 == 1) { return lr2; }
        }
    }
    return 0;
}

fn sl_defint_subiv(f, F, vname, lo_n, hi_n, lo_v, hi_v) {
    if (sl_defint_check_poles(f, F, vname, 1, 1, lo_v, hi_v) == 0) { return 0; }
    sp_op(17, 3, 1, vname);
    if (alg_main(25, f, lo_v, hi_v) == 0) { return 0; }
    let si = 1;
    let span = hi_v - lo_v;
    sp_op(17, 3, 1, vname);
    while (si <= 32) {
        if (sp_op(17, 4, F, lo_v + span * ((si - 37 / 100) / 32)) == 0) { return 0; }
        si = si + 1;
    }
    let fa = sl_defint_eval_at(F, vname, lo_n, 1);
    if (fa == 0) { return 0; }
    let fb = sl_defint_eval_at(F, vname, hi_n, -1);
    if (fb == 0) { return 0; }
    let sub = sp_op(17, 12, mkadd(fb, mkneg(fa)), 1);
    if (sub == 0 || laplace_main(15, sub, 4, 1) == 1) { return 0; }
    return sub;
}

fn sl_defint_run(f, vname) {
    let an = sp_op(17, 1, 0, 0);
    let bn = sp_op(17, 1, 1, 0);
    let lo_inf = 0; let lo_ninf = 0;
    if (an != 0 && nk(an) == K_INF) {
        if (nnum(an) < 0) { lo_ninf = 1; } else { lo_inf = 1; }
    }
    let hi_inf = 0; let hi_ninf = 0;
    if (bn != 0 && nk(bn) == K_INF) {
        if (nnum(bn) < 0) { hi_ninf = 1; } else { hi_inf = 1; }
    }
    let lo_is_inf = 0;
    if (lo_inf == 1 || lo_ninf == 1) { lo_is_inf = 1; }
    let hi_is_inf = 0;
    if (hi_inf == 1 || hi_ninf == 1) { hi_is_inf = 1; }
    let alo = 0; let lo_fin = 0;
    if (lo_is_inf == 0) {
        alo = sp_op(17, 2, an, 0);
        lo_fin = sp_op(17, 3, 0, 0);
    }
    let ahi = 0; let hi_fin = 0;
    if (hi_is_inf == 0) {
        ahi = sp_op(17, 2, bn, 0);
        hi_fin = sp_op(17, 3, 0, 0);
    }
    let f_only = laplace_main(15, f, 2, vname);
    if (lo_is_inf == 0 && hi_is_inf == 0) {
        if (lo_fin == 1 && hi_fin == 1 && alo == ahi && f_only == 1) {
            sp_op(17, 3, 1, vname);
            if (sp_op(17, 4, f, alo) == 1) { return mknum(0, 1); }
            return 0;
        }
        if (laplace_main(16, f, 0, 0) == 1) {
            if (sp_op(17, 3, 3, 0) == 1) { return mknum(0, 1); }
            let sum_ab = la_op(8, mkadd(an, bn), 0, 0);
            sp_op(17, 6, 0, 0);
            if (sum_ab != 0 && laplace_main(17, f, vname, sum_ab) == 1) { return mknum(0, 1); }
        }
    }
    let F = sp_op(17, 14, f, vname);
    if (F < 0) { return 0; }
    if (F == 0) {
        if (lo_fin == 1 && hi_fin == 1 && alo != ahi && f_only == 1) {
            let sum_ab2 = la_op(8, mkadd(an, bn), 0, 0);
            sp_op(17, 6, 0, 0);
            if (sum_ab2 != 0 && laplace_main(17, f, vname, sum_ab2) == 1) {
                let glo0 = alo; let ghi0 = ahi; let gan0 = an; let gbn0 = bn;
                if (glo0 > ghi0) { glo0 = ahi; ghi0 = alo; gan0 = bn; gbn0 = an; }
                as_op(3, 0, f, 0);
                sp_op(17, 6, 1, 0);
                sp_op(17, 3, 1, vname);
                if (sl_defint_check_poles(f, f, vname, 1, 1, glo0, ghi0) == 1 && alg_main(25, f, glo0, ghi0) == 1) {
                    sp_op(17, 3, 1, vname);
                    if (sp_op(17, 4, f, (glo0 + ghi0) / 2) == 1) {
                        let ok_lo = sp_op(17, 4, f, glo0);
                        if (ok_lo == 0) {
                            as_op(3, 0, f, 0);
                            sp_op(17, 3, 1, vname);
                            ok_lo = sp_op(17, 15, 20, gan0);
                        }
                        let ok_hi = 0;
                        if (ok_lo == 1) {
                            sp_op(17, 3, 1, vname);
                            ok_hi = sp_op(17, 4, f, ghi0);
                            if (ok_hi == 0) {
                                as_op(3, 0, f, 0);
                                sp_op(17, 3, 1, vname);
                                ok_hi = sp_op(17, 15, 21, gbn0);
                            }
                        }
                        if (ok_lo == 1 && ok_hi == 1) { return mknum(0, 1); }
                    }
                }
            }
        }
        return 0;
    }
    F = sp_op(17, 12, F, 0);
    as_op(3, 0, f, 0);
    sp_op(17, 6, 1, F);
    if (lo_fin == 1 && hi_fin == 1 && f_only == 1) {
        let glo = alo; let ghi = ahi; let g_an = an; let g_bn = bn; let flip = 0;
        if (glo > ghi) { glo = ahi; ghi = alo; g_an = bn; g_bn = an; flip = 1; }
        let r_one = sl_defint_subiv(f, F, vname, g_an, g_bn, glo, ghi);
        if (r_one != 0) {
            if (flip == 1) { r_one = mkneg(r_one); }
            return r_one;
        }
        if (sp_op(17, 5, -2, 0) == 1 && sl_defint_collect_splits(vname, glo, ghi) == 1) {
            let m = sp_op(17, 9, -3, 0);
            let j = 0;
            let total = 0;
            let all_ok = 1;
            while (j <= m && all_ok == 1) {
                let cur_n = g_an; let cur_v = glo;
                if (j > 0) { cur_n = sp_op(17, 9, -1, j); cur_v = sp_op(17, 9, -2, j); }
                let nxt_n = g_bn; let nxt_v = ghi;
                if (j < m) { nxt_n = sp_op(17, 9, -1, j + 1); nxt_v = sp_op(17, 9, -2, j + 1); }
                let sub = sl_defint_subiv(f, F, vname, cur_n, nxt_n, cur_v, nxt_v);
                if (sub == 0) { all_ok = 0; }
                else {
                    if (j == 0) { total = sub; } else { total = mkadd(total, sub); }
                }
                j = j + 1;
            }
            if (all_ok == 1 && total != 0) {
                total = sp_op(17, 12, total, 1);
                if (total != 0 && laplace_main(15, total, 4, 1) == 0) {
                    if (flip == 1) { total = mkneg(total); }
                    return total;
                }
            }
        }
        return 0;
    }
    if (sp_op(17, 5, -2, 0) == 1) {
        if (f_only == 0) { return 0; }
        if ((lo_fin == 0 && lo_is_inf == 0) || (hi_fin == 0 && hi_is_inf == 0)) { return 0; }
        let p_lfin = lo_fin; let p_hfin = hi_fin;
        if (lo_ninf == 1) { p_lfin = 0; }
        if (hi_ninf == 1) { p_hfin = 0; }
        if (sl_defint_check_poles(f, F, vname, p_lfin, p_hfin, alo, ahi) == 0) { return 0; }
    }
    if (f_only == 1 && (lo_is_inf == 1 || hi_is_inf == 1)) {
        if (lo_inf == 1 && hi_inf == 1) { return 0; }
        if (lo_ninf == 1 && hi_ninf == 1) { return 0; }
        let tp = 37 / 100;
        let dlt = 137 / 100;
        if (lo_fin == 1 && hi_inf == 1) { tp = alo + dlt; }
        else {
            if (lo_fin == 1 && hi_ninf == 1) { tp = alo - dlt; }
            else {
                if (hi_fin == 1 && lo_ninf == 1) { tp = ahi - dlt; }
                else {
                    if (hi_fin == 1 && lo_inf == 1) { tp = ahi + dlt; }
                }
            }
        }
        sp_op(17, 3, 1, vname);
        if (sp_op(17, 4, f, tp) == 0 || sp_op(17, 4, F, tp) == 0) { return 0; }
    }
    let dir_a = 0; let dir_b = 0;
    if (lo_is_inf == 0 && hi_inf == 1) { dir_a = 1; }
    else {
        if (lo_is_inf == 0 && hi_ninf == 1) { dir_a = -1; }
        else {
            if (lo_ninf == 1 && hi_is_inf == 0) { dir_b = -1; }
            else {
                if (lo_inf == 1 && hi_is_inf == 0) { dir_b = 1; }
                else {
                    if (lo_is_inf == 0 && hi_is_inf == 0) {
                        let cmp_ab = as_op(4, an, bn, 0);
                        if (cmp_ab == -1) { dir_a = 1; dir_b = -1; }
                        else { if (cmp_ab == 1) { dir_a = -1; dir_b = 1; } }
                    }
                }
            }
        }
    }
    let fa2 = sl_defint_eval_at(F, vname, an, dir_a);
    if (fa2 == 0) { return 0; }
    let fb2 = sl_defint_eval_at(F, vname, bn, dir_b);
    if (fb2 == 0) { return 0; }
    let out_r = sp_op(17, 12, mkadd(fb2, mkneg(fa2)), 1);
    if (sp_op(16, 0, 0, 0) == 1 || out_r == 0 || laplace_main(15, out_r, 4, 1) == 1) { return 0; }
    return out_r;
}

fn sl_apint_run(f, vname) {
    let flip = 1;
    let ia = 3; let ib = 4;
    let asg = sp_op(18, 1, 3, 0);
    let bsg = sp_op(18, 1, 4, 0);
    if ((asg == 1 && bsg == -1) || (asg == 1 && bsg == 0) || (asg == 0 && bsg == -1)) {
        ia = 4; ib = 3; flip = -1;
        let tsg = asg; asg = bsg; bsg = tsg;
    }
    let gk_mode = 0; let lo = 0; let hi = 0;
    if (asg == -1 && bsg == 1) { gk_mode = 1; }
    else {
        if (asg == 0 && bsg == 1) {
            lo = sp_op(18, 2, ia, 0);
            if (sp_op(17, 3, 0, 0) == 1) { gk_mode = 2; }
        } else {
            if (bsg == 0 && asg == -1) {
                hi = sp_op(18, 2, ib, 0);
                if (sp_op(17, 3, 0, 0) == 1) { gk_mode = 3; }
            } else {
                if (asg == 0 && bsg == 0) {
                    lo = sp_op(18, 2, ia, 0);
                    if (sp_op(17, 3, 0, 0) == 1) {
                        hi = sp_op(18, 2, ib, 0);
                        if (sp_op(17, 3, 0, 0) == 1) {
                            if (lo > hi) { let tv = lo; lo = hi; hi = tv; flip = 0 - flip; }
                            gk_mode = 4;
                        }
                    }
                }
            }
        }
    }
    let val = 0; let ok = 0;
    if (gk_mode > 0) {
        sp_op(17, 8, 0, lo);
        sp_op(17, 8, 1, hi);
        as_op(3, 0, gk_mode, 0);
        val = sp_op(18, 3, f, vname);
        ok = sp_op(17, 3, 0, 0);
    }
    if (ok == 1) {
        val = val * flip;
    } else {
        let r = sp_op(18, 4, f, vname);
        if (r != 0) {
            if (nk(r) == K_INF || nk(r) == K_UN) {
                return sp_op(18, 5, 1, r);
            }
            val = sp_op(17, 2, r, 0);
            ok = sp_op(17, 3, 0, 0);
        }
    }
    if (ok == 1) {
        if (sp_op(18, 5, 2, val) == 1) { return 1; }
    }
    return sp_op(18, 5, 3, vname);
}

fn sl_gcd_lcm(r1, r2, is_lcm) {
    if (iszero(r1) == 1 || iszero(r2) == 1) {
        if (is_lcm == 1 || (iszero(r1) == 1 && iszero(r2) == 1)) { return mknum(0, 1); }
        let nz = r1;
        if (iszero(r1) == 1) { nz = r2; }
        if (sp_op(18, 6, nz, 0) == 1) { return sp_op(18, 7, nz, 0); }
        let nzk = nk(nz);
        if (nzk == K_NUM || nzk == K_FLOAT || nzk == K_BIGFLOAT) { return alg_op(1, K_ABS, nz, 0); }
        as_op(3, 0, nz, 0);
        let bz = sp_op(18, 11, nz, 0);
        if (bz > 0) { return bz; }
        let mn0 = sp_op(18, 8, nz, 0);
        if (mn0 != 0) { return mn0; }
        if (sign(nz) == -1) { return mkneg(nz); }
        return nz;
    }
    if (sp_op(18, 6, r1, 0) == 1 && sp_op(18, 6, r2, 0) == 1) {
        as_op(3, 0, r2, 0);
        return sp_op(18, 7, r1, 1 + is_lcm);
    }
    if (sp_op(18, 9, r1, r2) > 2) {
        if (is_lcm == 0) {
            as_op(3, 0, r2, 0);
            let gx = sp_op(18, 10, r1, 0);
            if (sp_op(16, 0, 0, 0) == 1 || gx == 0) {
                if (sp_op(16, 0, 0, 0) == 0) { sp_op(18, 12, 1, 0); }
                return 0;
            }
            return gx;
        }
        as_op(3, 0, r2, 0);
        let ml = sp_op(18, 10, r1, 1);
        if (ml > 0) { return ml; }
        if (ml < 0 || sp_op(16, 0, 0, 0) == 1) {
            if (sp_op(16, 0, 0, 0) == 0) { sp_op(18, 12, 4, 0); }
            return 0;
        }
        as_op(3, 0, r2, 0);
        let gx2 = sp_op(18, 10, r1, 0);
        if (sp_op(16, 0, 0, 0) == 0 && gx2 != 0) {
            let prod = sp_op(18, 13, sp_op(18, 13, mkmul(r1, r2), 3), 6);
            if (sp_op(16, 0, 0, 0) == 0 && prod != 0) {
                if (isone(gx2) == 1) {
                    let mn1 = sp_op(18, 8, prod, 0);
                    if (mn1 != 0) { return mn1; }
                    return prod;
                }
                as_op(3, 0, gx2, 0);
                let qd = sp_op(18, 10, prod, 2);
                if (qd != 0) {
                    let mn2 = sp_op(18, 8, qd, 0);
                    if (mn2 != 0) { return mn2; }
                    return qd;
                }
            }
        }
        as_op(3, 0, r2, 0);
        let nl = sp_op(18, 10, r1, 3);
        if (nl < 0) { return sp_op(18, 12, 5, 0); }
        return nl;
    }
    as_op(3, 0, r2, 0);
    let br = sp_op(18, 11, r1, is_lcm);
    if (br == -1) {
        if (is_lcm == 0) { return sp_op(18, 12, 2, 0); }
        return sp_op(18, 12, 6, 0);
    }
    if (br == -2) { return sp_op(18, 12, 3, 0); }
    if (br == -3) { return sp_op(18, 12, 7, 0); }
    return br;
}

fn sl_trigtrans(root, mode) {
    as_op(3, 0, mode, 0);
    let tr = sp_op(18, 13, root, 1);
    if (tr == 0) { return 0; }
    if (tr < 0) { return 0 - tr; }
    tr = sp_op(18, 13, tr, 2);
    if (mode == 1 || mode == 5 || mode == 7) {
        if (mode != 5) { tr = sp_op(18, 13, tr, 3); }
        if (mode == 1 || mode == 5 || sp_op(18, 13, tr, 4) == 1) {
            tr = sp_op(18, 13, tr, 5);
        }
    }
    tr = sp_op(18, 13, tr, 6);
    if (tr == 0) { return 0; }
    if (mode != 5) { tr = sp_op(17, 12, tr, 0); }
    return tr;
}

fn sl_limit_run(e, mode) {
    if (mode == 1) {
        e = sp_op(18, 14, 1, e);
        if (e == 0) { return 0; }
        mode = 2;
    }
    if (mode == 2) {
        let r = sp_op(18, 14, 2, e);
        if (r == 0) { r = sp_op(18, 14, 3, e); }
        if (r == 0 || nk(r) == K_INF) {
            let sr = sp_op(18, 14, 4, e);
            if (sr != 0) { r = sr; }
        }
        if (r == 0) { return sp_op(18, 14, 5, 0); }
        return r;
    }
    return sp_op(18, 14, 6, e);
}

fn sl_cmd_groebner(g_ac, packed) {
    let ord = sp_op(18, 15, g_ac, packed);
    if (ord == 0) { return 0; }
    if (ord > 0) {
        sp_op(18, 16, 1, 0);
    } else {
        ord = 0 - ord;
        if (sp_op(18, 16, 2, 0) == 0) { return 0; }
    }
    return sp_op(18, 16, 3, ord);
}

fn sl_rn_up_deriv(id) {
    let d = risch_op(10, id, -1, 0);
    if (d <= 0) { return risch_op(26, 2, 1, 0); }
    let r = risch_op(26, 2, d, 0);
    let i = 1;
    while (i <= d) {
        if (risch_op(37, 5, id, i) == 0) {
            risch_op(37, 2, r, i - 1);
        } else {
            risch_op(37, 1, r, i - 1);
        }
        i = i + 1;
    }
    risch_op(26, 4, r, 0);
    return r;
}

fn sl_rn_up_add(a, b) {
    let da = risch_op(10, a, -1, 0);
    let db = risch_op(10, b, -1, 0);
    let md = da;
    if (db > md) { md = db; }
    let r = risch_op(26, 2, md + 1, 0);
    let sa = risch_op(37, 4, 0, 1);
    let sb = risch_op(37, 4, 0, 2);
    let i = 0;
    while (i <= md) {
        let an = 0; let ad = 1; let bn = 0; let bd = 1;
        risch_op(37, 4, i, 0);
        if (i <= da) { an = risch_op(37, 3, a, 0) * sa; ad = risch_op(37, 3, a, 1); }
        if (i <= db) { bn = risch_op(37, 3, b, 0) * sb; bd = risch_op(37, 3, b, 1); }
        risch_op(37, 7, ad, bd);
        if (risch_op(37, 6, an, bn) == 0) { risch_op(37, 2, r, i); }
        else { risch_op(37, 1, r, i); }
        i = i + 1;
    }
    risch_op(26, 4, r, 0);
    return r;
}

fn sl_rn_up_mul(a, b) {
    if (risch_op(10, a, -2, 0) == 1 || risch_op(10, b, -2, 0) == 1) {
        return risch_op(26, 2, 1, 0);
    }
    let da = risch_op(10, a, -1, 0);
    let db = risch_op(10, b, -1, 0);
    let r = risch_op(26, 2, da + db + 1, 0);
    let i = 0;
    while (i <= da) {
        risch_op(37, 4, i, 0);
        if (risch_op(37, 3, a, 0) != 0) {
            let j = 0;
            while (j <= db) {
                risch_op(37, 4, j, 0);
                if (risch_op(37, 3, b, 0) != 0) {
                    risch_op(37, 4, i, 0);
                    risch_op(37, 9, r, j);
                    risch_op(37, 8, a, b);
                }
                j = j + 1;
            }
        }
        i = i + 1;
    }
    risch_op(26, 4, r, 0);
    return r;
}

fn sl_rn_save_hs(h_id, s_id) {
    risch_op(37, 10, 1, 0);
    let dh = risch_op(10, h_id, -1, 0);
    let i = 0;
    while (i <= dh) {
        risch_op(37, 4, i, 0);
        risch_op(37, 10, 2, h_id);
        i = i + 1;
    }
    let ds = risch_op(10, s_id, -1, 0);
    i = 0;
    while (i <= ds) {
        risch_op(37, 4, i, 0);
        risch_op(37, 10, 3, s_id);
        i = i + 1;
    }
    return 1;
}

fn sl_rn_restore_hs() {
    risch_op(26, 21, 0, 0);
    let nh = risch_op(37, 10, 4, 0);
    let ch = risch_op(26, 2, nh, 0);
    let i = 0;
    while (i < nh) {
        risch_op(37, 4, i, 0);
        risch_op(37, 10, 5, ch);
        i = i + 1;
    }
    risch_op(26, 4, ch, 0);
    let ns = risch_op(37, 10, 4, 1);
    let cs = risch_op(26, 2, ns, 0);
    i = 0;
    while (i < ns) {
        risch_op(37, 4, i, 0);
        risch_op(37, 10, 6, cs);
        i = i + 1;
    }
    risch_op(26, 4, cs, 0);
    risch_op(27, 10, ch, cs);
    risch_op(37, 10, 7, sl_rn_up_deriv(cs));
    return 1;
}

fn sl_rmp_deg_ext(id, idx, want_min) {
    let plen = risch_op(36, 1, id, 1);
    if (plen == 0) {
        if (want_min == 1) { return 0; }
        return -1;
    }
    let s = risch_op(36, 1, id, 0);
    let md = -1;
    if (want_min == 1) { md = 999; }
    let i = 0;
    while (i < plen) {
        let d = risch_op(19, 6, risch_op(36, 2, s + i, 0), idx);
        if (want_min == 1) { if (d < md) { md = d; } }
        else { if (d > md) { md = d; } }
        i = i + 1;
    }
    if (want_min == 1 && md == 999) { return 0; }
    return md;
}

fn sl_rmp_div_mono(a, mk) {
    if (mk == 0 || risch_op(29, 15, a, 0) == 1) { return a; }
    let out_s = risch_op(36, 1, 0, 2);
    let s = risch_op(36, 1, a, 0);
    let plen = risch_op(36, 1, a, 1);
    risch_op(37, 9, 0, mk);
    let i = 0;
    while (i < plen) {
        risch_op(37, 11, 1, s + i);
        i = i + 1;
    }
    return risch_op(37, 11, 2, out_s);
}

fn sl_rmp_to_mp(p) {
    let pid = risch_op(37, 12, 2, 0);
    let s = risch_op(36, 1, p, 0);
    let plen = risch_op(36, 1, p, 1);
    risch_op(37, 9, pid, 0);
    let i = 0;
    while (i < plen) {
        if (risch_op(37, 12, 3, s + i) == 0) { return 0; }
        i = i + 1;
    }
    return pid;
}

fn sl_rmp_from_mp(pid) {
    let acc = risch_op(29, 9, 0, 0);
    let tot = risch_op(37, 12, 5, 0);
    let t = 1;
    while (t <= tot) {
        risch_op(37, 9, pid, 0);
        let term = risch_op(37, 12, 6, t);
        if (term != 0) {
            acc = alg_main(29, acc, term, 1);
            if (acc == 0 || risch_op(36, 1, 0, 4) == 0) { return 0; }
        }
        t = t + 1;
    }
    return acc;
}

fn sl_rmp_gcd_or_div(a, b, is_div) {
    if (a == 0 || b == 0) { return 0; }
    if (is_div == 0) {
        if (risch_op(29, 15, a, 0) == 1) { return b; }
        if (risch_op(29, 15, b, 0) == 1) { return a; }
    } else {
        if (risch_op(29, 15, b, 0) == 1) { return 0; }
        if (risch_op(29, 15, a, 0) == 1) { return risch_op(29, 9, 0, 0); }
    }
    risch_op(37, 12, 1, 0);
    let pa = sl_rmp_to_mp(a);
    if (pa == 0 || risch_op(36, 1, 0, 4) == 0) { return 0; }
    let pb = sl_rmp_to_mp(b);
    if (pb == 0 || risch_op(36, 1, 0, 4) == 0) { return 0; }
    risch_op(37, 4, pa, 0);
    risch_op(37, 9, 0, pb);
    let gq = risch_op(37, 12, 4, is_div);
    if (gq == 0) { return 0; }
    return sl_rmp_from_mp(gq);
}

fn sl_rmp_partial(p, idx) {
    if (risch_op(29, 15, p, 0) == 1) { return risch_op(29, 9, 0, 0); }
    let mul_step = 1;
    let k = 0;
    while (k < idx) { mul_step = mul_step * 256; k = k + 1; }
    let out_s = risch_op(36, 1, 0, 2);
    let s = risch_op(36, 1, p, 0);
    let plen = risch_op(36, 1, p, 1);
    let i = 0;
    while (i < plen) {
        let d = risch_op(19, 6, risch_op(36, 2, s + i, 0), idx);
        if (d > 0) {
            risch_op(37, 4, d, 0);
            risch_op(37, 9, 0, mul_step);
            if (risch_op(37, 11, 3, s + i) == 0) { return 0; }
        }
        i = i + 1;
    }
    return risch_op(37, 11, 2, out_s);
}

fn sl_psi_make(nx, nn) {
    let xk = nk(nx);
    let ok = nk(nn);
    if (xk == K_UN) { return sp_op(19, 1, 0, 0); }
    if (ok == K_NUM) {
        if (nden(nn) != 1 || nnum(nn) < 0) { return alg_op(64, 1, 16, 0); }
    } else {
        if (alg_op(63, 16, nn, 0) == 1) {
            if (alg_op(63, 13, ntxt(nn), 2) == 1) { return alg_op(64, 1, 16, 0); }
        } else {
            if (ok == K_UN || ok == K_FLOAT || ok == K_BIGFLOAT || ok == K_INF || ok == K_PI || ok == K_E || ok == K_EULERGAMMA || ok == K_I) {
                return alg_op(64, 1, 16, 0);
            }
        }
    }
    if (as_op(18, 12, nx, 0) == 1) {
        if (alg_op(63, 16, nx, 0) == 1) {
            let bt = alg_op(63, 13, ntxt(nx), 1);
            if (bt == "0" || alg_op(63, 13, bt, 2) == 1) { return sp_op(19, 1, 0, 0); }
        } else {
            if (nnum(nx) <= 0) { return sp_op(19, 1, 0, 0); }
        }
    }
    if (xk == K_FLOAT) {
        let fv = nnum(nx);
        if (fv <= 0 && fv == sp_op(17, 13, fv, 0)) { return sp_op(19, 1, 0, 0); }
    }
    if (xk == K_INF) {
        if (nnum(nx) > 0) {
            if (ok == K_NUM && nnum(nn) == 0) { return mkinf(1); }
            if (ok == K_NUM && nnum(nn) > 0) { return mknum(0, 1); }
        } else {
            return sp_op(19, 1, 0, 0);
        }
    }
    if (xk == K_NUM && ok == K_NUM) {
        let ex = sp_op(19, 10, nx, nn);
        if (ex != 0) { return ex; }
    }
    return sp_op(19, 9, nx, nn);
}

fn sl_psi_approx(n) {
    let xa = na(n);
    let oa = nb(n);
    if (nk(xa) == K_UN || nk(oa) == K_UN) { return sp_op(19, 1, 0, 0); }
    let r1 = sp_op(19, 11, xa, 0);
    if (r1 == -2) { return 0; }
    if (r1 == -1) { return -1; }
    let xv = sp_op(17, 2, xa, 0);
    if (sp_op(17, 3, 0, 0) == 0) { return -1; }
    let r2 = sp_op(19, 11, oa, 0);
    if (r2 == -2) { return 0; }
    if (r2 == -1) { return -1; }
    let ov = sp_op(17, 2, oa, 0);
    if (sp_op(17, 3, 0, 0) == 0) { return -1; }
    sp_op(17, 8, 0, xv);
    return sp_op(19, 12, ov, 0);
}

fn sl_fold_gamma_leaf(ch) {
    let r = sp_op(19, 13, ch, 0);
    if (r == -1) { return sp_op(19, 1, 0, 0); }
    return r;
}

fn sl_specfunc_make(nm, ch) {
    let ck = nk(ch);
    if (nm == "sinh" || nm == "cosh" || nm == "tanh" || nm == "asinh" || nm == "acosh" || nm == "atanh") {
        if (iszero(ch) == 1 && nm != "acosh") {
            if (nm == "cosh") { return mknum(1, 1); }
            return mknum(0, 1);
        }
        if (isone(ch) == 1 && nm == "acosh") { return mknum(0, 1); }
        if (nm == "atanh" && (ck == K_INF || isone(ch) == 1 || (ck == K_NUM && nnum(ch) == -1 && nden(ch) == 1))) {
            return sp_op(19, 1, 0, 0);
        }
        if (ck == K_INF) {
            let sg = nnum(ch);
            if (nm == "sinh" || nm == "asinh") { return mkinf(sg); }
            if (nm == "cosh") { return mkinf(1); }
            if (nm == "tanh") { return mknum(sg, 1); }
            if (sg > 0) { return mkinf(1); }
            return sp_op(19, 1, 0, 0);
        }
        if (ck == K_UNKNOWN) {
            let ct = ntxt(ch);
            if ((nm == "sinh" && ct == "asinh") || (nm == "cosh" && ct == "acosh") || (nm == "tanh" && ct == "atanh")) {
                let u = na(ch);
                let dom_ok = 0;
                if (alg_op(62, 1, u, 0) == 0) { dom_ok = 1; }
                if (dom_ok == 1 && nm == "cosh") {
                    let su = sign(u);
                    if (su == -1 || su == 0 || su == 3) { dom_ok = 0; }
                    else {
                        if (sign(mkadd(u, mknum(-1, 1))) == -1 || sp_op(19, 3, u, 1) == 1) { dom_ok = 0; }
                    }
                } else {
                    if (dom_ok == 1 && nm == "tanh") {
                        if (sp_op(19, 3, u, 2) == 1) { dom_ok = 0; }
                    }
                }
                if (dom_ok == 1) { return u; }
                return sp_op(19, 2, nm, ch);
            }
            if ((nm == "asinh" && ct == "sinh") || (nm == "acosh" && ct == "cosh") || (nm == "atanh" && ct == "tanh")) {
                if (alg_op(62, 1, na(ch), 0) == 0) {
                    if (nm == "acosh") { return alg_op(1, K_ABS, na(ch), 0); }
                    return na(ch);
                }
            }
        }
        let ng = sp_op(19, 4, ch, 0);
        if (ng != 0 && nm != "acosh") {
            let sr = sp_op(19, 2, nm, ng);
            if (nm == "cosh") { return sr; }
            return mkneg(sr);
        }
        return sp_op(19, 2, nm, ch);
    }
    if (nm == "factorial") {
        if (ck == K_INF) {
            if (nnum(ch) > 0) { return mkinf(1); }
            return sp_op(19, 1, 0, 0);
        }
        if (as_op(18, 12, ch, 0) == 1) {
            if (alg_op(63, 16, ch, 0) == 1) {
                if (alg_op(63, 13, alg_op(63, 13, ntxt(ch), 1), 2) == 1) { return alg_op(64, 1, 11, 0); }
                return sp_op(19, 5, 1, 0);
            }
            return sp_op(19, 6, nnum(ch), 0);
        }
        if (ck == K_NUM || ck == K_FLOAT || ck == K_BIGFLOAT || sp_op(19, 7, ch, 0) == 1) {
            return alg_op(64, 1, 11, 0);
        }
        return sp_op(19, 2, "factorial", ch);
    }
    if (nm == "gamma") {
        if (ck == K_INF) {
            if (nnum(ch) > 0) { return mkinf(1); }
            return sp_op(19, 1, 0, 0);
        }
        if (as_op(18, 12, ch, 0) == 1) {
            if (alg_op(63, 16, ch, 0) == 1) {
                let bt = alg_op(63, 13, ntxt(ch), 1);
                if (bt == "0" || alg_op(63, 13, bt, 2) == 1) { return sp_op(19, 1, 0, 0); }
                return sp_op(19, 5, 1, 0);
            }
            if (nnum(ch) <= 0) { return sp_op(19, 1, 0, 0); }
            return sp_op(19, 6, nnum(ch) - 1, 0);
        }
        if (ck == K_NUM && nden(ch) == 2 && nnum(ch) >= -2001 && nnum(ch) <= 2001) {
            return laplace_main(13, nnum(ch), 0, 0);
        }
        return sp_op(19, 2, "gamma", ch);
    }
    if (nm == "psi") { return sl_psi_make(ch, mknum(0, 1)); }
    if (nm == "zeta") {
        let ez = sp_op(19, 8, ch, 0);
        if (ez != 0) { return ez; }
        return sp_op(19, 2, "zeta", ch);
    }
    if (nm == "floor" || nm == "ceil") {
        let is_c = 0;
        if (nm == "ceil") { is_c = 1; }
        if (ck == K_INF || as_op(18, 12, ch, 0) == 1 || (as_op(18, 1, 0, 0) > 0 && sp_op(14, ch, 4, 0) >= 1)) {
            return ch;
        }
        let fc = sp_op(14, ch, 5, is_c);
        if (fc != 0) { return fc; }
        if (as_op(18, 1, 0, 0) > 0 && ck == K_ADD) {
            let fa = laplace_main(7, ch, 0, is_c);
            if (fa != 0) { return fa; }
        }
        return sp_op(19, 2, nm, ch);
    }
    return sp_op(19, 2, nm, ch);
}

fn sl_ahf_amc(x, mode) {
    if (x == 0) { return 0; }
    let k = nk(x);
    if (k == K_ROOTOF) {
        if (mode == 1 && nnum(x) > nden(x)) { return 1; }
        return 0;
    }
    if (mode == 0) {
        if (k == K_FLOAT || k == K_BIGFLOAT) { return 1; }
    } else {
        if (k == K_I) { return 1; }
        if (k == K_UNKNOWN) {
            let ut = ntxt(x);
            if (ut == "re" || ut == "im" || ut == "conj" || ut == "arg") { return 1; }
        }
        if (k == K_SQRT || k == K_LN || k == K_LOG) {
            let c = na(x);
            let ck = nk(c);
            if ((ck == K_NUM && nnum(c) < 0) || (ck == K_FLOAT && nnum(c) < 0) || (ck == K_BIGFLOAT && nnum(c) < 0) || (alg_op(63, 16, c, 0) == 1 && alg_op(63, 13, ntxt(c), 2) == 1)) {
                return 1;
            }
        }
        if (k == K_ASIN || k == K_ACOS) {
            let c2 = na(x);
            let ck2 = nk(c2);
            if (ck2 == K_NUM) {
                let an = nnum(c2);
                if (an < 0) { an = 0 - an; }
                if (an > nden(c2)) { return 1; }
            }
            if (ck2 == K_FLOAT) {
                let af = nnum(c2);
                if (af < 0) { af = 0 - af; }
                if (af > 1) { return 1; }
            }
        }
        if (k == K_POWE) {
            let b = na(x);
            let e = nb(x);
            let bk = nk(b);
            if (((bk == K_NUM && nnum(b) < 0) || (bk == K_FLOAT && nnum(b) < 0) || (alg_op(63, 16, b, 0) == 1 && alg_op(63, 13, ntxt(b), 2) == 1)) && as_op(18, 12, e, 0) == 0) {
                return 1;
            }
        }
    }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP || k == K_PSI) {
        if (sl_ahf_amc(na(x), mode) == 1) { return 1; }
        return sl_ahf_amc(nb(x), mode);
    }
    if (k == K_POW || k == K_SQRT || k == K_EXP || k == K_LN || k == K_LOG || k == K_ABS || k == K_SGN || (k >= K_SIN && k <= K_ATAN) || k == K_UNKNOWN || k == K_APPROX) {
        return sl_ahf_amc(na(x), mode);
    }
    return 0;
}

fn sl_cmp_ord_bool(op, ord) {
    let v = 0;
    if (op == 0 && ord < 0) { v = 1; }
    if (op == 1 && ord > 0) { v = 1; }
    if ((op == 2 || op == 7) && ord == 0) { v = 1; }
    if (op == 3 && ord <= 0) { v = 1; }
    if (op == 4 && ord >= 0) { v = 1; }
    if (op == 5 && ord != 0) { v = 1; }
    return sp_op(20, 1, v, -1);
}

fn sl_cmp_raw(a, b, op) {
    as_op(3, 0, op, 0);
    return sp_op(20, 1, a, b);
}

fn sl_cmp_is_atom(id) {
    if (id == 0) { return 0; }
    let k = nk(id);
    if (k == K_NUM || k == K_FLOAT || alg_op(63, 16, id, 0) == 1 || k == K_BIGFLOAT || k == K_INF || k == K_PI || k == K_E || k == K_EULERGAMMA || k == K_ROOTOF || k == K_I || k == K_BOOL || k == K_NIL) {
        return 1;
    }
    return 0;
}

fn sl_mk_cmp(a, b, op) {
    if (op == 7) { return sl_cmp_raw(a, b, 7); }
    let ka = nk(a);
    let kb = nk(b);
    if (op == 6) {
        if ((ka == K_BOOL && nnum(a) == 0) || (kb == K_BOOL && nnum(b) == 0)) { return sp_op(20, 1, 0, -1); }
        if (ka == K_BOOL && nnum(a) == 1) { return b; }
        if (kb == K_BOOL && nnum(b) == 1) { return a; }
        return sl_cmp_raw(a, b, 6);
    }
    if (ka == K_UN || kb == K_UN || alg_op(63, 18, a, 0) == 1 || alg_op(63, 18, b, 0) == 1 || sl_ahf_amc(a, 1) == 1 || sl_ahf_amc(b, 1) == 1) {
        if ((op == 2 || op == 5) && ka != K_UN && kb != K_UN && alg_op(6, a, b, 0) == 1) {
            if (op == 2) { return sp_op(20, 1, 1, -1); }
            return sp_op(20, 1, 0, -1);
        }
        return sl_cmp_raw(a, b, op);
    }
    if (ka == K_BOOL || kb == K_BOOL || ka == K_NIL || kb == K_NIL) {
        if ((op == 2 || op == 5) && ka == kb) {
            let eqv = 0;
            if (ka == K_NIL || nnum(a) == nnum(b)) { eqv = 1; }
            if (op == 5) { eqv = 1 - eqv; }
            return sp_op(20, 1, eqv, -1);
        }
        if ((op == 2 || op == 5) && sl_cmp_is_atom(a) == 1 && sl_cmp_is_atom(b) == 1) {
            if (op == 5) { return sp_op(20, 1, 1, -1); }
            return sp_op(20, 1, 0, -1);
        }
        return sl_cmp_raw(a, b, op);
    }
    if (ka == K_INF || kb == K_INF) {
        if (ka == K_INF && kb == K_INF) {
            let ord0 = 0;
            if (nnum(a) < nnum(b)) { ord0 = -1; }
            if (nnum(a) > nnum(b)) { ord0 = 1; }
            return sl_cmp_ord_bool(op, ord0);
        }
        let other = b;
        let si = 1;
        if (ka == K_INF) { si = nnum(a); other = b; }
        else { si = 0 - nnum(b); other = a; }
        if (sp_op(20, 2, other, 1) == 1) {
            let ord1 = 1;
            if (si < 0) { ord1 = -1; }
            return sl_cmp_ord_bool(op, ord1);
        }
        return sl_cmp_raw(a, b, op);
    }
    as_op(3, 0, b, 0);
    let rc = sp_op(20, 2, a, 2);
    if (rc != 9) { return sl_cmp_ord_bool(op, rc); }
    if (alg_op(6, a, b, 0) == 1) { return sl_cmp_ord_bool(op, 0); }
    if (ka == K_ROOTOF || kb == K_ROOTOF) {
        let ro_c = sl_ro_cmp_atoms(a, b);
        if (ro_c == -1 || ro_c == 0 || ro_c == 1) {
            return sl_cmp_ord_bool(op, ro_c);
        }
    }
    as_op(3, 0, b, 0);
    let diff = sp_op(20, 2, a, 9);
    if (diff == 0) { return sl_cmp_raw(a, b, op); }
    diff = sp_op(20, 2, diff, 3);
    let fa = sl_ahf_amc(a, 0);
    let fb = sl_ahf_amc(b, 0);
    if (iszero(diff) == 1 && fa == fb) {
        return sl_cmp_ord_bool(op, 0);
    }
    if (nk(diff) == K_BIGFLOAT && nnum(diff) != 0) {
        if (nnum(diff) > 0) { return sl_cmp_ord_bool(op, 1); }
        return sl_cmp_ord_bool(op, -1);
    }
    if (alg_op(63, 16, diff, 0) == 1) {
        return sl_cmp_ord_bool(op, sp_op(20, 2, diff, 4));
    }
    let cs = sp_op(20, 2, diff, 5);
    if (cs == 1 || cs == -1 || cs == 0) {
        return sl_cmp_ord_bool(op, cs);
    }
    if (sp_op(20, 2, diff, 6) == 1) {
        let bfa = sp_op(20, 2, a, 7);
        if (bfa != 0) {
            let bfb = sp_op(20, 2, b, 7);
            if (bfb != 0 && nk(bfa) == K_BIGFLOAT && nk(bfb) == K_BIGFLOAT) {
                as_op(3, 0, bfb, 0);
                let ec = sp_op(20, 2, bfa, 8);
                if (ec != 999) {
                    let ma = nnum(bfa);
                    let mb = nnum(bfb);
                    let ord = 0;
                    if (ma > 0 && mb <= 0) { ord = 1; }
                    else {
                        if (ma < 0 && mb >= 0) { ord = -1; }
                        else {
                            if (ma == 0 && mb < 0) { ord = 1; }
                            else {
                                if (ma == 0 && mb > 0) { ord = -1; }
                                else {
                                    if (ma != 0 && mb != 0) {
                                        if (ec != 0) {
                                            if (ma > 0) { ord = ec; } else { ord = 0 - ec; }
                                        } else {
                                            let ama = ma; if (ama < 0) { ama = 0 - ama; }
                                            let amb = mb; if (amb < 0) { amb = 0 - amb; }
                                            let dmm = ma - mb; if (dmm < 0) { dmm = 0 - dmm; }
                                            if (dmm > (ama + amb) / 10000000000) {
                                                if (ma > mb) { ord = 1; } else { ord = -1; }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if (ord != 0) { return sl_cmp_ord_bool(op, ord); }
                }
            }
        }
    }
    return sl_cmp_raw(a, b, op);
}

fn sl_cont_norm_acc(x, acc) {
    if (x == 0) { return 0; }
    if (alg_op(63, 18, x, 0) == 1) {
        let n = nden(x);
        let i = 1;
        let cur = acc;
        while (i <= n) {
            cur = sl_cont_norm_acc(alg_op(8, 4, x, i), cur);
            if (cur == 0) { return 0; }
            i = i + 1;
        }
        return cur;
    }
    let ab = alg_op(1, K_ABS, x, 0);
    if (ab == 0) { return 0; }
    let ax = sp_op(20, 3, ab, 1);
    if (ax == 0) { return 0; }
    let p2 = mkpow(ax, 2);
    if (p2 == 0) { return 0; }
    return mkadd(acc, p2);
}

fn sl_cont_op(c, mode) {
    let sq = sl_cont_norm_acc(c, mknum(0, 1));
    if (sq == 0) { return 0; }
    if (mode == 0) { return sq; }
    let nv = mksqrt(sq);
    if (nv == 0) { return 0; }
    if (mode == 1) { return nv; }
    if (iszero(nv) == 1) { return sp_op(20, 3, 1, 6); }
    let inv = mkpow(nv, -1);
    if (inv == 0) { return 0; }
    alg_op(8, 1, nk(c), 0);
    let n = nden(c);
    let i = 1;
    while (i <= n) {
        let pr = mkmul(alg_op(8, 4, c, i), inv);
        if (pr == 0) { alg_op(8, 5, 0, 0); return 0; }
        alg_op(8, 2, pr, 0);
        i = i + 1;
    }
    return alg_op(8, 3, 0, 0);
}

fn sl_sqrt_factor(f) {
    let k = nk(f);
    if (k == K_POW) {
        let e = nnum(f);
        if (e % 2 == 0 && sl_ahf_amc(na(f), 1) == 0) {
            let ab = alg_op(1, K_ABS, na(f), 0);
            return mkpow(ab, e / 2);
        }
        return alg_op(2, K_SQRT, f, 0);
    }
    if (k == K_POWE) {
        let en = nb(f);
        let base = na(f);
        if (nk(en) == K_NUM && nnum(en) % 2 == 0 && sl_ahf_amc(base, 1) == 0) {
            if (nden(en) == 1) {
                let ab2 = alg_op(1, K_ABS, base, 0);
                return mkpow(ab2, nnum(en) / 2);
            }
            let sg = sign(base);
            if (sg == 1 || sg == 2) {
                return mkpowexpr(base, mknum(nnum(en) / 2, nden(en)));
            }
            return alg_op(2, K_SQRT, f, 0);
        }
        return alg_op(2, K_SQRT, f, 0);
    }
    if (k == K_SQRT) {
        return mkpowexpr(na(f), mknum(1, 4));
    }
    return alg_op(2, K_SQRT, f, 0);
}

fn sl_sqsum_cnt(cur) {
    if (nk(cur) != K_ADD) { return 1; }
    let l = sl_sqsum_cnt(na(cur));
    if (l > 24) { return 25; }
    return l + sl_sqsum_cnt(nb(cur));
}

fn sl_sqsum_gcd(cur, g) {
    if (nk(cur) == K_ADD) {
        let g1 = sl_sqsum_gcd(na(cur), g);
        if (g1 < 0 || g1 == 1) { return g1; }
        return sl_sqsum_gcd(nb(cur), g1);
    }
    let c = 1;
    if (nk(cur) == K_NUM && nden(cur) == 1) {
        c = nnum(cur);
        if (c < 0) { c = 0 - c; }
    } else {
        if (nk(cur) == K_MUL && nk(na(cur)) == K_NUM && nden(na(cur)) == 1) {
            c = nnum(na(cur));
            if (c < 0) { c = 0 - c; }
        }
    }
    if (c == 0) { return -1; }
    if (g == 0) { return c; }
    let a = g;
    let b = c;
    while (b != 0) {
        let t = a % b;
        a = b;
        b = t;
    }
    return a;
}

fn sl_sqsum_rebuild(cur, k2) {
    if (nk(cur) == K_ADD) {
        return mkadd(sl_sqsum_rebuild(na(cur), k2), sl_sqsum_rebuild(nb(cur), k2));
    }
    if (nk(cur) == K_NUM) {
        return mknum(nnum(cur) / k2, 1);
    }
    let q = nnum(na(cur)) / k2;
    if (q == 1) { return nb(cur); }
    if (q == -1) { return mkneg(nb(cur)); }
    return mkmul(mknum(q, 1), nb(cur));
}

fn sl_sqrt_sum_sqfactor(s) {
    if (sl_sqsum_cnt(s) <= 24) {
        let g = sl_sqsum_gcd(s, 0);
        if (g >= 4 && g <= 1000000) {
            let k = 1;
            let rem = g;
            let d = 2;
            while (d * d <= rem) {
                let d2 = d * d;
                while (rem % d2 == 0) {
                    rem = rem / d2;
                    k = k * d;
                }
                if (d == 2) { d = 3; } else { d = d + 2; }
            }
            if (k >= 2) {
                let acc = sl_sqsum_rebuild(s, k * k);
                return mkmul(mknum(k, 1), alg_op(2, K_SQRT, acc, 0));
            }
        }
    }
    return alg_op(2, K_SQRT, s, 0);
}

fn sl_sqprod_leaf_kind(f) {
    let fk = nk(f);
    if (fk == K_NUM && nnum(f) >= 0) { return 1; }
    if (fk == K_POW && (nnum(f) % 2) == 0 && sl_ahf_amc(na(f), 1) == 0) { return 2; }
    if (fk == K_POWE && nk(nb(f)) == K_NUM && (nnum(nb(f)) % 2) == 0 && sl_ahf_amc(na(f), 1) == 0) {
        let sg = sign(na(f));
        if (sg == 1 || sg == 2) { return 2; }
    }
    return 0;
}

fn sl_sqprod_out(x) {
    if (nk(x) == K_MUL) {
        let a = sl_sqprod_out(na(x));
        let b = sl_sqprod_out(nb(x));
        if (a == 0) { return b; }
        if (b == 0) { return a; }
        return mkmul(a, b);
    }
    let lk = sl_sqprod_leaf_kind(x);
    if (lk == 1) { return mksqrt(x); }
    if (lk == 2) { return sl_sqrt_factor(x); }
    return 0;
}

fn sl_sqprod_has_rem(x) {
    if (nk(x) == K_MUL) {
        if (sl_sqprod_has_rem(na(x)) == 1) { return 1; }
        return sl_sqprod_has_rem(nb(x));
    }
    if (sl_sqprod_leaf_kind(x) == 0) { return 1; }
    return 0;
}

fn sl_sqprod_rem(x) {
    if (nk(x) == K_MUL) {
        let a = sl_sqprod_rem(na(x));
        let b = sl_sqprod_rem(nb(x));
        if (a == 0) { return b; }
        if (b == 0) { return a; }
        return mkmul(a, b);
    }
    if (sl_sqprod_leaf_kind(x) == 0) { return x; }
    return 0;
}

fn sl_sqrt_product(ch) {
    let out = sl_sqprod_out(ch);
    if (sl_sqprod_has_rem(ch) == 1) {
        if (out == 0) { return alg_op(2, K_SQRT, ch, 0); }
        let prod = sl_sqprod_rem(ch);
        let pk = nk(prod);
        let rem = 0;
        if (pk == K_SQRT || pk == K_POW || pk == K_POWE) { rem = sl_sqrt_factor(prod); }
        else {
            if (pk == K_NUM) { rem = mksqrt(prod); }
            else { rem = alg_op(2, K_SQRT, prod, 0); }
        }
        if (rem == 0) { return 0; }
        return mkmul(out, rem);
    }
    if (out == 0) { return mknum(1, 1); }
    return out;
}

fn sl_mk_func_cold(kind, ch) {
    let ck = nk(ch);
    if (kind == K_SGN && ck == K_INF) {
        if (nnum(ch) < 0) { return mknum(-1, 1); }
        return mknum(1, 1);
    }
    if (ck == K_INF) {
        let sg = nnum(ch);
        if (kind == K_ABS) { return mkinf(1); }
        if (kind == K_EXP) { if (sg < 0) { return mknum(0, 1); } return mkinf(1); }
        if (kind == K_LN || kind == K_LOG || kind == K_SQRT) {
            if (sg < 0) { return alg_op(5, 0, 0, 0); }
            return mkinf(1);
        }
        if (kind == K_ATAN) {
            let h = mkmul(const_pi(), mknum(1, 2));
            if (sg < 0) { return mkneg(h); }
            return h;
        }
        if (kind == K_SIN || kind == K_COS || kind == K_TAN || kind == K_ASIN || kind == K_ACOS) {
            return alg_op(5, 0, 0, 0);
        }
        if (kind == K_LENGTH) { return sp_op(20, 3, 2, 6); }
        if (kind == K_TRANSPOSE) { return sp_op(20, 3, 3, 6); }
        if (kind == K_DET) { return sp_op(20, 3, 4, 6); }
        if (kind == K_UNITV) { return sp_op(20, 3, 5, 6); }
        return ch;
    }
    if (kind == K_SGN) {
        if (ck == K_NUM || ck == K_FLOAT || ck == K_BIGFLOAT) {
            if (nnum(ch) > 0) { return mknum(1, 1); }
            if (nnum(ch) < 0) { return mknum(-1, 1); }
            return mknum(0, 1);
        }
        if (alg_op(63, 16, ch, 0) == 1) {
            let bt = alg_op(63, 13, ntxt(ch), 1);
            if (bt == "0") { return mknum(0, 1); }
            if (alg_op(63, 13, bt, 2) == 1) { return mknum(-1, 1); }
            return mknum(1, 1);
        }
        if (sl_ahf_amc(ch, 1) == 1) { return sp_op(20, 3, ch, 10); }
        let s = sign(ch);
        if (s == 1) { return mknum(1, 1); }
        if (s == -1) { return mknum(-1, 1); }
        if (s == 0) { return mknum(0, 1); }
        return sp_op(20, 3, ch, 10);
    }
    if (kind == K_ABS) {
        if (ck == K_NUM) {
            if (nnum(ch) < 0) { return mknum(0 - nnum(ch), nden(ch)); }
            return ch;
        }
        if (ck == K_FLOAT) {
            if (nnum(ch) < 0) { return alg_op(64, 6, 0 - nnum(ch), 0); }
            return ch;
        }
        if (alg_op(63, 16, ch, 0) == 1) {
            let bt2 = alg_op(63, 13, ntxt(ch), 1);
            if (bt2 == "0") { return mknum(0, 1); }
            if (alg_op(63, 13, bt2, 2) == 1) { return mkbig(alg_op(63, 12, bt2, 2)); }
            return ch;
        }
        if (ck == K_BIGFLOAT) {
            if (nnum(ch) == 0) { return mknum(0, 1); }
            if (nnum(ch) < 0) { return sp_op(20, 3, ch, 3); }
            return ch;
        }
        if (ck == K_I) { return mknum(1, 1); }
        if (ck == K_MUL) {
            let aa = na(ch);
            let bb = nb(ch);
            if (nk(aa) == K_NUM) {
                let cc = nnum(aa);
                if (cc < 0) { cc = 0 - cc; }
                let ac = mknum(cc, nden(aa));
                let ar = alg_op(1, K_ABS, bb, 0);
                if (isone(ac) == 1) { return ar; }
                return mkmul(ac, ar);
            }
            if (nk(bb) == K_NUM) {
                let cc2 = nnum(bb);
                if (cc2 < 0) { cc2 = 0 - cc2; }
                let ac2 = mknum(cc2, nden(bb));
                let ar2 = alg_op(1, K_ABS, aa, 0);
                if (isone(ac2) == 1) { return ar2; }
                return mkmul(ac2, ar2);
            }
        }
        if (sl_ahf_amc(ch, 1) == 1) { return alg_op(2, K_ABS, ch, 0); }
        let s2 = sign(ch);
        if (s2 == 1 || s2 == 2) { return ch; }
        if (s2 == -1 || s2 == 3) { return mkneg(ch); }
        if (s2 == 0) { return mknum(0, 1); }
        return alg_op(2, K_ABS, ch, 0);
    }
    if (kind == K_SQRT) {
        if (ck == K_POW || ck == K_POWE) { return sl_sqrt_factor(ch); }
        if (alg_op(63, 17, ch, 0) == 1 || alg_op(63, 16, ch, 0) == 1) {
            let bf = "";
            if (alg_op(63, 16, ch, 0) == 1) { bf = ntxt(ch); }
            else { bf = sp_op(20, 3, ch, 4); }
            let sl = sp_op(20, 3, bf, 9);
            if (sl > 0) {
                let nn = alg_op(63, 11, bf, sl - 1);
                let dd = alg_op(63, 12, bf, sl + 1);
                if (alg_op(63, 13, nn, 2) == 1) { return alg_op(2, K_SQRT, ch, 0); }
                let sn = mkbig(nt_mul(nn, dd));
                let rad = alg_op(2, K_SQRT, sn, 0);
                let dn = mkbig(dd);
                return mkmul(rad, mkpow(dn, -1));
            }
            if (alg_op(63, 13, bf, 2) == 1) { return alg_op(2, K_SQRT, ch, 0); }
            as_op(3, 0, 2, 0);
            let rt = sp_op(20, 3, bf, 5);
            if (rt != "") { return mkbig(rt); }
            return alg_op(2, K_SQRT, mkbig(bf), 0);
        }
        if (ck == K_MUL) { return sl_sqrt_product(ch); }
        if (ck == K_ADD) { return sl_sqrt_sum_sqfactor(ch); }
        return alg_op(2, K_SQRT, ch, 0);
    }
    if (kind == K_LENGTH) { return sp_op(20, 3, 2, 6); }
    if ((kind == K_TRANSPOSE || kind == K_DET || kind == K_UNITV) && sl_cmp_is_atom(ch) == 1) {
        if (kind == K_TRANSPOSE) { return sp_op(20, 3, 3, 6); }
        if (kind == K_DET) { return sp_op(20, 3, 4, 6); }
        return sp_op(20, 3, 5, 6);
    }
    return alg_op(2, kind, ch, 0);
}

fn sl_mk_pow_expr_cold(ebase, eexp) {
    let bk = nk(ebase);
    let ek = nk(eexp);
    if (bk == K_E && ek == K_INF) {
        if (nnum(eexp) > 0) { return mkinf(1); }
        return mknum(0, 1);
    }
    if (bk == K_INF) {
        if (ek == K_INF) {
            if (nnum(ebase) > 0 && nnum(eexp) > 0) { return mkinf(1); }
            if (nnum(ebase) > 0) { return mknum(0, 1); }
            return alg_op(5, 0, 0, 0);
        }
        if (ek == K_NUM) {
            if (nnum(eexp) > 0) {
                if (nnum(ebase) < 0 && nden(eexp) > 1) { return alg_op(5, 0, 0, 0); }
                if (nnum(ebase) < 0 && nden(eexp) == 1 && (nnum(eexp) % 2) == 0) { return mkinf(1); }
                return ebase;
            }
            if (nnum(eexp) == 0) { return alg_op(5, 0, 0, 0); }
            return mknum(0, 1);
        }
        return alg_op(5, 0, 0, 0);
    }
    if (ek == K_INF && (bk == K_NUM || bk == K_FLOAT || bk == K_BIG || bk == K_BIGFLOAT || bk == K_PI || bk == K_E)) {
        let b_neg = 0;
        let b_eq1 = 0;
        let b_gt1 = 0;
        if (bk == K_NUM) {
            if (nnum(ebase) < 0) { b_neg = 1; }
            else { if (nnum(ebase) == nden(ebase)) { b_eq1 = 1; } else { if (nnum(ebase) > nden(ebase)) { b_gt1 = 1; } } }
        } else {
            if (bk == K_FLOAT) {
                let bv = nnum(ebase);
                if (bv < 0) { b_neg = 1; }
                else { if (bv == 1) { b_eq1 = 1; } else { if (bv > 1) { b_gt1 = 1; } } }
            } else {
                if (bk == K_BIG) {
                    let bt = alg_op(63, 13, ntxt(ebase), 1);
                    if (alg_op(63, 13, bt, 2) == 1) { b_neg = 1; }
                    else { if (bt == "1") { b_eq1 = 1; } else { if (bt != "0") { b_gt1 = 1; } } }
                } else {
                    if (bk == K_BIGFLOAT) {
                        if (nnum(ebase) < 0) { b_neg = 1; }
                        else {
                            if (nnum(ebase) != 0) {
                                let c = sp_op(20, 3, ebase, 8);
                                if (c > 0) { b_gt1 = 1; }
                                else {
                                    if (c == 0 && nnum(ebase) == 1) { b_eq1 = 1; }
                                    else { if (c == 0 && nnum(ebase) > 1) { b_gt1 = 1; } }
                                }
                            }
                        }
                    } else {
                        b_gt1 = 1;
                    }
                }
            }
        }
        if (b_neg == 1 || b_eq1 == 1) { return alg_op(5, 0, 0, 0); }
        if (nnum(eexp) > 0) {
            if (b_gt1 == 1) { return mkinf(1); }
            return mknum(0, 1);
        }
        if (b_gt1 == 1) { return mknum(0, 1); }
        return mkinf(1);
    }
    if (ek == K_NUM && nnum(eexp) == 1 && nden(eexp) == 2) { return mksqrt(ebase); }
    if (iszero(ebase) == 1) {
        if (ek == K_NUM || ek == K_FLOAT) {
            let ev = nnum(eexp);
            if (ek == K_NUM) { ev = ev / nden(eexp); }
            if (ev > 0) { return mknum(0, 1); }
            return alg_op(5, 0, 0, 0);
        }
        if (as_op(18, 1, 0, 0) > 0 && sl_ahf_amc(eexp, 1) == 0) {
            let s0 = sign(eexp);
            if (s0 == 1) { return mknum(0, 1); }
            if (s0 == -1 || s0 == 0 || s0 == 3) { return alg_op(5, 0, 0, 0); }
        }
        as_op(3, 0, eexp, 0);
        return sp_op(20, 3, ebase, 2);
    }
    if (as_op(18, 1, 0, 0) > 0 && sl_ahf_amc(ebase, 1) == 0 && sign(ebase) == 0) {
        if (ek == K_NUM || ek == K_FLOAT) {
            let ev0 = nnum(eexp);
            if (ek == K_NUM) { ev0 = ev0 / nden(eexp); }
            if (ev0 > 0) { return mknum(0, 1); }
            return alg_op(5, 0, 0, 0);
        }
        if (sl_ahf_amc(eexp, 1) == 0) {
            let se0 = sign(eexp);
            if (se0 == 1) { return mknum(0, 1); }
            if (se0 == -1 || se0 == 0 || se0 == 3) { return alg_op(5, 0, 0, 0); }
        }
    }
    if (bk == K_NUM && nnum(ebase) == -1 && nden(ebase) == 1 && as_op(18, 1, 0, 0) > 0 && (ek != K_NUM || nden(eexp) != 1)) {
        let par1 = sl_as_parity(eexp);
        if (par1 == 2) { return mknum(1, 1); }
        if (par1 == 3) { return mknum(-1, 1); }
        as_op(3, 0, eexp, 0);
        return sp_op(20, 3, ebase, 2);
    }
    if (isone(ebase) == 1) { return mknum(1, 1); }
    if (ek == K_NUM && nden(eexp) == 1) { return mkpow(ebase, nnum(eexp)); }
    if (isone(eexp) == 1) { return ebase; }
    if (bk == K_POWE) {
        let can_merge = 0;
        if (ek == K_NUM && nden(eexp) == 1) { can_merge = 1; }
        if (can_merge == 0 && sl_ahf_amc(na(ebase), 1) == 0) {
            if (sign(na(ebase)) == 1) { can_merge = 1; }
        }
        if (can_merge == 1) {
            return mkpowexpr(na(ebase), mkmul(nb(ebase), eexp));
        }
        as_op(3, 0, eexp, 0);
        return sp_op(20, 3, ebase, 2);
    }
    if (bk == K_POW) {
        let ubase = na(ebase);
        let can_m = 0;
        if (ek == K_NUM && nden(eexp) == 1) { can_m = 1; }
        if (can_m == 0 && sl_ahf_amc(ubase, 1) == 0) {
            if ((nnum(ebase) % 2) == 0) {
                ubase = alg_op(1, K_ABS, ubase, 0);
                can_m = 1;
            } else {
                let su = sign(ubase);
                if (su == 1 || (su == 2 && nnum(ebase) > 0)) { can_m = 1; }
                else {
                    if (as_op(18, 1, 0, 0) > 0 && ek == K_NUM && (nden(eexp) % 2) != 0 && (nnum(ebase) % nden(eexp)) == 0) {
                        if (sl_as_is_real(ubase) == 1) { can_m = 1; }
                    }
                }
            }
        }
        if (can_m == 0) {
            as_op(3, 0, eexp, 0);
            return sp_op(20, 3, ebase, 2);
        }
        return mkpowexpr(ubase, mkmul(mknum(nnum(ebase), 1), eexp));
    }
    if (bk == K_BIG && ek == K_NUM && nden(eexp) > 1) {
        let q = nden(eexp);
        let p = nnum(eexp);
        let btxt = alg_op(63, 13, ntxt(ebase), 1);
        let is_nb = alg_op(63, 13, btxt, 2);
        let abs_txt = btxt;
        if (is_nb == 1) { abs_txt = alg_op(63, 12, btxt, 2); }
        as_op(3, 0, q, 0);
        let rt = sp_op(20, 3, abs_txt, 5);
        if (is_nb == 1) {
            as_op(3, 0, eexp, 0);
            let sign_pow = sp_op(20, 3, mknum(-1, 1), 2);
            let mag = 0;
            if (rt != "") {
                mag = mkpow(mkbig(rt), p);
            } else {
                let ab = mkbig(abs_txt);
                as_op(3, 0, eexp, 0);
                mag = sp_op(20, 3, ab, 2);
            }
            return mkmul(sign_pow, mag);
        }
        if (rt != "") {
            return mkpow(mkbig(rt), p);
        }
        as_op(3, 0, eexp, 0);
        return sp_op(20, 3, ebase, 2);
    }
    as_op(3, 0, eexp, 0);
    return sp_op(20, 3, ebase, 2);
}

fn sl_tt_half_arg(x) {
    if (nk(x) != K_MUL) { return 0; }
    let a1 = na(x);
    let b1 = nb(x);
    if (nk(a1) == K_NUM && nden(a1) == 2 && (nnum(a1) == 1 || nnum(a1) == -1)) { return 1; }
    if (nk(b1) == K_NUM && nden(b1) == 2 && (nnum(b1) == 1 || nnum(b1) == -1)) { return 1; }
    return 0;
}

fn sl_tt_scan(n, mode) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (mode == 1 && k == K_TAN && sl_tt_half_arg(na(n)) == 1) { return 1; }
    let c = 0;
    if (mode == 0 && k >= K_SIN && k <= K_TAN) { c = 1; }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP || k == K_PSI) {
        let ra = sl_tt_scan(na(n), mode);
        if (mode == 1 && ra == 1) { return 1; }
        return c + ra + sl_tt_scan(nb(n), mode);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX || k == K_UNKNOWN) {
        return c + sl_tt_scan(na(n), mode);
    }
    return c;
}

fn sl_as_const_ord(a, b) {
    let c = sl_cmp_nodes_exact(a, b);
    if (c == -1 || c == 0 || c == 1) { return c; }
    return as_op(20, 1, a, b);
}

fn sl_as_strict_rc(x) {
    if (x == 0) { return 1; }
    let k = nk(x);
    if (k == K_I || k == K_UN || k == K_INF) { return 0; }
    if (k == K_ROOTOF) {
        if (nnum(x) > nden(x)) { return 0; }
        return 1;
    }
    let z0 = mknum(0, 1);
    let p1 = mknum(1, 1);
    let m1 = mknum(-1, 1);
    if (k == K_SQRT) {
        if (sl_as_const_ord(na(x), z0) == -1) { return 0; }
        return sl_as_strict_rc(na(x));
    }
    if (k == K_LN || k == K_LOG) {
        let cl = sl_as_const_ord(na(x), z0);
        if (cl == -1 || cl == 0) { return 0; }
        return sl_as_strict_rc(na(x));
    }
    if (k == K_ASIN || k == K_ACOS) {
        if (sl_as_const_ord(na(x), p1) == 1 || sl_as_const_ord(na(x), m1) == -1) { return 0; }
        return sl_as_strict_rc(na(x));
    }
    if (k == K_UNKNOWN) {
        let fnm = ntxt(x);
        if (fnm == "acosh" && sl_as_const_ord(na(x), p1) == -1) { return 0; }
        if (fnm == "atanh") {
            let ch = sl_as_const_ord(na(x), p1);
            let cl2 = sl_as_const_ord(na(x), m1);
            if (ch == 1 || ch == 0 || cl2 == -1 || cl2 == 0) { return 0; }
        }
        return sl_as_strict_rc(na(x));
    }
    if (k == K_POWE) {
        if (as_op(18, 12, nb(x), 0) == 0 && sl_as_const_ord(na(x), z0) == -1) { return 0; }
        if (sl_as_strict_rc(na(x)) == 0) { return 0; }
        return sl_as_strict_rc(nb(x));
    }
    if (k == K_ADD || k == K_MUL || k == K_PSI) {
        if (sl_as_strict_rc(na(x)) == 0) { return 0; }
        return sl_as_strict_rc(nb(x));
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN) {
        return sl_as_strict_rc(na(x));
    }
    return 1;
}

fn sl_fa_scan(n, mode) {
    if (n == 0) { return 0; }
    let k = nk(n);
    if (mode == 1) {
        if (k == K_MUL) { return 1; }
        if (k == K_ADD) {
            if (sl_fa_scan(na(n), 1) == 1) { return 1; }
            return sl_fa_scan(nb(n), 1);
        }
        if (k == K_POW || (k >= K_SIN && k <= K_ATAN)) {
            if (k == K_POW && nden(n) == 1 && nnum(n) >= 2 && nk(na(n)) == K_ADD) { return 1; }
            return sl_fa_scan(na(n), 1);
        }
        return 0;
    }
    if (mode == 3) {
        if (k == K_POW && nnum(n) < 0) { return 1; }
        if (k == K_POWE && nk(nb(n)) == K_NUM && nnum(nb(n)) < 0) { return 1; }
        if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_PSI) {
            if (sl_fa_scan(na(n), 3) == 1) { return 1; }
            return sl_fa_scan(nb(n), 3);
        }
        if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX || k == K_UNKNOWN) {
            return sl_fa_scan(na(n), 3);
        }
        return 0;
    }
    let neg_p = 0;
    if (k == K_POW && nden(n) == 1 && nnum(n) < 0) { neg_p = 1; }
    if (k == K_POWE && nk(nb(n)) == K_NUM && nnum(nb(n)) < 0) { neg_p = 1; }
    if (neg_p == 1 && mode == 4) { return 1; }
    let nm = mode;
    if (k == K_POW && nden(n) == 1 && nnum(n) < 0) { nm = 4; }
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP || k == K_PSI) {
        if (sl_fa_scan(na(n), nm) == 1) { return 1; }
        return sl_fa_scan(nb(n), nm);
    }
    if (k == K_POW || (k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX || k == K_UNKNOWN) {
        return sl_fa_scan(na(n), nm);
    }
    return 0;
}

fn sl_fa_recip_walk(n) {
    if (n == 0) { return 0; }
    let hit = as_op(20, 2, n, 0);
    if (hit != 0) { return hit; }
    let k = nk(n);
    let r = n;
    if (k == K_ADD || k == K_MUL || k == K_POWE || k == K_CMP || k == K_PSI) {
        let va = sl_fa_recip_walk(na(n));
        let vb = sl_fa_recip_walk(nb(n));
        if (va == 0 || vb == 0) { return 0; }
        if (va != na(n) || vb != nb(n)) {
            if (k == K_ADD) { r = mkadd(va, vb); }
            else {
                if (k == K_MUL) { r = mkmul(va, vb); }
                else {
                    if (k == K_POWE) { r = mkpowexpr(va, vb); }
                    else {
                        if (k == K_CMP) { r = sl_mk_cmp(va, vb, nnum(n)); }
                        else { r = sl_psi_make(va, vb); }
                    }
                }
            }
        }
    } else {
        if (k == K_POW) {
            let vb2 = sl_fa_recip_walk(na(n));
            if (vb2 == 0) { return 0; }
            let e = nnum(n);
            if (e < 0 && nden(n) == 1) {
                let flp = as_op(20, 4, vb2, e);
                if (flp != 0) { r = flp; }
                else { if (vb2 != na(n)) { r = mkpow(vb2, e); } }
            } else {
                if (vb2 != na(n)) { r = mkpow(vb2, e); }
            }
        } else {
            if (k == K_UNKNOWN) {
                let vu = sl_fa_recip_walk(na(n));
                if (vu == 0) { return 0; }
                if (vu != na(n)) { r = sp_op(13, n, vu, 0); }
            } else {
                if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX) {
                    let vf = sl_fa_recip_walk(na(n));
                    if (vf == 0) { return 0; }
                    if (vf != na(n)) { r = alg_op(1, k, vf, 0); }
                }
            }
        }
    }
    if (r == 0) { return 0; }
    return as_op(20, 3, n, r);
}

fn sl_surd_term_d(t) {
    if (nk(t) == K_SQRT && nk(na(t)) == K_NUM && nden(na(t)) == 1) {
        return nnum(na(t));
    }
    if (nk(t) == K_MUL) {
        let a = na(t);
        let b = nb(t);
        if (nk(a) == K_NUM && nden(a) <= 1000000 && nk(b) == K_SQRT && nk(na(b)) == K_NUM && nden(na(b)) == 1) {
            return nnum(na(b));
        }
        if (nk(b) == K_NUM && nden(b) <= 1000000 && nk(a) == K_SQRT && nk(na(a)) == K_NUM && nden(na(a)) == 1) {
            return nnum(na(a));
        }
    }
    return 0;
}

fn sl_surd_term_coef(t, is_den) {
    if (nk(t) == K_SQRT) { return 1; }
    let a = na(t);
    let b = nb(t);
    if (nk(a) == K_NUM) {
        if (is_den == 1) { return nden(a); }
        return nnum(a);
    }
    if (is_den == 1) { return nden(b); }
    return nnum(b);
}

fn sl_rule_sqrt_denest(ch) {
    let t1 = na(ch);
    let t2 = nb(ch);
    let an = 0; let ad = 1; let bn = 0; let bd = 1; let dv = 0;
    if (nk(t1) == K_NUM && nden(t1) <= 1000000) {
        let d2 = sl_surd_term_d(t2);
        if (d2 > 1) {
            an = nnum(t1); ad = nden(t1);
            bn = sl_surd_term_coef(t2, 0); bd = sl_surd_term_coef(t2, 1); dv = d2;
        }
    }
    if (dv <= 1 && nk(t2) == K_NUM && nden(t2) <= 1000000) {
        let d1 = sl_surd_term_d(t1);
        if (d1 > 1) {
            an = nnum(t2); ad = nden(t2);
            bn = sl_surd_term_coef(t1, 0); bd = sl_surd_term_coef(t1, 1); dv = d1;
        }
    }
    if (dv <= 1 || an <= 0 || bn == 0) { return 0; }
    let g = sl_igcd_pos(ad, bd);
    let qa_s = alg_op(63, 8, ad / g, 0);
    let qb_s = alg_op(63, 8, bd / g, 0);
    let l_s = alg_op(63, 13, nt_mul(qa_s, alg_op(63, 8, bd, 0)), 1);
    if (nt_len(l_s) > 8) { return 0; }
    let av_s = alg_op(63, 13, nt_mul(alg_op(63, 8, an, 0), qb_s), 1);
    let bv_s = alg_op(63, 13, nt_mul(alg_op(63, 8, bn, 0), qa_s), 1);
    let dv_s = alg_op(63, 8, dv, 0);
    let a2_s = nt_mul(av_s, av_s);
    let b2d_s = nt_mul(nt_mul(bv_s, bv_s), dv_s);
    let delta_s = as_op(20, 11, a2_s, b2d_s);
    if (alg_op(63, 13, delta_s, 2) == 1) { return 0; }
    as_op(3, 0, 2, 0);
    let r_raw = sp_op(20, 3, delta_s, 5);
    if (r_raw == "") { return 0; }
    let r_s = alg_op(63, 13, r_raw, 1);
    if (alg_op(63, 13, nt_mul(r_s, r_s), 1) != delta_s) { return 0; }
    let un_s = alg_op(63, 13, nt_add(av_s, r_s), 1);
    let vn_s = as_op(20, 11, av_s, r_s);
    if (alg_op(63, 13, un_s, 2) == 1 || alg_op(63, 13, vn_s, 2) == 1 || vn_s == "0") { return 0; }
    if (bn < 0 && nt_cmp(un_s, vn_s) < 0) {
        let tt_s = un_s;
        un_s = vn_s;
        vn_s = tt_s;
    }
    let den2_s = alg_op(63, 13, nt_mul("2", l_s), 1);
    let su = mksqrt(sys_nl_op(20, 20, un_s, den2_s));
    let sv = mksqrt(sys_nl_op(20, 20, vn_s, den2_s));
    if (bn < 0) { return mkadd(su, mkneg(sv)); }
    return mkadd(su, sv);
}

fn sl_is_pi_node(node) {
    if (node == 0) { return 0; }
    if (nk(node) == K_PI || (nk(node) == K_VAR && ntxt(node) == "pi")) { return 1; }
    return 0;
}

fn sl_rule_is_pos_real(node) {
    if (node == 0 || alg_op(62, 1, node, 0) == 1) { return 0; }
    if (alg_op(63, 16, node, 0) == 1) {
        let bt = alg_op(63, 13, ntxt(node), 1);
        if (bt != "0" && alg_op(63, 13, bt, 2) == 0) { return 1; }
        return 0;
    }
    if (nk(node) == K_BIGFLOAT) {
        if (nnum(node) > 0) { return 1; }
        return 0;
    }
    if (sign(node) == 1) { return 1; }
    return 0;
}

fn sl_rule_principal_ln_exp(z) {
    if (z == 0) { return 0; }
    if (alg_op(62, 1, z, 0) == 0) { return z; }
    if (sl_cx_pair(z) == 0) { return 0; }
    let re = alg_op(61, 1, 0, 0);
    let im = alg_op(61, 2, 0, 0);
    if (alg_op(62, 1, re, 0) == 1 || alg_op(62, 1, im, 0) == 1) { return 0; }
    if (iszero(im) == 1) { return re; }
    let ok_pi = 0; let p = 0; let q = 1;
    if (sl_is_pi_node(im) == 1) { ok_pi = 1; p = 1; q = 1; }
    else {
        if (nk(im) == K_MUL) {
            let a = na(im); let b = nb(im);
            if (sl_is_pi_node(a) == 1 && nk(b) == K_NUM) { ok_pi = 1; p = nnum(b); q = nden(b); }
            else {
                if (sl_is_pi_node(b) == 1 && nk(a) == K_NUM) { ok_pi = 1; p = nnum(a); q = nden(a); }
            }
        }
    }
    if (ok_pi == 1) {
        let twoq = 2 * q;
        let r = p % twoq;
        if (r < 0) { r = r + twoq; }
        if (r > q) { r = r - twoq; }
        if (r == 0) { return re; }
        let pv = mkvar("pi");
        let new_im = pv;
        if (r == -1 && q == 1) { new_im = mkneg(pv); }
        else {
            if (!(r == 1 && q == 1)) { new_im = mkmul(mknum(r, q), pv); }
        }
        return cs_op(3, 5, re, new_im);
    }
    if (nk(im) == K_NUM || nk(im) == K_FLOAT) {
        let yv = nnum(im);
        if (nk(im) == K_NUM) { yv = yv / nden(im); }
        if (cs_op(7, 8, 5, yv) == 0) { return 0; }
        let pif = 3141592653589793 / 1000000000000000;
        let tpif = 6283185307179586 / 1000000000000000;
        if (yv > 0 - pif && yv <= pif) { return cs_op(3, 5, re, im); }
        let k = alg_op(64, 8, 8, (yv + pif) / tpif);
        if ((yv - tpif * k) <= 0 - pif) { k = k - 1; }
        return cs_op(3, 5, re, mkadd(im, mkmul(mknum(-2 * k, 1), mkvar("pi"))));
    }
    return 0;
}

fn sl_rule_log_rewrite(node, rk) {
    let ch = na(node);
    let ck = nk(ch);
    if (ck == K_NUM && nnum(ch) == 1 && nden(ch) == 1) { return mknum(0, 1); }
    if (rk == K_LN && ck == K_E) { return mknum(1, 1); }
    if (rk == K_LOG && ck == K_NUM && nnum(ch) == 10 && nden(ch) == 1) { return mknum(1, 1); }
    if (ck == K_MUL) {
        if (sl_rule_is_pos_real(na(ch)) == 1 && sl_rule_is_pos_real(nb(ch)) == 1) {
            return mkadd(alg_op(1, rk, na(ch), 0), alg_op(1, rk, nb(ch), 0));
        }
        return 0;
    }
    if (ck == K_POW) {
        let e = nnum(ch);
        if (nden(ch) == 1 && e != 0) {
            if (sl_rule_is_pos_real(na(ch)) == 1) {
                return mkmul(mknum(e, 1), alg_op(1, rk, na(ch), 0));
            }
            if ((e % 2) == 0 && alg_op(62, 1, na(ch), 0) == 0 && sign(na(ch)) == -1) {
                return mkmul(mknum(e, 1), alg_op(1, rk, mkneg(na(ch)), 0));
            }
        }
        return 0;
    }
    if (ck == K_POWE && rk == K_LN && nk(na(ch)) == K_E) {
        return sl_rule_principal_ln_exp(nb(ch));
    }
    if (ck == K_POWE && rk == K_LOG && nk(na(ch)) == K_NUM && nnum(na(ch)) == 10 && nden(na(ch)) == 1) {
        if (alg_op(62, 1, nb(ch), 0) == 0) { return nb(ch); }
        return 0;
    }
    if (ck == K_POWE && sl_rule_is_pos_real(na(ch)) == 1 && as_op(18, 1, 0, 0) > 0 && alg_op(62, 1, nb(ch), 0) == 0 && sl_ahf_amc(nb(ch), 1) == 0 && sl_as_is_real(nb(ch)) == 1) {
        return mkmul(nb(ch), alg_op(1, rk, na(ch), 0));
    }
    return 0;
}

fn sl_rx_log_kind(t) {
    if (nk(t) == K_LN) { return 2; }
    if (nk(t) == K_NUM) { return 1; }
    if (nk(t) == K_MUL) {
        let a = na(t); let b = nb(t);
        if ((nk(a) == K_NUM && nk(b) == K_LN) || (nk(b) == K_NUM && nk(a) == K_LN)) { return 2; }
    }
    return 0;
}

fn sl_rule_exp_ln(node, rk) {
    let ebase = 0;
    let ex = 0;
    if (rk == K_EXP) {
        let ch = na(node);
        if (nk(ch) == K_LN) { return na(ch); }
        ebase = mkvar("e");
        ex = ch;
    } else {
        ebase = na(node);
        ex = nb(node);
    }
    let ex2 = sp_op(18, 13, ex, 3);
    if (ex2 != 0) { ex = ex2; }
    if (ex == 0 || nk(ex) != K_ADD) { return 0; }
    let tlist = sl_lp_add_collect(ex);
    let tcnt = la_op(15, 4, tlist, 0);
    let has_log = 0;
    let i = 1;
    while (i <= tcnt) {
        let lk = sl_rx_log_kind(la_op(15, 5, tlist, i));
        if (lk == 0) { return 0; }
        if (lk == 2) { has_log = 1; }
        i = i + 1;
    }
    if (has_log == 0) { return 0; }
    let acc = 0;
    i = 1;
    while (i <= tcnt) {
        let f = mkpowexpr(ebase, la_op(15, 5, tlist, i));
        if (f == 0) { return 0; }
        if (acc == 0) { acc = f; } else { acc = mkmul(acc, f); }
        i = i + 1;
    }
    return acc;
}

fn sl_rules_apply(node) {
    let rk = nk(node);
    if (rk == K_ABS) {
        if (nk(na(node)) == K_ABS) { return na(node); }
        return 0;
    }
    if (rk == K_POW) {
        let base = na(node);
        let e = nnum(node);
        if (nk(base) == K_SQRT) {
            let u = na(base);
            if (e == 0 || e == 1) { return 0; }
            if ((e % 2) == 0) { return mkpow(u, e / 2); }
            if (e > 1) { return mkmul(mkpow(u, (e - 1) / 2), base); }
            return 0;
        }
        if (nk(base) == K_ABS && nden(node) == 1 && (e % 2) == 0) {
            let au = na(base);
            if (alg_op(62, 1, au, 0) == 0 && sl_ahf_amc(au, 1) == 0) {
                return mkpow(au, e);
            }
        }
        return 0;
    }
    if (rk == K_SQRT) {
        let ch = na(node);
        let ck = nk(ch);
        if (ck == K_POW && nnum(ch) == 2 && sl_ahf_amc(na(ch), 1) == 0) {
            return alg_op(1, K_ABS, na(ch), 0);
        }
        if (ck == K_POW && nnum(ch) == -2 && nden(ch) == 1 && sl_ahf_amc(na(ch), 1) == 0) {
            return mkpow(alg_op(1, K_ABS, na(ch), 0), -1);
        }
        if (ck == K_MUL) {
            let a = na(ch); let b = nb(ch);
            let c = 0; let u = 0;
            if (nk(a) == K_NUM && nk(b) == K_POW && nnum(b) == 2 && nden(b) == 1) { c = a; u = na(b); }
            else {
                if (nk(b) == K_NUM && nk(a) == K_POW && nnum(a) == 2 && nden(a) == 1) { c = b; u = na(a); }
            }
            if (c != 0 && nnum(c) >= 0 && sl_ahf_amc(u, 1) == 0) {
                return mkmul(mksqrt(c), alg_op(1, K_ABS, u, 0));
            }
        }
        if (ck == K_ADD) {
            let dn = sl_rule_sqrt_denest(ch);
            if (dn != 0) { return dn; }
            return as_op(20, 12, ch, 0);
        }
        return 0;
    }
    if (rk == K_MUL) {
        let a = na(node); let b = nb(node);
        let other = 0;
        if (nk(a) == K_NUM && nnum(a) == -1 && nden(a) == 1) { other = b; }
        else { if (nk(b) == K_NUM && nnum(b) == -1 && nden(b) == 1) { other = a; } }
        if (other == 0 || nk(other) != K_ADD) { return 0; }
        let tlist = sl_lp_add_collect(other);
        let tcnt = la_op(15, 4, tlist, 0);
        let acc = 0;
        let i = 1;
        while (i <= tcnt) {
            let nt = mkneg(la_op(15, 5, tlist, i));
            if (acc == 0) { acc = nt; } else { acc = mkadd(acc, nt); }
            i = i + 1;
        }
        return acc;
    }
    if (rk == K_LN) {
        if (nk(na(node)) == K_EXP) {
            let le = sl_rule_principal_ln_exp(na(na(node)));
            if (le != 0) { return le; }
        }
        return sl_rule_log_rewrite(node, K_LN);
    }
    if (rk == K_LOG) {
        return sl_rule_log_rewrite(node, K_LOG);
    }
    if (rk == K_EXP || (rk == K_POWE && nk(na(node)) == K_E)) {
        return sl_rule_exp_ln(node, rk);
    }
    return 0;
}

fn sl_tt_pow2_frac(c_str, den_exp, neg) {
    let num_s = alg_op(63, 13, c_str, 1);
    if (num_s == "0") { return mknum(0, 1); }
    let p = den_exp;
    while (p > 0 && alg_op(63, 13, num_s, 3) == 0) {
        num_s = nt_div(num_s, "2");
        p = p - 1;
    }
    if (p == 0) {
        if (neg == 1) { num_s = alg_op(63, 13, num_s, 4); }
        return nt_node(num_s);
    }
    if (p <= 52 && alg_op(63, 13, num_s, 5) == 1) {
        let dv = 1;
        let j = 0;
        while (j < p) { dv = dv * 2; j = j + 1; }
        let nv = alg_op(63, 13, num_s, 6);
        if (neg == 1) { nv = 0 - nv; }
        return mknum(nv, dv);
    }
    let pid = as_op(20, 15, p, 0);
    if (pid == 0) { return 0; }
    if (num_s == "1") {
        if (neg == 1) { return as_op(20, 14, mknum(-1, 1), pid); }
        return pid;
    }
    if (alg_op(63, 13, num_s, 5) == 1) {
        let nv2 = alg_op(63, 13, num_s, 6);
        if (neg == 1) { nv2 = 0 - nv2; }
        return as_op(20, 14, mknum(nv2, 1), pid);
    }
    let mid = as_op(20, 14, mkbig(num_s), pid);
    if (neg == 1) { return as_op(20, 14, mknum(-1, 1), mid); }
    return mid;
}

fn sl_tt_even_pow(arg, packed) {
    let n = packed % 1000000;
    let kind = (packed - n) / 1000000;
    let m = n / 2;
    let fast = 0;
    if (n > 12) { fast = 1; }
    let c = "1";
    list_begin();
    let k = 0;
    while (k < m) {
        let is_neg = 0;
        if (kind == K_SIN && ((m - k) % 2) == 1) { is_neg = 1; }
        let co = sl_tt_pow2_frac(c, n - 1, is_neg);
        if (co == 0) { return 0; }
        let ct = alg_op(1, K_COS, mkmul(mknum(n - 2 * k, 1), arg), 0);
        if (fast == 1) { list_add(as_op(20, 14, co, ct)); }
        else { list_add(mkmul(co, ct)); }
        c = nt_div(nt_mul(c, alg_op(63, 8, n - k, 0)), alg_op(63, 8, k + 1, 0));
        k = k + 1;
    }
    let last_co = sl_tt_pow2_frac(c, n, 0);
    if (last_co == 0) { return 0; }
    list_add(last_co);
    let cur = list_end();
    let cnt = m + 1;
    while (cnt > 1) {
        list_begin();
        let half = 0;
        let idx = 1;
        while (idx <= cnt) {
            if (idx + 1 <= cnt) {
                let lnode = as_op(20, 10, cur, idx);
                let rnode = as_op(20, 10, cur, idx + 1);
                if (fast == 1) { list_add(as_op(20, 13, lnode, rnode)); }
                else { list_add(mkadd(lnode, rnode)); }
                half = half + 1;
            } else {
                list_add(as_op(20, 10, cur, idx));
                half = half + 1;
            }
            idx = idx + 2;
        }
        cur = list_end();
        cnt = half;
    }
    return as_op(20, 10, cur, 1);
}

fn sl_sx_bisect(a, b, fa, expr) {
    let lo = a;
    let hi = b;
    let flo = fa;
    let root = 0;
    let i = 0;
    while (i < 50 && root == 0) {
        let m = (lo + hi) / 2;
        let fm = sx_op(3, 5, m, expr);
        if (sx_op(3, 2, 0, 0) == 0) {
            i = 60;
        } else {
            if (sl_sx_abs(fm) <= 1 / 1000000000000 || (hi - lo) <= 1 / 1000000000000) {
                root = m;
            } else {
                if ((flo < 0 && fm > 0) || (flo > 0 && fm < 0)) {
                    hi = m;
                } else {
                    lo = m;
                    flo = fm;
                }
            }
        }
        i = i + 1;
    }
    if (root == 0) { root = (lo + hi) / 2; }
    return root;
}

fn sl_sx_num_scan(a, b, step, expr) {
    let prev_ok = 0;
    let px = 0;
    let pf = 0;
    let x = a;
    while (x <= b) {
        let f = sx_op(3, 5, x, expr);
        if (sx_op(3, 2, 0, 0) == 1) {
            if (prev_ok == 1 && sl_sx_abs(pf) <= 1 / 100000000000 && sl_sx_abs(f) <= 1 / 100000000000) {
                let fmid = sx_op(3, 5, (px + x) / 2, expr);
                if (sx_op(3, 2, 0, 0) == 1 && sl_sx_abs(fmid) <= 1 / 100000000000) {
                    return -1;
                }
            }
            if (sl_sx_abs(f) <= 1 / 1000000000) {
                sx_op(3, 6, x, 0);
            }
            if (prev_ok == 1) {
                if ((pf < 0 && f > 0) || (pf > 0 && f < 0)) {
                    sx_op(3, 6, sl_sx_bisect(px, x, pf, expr), 0);
                }
            }
            prev_ok = 1;
            px = x;
            pf = f;
        } else {
            prev_ok = 0;
        }
        x = x + step;
    }
    return 0;
}

fn sl_sx_numeric_run(expr) {
    if (sl_sx_num_scan(-20, 20, 1 / 4, expr) == -1) { return 0; }
    if (sl_sx_num_scan(-100, -20, 1, expr) == -1) { return 0; }
    if (sl_sx_num_scan(20, 100, 1, expr) == -1) { return 0; }
    if (sx_op(3, 7, 0, 0) > 0) { return 2; }
    return 1;
}

fn sl_fn_tidy_walk(n) {
    if (n == 0) { return 0; }
    let hit = as_op(20, 6, n, 0);
    if (hit != 0) { return hit; }
    let k = nk(n);
    let r = n;
    if (k == K_ADD) {
        let va = sl_fn_tidy_walk(na(n));
        let vb = sl_fn_tidy_walk(nb(n));
        if (va == 0 || vb == 0) { return 0; }
        r = mkadd(va, vb);
        if (r != 0) { r = as_op(20, 8, 1, r); }
    } else {
        if (k == K_MUL) {
            let ma = sl_fn_tidy_walk(na(n));
            let mb = sl_fn_tidy_walk(nb(n));
            if (ma == 0 || mb == 0) { return 0; }
            r = mkmul(ma, mb);
            if (r != 0) { r = as_op(20, 8, 2, r); }
        } else {
            if (k == K_POW) {
                let pb = sl_fn_tidy_walk(na(n));
                if (pb == 0) { return 0; }
                r = mkpow(pb, nnum(n));
            } else {
                if (k == K_POWE) {
                    let ea = sl_fn_tidy_walk(na(n));
                    let eb = sl_fn_tidy_walk(nb(n));
                    if (ea == 0 || eb == 0) { return 0; }
                    r = mkpowexpr(ea, eb);
                } else {
                    if (k == K_CMP) {
                        let ca = sl_fn_tidy_walk(na(n));
                        let cb = sl_fn_tidy_walk(nb(n));
                        if (ca == 0 || cb == 0) { return 0; }
                        if (ca != na(n) || cb != nb(n)) { r = sl_mk_cmp(ca, cb, nnum(n)); }
                    } else {
                        if (k == K_VEC || k == K_LIST) {
                            let cn = as_op(20, 8, 3, n);
                            let ci = 1;
                            while (ci <= cn) {
                                if (sl_fn_tidy_walk(as_op(20, 10, n, ci)) == 0) { return 0; }
                                ci = ci + 1;
                            }
                            as_op(20, 8, 4, k);
                            ci = 1;
                            while (ci <= cn) {
                                as_op(20, 8, 5, as_op(20, 6, as_op(20, 10, n, ci), 0));
                                ci = ci + 1;
                            }
                            r = as_op(20, 8, 6, 0);
                        } else {
                            if (k == K_UNKNOWN) {
                                let vu = sl_fn_tidy_walk(na(n));
                                if (vu == 0) { return 0; }
                                r = sp_op(13, n, vu, 0);
                            } else {
                                if (k == K_PSI) {
                                    let pa = sl_fn_tidy_walk(na(n));
                                    let pb2 = sl_fn_tidy_walk(nb(n));
                                    if (pa == 0 || pb2 == 0) { return 0; }
                                    r = sl_psi_make(pa, pb2);
                                } else {
                                    if ((k >= K_SIN && k <= K_ATAN) || k == K_SGN || k == K_APPROX) {
                                        let vf = sl_fn_tidy_walk(na(n));
                                        if (vf == 0) { return 0; }
                                        r = alg_op(1, k, vf, 0);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if (r == 0) { return 0; }
    return as_op(20, 7, n, r);
}

fn sl_filter_raw_dens(res_list, nvars) {
    let cnt = as_op(20, 8, 3, res_list);
    if (cnt == 0) { return res_list; }
    let first = as_op(20, 10, res_list, 1);
    if (nvars >= 2 && nk(first) != K_LIST) {
        if (as_op(20, 9, res_list, 1) == 1) { return res_list; }
        list_begin();
        return list_end();
    }
    let is_v = 0;
    if (nvars >= 2) { is_v = 1; }
    list_begin();
    let kept = 0;
    let i = 1;
    while (i <= cnt) {
        let el = as_op(20, 10, res_list, i);
        if (as_op(20, 9, el, is_v) == 1) {
            list_add(el);
            kept = kept + 1;
        }
        i = i + 1;
    }
    let out = list_end();
    if (kept == cnt) { return res_list; }
    if (is_v == 1 && kept == 1) { return as_op(20, 10, out, 1); }
    return out;
}

fn ineq_main(op, a, vname) {
    if (op == 2) { return sl_as_validate(a); }
    if (op == 3) { return sl_as_list_node(a); }
    if (op == 4) { return sl_as_add_bound(a, vname); }
    if (op == 5) { return sl_ast_unwrap(a, vname, 0); }
    if (op == 6) { return sl_defint_run(a, vname); }
    if (op == 7) { return sl_simp_cmp(a); }
    if (op == 8) { return sl_apint_run(a, vname); }
    if (op == 9) { return sl_gcd_lcm(a, vname, 0); }
    if (op == 10) { return sl_gcd_lcm(a, vname, 1); }
    if (op == 11) { return sl_trigtrans(a, vname); }
    if (op == 12) { return sl_limit_run(a, vname); }
    if (op == 13) { return sl_cmd_groebner(a, vname); }
    if (op == 14) { return sl_rn_up_deriv(a); }
    if (op == 15) { return sl_rn_up_add(a, vname); }
    if (op == 16) { return sl_rn_up_mul(a, vname); }
    if (op == 17) { return sl_rn_save_hs(a, vname); }
    if (op == 18) { return sl_rn_restore_hs(); }
    if (op == 19) { return sl_rmp_deg_ext(a, vname, 0); }
    if (op == 20) { return sl_rmp_deg_ext(a, vname, 1); }
    if (op == 21) { return sl_rmp_div_mono(a, vname); }
    if (op == 22) { return sl_rmp_gcd_or_div(a, vname, 0); }
    if (op == 23) { return sl_psi_make(a, vname); }
    if (op == 24) { return sl_psi_approx(a); }
    if (op == 25) { return sl_fold_gamma_leaf(a); }
    if (op == 26) { return sl_specfunc_make(a, vname); }
    if (op == 27) { return sl_rmp_gcd_or_div(a, vname, 1); }
    if (op == 28) { return sl_rmp_partial(a, vname); }
    if (op == 29) { return sl_ahf_amc(a, vname); }
    if (op >= 30 && op <= 37) { return sl_mk_cmp(a, vname, op - 30); }
    if (op == 38) { return sl_cont_op(a, vname); }
    if (op == 39) { return sl_mk_func_cold(a, vname); }
    if (op == 40) { return sl_mk_pow_expr_cold(a, vname); }
    if (op == 41) { return sl_tt_scan(a, vname); }
    if (op == 42) { return sl_as_strict_rc(a); }
    if (op == 43) { return sl_fa_scan(a, vname); }
    if (op == 44) { return sl_fa_recip_walk(a); }
    if (op == 45) { return sl_rules_apply(a); }
    if (op == 46) { return sl_fn_tidy_walk(a); }
    if (op == 47) { return sl_filter_raw_dens(a, vname); }
    if (op == 48) { return sl_tt_even_pow(a, vname); }
    if (op == 49) { return sl_sx_numeric_run(a); }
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
