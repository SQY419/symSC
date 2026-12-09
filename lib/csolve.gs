# Complex polynomial solver used by the csolve command.
#
# The real solver (lang/solve.sl on the VM) deliberately filters real roots.
# csolve reuses the same polynomial preparation and factor engine, but keeps
# the complex roots: linear, quadratic (negative discriminant), x^n = c and
# anything the real factorizer splits into those shapes.

list cs_roots;
list cs_all;

func cs_root_dup(node) {
    local i = 1;
    until i > length(cs_roots) {
        if nd_sig[cs_roots[i]] == nd_sig[$node] {
            return true;
        }
        i++;
    }
    return false;
}

proc cs_root_add node {
    if $node != 0 and cs_root_dup($node) == false {
        add $node to cs_roots;
    }
}

proc cs_all_add node {
    if $node == 0 { return 0; }
    local i = 1;
    until i > length(cs_all) {
        if nd_sig[cs_all[i]] == nd_sig[$node] {
            return 0;
        }
        i++;
    }
    add $node to cs_all;
}

func cs_list_from_roots() {
    ctb_begin K.List;
    local i = 1;
    until i > length(cs_roots) {
        ctb_add cs_roots[i];
        i++;
    }
    ctb_end;
    return ctb_out;
}

func cs_neg(node) {
    mk_neg $node;
    return mk_neg;
}

func cs_add(a, b) {
    mk_add $a, $b;
    return mk_add;
}

func cs_mul(a, b) {
    mk_mul $a, $b;
    return mk_mul;
}

func cs_pow(a, e) {
    mk_pow $a, $e;
    return mk_pow;
}

func cs_sqrt(a) {
    if $a != 0 and nd_kind[$a] == K.Big {
        local txt = nd_txt[$a];
        if length(txt) > 0 and txt[1] != "-" {
            bi_root_str txt, 2;
            if err == "" and bi_root_str != "" {
                local max_s = MAX_SAFE & "";
                if bi_cmp_str(bi_root_str, max_s) <= 0 {
                    mk_num bi_root_str + 0, 1;
                    return mk_num;
                }
                mk_big bi_root_str;
                return mk_big;
            }
            err = "";
        }
    }
    mk_func K.Sqrt, $a;
    return mk_func;
}

func cs_trig(kind, arg) {
    mk_func $kind, $arg;
    local r = mk_func;
    trig_simplify r;
    if err == "" and trig_simplify != 0 { r = trig_simplify; }
    return r;
}

# Coefficient of x^k in the prepared polynomial.
var cs_gmode = 0;
list cs_gcoefs;
var cs_gdeg = 0;

func cs_coef(k) {
    if cs_gmode == 1 {
        if $k < 0 or $k > cs_gdeg {
            mk_num 0, 1;
            return mk_num;
        }
        return cs_gcoefs[$k + 1];
    }
    return solve_poly_coef($k);
}

list cs_hv_stk;
list cs_hv_arr;
list cs_pco;
list cs_psb;
list cs_psl;
list cs_psg;
list cs_pstk_n;
list cs_pstk_s;

func cs_has_var(root, vn) {
    if $root == 0 { return 0; }
    delete cs_hv_stk;
    local sp = 1;
    add $root to cs_hv_stk;
    local found = 0;
    until sp == 0 or found == 1 {
        local x = cs_hv_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.Var and nd_txt[x] == $vn {
            found = 1;
        } elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(cs_hv_stk) { add nd_b[x] to cs_hv_stk; } else { cs_hv_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(cs_hv_stk) { add nd_a[x] to cs_hv_stk; } else { cs_hv_stk[sp] = nd_a[x]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or k == K.Approx or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
            sp++;
            if sp > length(cs_hv_stk) { add nd_a[x] to cs_hv_stk; } else { cs_hv_stk[sp] = nd_a[x]; }
        }
    }
    return found;
}

proc cs_p_const n, c {
    cs_psb[$n] = length(cs_pco) + 1;
    cs_psl[$n] = 1;
    cs_psg[$n] = 1;
    add $c to cs_pco;
}

func cs_p_add(a, b, dst) {
    local la = cs_psl[$a];
    local lb = cs_psl[$b];
    local len = la;
    if lb > len { len = lb; }
    cs_psb[$dst] = length(cs_pco) + 1;
    cs_psl[$dst] = len;
    cs_psg[$dst] = 1;
    local sa = cs_psb[$a];
    local sb = cs_psb[$b];
    local i = 0;
    until i >= len {
        local ca = 0;
        local cb = 0;
        if i < la { ca = cs_pco[sa + i]; }
        if i < lb { cb = cs_pco[sb + i]; }
        local s = 0;
        if ca == 0 or is_zero(ca) { s = cb; }
        elif cb == 0 or is_zero(cb) { s = ca; }
        else { s = cs_add(ca, cb); }
        if s == 0 {
            mk_num 0, 1;
            s = mk_num;
        }
        if err != "" { return 0; }
        add s to cs_pco;
        i++;
    }
    return 1;
}

func cs_p_mul(a, b, dst) {
    local la = cs_psl[$a];
    local lb = cs_psl[$b];
    local len = la + lb - 1;
    if len > 25 { return 0; }
    cs_psb[$dst] = length(cs_pco) + 1;
    cs_psl[$dst] = len;
    cs_psg[$dst] = 1;
    local sa = cs_psb[$a];
    local sb = cs_psb[$b];
    local base = length(cs_pco);
    mk_num 0, 1;
    local z0 = mk_num;
    local k = 0;
    until k >= len {
        add z0 to cs_pco;
        k++;
    }
    local i = 0;
    until i >= la {
        local ca = cs_pco[sa + i];
        if is_zero(ca) == false {
            local j = 0;
            until j >= lb {
                local cb = cs_pco[sb + j];
                if is_zero(cb) == false {
                    local pr = cs_mul(ca, cb);
                    if err != "" or pr == 0 { return 0; }
                    local idx = base + i + j + 1;
                    local cur = cs_pco[idx];
                    if is_zero(cur) { cs_pco[idx] = pr; }
                    else {
                        cs_pco[idx] = cs_add(cur, pr);
                        if err != "" or cs_pco[idx] == 0 { return 0; }
                    }
                }
                j++;
            }
        }
        i++;
    }
    return 1;
}

func cs_p_tmp() {
    add 0 to cs_psb;
    add 0 to cs_psl;
    add 0 to cs_psg;
    return length(cs_psb);
}

func cs_p_pow(a, e, dst) {
    if $e < 0 or $e > 24 { return 0; }
    if $e == 0 {
        mk_num 1, 1;
        cs_p_const $dst, mk_num;
        return 1;
    }
    if $e == 1 {
        cs_psb[$dst] = cs_psb[$a];
        cs_psl[$dst] = cs_psl[$a];
        cs_psg[$dst] = 1;
        return 1;
    }
    local base = cs_p_tmp();
    cs_psb[base] = cs_psb[$a];
    cs_psl[base] = cs_psl[$a];
    cs_psg[base] = 1;
    local acc = cs_p_tmp();
    mk_num 1, 1;
    cs_p_const acc, mk_num;
    local ex = $e;
    until ex <= 0 {
        if ex % 2 == 1 {
            local t1 = cs_p_tmp();
            if cs_p_mul(acc, base, t1) == 0 { return 0; }
            cs_psb[acc] = cs_psb[t1];
            cs_psl[acc] = cs_psl[t1];
        }
        ex = floor(ex / 2);
        if ex > 0 {
            local t2 = cs_p_tmp();
            if cs_p_mul(base, base, t2) == 0 { return 0; }
            cs_psb[base] = cs_psb[t2];
            cs_psl[base] = cs_psl[t2];
        }
    }
    cs_psb[$dst] = cs_psb[acc];
    cs_psl[$dst] = cs_psl[acc];
    cs_psg[$dst] = 1;
    return 1;
}

func cs_prep_general(e, v) {
    cs_gmode = 0;
    delete cs_gcoefs;
    cs_gdeg = 0;
    if $e == 0 { return 0; }
    local vn = norm_ident($v);
    delete cs_pco;
    delete cs_psb;
    delete cs_psl;
    delete cs_psg;
    delete cs_pstk_n;
    delete cs_pstk_s;
    local i = 1;
    until i > node_count {
        add 0 to cs_psb;
        add 0 to cs_psl;
        add 0 to cs_psg;
        i++;
    }
    local sp = 1;
    add $e to cs_pstk_n;
    add 0 to cs_pstk_s;
    local ok = 1;
    until sp == 0 or ok == 0 {
        local n = cs_pstk_n[sp];
        local st = cs_pstk_s[sp];
        sp--;
        if st == 0 {
            if cs_has_var(n, vn) == 0 {
                cs_p_const n, n;
            } else {
                sp++;
                if sp > length(cs_pstk_n) { add n to cs_pstk_n; add 1 to cs_pstk_s; }
                else { cs_pstk_n[sp] = n; cs_pstk_s[sp] = 1; }
                local k0 = nd_kind[n];
                if k0 == K.Add or k0 == K.Mul {
                    sp++;
                    if sp > length(cs_pstk_n) { add nd_b[n] to cs_pstk_n; add 0 to cs_pstk_s; }
                    else { cs_pstk_n[sp] = nd_b[n]; cs_pstk_s[sp] = 0; }
                    sp++;
                    if sp > length(cs_pstk_n) { add nd_a[n] to cs_pstk_n; add 0 to cs_pstk_s; }
                    else { cs_pstk_n[sp] = nd_a[n]; cs_pstk_s[sp] = 0; }
                } elif k0 == K.Pow {
                    if nd_den[n] != 1 or nd_num[n] < 0 or nd_num[n] > 24 {
                        ok = 0;
                    } else {
                        sp++;
                        if sp > length(cs_pstk_n) { add nd_a[n] to cs_pstk_n; add 0 to cs_pstk_s; }
                        else { cs_pstk_n[sp] = nd_a[n]; cs_pstk_s[sp] = 0; }
                    }
                } elif k0 == K.PowE {
                    local eb = nd_b[n];
                    if cs_has_var(eb, vn) == 1 or nd_kind[eb] != K.Num or nd_den[eb] != 1 or nd_num[eb] < 0 or nd_num[eb] > 24 {
                        ok = 0;
                    } else {
                        sp++;
                        if sp > length(cs_pstk_n) { add nd_a[n] to cs_pstk_n; add 0 to cs_pstk_s; }
                        else { cs_pstk_n[sp] = nd_a[n]; cs_pstk_s[sp] = 0; }
                    }
                } elif k0 != K.Var {
                    ok = 0;
                }
            }
        } else {
            local k = nd_kind[n];
            if k == K.Var {
                cs_psb[n] = length(cs_pco) + 1;
                cs_psl[n] = 2;
                cs_psg[n] = 1;
                mk_num 0, 1;
                add mk_num to cs_pco;
                mk_num 1, 1;
                add mk_num to cs_pco;
            } elif k == K.Add {
                if cs_p_add(nd_a[n], nd_b[n], n) == 0 { ok = 0; }
            } elif k == K.Mul {
                if cs_p_mul(nd_a[n], nd_b[n], n) == 0 { ok = 0; }
            } elif k == K.Pow {
                if cs_p_pow(nd_a[n], nd_num[n], n) == 0 { ok = 0; }
            } elif k == K.PowE {
                if cs_p_pow(nd_a[n], nd_num[nd_b[n]], n) == 0 { ok = 0; }
            } else {
                ok = 0;
            }
        }
    }
    if ok == 0 or cs_psg[$e] == 0 or err != "" {
        err = "";
        return 0;
    }
    local sb = cs_psb[$e];
    local sl = cs_psl[$e];
    local j = 0;
    until j >= sl {
        local cj = cs_pco[sb + j];
        local sc = solve_simp(cj);
        if err == "" and sc != 0 { cj = sc; }
        local ncj = cx_normalize(cj);
        if err == "" and ncj != 0 { cj = ncj; } else { err = ""; }
        add cj to cs_gcoefs;
        j++;
    }
    local d = sl - 1;
    until d <= 0 or is_zero(cs_gcoefs[d + 1]) == false {
        d--;
    }
    cs_gdeg = d;
    cs_gmode = 1;
    return 1;
}

func cs_linear_root() {
    local a = cs_coef(1);
    local b = cs_coef(0);
    local nb = cs_neg(b);
    local inv = cs_pow(a, -1);
    local r = solve_simp(cs_mul(nb, inv));
    local nr = cx_normalize(r);
    if err == "" and nr != 0 { return nr; }
    err = "";
    return r;
}

func cs_quadratic_roots() {
    local a = cs_coef(2);
    local b = cs_coef(1);
    local c = cs_coef(0);
    if cx_needs(a) or cx_needs(b) or cx_needs(c) {
        local b2 = cs_pow(b, 2);
        mk_num 4, 1;
        local four = cs_mul(mk_num, a);
        four = cs_mul(four, c);
        local disc = cx_normalize(solve_simp(cs_add(b2, cs_neg(four))));
        mk_num 2, 1;
        local den = cs_mul(mk_num, a);
        local dinv = cs_pow(den, -1);
        local base = cx_normalize(solve_simp(cs_mul(cs_neg(b), dinv)));
        if is_zero(disc) {
            cs_root_add base;
        } else {
            local sqc = cx_normalize(cs_sqrt(disc));
            local d1 = cx_normalize(solve_simp(cs_mul(sqc, dinv)));
            cs_root_add cx_normalize(solve_simp(cs_add(base, cs_neg(d1))));
            cs_root_add cx_normalize(solve_simp(cs_add(base, d1)));
        }
        return cs_list_from_roots();
    }
    if cx_is_neg_real(a) {
        a = cs_neg(a);
        b = cs_neg(b);
        c = cs_neg(c);
    }
    local b2 = cs_pow(b, 2);
    mk_num 4, 1;
    local four = cs_mul(mk_num, a);
    four = cs_mul(four, c);
    local disc = solve_simp(cs_add(b2, cs_neg(four)));
    mk_num 2, 1;
    local den = cs_mul(mk_num, a);
    local dinv = cs_pow(den, -1);
    local base = solve_simp(cs_mul(cs_neg(b), dinv));
    if is_zero(disc) {
        cs_root_add base;
    } elif cx_is_neg_real(disc) {
        local nd = solve_simp(cs_neg(disc));
        local sq = solve_simp(cs_sqrt(nd));
        local im = solve_simp(cs_mul(sq, dinv));
        cs_root_add cx_build(base, cs_neg(im));
        cs_root_add cx_build(base, im);
    } else {
        local sq = solve_simp(cs_mul(cs_sqrt(disc), dinv));
        cs_root_add solve_simp(cs_add(base, cs_neg(sq)));
        cs_root_add solve_simp(cs_add(base, sq));
    }
    return cs_list_from_roots();
}

func cs_root_of_magnitude(mag, n) {
    if $n == 2 {
        return cs_sqrt($mag);
    }
    mk_num 1, $n;
    local e = mk_num;
    mk_pow_expr $mag, e;
    return mk_pow_expr;
}

# All n roots of x^n = rhs (supports real, irrational, big and complex rhs).
func cs_binomial_roots(n, rhs) {
    if is_zero($rhs) {
        mk_num 0, 1;
        cs_root_add mk_num;
        return cs_list_from_roots();
    }
    if cx_needs($rhs) {
        cx_pair $rhs;
        if err == "" and cx_pok and is_zero(cx_pi) == false {
            local re0 = cx_pr;
            local im0 = cx_pi;
            local theta0 = cx_arg(re0, im0);
            if cx_arg_ok and theta0 != 0 {
                local mag2 = solve_simp(cs_add(cs_pow(re0, 2), cs_pow(im0, 2)));
                local mag = solve_simp(cs_sqrt(mag2));
                local r = solve_simp(cs_root_of_magnitude(mag, $n));
                mk_var "pi";
                local piv = mk_var;
                mk_num 1, $n;
                local invn = mk_num;
                local k = 0;
                until k >= $n or err != "" {
                    local ang = theta0;
                    if k > 0 {
                        mk_num 2 * k, 1;
                        ang = solve_simp(cs_add(theta0, cs_mul(mk_num, piv)));
                    }
                    ang = solve_simp(cs_mul(ang, invn));
                    local cv = cs_trig(K.Cos, ang);
                    local sv = cs_trig(K.Sin, ang);
                    local re = solve_simp(cs_mul(r, cv));
                    local im = solve_simp(cs_mul(r, sv));
                    cs_root_add cx_build(re, im);
                    k++;
                }
                return cs_list_from_roots();
            }
        }
        err = "";
    }
    local mag = $rhs;
    local offset = 0;
    if cx_is_neg_real($rhs) {
        mag = solve_simp(cs_neg($rhs));
        offset = 1;
    }
    local r = solve_simp(cs_root_of_magnitude(mag, $n));
    local k = 0;
    until k >= $n or err != "" {
        local num = offset + 2 * k;
        mk_num num, $n;
        local coeff = mk_num;
        mk_var "pi";
        local pi = mk_var;
        local ang = cs_mul(coeff, pi);
        local cv = cs_trig(K.Cos, ang);
        local sv = cs_trig(K.Sin, ang);
        local re = solve_simp(cs_mul(r, cv));
        local im = solve_simp(cs_mul(r, sv));
        cs_root_add cx_build(re, im);
        k++;
    }
    return cs_list_from_roots();
}

# Does the prepared polynomial have only the leading and constant terms?
func cs_is_binomial(d) {
    local k = 1;
    until k >= $d {
        local c = cs_coef(k);
        if is_zero(c) == false {
            return false;
        }
        k++;
    }
    return true;
}

func cs_solve_prepared(d) {
    if $d == 1 {
        cs_root_add cs_linear_root();
        return cs_list_from_roots();
    }
    if $d == 2 {
        return cs_quadratic_roots();
    }
    if cs_is_binomial($d) {
        local a = cs_coef($d);
        local b = cs_coef(0);
        local rhs = solve_simp(cs_mul(cs_neg(b), cs_pow(a, -1)));
        return cs_binomial_roots($d, rhs);
    }
    return 0;
}

# Try the real factorizer.  Exact factors stay exact; an irreducible cubic or
# quartic factor is solved numerically and merged with the exact roots.  This
# keeps e.g. the two quadratic surds of x^5+x+1 while still returning its three
# cubic roots.
func cs_try_factor(e, v) {
    local fp = solve_factor_prep($e, $v);
    if err != "" or fp == 0 {
        err = "";
        return 0;
    }
    local nf = solve_factor_count();
    if nf <= 1 {
        return 0;
    }
    delete cs_roots;
    delete cs_all;
    local fi = 1;
    until fi > nf or err != "" {
        local f = solve_factor(fi);
        local ok = solve_prep_single(f, $v);
        if err != "" or ok == 0 {
            return 0;
        }
        local d = solve_deg;
        if d >= 1 {
            local sub = cs_solve_prepared(d);
            if sub == 0 {
                if d >= 3 and d <= 8 {
                    nz_d = d;
                    sub = cs_numeric_roots();
                }
                if sub == 0 {
                    return 0;
                }
            }
            local k = 1;
            until k > nd_den[sub] {
                cs_all_add ct_elems[nd_num[sub] + k - 1];
                k++;
            }
            delete cs_roots;
        }
        fi++;
    }
    delete cs_roots;
    local i = 1;
    until i > length(cs_all) {
        add cs_all[i] to cs_roots;
        i++;
    }
    return cs_list_from_roots();
}

# ---------------------------------------------------------- numeric fallback
# Durand-Kerner on the real coefficients of the prepared polynomial.  This is
# only reached for irreducible cubics and higher degrees that have no exact
# closed form in the supported subset.

list nz_r;
list nz_i;
list nz_cr;
list nz_ci;
list nz_scr;
list nz_sci;
list nz_orig_cr;
list nz_orig_ci;
list nz_shift_c;
list nz_old_r;
list nz_old_i;
list nz_tried_c0;
var nz_d = 0;
var nz_or = 0;
var nz_oi = 0;
var cs_has_imag_coeff = false;

proc nz_mul ar, ai, br, bi {
    nz_or = $ar * $br - $ai * $bi;
    nz_oi = $ar * $bi + $ai * $br;
}

proc nz_div ar, ai, br, bi {
    local den = $br * $br + $bi * $bi;
    if den == 0 or not is_finite_num(den) {
        nz_or = 0;
        nz_oi = 0;
    } else {
        nz_or = ($ar * $br + $ai * $bi) / den;
        nz_oi = ($ai * $br - $ar * $bi) / den;
    }
}

proc nz_eval_arr zr, zi, use_scaled {
    local rr = 0;
    local ri = 0;
    if $use_scaled == 1 {
        rr = nz_scr[nz_d + 1];
        ri = nz_sci[nz_d + 1];
    } else {
        rr = nz_cr[nz_d + 1];
        ri = nz_ci[nz_d + 1];
    }
    local k = nz_d;
    until k < 1 {
        nz_mul rr, ri, $zr, $zi;
        if $use_scaled == 1 {
            rr = nz_or + nz_scr[k];
            ri = nz_oi + nz_sci[k];
        } else {
            rr = nz_or + nz_cr[k];
            ri = nz_oi + nz_ci[k];
        }
        k--;
    }
    nz_or = rr;
    nz_oi = ri;
}

proc nz_eval_deriv zr, zi {
    local rr = nz_d * nz_cr[nz_d + 1];
    local ri = nz_d * nz_ci[nz_d + 1];
    local k = nz_d - 1;
    until k < 1 {
        nz_mul rr, ri, $zr, $zi;
        rr = nz_or + k * nz_cr[k + 1];
        ri = nz_oi + k * nz_ci[k + 1];
        k--;
    }
    nz_or = rr;
    nz_oi = ri;
}

func cs_numeric_coeffs() {
    delete nz_cr;
    delete nz_ci;
    cs_has_imag_coeff = false;
    local k = 0;
    until k > nz_d {
        local c = cs_coef(k);
        if cx_needs(c) {
            cx_pair c;
            if err != "" or cx_pok == false {
                err = "";
                return false;
            }
            local re_n = cx_pr;
            local im_n = cx_pi;
            if is_zero(im_n) == false { cs_has_imag_coeff = true; }
            eval_expr re_n;
            if err != "" or not is_finite_num(eval_expr) { err = ""; return false; }
            add eval_expr to nz_cr;
            eval_expr im_n;
            if err != "" or not is_finite_num(eval_expr) { err = ""; return false; }
            add eval_expr to nz_ci;
        } else {
            eval_expr c;
            if err != "" or not is_finite_num(eval_expr) {
                err = "";
                return false;
            }
            add eval_expr to nz_cr;
            add 0 to nz_ci;
        }
        k++;
    }
    return true;
}

proc cs_dk_solve_scaled deg, scale_r {
    delete nz_r;
    delete nz_i;
    local sr = 1;
    local si = 0;
    local br = 0.4;
    local bi = 0.9;
    local k = 1;
    until k > $deg {
        add sr to nz_r;
        add si to nz_i;
        nz_mul sr, si, br, bi;
        sr = nz_or;
        si = nz_oi;
        k++;
    }
    local iter = 0;
    local maxd = 1;
    until iter >= 240 or maxd < 0.0000000000001 {
        maxd = 0;
        k = 1;
        until k > $deg {
            local zr = nz_r[k];
            local zi = nz_i[k];
            nz_eval_arr zr, zi, 1;
            local pr = nz_or;
            local pi = nz_oi;
            local dr = 1;
            local di = 0;
            local j = 1;
            until j > $deg {
                if j != k {
                    nz_mul dr, di, zr - nz_r[j], zi - nz_i[j];
                    dr = nz_or;
                    di = nz_oi;
                }
                j++;
            }
            nz_div pr, pi, dr, di;
            local qr = nz_or;
            local qi = nz_oi;
            nz_r[k] = zr - qr;
            nz_i[k] = zi - qi;
            local zmag = sqrt(zr * zr + zi * zi);
            if zmag < 1 { zmag = 1; }
            local dmag = sqrt(qr * qr + qi * qi) / zmag;
            if dmag > maxd { maxd = dmag; }
            k++;
        }
        iter++;
    }
    k = 1;
    until k > $deg {
        nz_r[k] = nz_r[k] * $scale_r;
        nz_i[k] = nz_i[k] * $scale_r;
        k++;
    }
}

func cs_calc_scale(deg) {
    local rmax = 0;
    local k = 0;
    until k >= $deg {
        local mag = sqrt(nz_cr[k + 1] * nz_cr[k + 1] + nz_ci[k + 1] * nz_ci[k + 1]);
        if mag > 0 and is_finite_num(mag) {
            local rk = 1;
            if mag > 0 {
                rk = antiln(ln(mag) / ($deg - k));
            }
            if is_finite_num(rk) and rk > rmax { rmax = rk; }
        }
        k++;
    }
    if rmax <= 0 or not is_finite_num(rmax) { return 1; }
    return rmax;
}

proc cs_build_scaled deg, scale_r {
    delete nz_scr;
    delete nz_sci;
    local k = 0;
    until k > $deg {
        add nz_cr[k + 1] to nz_scr;
        add nz_ci[k + 1] to nz_sci;
        k++;
    }
    local rp = 1;
    k = $deg - 1;
    until k < 0 {
        rp = rp * $scale_r;
        if rp != 0 and is_finite_num(rp) {
            nz_scr[k + 1] = nz_scr[k + 1] / rp;
            nz_sci[k + 1] = nz_sci[k + 1] / rp;
        }
        k--;
    }
}

proc cs_refine_newton k {
    local zr = nz_r[$k];
    local zi = nz_i[$k];
    local it = 0;
    until it >= 6 {
        nz_eval_arr zr, zi, 0;
        local pr = nz_or;
        local pi = nz_oi;
        local pm = sqrt(pr * pr + pi * pi);
        if pm == 0 { it = 6; } else {
            nz_eval_deriv zr, zi;
            local ddr = nz_or;
            local ddi = nz_oi;
            local dm = ddr * ddr + ddi * ddi;
            if dm == 0 { it = 6; } else {
                nz_div pr, pi, ddr, ddi;
                local nr = zr - nz_or;
                local ni = zi - nz_oi;
                nz_eval_arr nr, ni, 0;
                local npm = sqrt(nz_or * nz_or + nz_oi * nz_oi);
                if is_finite_num(npm) and npm < pm {
                    zr = nr;
                    zi = ni;
                } else {
                    it = 6;
                }
            }
        }
        it++;
    }
    nz_r[$k] = zr;
    nz_i[$k] = zi;
}

func cs_try_shift_cluster(deg, c0_val) {
    delete nz_shift_c;
    local k = 0;
    until k > $deg {
        add cs_coef(k) to nz_shift_c;
        k++;
    }
    mk_num $c0_val, 1;
    local cnode = mk_num;
    local i = 1;
    until i > $deg {
        local j = $deg - 1;
        until j < i - 1 {
            local prod = cs_mul(cnode, nz_shift_c[j + 2]);
            local sum = solve_simp(cs_add(nz_shift_c[j + 1], prod));
            if err != "" or sum == 0 { err = ""; return 0; }
            nz_shift_c[j + 1] = sum;
            j--;
        }
        i++;
    }
    delete nz_orig_cr;
    delete nz_orig_ci;
    k = 0;
    until k > $deg {
        add nz_cr[k + 1] to nz_orig_cr;
        add nz_ci[k + 1] to nz_orig_ci;
        k++;
    }
    delete nz_cr;
    delete nz_ci;
    k = 0;
    until k > $deg {
        local sc = nz_shift_c[k + 1];
        if cx_needs(sc) {
            cx_pair sc;
            if err != "" or cx_pok == false { err = ""; return 0; }
            eval_expr cx_pr;
            if err != "" or not is_finite_num(eval_expr) { err = ""; return 0; }
            add eval_expr to nz_cr;
            eval_expr cx_pi;
            if err != "" or not is_finite_num(eval_expr) { err = ""; return 0; }
            add eval_expr to nz_ci;
        } else {
            eval_expr sc;
            if err != "" or not is_finite_num(eval_expr) { err = ""; return 0; }
            add eval_expr to nz_cr;
            add 0 to nz_ci;
        }
        k++;
    }
    local lr = nz_cr[$deg + 1];
    local li = nz_ci[$deg + 1];
    if lr * lr + li * li == 0 { return 0; }
    k = 0;
    until k > $deg {
        nz_div nz_cr[k + 1], nz_ci[k + 1], lr, li;
        nz_cr[k + 1] = nz_or;
        nz_ci[k + 1] = nz_oi;
        k++;
    }
    local sr2 = cs_calc_scale($deg);
    # Pick smallest root scale around c0 when clustered near 0 in shifted coords
    local rmin = sr2;
    k = 0;
    until k >= $deg {
        local m2 = sqrt(nz_cr[k + 1] * nz_cr[k + 1] + nz_ci[k + 1] * nz_ci[k + 1]);
        if m2 > 0 and is_finite_num(m2) {
            local rk2 = antiln(ln(m2) / ($deg - k));
            if is_finite_num(rk2) and rk2 > 0 and rk2 < rmin { rmin = rk2; }
        }
        k++;
    }
    if rmin > 0 and rmin < sr2 { sr2 = rmin; }
    delete nz_old_r;
    delete nz_old_i;
    k = 1;
    until k > $deg {
        add nz_r[k] to nz_old_r;
        add nz_i[k] to nz_old_i;
        k++;
    }
    cs_build_scaled $deg, sr2;
    cs_dk_solve_scaled $deg, sr2;
    k = 1;
    until k > $deg {
        cs_refine_newton k;
        local yr = nz_r[k];
        local yi = nz_i[k];
        local ym = sqrt(yr * yr + yi * yi);
        if ym < abs($c0_val) * 0.1 {
            # Replace the closest root in nz_old_r/nz_old_i
            local best = 1;
            local bestd = -1;
            local cand_r = $c0_val + yr;
            local cand_i = yi;
            local p = 1;
            until p > $deg {
                local dr = nz_old_r[p] - cand_r;
                local di = nz_old_i[p] - cand_i;
                local dd = dr * dr + di * di;
                if bestd < 0 or dd < bestd { bestd = dd; best = p; }
                p++;
            }
            nz_old_r[best] = cand_r;
            nz_old_i[best] = cand_i;
        }
        k++;
    }
    delete nz_r;
    delete nz_i;
    k = 1;
    until k > $deg {
        add nz_old_r[k] to nz_r;
        add nz_old_i[k] to nz_i;
        k++;
    }
    delete nz_cr;
    delete nz_ci;
    k = 1;
    until k > $deg + 1 {
        add nz_orig_cr[k] to nz_cr;
        add nz_orig_ci[k] to nz_ci;
        k++;
    }
    return 1;
}

func cs_numeric_roots() {
    if nz_d < 3 or nz_d > 8 {
        return 0;
    }
    if cs_numeric_coeffs() == false {
        return 0;
    }
    local lr = nz_cr[nz_d + 1];
    local li = nz_ci[nz_d + 1];
    if lr * lr + li * li == 0 {
        return 0;
    }
    local k = 0;
    until k > nz_d {
        nz_div nz_cr[k + 1], nz_ci[k + 1], lr, li;
        nz_cr[k + 1] = nz_or;
        nz_ci[k + 1] = nz_oi;
        k++;
    }
    local c0_zero = is_zero(cs_coef(0));
    local scale_r = cs_calc_scale(nz_d);
    cs_build_scaled nz_d, scale_r;
    cs_dk_solve_scaled nz_d, scale_r;
    k = 1;
    until k > nz_d {
        cs_refine_newton k;
        k++;
    }
    # Check for large clustered roots (|z| > 10) where Horner cancellation can occur;
    # re-expand around rounded integer real center if applicable.
    if cs_has_imag_coeff == false {
        delete nz_tried_c0;
        k = 1;
        until k > nz_d {
            local zr0 = nz_r[k];
            if abs(zr0) > 10 and abs(zr0) < 1000000000 {
                local c0 = round(zr0);
                if c0 != 0 {
                    local seen = false;
                    local ti = 1;
                    until ti > length(nz_tried_c0) or seen {
                        if nz_tried_c0[ti] == c0 { seen = true; }
                        ti++;
                    }
                    if not seen {
                        local close = 0;
                        local p = 1;
                        until p > nz_d {
                            if p != k {
                                local dx = nz_r[p] - zr0;
                                local dy = nz_i[p] - nz_i[k];
                                if sqrt(dx * dx + dy * dy) < abs(zr0) * 0.25 {
                                    close = 1;
                                }
                            }
                            p++;
                        }
                        if close == 1 {
                            add c0 to nz_tried_c0;
                            local ok_sh = cs_try_shift_cluster(nz_d, c0);
                        }
                    }
                }
            }
            k++;
        }
    }
    # Clean near-zero imaginary parts with relative tolerance, and enforce
    # conjugate symmetry for real-coefficient polynomials.
    k = 1;
    until k > nz_d {
        local zr = nz_r[k];
        local zi = nz_i[k];
        local zsc = abs(zr);
        if zsc < 1 { zsc = 1; }
        local itol = 0.00000000001 * zsc;
        if cs_has_imag_coeff { itol = 0.000000000001 * zsc; }
        if abs(zi) < itol { zi = 0; }
        if c0_zero and abs(zr) < 0.000000000001 { zr = 0; }
        nz_r[k] = zr;
        nz_i[k] = zi;
        k++;
    }
    # Sort by real, then imaginary.
    local i = 2;
    until i > nz_d {
        local xr = nz_r[i];
        local xi = nz_i[i];
        local j = i - 1;
        until j < 1 or nz_r[j] < xr or (nz_r[j] == xr and nz_i[j] <= xi) {
            nz_r[j + 1] = nz_r[j];
            nz_i[j + 1] = nz_i[j];
            j--;
        }
        nz_r[j + 1] = xr;
        nz_i[j + 1] = xi;
        i++;
    }
    if cs_has_imag_coeff == false {
        local a = 1;
        until a >= nz_d {
            if nz_i[a] < 0 {
                local best_b = 0;
                local best_d = -1;
                local b = 1;
                until b > nz_d {
                    if nz_i[b] > 0 {
                        local dr = abs(nz_r[a] - nz_r[b]);
                        local di = abs(nz_i[a] + nz_i[b]);
                        local rsc = abs(nz_r[a]);
                        if rsc < 1 { rsc = 1; }
                        local isc = abs(nz_i[a]);
                        if isc < 1 { isc = 1; }
                        if dr <= 0.001 * rsc and di <= 0.001 * isc and (best_d < 0 or dr + di < best_d) {
                            best_d = dr + di;
                            best_b = b;
                        }
                    }
                    b++;
                }
                if best_b != 0 {
                    local rm = (nz_r[a] + nz_r[best_b]) / 2;
                    local im = (abs(nz_i[a]) + abs(nz_i[best_b])) / 2;
                    nz_r[a] = rm;
                    nz_i[a] = 0 - im;
                    nz_r[best_b] = rm;
                    nz_i[best_b] = im;
                }
            }
            a++;
        }
    }
    delete cs_roots;
    k = 1;
    until k > nz_d {
        local zr = nz_r[k];
        local zi = nz_i[k];
        if zi == 0 {
            cs_root_add new_float(zr);
        } else {
            local re = new_float(zr);
            local im = new_float(zi);
            cs_root_add cx_build(re, im);
        }
        k++;
    }
    return cs_list_from_roots();
}

func csolve_poly_node(e, v) {
    cs_gmode = 0;
    local ok = solve_prep_single($e, $v);
    local d = 0;
    if err == "" and ok != 0 {
        d = solve_deg;
    } else {
        err = "";
        if cs_prep_general($e, $v) == 1 {
            d = cs_gdeg;
        } else {
            set_err "csolve 只支持多项式方程";
            return 0;
        }
    }
    delete cs_roots;
    if d == 0 {
        local c = cs_coef(0);
        if is_zero(c) {
            set_err "csolve 方程有无穷多解";
            return 0;
        }
        delete cs_roots;
        return cs_list_from_roots();
    }
    if d <= 2 {
        return cs_solve_prepared(d);
    }
    local bin = cs_is_binomial(d);
    if bin {
        return cs_solve_prepared(d);
    }
    if cs_gmode == 0 {
        local fac = cs_try_factor($e, $v);
        if fac != 0 {
            return fac;
        }
        # cs_try_factor re-prepares each factor; restore the original polynomial
        # before reading its coefficients for the numeric fallback.
        local ok2 = solve_prep_single($e, $v);
        if err == "" and ok2 != 0 {
            nz_d = solve_deg;
            local nr = cs_numeric_roots();
            if nr != 0 {
                return nr;
            }
        }
    } else {
        nz_d = d;
        local nr2 = cs_numeric_roots();
        if nr2 != 0 {
            return nr2;
        }
    }
    set_err "csolve 暂不支持该高次方程";
    return 0;
}

proc csolve_build_node etext, vtext {
    csolve_build_node = 0;
    solve_reset;
    solve_parse_equations $etext;
    if err != "" {
        csolve_build_node = 0;
    } elif solve_mode != 1 {
        set_err "csolve 只支持单个方程";
    } else {
        if trim($vtext) != "" {
            solve_parse_var_list $vtext;
        } else {
            solve_infer_one_var;
        }
        if err == "" and solve_neq == 1 and solve_nvars == 1 {
            csolve_build_node = csolve_poly_node(solve_eqs[1], solve_vars[1]);
        }
    }
}
