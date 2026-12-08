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

# Coefficient of x^k in the polynomial prepared by solve_prep_single.
func cs_coef(k) {
    return solve_poly_coef($k);
}

func cs_linear_root() {
    local a = cs_coef(1);
    local b = cs_coef(0);
    local nb = cs_neg(b);
    local inv = cs_pow(a, -1);
    return solve_simp(cs_mul(nb, inv));
}

func cs_quadratic_roots() {
    local a = cs_coef(2);
    local b = cs_coef(1);
    local c = cs_coef(0);
    sign_of a;
    local sa = sign_of;
    if sa == -1 {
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
    sign_of disc;
    local sd = sign_of;
    if sd == 0 {
        cs_root_add base;
    } elif sd == -1 {
        local nd = cs_neg(disc);
        local sq = cs_sqrt(nd);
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

# All n roots of x^n = rhs.  rhs must be real (the caller only accepts real
# coefficients), so the angles are k*pi/n or (2k+1)*pi/n.
func cs_binomial_roots(n, rhs) {
    if is_zero($rhs) {
        mk_num 0, 1;
        cs_root_add mk_num;
        return cs_list_from_roots();
    }
    sign_of $rhs;
    local s = sign_of;
    local mag = $rhs;
    local offset = 0;
    if s == -1 or s == 3 {
        mag = cs_neg($rhs);
        offset = 1;
    }
    local r = cs_root_of_magnitude(mag, $n);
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
var nz_d = 0;
var nz_or = 0;
var nz_oi = 0;

proc nz_mul ar, ai, br, bi {
    nz_or = $ar * $br - $ai * $bi;
    nz_oi = $ar * $bi + $ai * $br;
}

proc nz_div ar, ai, br, bi {
    local den = $br * $br + $bi * $bi;
    if den == 0 {
        nz_or = 0;
        nz_oi = 0;
    } else {
        nz_or = ($ar * $br + $ai * $bi) / den;
        nz_oi = ($ai * $br - $ar * $bi) / den;
    }
}

proc nz_eval zr, zi {
    local rr = nz_cr[nz_d + 1];
    local ri = 0;
    local k = nz_d;
    until k < 1 {
        nz_mul rr, ri, $zr, $zi;
        rr = nz_or + nz_cr[k];
        ri = nz_oi;
        k--;
    }
    nz_or = rr;
    nz_oi = ri;
}

func cs_numeric_coeffs() {
    delete nz_cr;
    local k = 0;
    until k > nz_d {
        local c = cs_coef(k);
        eval_expr c;
        if err != "" {
            err = "";
            return false;
        }
        add eval_expr to nz_cr;
        k++;
    }
    return true;
}

func cs_numeric_roots() {
    if nz_d < 3 or nz_d > 8 {
        return 0;
    }
    if cs_numeric_coeffs() == false {
        return 0;
    }
    local lead = nz_cr[nz_d + 1];
    if lead == 0 {
        return 0;
    }
    local k = 0;
    until k > nz_d {
        nz_cr[k + 1] = nz_cr[k + 1] / lead;
        k++;
    }
    delete nz_r;
    delete nz_i;
    local sr = 1;
    local si = 0;
    local br = 0.4;
    local bi = 0.9;
    k = 1;
    until k > nz_d {
        add sr to nz_r;
        add si to nz_i;
        nz_mul sr, si, br, bi;
        sr = nz_or;
        si = nz_oi;
        k++;
    }
    local iter = 0;
    local maxd = 1;
    until iter >= 120 or maxd < 0.000000000001 {
        maxd = 0;
        k = 1;
        until k > nz_d {
            local zr = nz_r[k];
            local zi = nz_i[k];
            nz_eval zr, zi;
            local pr = nz_or;
            local pi = nz_oi;
            local dr = 1;
            local di = 0;
            local j = 1;
            until j > nz_d {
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
            local dmag = sqrt(qr * qr + qi * qi);
            if dmag > maxd { maxd = dmag; }
            k++;
        }
        iter++;
    }
    if maxd > 0.001 {
        return 0;
    }
    # Sort by real, then imaginary, and drop near-duplicates.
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
    delete cs_roots;
    k = 1;
    until k > nz_d {
        local zr = nz_r[k];
        local zi = nz_i[k];
        if abs(zi) < 0.0000001 { zi = 0; }
        if abs(zr) < 0.000000000001 { zr = 0; }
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
    local ok = solve_prep_single($e, $v);
    if err != "" or ok == 0 {
        if err == "solve 只支持多项式方程" {
            err = "";
            set_err "csolve 只支持多项式方程";
        }
        return 0;
    }
    delete cs_roots;
    local d = solve_deg;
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
