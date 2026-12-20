# Native helpers for the .sl integration engine.
#
# The integration strategy itself lives in lang/integrate.sl.  These helpers
# only expose linear decomposition (u = a*x+b) and a few wrapper functions.

var integ_va = 0;
var integ_vb = 0;

func integ_lin_prep(e, v) {
    local ok = solve_prep_single($e, $v);
    if ok == 0 or err != "" {
        err = "";
        return 0;
    }
    if solve_deg > 1 {
        err = "";
        return 0;
    }
    integ_va = solve_poly_coef(1);
    integ_vb = solve_poly_coef(0);
    return 1;
}

func integ_a() {
    return integ_va;
}

func integ_b() {
    return integ_vb;
}

func integ_func(k, e) {
    mk_func $k, $e;
    return mk_func;
}

func integ_abs(e) {
    mk_func K.Abs, $e;
    return mk_func;
}

var rn_skip_simp = 0;

func integ_simp(e) {
    if $e == 0 or err != "" {
        return 0;
    }
    if rn_skip_simp == 1 {
        rn_skip_simp = 0;
        return $e;
    }
    local r = solve_simp($e);
    if err != "" or r == 0 {
        if node_count >= MAX_NODES { return 0; }
        err = "";
        return $e;
    }
    return r;
}

func integ_expand(e) {
    expand_expr $e;
    if err != "" or expand_expr == 0 {
        err = "";
        return $e;
    }
    return expand_expr;
}

func integ_diff(e, v) {
    diff_expr $e, $v;
    if err != "" {
        err = "";
        return 0;
    }
    return diff_expr;
}

# ---- inverse-trigonometric standard forms -------------------------------
func integ_div(a, b) {
    if $b == 0 {
        return 0;
    }
    mk_pow $b, -1;
    local inv = mk_pow;
    mk_mul $a, inv;
    local r = mk_mul;
    local s = integ_simp(r);
    return s;
}


# ---- general substitution helpers for the DSL integrator ----------------

var integ_depth = 0;

func integ_clear_err() {
    err = "";
    return 1;
}

func integ_depth_get() {
    return integ_depth;
}

func integ_depth_inc() {
    integ_depth++;
    return integ_depth;
}

func integ_depth_dec() {
    if integ_depth > 0 {
        integ_depth--;
    }
    return integ_depth;
}

func integ_getvar() {
    return lim_vname;
}

func integ_setvar(name) {
    lim_vname = norm_ident($name);
    return 1;
}

func integ_rules(e) {
    err = "";
    rules_simplify $e;
    if err != "" {
        err = "";
        return 0;
    }
    return rules_simplify;
}

func integ_combine(e) {
    err = "";
    combine_fractions $e;
    if err != "" {
        err = "";
        return 0;
    }
    return combine_fractions;
}

func integ_subst(e, name, repl) {
    subst_clear;
    subst_add norm_ident($name), $repl;
    subst_expr $e;
    local r = subst_expr;
    subst_clear;
    if err != "" {
        return 0;
    }
    return r;
}

list integ_scan;

func integ_has_sqrt(e, name) {
    delete integ_scan;
    local sp = 0;
    sp++;
    add $e to integ_scan;
    local found = 0;
    until sp == 0 or found == 1 {
        local n = integ_scan[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Sqrt and nd_kind[nd_a[n]] == K.Var and nd_txt[nd_a[n]] == $name {
            found = 1;
        } elif k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
            sp++;
            if sp > length(integ_scan) { add nd_b[n] to integ_scan; } else { integ_scan[sp] = nd_b[n]; }
            sp++;
            if sp > length(integ_scan) { add nd_a[n] to integ_scan; } else { integ_scan[sp] = nd_a[n]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
            sp++;
            if sp > length(integ_scan) { add nd_a[n] to integ_scan; } else { integ_scan[sp] = nd_a[n]; }
        } elif k == K.Psi {
            sp++;
            if sp > length(integ_scan) { add nd_b[n] to integ_scan; } else { integ_scan[sp] = nd_b[n]; }
            sp++;
            if sp > length(integ_scan) { add nd_a[n] to integ_scan; } else { integ_scan[sp] = nd_a[n]; }
        }
    }
    return found;
}

func integ_has_ln(e) {
    delete integ_scan;
    local sp = 0;
    sp++;
    add $e to integ_scan;
    local found = 0;
    until sp == 0 or found == 1 {
        local n = integ_scan[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Ln or k == K.Log {
            found = 1;
        } elif k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
            sp++;
            if sp > length(integ_scan) { add nd_b[n] to integ_scan; } else { integ_scan[sp] = nd_b[n]; }
            sp++;
            if sp > length(integ_scan) { add nd_a[n] to integ_scan; } else { integ_scan[sp] = nd_a[n]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
            sp++;
            if sp > length(integ_scan) { add nd_a[n] to integ_scan; } else { integ_scan[sp] = nd_a[n]; }
        } elif k == K.Psi {
            sp++;
            if sp > length(integ_scan) { add nd_b[n] to integ_scan; } else { integ_scan[sp] = nd_b[n]; }
            sp++;
            if sp > length(integ_scan) { add nd_a[n] to integ_scan; } else { integ_scan[sp] = nd_a[n]; }
        }
    }
    return found;
}

func integ_has_exp(e) {
    delete integ_scan;
    local sp = 0;
    sp++;
    add $e to integ_scan;
    local found = 0;
    until sp == 0 or found == 1 {
        local n = integ_scan[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Exp or (k == K.PowE and nd_kind[nd_a[n]] == K.E) {
            found = 1;
        } elif k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
            sp++;
            if sp > length(integ_scan) { add nd_b[n] to integ_scan; } else { integ_scan[sp] = nd_b[n]; }
            sp++;
            if sp > length(integ_scan) { add nd_a[n] to integ_scan; } else { integ_scan[sp] = nd_a[n]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
            sp++;
            if sp > length(integ_scan) { add nd_a[n] to integ_scan; } else { integ_scan[sp] = nd_a[n]; }
        } elif k == K.Psi {
            sp++;
            if sp > length(integ_scan) { add nd_b[n] to integ_scan; } else { integ_scan[sp] = nd_b[n]; }
            sp++;
            if sp > length(integ_scan) { add nd_a[n] to integ_scan; } else { integ_scan[sp] = nd_a[n]; }
        }
    }
    return found;
}

# ---- rational integration: polynomial coefficient helpers ----------------
list ir_pn;
list ir_qn;
var ir_pdeg = 0;
var ir_qdeg = 0;
var ir_num = 0;
var ir_den = 0;

func ir_load_poly(e, v, which) {
    poly_reset;
    err = "";
    local ok = solve_prep_single($e, $v);
    if ok == 0 or err != "" {
        err = "";
        return 0;
    }
    local d = solve_deg;
    if $which == 1 {
        delete ir_pn;
        ir_pdeg = d;
    } else {
        delete ir_qn;
        ir_qdeg = d;
    }
    local k = 0;
    until k > d {
        local c = solve_poly_coef(k);
        if $which == 1 { add c to ir_pn; } else { add c to ir_qn; }
        k++;
    }
    return 1;
}

# ---- general partial fractions data & dense univariate helpers -----------

var irf_num = 0;
var irf_den = 0;

func irr_up_scale(id, n, d) {
    upoly_copy $id;
    local out = upoly_copy;
    local deg = upoly_deg(out);
    local i = 0;
    until i > deg {
        rat_mul up_n(out, i), up_d(out, i), $n, $d;
        if rok == false {
            return 0;
        }
        up_set out, i, rn, rd;
        i++;
    }
    return out;
}

func irr_up_mul(a, b) {
    local da = upoly_deg($a);
    local db = upoly_deg($b);
    upoly_new da + db + 1;
    local out = upoly_new;
    local i = 0;
    until i > da {
        local an = up_n($a, i);
        local ad = up_d($a, i);
        local j = 0;
        until j > db {
            local bn = up_n($b, j);
            local bd = up_d($b, j);
            rat_mul an, ad, bn, bd;
            if rok == false {
                return 0;
            }
            local pn = rn;
            local pd = rd;
            rat_add up_n(out, i + j), up_d(out, i + j), pn, pd;
            if rok == false {
                return 0;
            }
            up_set out, i + j, rn, rd;
            j++;
        }
        i++;
    }
    return out;
}

func irr_up_pow(a, e) {
    upoly_new 1;
    local out = upoly_new;
    up_set out, 0, 1, 1;
    local k = 0;
    until k >= $e {
        local t = irr_up_mul(out, $a);
        if t == 0 {
            return 0;
        }
        out = t;
        k++;
    }
    return out;
}

var irr_divrem = 0;

func irr_up_divrem(a, b) {
    upoly_copy $a;
    local rem = upoly_copy;
    local db = upoly_deg($b);
    local lbn = up_n($b, db);
    local lbd = up_d($b, db);
    local dq = upoly_deg($a) - db;
    if dq < 0 {
        dq = 0;
    }
    upoly_new dq + 1;
    local quot = upoly_new;
    local steps = 0;
    local run = 1;
    until run == 0 {
        local dr = upoly_deg(rem);
        if dr < db {
            run = 0;
        } elif upoly_is_zero(rem) {
            run = 0;
        } elif steps > 400 {
            run = 0;
        } else {
            local cur_n = up_n(rem, dr);
            local cur_d = up_d(rem, dr);
            rat_div cur_n, cur_d, lbn, lbd;
            if rok == false {
                poly_ok = false;
                run = 0;
            } else {
                local f_n = rn;
                local f_d = rd;
                local shift = dr - db;
                up_set quot, shift, f_n, f_d;
                local i = 0;
                until i > db {
                    local bi_n = up_n($b, i);
                    local bi_d = up_d($b, i);
                    rat_mul f_n, f_d, bi_n, bi_d;
                    if rok == false {
                        poly_ok = false;
                        run = 0;
                    } else {
                        local j = i + shift;
                        rat_add up_n(rem, j), up_d(rem, j), 0 - rn, rd;
                        if rok == false {
                            poly_ok = false;
                            run = 0;
                        } else {
                            up_set rem, j, rn, rd;
                        }
                    }
                    i++;
                }
                upoly_trim rem;
                steps++;
            }
        }
    }
    irr_divrem = rem;
    return quot;
}

list irr_ac;
list irr_bc;
list irr_qc;
list irr_fac;
list irr_fmult;
list irr_fdeg;
list irr_fid;
list irr_fb;
list irr_fc;
list irr_colid;
list irr_colx;
list irr_colfi;
list irr_colk;
var irr_mode = 1;
var irr_part_ok = 0;
var irr_part_ast = 0;
list irr_src;
list irr_matn;
list irr_matd;
list irr_rhs;
list irr_soln;
var irr_cols = 0;
var irr_rows = 0;

func irr_build_q_up() {
    upoly_new ir_qdeg + 1;
    local q = upoly_new;
    local k = 0;
    until k > ir_qdeg {
        local c = ir_qn[k + 1];
        if nd_kind[c] != K.Num {
            return 0;
        }
        up_set q, k, nd_num[c], nd_den[c];
        k++;
    }
    return q;
}

# ---- extended log-derivative helper --------------------------------------

list ild_cand;
list ild_hv;

func ild_has_var(e, v) {
    delete ild_hv;
    local sp = 0;
    sp++;
    add $e to ild_hv;
    local found = 0;
    until sp == 0 or found == 1 {
        local n = ild_hv[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Var and nd_txt[n] == $v {
            found = 1;
        } elif k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
            sp++;
            if sp > length(ild_hv) { add nd_b[n] to ild_hv; } else { ild_hv[sp] = nd_b[n]; }
            sp++;
            if sp > length(ild_hv) { add nd_a[n] to ild_hv; } else { ild_hv[sp] = nd_a[n]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
            sp++;
            if sp > length(ild_hv) { add nd_a[n] to ild_hv; } else { ild_hv[sp] = nd_a[n]; }
        } elif k == K.Psi {
            sp++;
            if sp > length(ild_hv) { add nd_b[n] to ild_hv; } else { ild_hv[sp] = nd_b[n]; }
            sp++;
            if sp > length(ild_hv) { add nd_a[n] to ild_hv; } else { ild_hv[sp] = nd_a[n]; }
        }
    }
    return found;
}

proc ild_add u {
    if $u == 0 or length(ild_cand) >= 96 {
        return 0;
    }
    local sig = nd_sig[$u];
    local i = 1;
    until i > length(ild_cand) {
        if nd_sig[ild_cand[i]] == sig {
            return 0;
        }
        i++;
    }
    add $u to ild_cand;
    return 1;
}
