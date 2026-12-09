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

func integ_simp(e) {
    if $e == 0 or err != "" {
        return 0;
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
# These helpers recognise c0 + c2*x^2 (c1 = 0) and build the asin/atan
# antiderivatives.  They keep the AST construction out of the .sl engine.

func integ_asin_form(e, v) {
    integ_asin_form = 0;
    local ok = solve_prep_single($e, $v);
    if ok == 0 or err != "" {
        err = "";
        return 0;
    }
    if solve_deg != 2 { err = ""; return 0; }
    local c0 = solve_poly_coef(0);
    local c1 = solve_poly_coef(1);
    local c2 = solve_poly_coef(2);
    if is_zero(c1) == false { return 0; }
    sign_of c0;
    local s0 = sign_of;
    sign_of c2;
    local s2 = sign_of;
    if (s0 != 1 and s0 != 2) or (s2 != -1 and s2 != 3) { return 0; }
    mk_neg c2;
    local n2 = mk_neg;
    local ratio = integ_div(n2, c0);
    local half = 1;
    mk_num 1, 2;
    half = mk_num;
    mk_pow_expr ratio, half;
    local rt = mk_pow_expr;
    mk_var $v;
    local x = mk_var;
    mk_mul x, rt;
    local arg = mk_mul;
    mk_func K.Asin, arg;
    local asn = mk_func;
    mk_num -1, 2;
    local mh = mk_num;
    mk_pow_expr n2, mh;
    local beta = mk_pow_expr;
    mk_mul beta, asn;
    local res = mk_mul;
    local r = integ_simp(res);
    if err != "" { err = ""; return 0; }
    return r;
}

func integ_sqrt_quad(e, v) {
    integ_sqrt_quad = 0;
    local ok = solve_prep_single($e, $v);
    if ok == 0 or err != "" { err = ""; return 0; }
    if solve_deg != 2 { err = ""; return 0; }
    local c0 = solve_poly_coef(0);
    local c1 = solve_poly_coef(1);
    local c2 = solve_poly_coef(2);
    if is_zero(c1) == false { return 0; }
    sign_of c0;
    local s0 = sign_of;
    sign_of c2;
    local s2 = sign_of;
    if (s0 != 1 and s0 != 2) or (s2 != -1 and s2 != 3) { return 0; }
    mk_neg c2;
    local n2 = mk_neg;
    mk_var $v;
    local x = mk_var;
    mk_num 1, 2;
    local half = mk_num;
    mk_mul x, half;
    local xh = mk_mul;
    local sq = integ_func(K_SQRT, $e);
    mk_mul xh, sq;
    local t1 = mk_mul;
    local ratio = integ_div(n2, c0);
    mk_pow_expr ratio, half;
    local rt = mk_pow_expr;
    mk_mul x, rt;
    local arg = mk_mul;
    mk_func K.Asin, arg;
    local asn = mk_func;
    mk_pow_expr n2, half;
    local sqc2 = mk_pow_expr;
    mk_num 2, 1;
    local two = mk_num;
    mk_mul two, sqc2;
    local den = mk_mul;
    local coef = integ_div(c0, den);
    mk_mul coef, asn;
    local t2 = mk_mul;
    mk_add t1, t2;
    local res = mk_add;
    local r = integ_simp(res);
    if err != "" { err = ""; return 0; }
    return r;
}

list ixf_facs;
list ixf_stk;

var ixs_sq = 0;
var ixs_rad = 0;

func ixs_is_inv(f) {
    ixs_is_inv = false;
    if $f == 0 or nd_kind[$f] != K.Pow { return false; }
    if nd_num[$f] != -1 { return false; }
    if nd_den[$f] == 1 and nd_kind[nd_a[$f]] == K.Sqrt {
        ixs_rad = nd_a[nd_a[$f]];
        return true;
    }
    if nd_den[$f] == 2 {
        ixs_rad = nd_a[$f];
        return true;
    }
    return false;
}

func ixs_scan(e) {
    ixs_scan = 0;
    if $e == 0 or nd_kind[$e] != K.Mul { return 0; }
    delete ixf_stk;
    delete ixf_facs;
    local sp = 1;
    add $e to ixf_stk;
    until sp == 0 {
        local cur = ixf_stk[sp];
        sp--;
        if nd_kind[cur] == K.Mul {
            sp++;
            if sp > length(ixf_stk) { add nd_b[cur] to ixf_stk; } else { ixf_stk[sp] = nd_b[cur]; }
            sp++;
            if sp > length(ixf_stk) { add nd_a[cur] to ixf_stk; } else { ixf_stk[sp] = nd_a[cur]; }
        } elif ixs_sq == 0 and ixs_is_inv(cur) == true {
            ixs_sq = cur;
        } else {
            add cur to ixf_facs;
        }
    }
    if ixs_sq == 0 or length(ixf_facs) == 0 { return 0; }
    local rest = ixf_facs[1];
    local i = 2;
    until i > length(ixf_facs) {
        mk_mul rest, ixf_facs[i];
        if err != "" or mk_mul == 0 { return 0; }
        rest = mk_mul;
        i++;
    }
    return rest;
}

func integ_x_over_sqrt(e, v) {
    integ_x_over_sqrt = 0;
    if nd_kind[$e] != K.Mul { return 0; }
    ixs_sq = 0;
    ixs_rad = 0;
    local rest = ixs_scan($e);
    if ixs_sq == 0 or rest == 0 { return 0; }
    if integ_lin_prep(rest, $v) == 0 {
        err = "";
        return 0;
    }
    local a = integ_a();
    local b = integ_b();
    local rad = ixs_rad;
    local ok = solve_prep_single(rad, $v);
    if ok == 0 or err != "" { err = ""; return 0; }
    if solve_deg != 2 { err = ""; return 0; }
    local c0 = solve_poly_coef(0);
    local c1 = solve_poly_coef(1);
    local c2 = solve_poly_coef(2);
    if is_zero(c1) == false { return 0; }
    if is_zero(c2) { return 0; }
    local sqrtrad = integ_func(K_SQRT, rad);
    local res = 0;
    if is_zero(a) == false {
        local coef = integ_div(a, c2);
        mk_mul coef, sqrtrad;
        res = mk_mul;
    }
    if is_zero(b) == false {
        local af = integ_asin_form(rad, $v);
        if af == 0 { return 0; }
        mk_mul b, af;
        if res == 0 { res = mk_mul; }
        else {
            mk_add res, mk_mul;
            res = mk_add;
        }
    }
    if res == 0 { return 0; }
    local r = integ_simp(res);
    if err != "" { err = ""; return 0; }
    return r;
}

func integ_atan_form(e, v) {
    integ_atan_form = 0;
    local ok = solve_prep_single($e, $v);
    if ok == 0 or err != "" { err = ""; return 0; }
    if solve_deg != 2 { err = ""; return 0; }
    local c0 = solve_poly_coef(0);
    local c1 = solve_poly_coef(1);
    local c2 = solve_poly_coef(2);
    if is_zero(c1) == false { return 0; }
    sign_of c0;
    local s0 = sign_of;
    sign_of c2;
    local s2 = sign_of;
    if (s0 != 1 and s0 != 2) or (s2 != 1 and s2 != 2) { return 0; }
    mk_num 1, 2;
    local half = mk_num;
    mk_mul c0, c2;
    local prod = mk_mul;
    mk_pow_expr prod, half;
    local root = mk_pow_expr;
    mk_var $v;
    local x = mk_var;
    mk_mul c2, x;
    local num = mk_mul;
    local arg = integ_div(num, root);
    mk_func K.Atan, arg;
    local atn = mk_func;
    local res = integ_div(atn, root);
    local r = integ_simp(res);
    if err != "" { err = ""; return 0; }
    return r;
}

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
        }
    }
    return found;
}

list ia_done;
list ia_val;
list ia_stk_node;
list ia_stk_state;
var ia_sp = 0;

proc ia_push n, st {
    ia_sp++;
    if ia_sp > length(ia_stk_node) {
        add $n to ia_stk_node;
        add $st to ia_stk_state;
    } else {
        ia_stk_node[ia_sp] = $n;
        ia_stk_state[ia_sp] = $st;
    }
}

# Replace Abs(_t) by _t.  This is only called after the sqrt(x) substitution
# x=_t^2, where the chosen square root branch has _t >= 0.
func integ_abs_to_var(e, name) {
    if $e == 0 {
        return 0;
    }
    delete ia_done;
    delete ia_val;
    local i = 1;
    until i > node_count {
        add 0 to ia_done;
        add 0 to ia_val;
        i++;
    }
    delete ia_stk_node;
    delete ia_stk_state;
    ia_sp = 0;
    ia_push $e, 0;
    until ia_sp == 0 or err != "" {
        local n = ia_stk_node[ia_sp];
        local st = ia_stk_state[ia_sp];
        ia_sp--;
        if st == 0 {
            if ia_done[n] == 0 {
                ia_push n, 1;
                local k = nd_kind[n];
                if k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
                    ia_push nd_b[n], 0;
                    ia_push nd_a[n], 0;
                } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
                    ia_push nd_a[n], 0;
                }
            }
        } else {
            if ia_done[n] == 0 {
                local k = nd_kind[n];
                local d = n;
                if k == K.Abs and nd_kind[nd_a[n]] == K.Var and nd_txt[nd_a[n]] == $name {
                    d = nd_a[n];
                } elif k == K.Add {
                    mk_add ia_val[nd_a[n]], ia_val[nd_b[n]];
                    d = mk_add;
                } elif k == K.Mul {
                    mk_mul ia_val[nd_a[n]], ia_val[nd_b[n]];
                    d = mk_mul;
                } elif k == K.Pow {
                    mk_pow ia_val[nd_a[n]], nd_num[n];
                    d = mk_pow;
                } elif k == K.PowE {
                    mk_pow_expr ia_val[nd_a[n]], ia_val[nd_b[n]];
                    d = mk_pow_expr;
                } elif k == K.Cmp {
                    mk_cmp ia_val[nd_a[n]], ia_val[nd_b[n]], nd_num[n];
                    d = mk_cmp;
                } elif k == K.Unknown {
                    mk_genfunc nd_txt[n], ia_val[nd_a[n]];
                    d = mk_genfunc;
                } elif k >= K.Sin and k <= K.Atan or k == K.Abs or k == K.Sqrt {
                    mk_func k, ia_val[nd_a[n]];
                    d = mk_func;
                }
                if d != 0 {
                    ia_val[n] = d;
                }
                ia_done[n] = 1;
            }
        }
    }
    if err != "" {
        return 0;
    }
    return ia_val[$e];
}


# ---- rational integration: polynomial coefficient helpers ----------------
list ir_pn;
list ir_qn;
var ir_pdeg = 0;
var ir_qdeg = 0;
var ir_num = 0;
var ir_den = 0;

var im_pn = 0;
var im_pd = 1;
var im_cn = 1;
var im_cd = 1;
var im_ok = false;
var im_sp = 0;
var im_root = 0;
list im_done;
list im_pnv;
list im_pdv;
list im_cnv;
list im_cdv;
list im_hv;
list im_stk;
list im_st;

proc im_push n, st {
    im_sp++;
    if im_sp > length(im_stk) {
        add $n to im_stk;
        add $st to im_st;
    } else {
        im_stk[im_sp] = $n;
        im_st[im_sp] = $st;
    }
}

func integ_monomial(e, v) {
    delete im_done;
    delete im_pnv;
    delete im_pdv;
    delete im_cnv;
    delete im_cdv;
    delete im_hv;
    delete im_stk;
    delete im_st;
    local i = 1;
    until i > node_count {
        add 0 to im_done;
        add 0 to im_pnv;
        add 1 to im_pdv;
        add 1 to im_cnv;
        add 1 to im_cdv;
        add 0 to im_hv;
        i++;
    }
    im_ok = true;
    add $e to im_stk;
    add 0 to im_st;
    until length(im_stk) == 0 or im_ok == false {
        local si = length(im_stk);
        local n = im_stk[si];
        local st = im_st[si];
        delete im_stk[si];
        delete im_st[si];
        if st == 0 {
            add n to im_stk;
            add 1 to im_st;
            local k = nd_kind[n];
            if k == K.Mul {
                add nd_b[n] to im_stk;
                add 0 to im_st;
                add nd_a[n] to im_stk;
                add 0 to im_st;
            } elif k == K.Pow or k == K.PowE or k == K.Sqrt {
                add nd_a[n] to im_stk;
                add 0 to im_st;
            }
        } else {
            if im_done[n] == 0 {
                local k2 = nd_kind[n];
                if k2 == K.Var {
                    if norm_ident(nd_txt[n]) == norm_ident($v) {
                        im_pnv[n] = 1;
                        im_pdv[n] = 1;
                        im_hv[n] = 1;
                        im_done[n] = 1;
                    } else {
                        im_ok = false;
                    }
                } elif k2 == K.Num {
                    im_pnv[n] = 0;
                    im_pdv[n] = 1;
                    im_cnv[n] = nd_num[n];
                    im_cdv[n] = nd_den[n];
                    im_hv[n] = 0;
                    im_done[n] = 1;
                } elif k2 == K.Sqrt {
                    local ch = nd_a[n];
                    im_pnv[n] = im_pnv[ch];
                    im_pdv[n] = im_pdv[ch] * 2;
                    im_cnv[n] = im_cnv[ch];
                    im_cdv[n] = im_cdv[ch];
                    im_hv[n] = im_hv[ch];
                    im_done[n] = 1;
                } elif k2 == K.Pow {
                    local cb = nd_a[n];
                    im_pnv[n] = im_pnv[cb] * nd_num[n];
                    im_pdv[n] = im_pdv[cb];
                    im_cnv[n] = im_cnv[cb];
                    im_cdv[n] = im_cdv[cb];
                    im_hv[n] = im_hv[cb];
                    im_done[n] = 1;
                } elif k2 == K.PowE and nd_kind[nd_b[n]] == K.Num {
                    local ce = nd_a[n];
                    im_pnv[n] = im_pnv[ce] * nd_num[nd_b[n]];
                    im_pdv[n] = im_pdv[ce] * nd_den[nd_b[n]];
                    im_cnv[n] = im_cnv[ce];
                    im_cdv[n] = im_cdv[ce];
                    im_hv[n] = im_hv[ce];
                    im_done[n] = 1;
                } elif k2 == K.Mul {
                    local ma = nd_a[n];
                    local mb = nd_b[n];
                    im_pnv[n] = im_pnv[ma] * im_pdv[mb] + im_pnv[mb] * im_pdv[ma];
                    im_pdv[n] = im_pdv[ma] * im_pdv[mb];
                    im_cnv[n] = im_cnv[ma] * im_cnv[mb];
                    im_cdv[n] = im_cdv[ma] * im_cdv[mb];
                    if im_hv[ma] == 1 or im_hv[mb] == 1 { im_hv[n] = 1; } else { im_hv[n] = 0; }
                    im_done[n] = 1;
                } else {
                    im_ok = false;
                }
            }
        }
    }
    if im_ok == false or im_hv[$e] == 0 or im_pdv[$e] == 0 {
        return 0;
    }
    im_pn = im_pnv[$e];
    im_pd = im_pdv[$e];
    im_cn = im_cnv[$e];
    im_cd = im_cdv[$e];
    mk_num im_pn, im_pd;
    return mk_num;
}

func integ_monocoef() {
    mk_num im_cn, im_cd;
    return mk_num;
}

func ir_load_poly(e, v, which) {
    # solve_prep_single accumulates variables and stores polynomial terms with
    # a pv_count-sized exponent stride, so every independent preparation must
    # start from a clean polynomial arena.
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

func ir_poly_ast(start, v) {
    mk_var $v;
    local x = mk_var;
    local out = 0;
    local k = ir_qdeg;
    until k < $start {
        local c = ir_qn[k + 1];
        if is_zero(c) == false {
            local term = c;
            if k > $start {
                mk_pow x, k - $start;
                local xp = mk_pow;
                mk_mul c, xp;
                term = mk_mul;
            }
            if out == 0 { out = term; } else { mk_add out, term; out = mk_add; }
        }
        k--;
    }
    if out == 0 {
        mk_num 0, 1;
        out = mk_num;
    }
    return out;
}

# ---- general partial fractions -------------------------------------------
#
# The routines above only handle factors of degree one and a few standard
# cubic denominators.  The block below completes the rational case:
#
#   * flatten a product/power expression into numerator and denominator
#   * divide out the polynomial part of an improper fraction
#   * factor the denominator over Q and group repeated factors
#   * solve the partial-fraction coefficients with a linear system
#   * integrate linear factors (any multiplicity) and quadratic factors
#     (any multiplicity, including real and complex roots)
#
# Coefficient-level work is done with small dense univariate polynomials
# (lib/poly.gs upoly_* ids).  Only AST nodes are stored in the result.

list irf_n;
list irf_e;
var irf_num = 0;
var irf_den = 0;
var irf_ok = true;
var irf_sp = 0;

func irr_mul(a, b) {
    mk_mul $a, $b;
    return mk_mul;
}

func irr_add(a, b) {
    mk_add $a, $b;
    return mk_add;
}

func irr_neg(a) {
    mk_neg $a;
    return mk_neg;
}

func irr_num(n, d) {
    mk_num $n, $d;
    return mk_num;
}

func irf_side(cur, x, s) {
    if $s == 0 {
        return $cur;
    }
    local f = $x;
    if $s != 1 {
        mk_pow $x, $s;
        f = mk_pow;
    }
    if f == 0 {
        irf_ok = false;
        irf_sp = 0;
        return 0;
    }
    if $cur == 0 {
        return f;
    }
    mk_mul $cur, f;
    return mk_mul;
}

# Flatten `e` into irf_num / irf_den.  Multiplication distributes over
# integer powers, so (x*(x+1))^-1, (1/x)^2 and x^-3 all normalize.
func irf_collect(e) {
    irf_num = 0;
    irf_den = 0;
    irf_ok = true;
    delete irf_n;
    delete irf_e;
    irf_sp = 0;
    irf_sp++;
    add $e to irf_n;
    add 1 to irf_e;
    until irf_sp == 0 {
        local x = irf_n[irf_sp];
        local s = irf_e[irf_sp];
        irf_sp--;
        if s != 0 {
            local k = nd_kind[x];
            if k == K.Mul {
                irf_sp++;
                if irf_sp > length(irf_n) { add nd_b[x] to irf_n; add s to irf_e; }
                else { irf_n[irf_sp] = nd_b[x]; irf_e[irf_sp] = s; }
                irf_sp++;
                if irf_sp > length(irf_n) { add nd_a[x] to irf_n; add s to irf_e; }
                else { irf_n[irf_sp] = nd_a[x]; irf_e[irf_sp] = s; }
            } elif k == K.Pow and nd_den[x] == 1 {
                local ne = s * nd_num[x];
                if abs(ne) > MAX_EXP {
                    irf_ok = false;
                    irf_sp = 0;
                } elif ne != 0 {
                    irf_sp++;
                    if irf_sp > length(irf_n) { add nd_a[x] to irf_n; add ne to irf_e; }
                    else { irf_n[irf_sp] = nd_a[x]; irf_e[irf_sp] = ne; }
                }
            } elif k == K.PowE and nd_kind[nd_b[x]] == K.Num and nd_den[nd_b[x]] == 1 {
                local ne = s * nd_num[nd_b[x]];
                if abs(ne) > MAX_EXP {
                    irf_ok = false;
                    irf_sp = 0;
                } elif ne != 0 {
                    irf_sp++;
                    if irf_sp > length(irf_n) { add nd_a[x] to irf_n; add ne to irf_e; }
                    else { irf_n[irf_sp] = nd_a[x]; irf_e[irf_sp] = ne; }
                }
            } elif s > 0 {
                irf_num = irf_side(irf_num, x, s);
            } else {
                irf_den = irf_side(irf_den, x, 0 - s);
            }
        }
    }
    if irf_ok == false {
        return 0;
    }
    if irf_num == 0 {
        mk_num 1, 1;
        irf_num = mk_num;
    }
    if irf_den == 0 {
        mk_num 1, 1;
        irf_den = mk_num;
    }
    return 1;
}

# ---- dense univariate helpers -------------------------------------------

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

func irr_ast_from_upoly(id, v) {
    local d = upoly_deg($id);
    local out = 0;
    local k = d;
    until k < 0 {
        local cn = up_n($id, k);
        local cd = up_d($id, k);
        if cn != 0 {
            local term = 0;
            if k == 0 {
                mk_num cn, cd;
                term = mk_num;
            } else {
                mk_var $v;
                local x = mk_var;
                if k == 1 {
                    term = x;
                } else {
                    mk_pow x, k;
                    term = mk_pow;
                }
                if cn != 1 or cd != 1 {
                    mk_num cn, cd;
                    local c = mk_num;
                    mk_mul c, term;
                    term = mk_mul;
                }
            }
            if out == 0 {
                out = term;
            } else {
                mk_add out, term;
                out = mk_add;
            }
        }
        k--;
    }
    if out == 0 {
        mk_num 0, 1;
        out = mk_num;
    }
    return out;
}

func irr_int_poly(id, v) {
    local d = upoly_deg($id);
    local out = 0;
    local k = 0;
    until k > d {
        local cn = up_n($id, k);
        local cd = up_d($id, k);
        if cn != 0 {
            mk_num cn, cd;
            local c = mk_num;
            mk_num k + 1, 1;
            local den = mk_num;
            local coeff = integ_div(c, den);
            mk_var $v;
            local x = mk_var;
            mk_pow x, k + 1;
            local xp = mk_pow;
            local term = integ_simp(irr_mul(coeff, xp));
            if out == 0 {
                out = term;
            } else {
                out = integ_simp(irr_add(out, term));
            }
        }
        k++;
    }
    return out;
}

list irr_ac;
list irr_bc;
list irr_qc;

# Polynomial long division when the numerator has symbolic coefficients.
# irr_ac/irr_bc hold low-to-high coefficient ASTs; the quotient is integrated
# and the remainder is left in irr_ac for the partial-fraction system.
# Long division of the numerator by the denominator when the coefficients are
# symbolic.  irr_ac/irr_bc hold low-to-high coefficient ASTs; the quotient is
# left in irr_qc and the remainder in irr_ac.  Callers build their own AST
# from those arrays (integrand for integrate, plain polynomial for apart).
func irr_ast_divide(v) {
    delete irr_qc;
    local qn = ir_pdeg - ir_qdeg + 1;
    local i = 1;
    until i > qn {
        mk_num 0, 1;
        add mk_num to irr_qc;
        i++;
    }
    local lead = irr_bc[ir_qdeg + 1];
    local k = ir_pdeg;
    until k < ir_qdeg {
        local cur = irr_ac[k + 1];
        if is_zero(cur) == false {
            local f = integ_div(cur, lead);
            if f == 0 {
                return 0;
            }
            irr_qc[k - ir_qdeg + 1] = f;
            local j = 0;
            until j > ir_qdeg {
                local prod = integ_simp(irr_mul(f, irr_bc[j + 1]));
                local pos = k - ir_qdeg + j + 1;
                irr_ac[pos] = integ_simp(irr_add(irr_ac[pos], irr_neg(prod)));
                j++;
            }
        }
        k--;
    }
    delete irr_src;
    k = 0;
    until k >= ir_qdeg {
        add irr_ac[k + 1] to irr_src;
        k++;
    }
    return 1;
}

# Integral of the quotient of that division (x^k -> x^(k+1)/(k+1)).
func irr_ast_div(v) {
    if irr_ast_divide($v) == 0 {
        return 0;
    }
    local qn = length(irr_qc);
    local out = 0;
    local k = 0;
    until k >= qn {
        local c = irr_qc[k + 1];
        if is_zero(c) == false {
            mk_num k + 1, 1;
            local den = mk_num;
            local coeff = integ_div(c, den);
            mk_var $v;
            local x = mk_var;
            mk_pow x, k + 1;
            local xp = mk_pow;
            local term = integ_simp(irr_mul(coeff, xp));
            if out == 0 {
                out = term;
            } else {
                out = integ_simp(irr_add(out, term));
            }
        }
        k++;
    }
    return out;
}

# Quotient of that division as a plain polynomial (used by apart).
func irr_ast_div_quot(v) {
    if irr_ast_divide($v) == 0 {
        return 0;
    }
    local qn = length(irr_qc);
    local out = 0;
    local k = 0;
    until k >= qn {
        local c = irr_qc[k + 1];
        if is_zero(c) == false {
            local term = c;
            if k > 0 {
                mk_var $v;
                local x = mk_var;
                mk_pow x, k;
                local xp = mk_pow;
                term = integ_simp(irr_mul(c, xp));
            }
            if out == 0 {
                out = term;
            } else {
                out = integ_simp(irr_add(out, term));
            }
        }
        k++;
    }
    return out;
}

# ---- denominators / factors ---------------------------------------------

list irr_fac;
list irr_fmult;
list irr_fdeg;
list irr_fid;
list irr_fb;
list irr_fc;
list irr_tmpn;
list irr_tmpd;

var irr_qleadn = 1;
var irr_qleadd = 1;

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

func irr_add_factor(f, v) {
    local ok = solve_prep_single($f, $v);
    if ok == 0 or err != "" {
        err = "";
        return 0;
    }
    local d = solve_deg;
    if d < 1 or d > 4 {
        return 0;
    }
    if d == 3 {
        return 0;
    }
    delete irr_tmpn;
    delete irr_tmpd;
    local k = 0;
    until k > d {
        local c = solve_poly_coef(k);
        if nd_kind[c] != K.Num {
            return 0;
        }
        add nd_num[c] to irr_tmpn;
        add nd_den[c] to irr_tmpd;
        k++;
    }
    local leadn = irr_tmpn[d + 1];
    local leadd = irr_tmpd[d + 1];
    if leadn == 0 {
        return 0;
    }
    if d == 4 {
        # The quartic integrator below handles depressed quartics only.
        if irr_tmpn[4] != 0 or irr_tmpn[2] != 0 {
            return 0;
        }
    }
    upoly_new d + 1;
    local fid = upoly_new;
    k = 0;
    until k > d {
        rat_div irr_tmpn[k + 1], irr_tmpd[k + 1], leadn, leadd;
        if rok == false {
            return 0;
        }
        up_set fid, k, rn, rd;
        k++;
    }
    local mono = irr_ast_from_upoly(fid, $v);
    local sig = nd_sig[mono];
    local found = 0;
    local i = 1;
    until i > length(irr_fac) {
        if nd_sig[irr_fac[i]] == sig {
            irr_fmult[i] = irr_fmult[i] + 1;
            found = 1;
        }
        i++;
    }
    if found == 0 {
        add mono to irr_fac;
        add 1 to irr_fmult;
        add d to irr_fdeg;
        add fid to irr_fid;
        if d == 2 {
            rat_div irr_tmpn[2], irr_tmpd[2], leadn, leadd;
            mk_num rn, rd;
            add mk_num to irr_fb;
            rat_div irr_tmpn[1], irr_tmpd[1], leadn, leadd;
            mk_num rn, rd;
            add mk_num to irr_fc;
        } elif d == 4 {
            rat_div irr_tmpn[3], irr_tmpd[3], leadn, leadd;
            mk_num rn, rd;
            add mk_num to irr_fb;
            rat_div irr_tmpn[1], irr_tmpd[1], leadn, leadd;
            mk_num rn, rd;
            add mk_num to irr_fc;
        } else {
            add 0 to irr_fb;
            add 0 to irr_fc;
        }
    }
    return 1;
}

func irr_collect_factors(qast, v) {
    delete irr_fac;
    delete irr_fmult;
    delete irr_fdeg;
    delete irr_fid;
    delete irr_fb;
    delete irr_fc;
    local ok = solve_factor_prep($qast, $v);
    if ok == 0 or err != "" {
        err = "";
        return 0;
    }
    local nf = solve_factor_count();
    if nf < 1 {
        return 0;
    }
    local i = 1;
    until i > nf {
        if irr_add_factor(solve_factor(i), $v) == 0 {
            return 0;
        }
        i++;
    }
    local total = 0;
    i = 1;
    until i > length(irr_fac) {
        total = total + irr_fmult[i] * irr_fdeg[i];
        i++;
    }
    if total != ir_qdeg {
        return 0;
    }
    return 1;
}

# ---- linear system -------------------------------------------------------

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
list irr_pivrow;
list irr_soln;
var irr_cols = 0;
var irr_rows = 0;

func irr_mi(i, j) {
    return ($i - 1) * irr_cols + $j;
}

func irr_mn(i, j) {
    return irr_matn[irr_mi($i, $j)];
}

func irr_md(i, j) {
    return irr_matd[irr_mi($i, $j)];
}

proc irr_mset i, j, n, d {
    irr_matn[irr_mi($i, $j)] = $n;
    irr_matd[irr_mi($i, $j)] = $d;
}

proc irr_src_from_irp {
    delete irr_src;
    local k = 0;
    until k >= ir_qdeg {
        if k <= ir_pdeg {
            add ir_pn[k + 1] to irr_src;
        } else {
            mk_num 0, 1;
            add mk_num to irr_src;
        }
        k++;
    }
}

proc irr_src_from_upoly id {
    delete irr_src;
    local d = upoly_deg($id);
    local k = 0;
    until k >= ir_qdeg {
        if k <= d {
            mk_num up_n($id, k), up_d($id, k);
            add mk_num to irr_src;
        } else {
            mk_num 0, 1;
            add mk_num to irr_src;
        }
        k++;
    }
}

func irr_build_system(nv) {
    irr_cols = $nv;
    irr_rows = ir_qdeg;
    delete irr_matn;
    delete irr_matd;
    delete irr_rhs;
    local i = 1;
    until i > irr_rows {
        local j = 1;
        until j > irr_cols {
            add 0 to irr_matn;
            add 1 to irr_matd;
            j++;
        }
        add irr_src[i] to irr_rhs;
        i++;
    }
    local c = 1;
    until c > irr_cols {
        local id = irr_colid[c];
        local shift = irr_colx[c];
        local deg = upoly_deg(id);
        local k = 0;
        until k > deg {
            local t = k + shift + 1;
            if t <= irr_rows {
                irr_mset t, c, up_n(id, k), up_d(id, k);
            }
            k++;
        }
        c++;
    }
    return 1;
}

func irr_solve(nv) {
    delete irr_pivrow;
    local r = 1;
    local c = 1;
    until r > $nv {
        local p = r;
        local searching = 1;
        until searching == 0 {
            if p > $nv {
                searching = 0;
            } elif irr_mn(p, c) != 0 {
                searching = 0;
            } else {
                p++;
            }
        }
        if p > $nv {
            return 0;
        }
        if p != r {
            local jj = 1;
            until jj > $nv {
                local tn = irr_mn(r, jj);
                local td = irr_md(r, jj);
                irr_mset r, jj, irr_mn(p, jj), irr_md(p, jj);
                irr_mset p, jj, tn, td;
                jj++;
            }
            local tr = irr_rhs[r];
            irr_rhs[r] = irr_rhs[p];
            irr_rhs[p] = tr;
        }
        local pn = irr_mn(r, c);
        local pd = irr_md(r, c);
        local j = c;
        until j > $nv {
            rat_div irr_mn(r, j), irr_md(r, j), pn, pd;
            if rok == false {
                return 0;
            }
            irr_mset r, j, rn, rd;
            j++;
        }
        mk_num pn, pd;
        local pa = mk_num;
        irr_rhs[r] = integ_div(irr_rhs[r], pa);
        if err != "" or irr_rhs[r] == 0 {
            return 0;
        }
        local i = 1;
        until i > $nv {
            if i != r and irr_mn(i, c) != 0 {
                local fn = irr_mn(i, c);
                local fd = irr_md(i, c);
                j = c;
                until j > $nv {
                    rat_mul fn, fd, irr_mn(r, j), irr_md(r, j);
                    if rok == false {
                        return 0;
                    }
                    local tn = rn;
                    local td = rd;
                    rat_add irr_mn(i, j), irr_md(i, j), 0 - tn, td;
                    if rok == false {
                        return 0;
                    }
                    irr_mset i, j, rn, rd;
                    j++;
                }
                mk_num fn, fd;
                local fa = mk_num;
                local prod = integ_simp(irr_mul(fa, irr_rhs[r]));
                if err != "" or prod == 0 {
                    return 0;
                }
                irr_rhs[i] = integ_simp(irr_add(irr_rhs[i], irr_neg(prod)));
                if err != "" or irr_rhs[i] == 0 {
                    return 0;
                }
            }
            i++;
        }
        add r to irr_pivrow;
        r++;
        c++;
    }
    delete irr_soln;
    c = 1;
    until c > $nv {
        add irr_rhs[irr_pivrow[c]] to irr_soln;
        c++;
    }
    return 1;
}

# ---- integrating the partial fractions ----------------------------------

func irr_int_lin(f, a, k) {
    local out = 0;
    if $k == 1 {
        local lg = integ_func(K_LN, integ_abs($f));
        out = integ_simp(irr_mul($a, lg));
    } else {
        mk_pow $f, 1 - $k;
        local fp = mk_pow;
        mk_num 1 - $k, 1;
        local den = mk_num;
        local c = integ_div($a, den);
        out = integ_simp(irr_mul(c, fp));
    }
    return out;
}

func irr_int_quad_i(f, b, d, k, v) {
    local cur_i = 0;
    sign_of $d;
    local s = sign_of;
    if s > 0 {
        local sq = integ_func(K_SQRT, $d);
        mk_var $v;
        local x = mk_var;
        local two = irr_num(2, 1);
        mk_mul two, x;
        local tx = mk_mul;
        mk_add tx, $b;
        local top = mk_add;
        local arg = integ_div(top, sq);
        local atn = integ_func(K_ATAN, arg);
        cur_i = integ_div(irr_mul(irr_num(2, 1), atn), sq);
    } elif s < 0 {
        local nd = irr_neg($d);
        local sq = integ_func(K_SQRT, nd);
        mk_var $v;
        local x = mk_var;
        local two = irr_num(2, 1);
        mk_mul two, x;
        local tx = mk_mul;
        mk_add tx, $b;
        local top = mk_add;
        mk_add top, irr_neg(sq);
        local lo = mk_add;
        mk_add top, sq;
        local hi = mk_add;
        mk_pow hi, -1;
        local invhi = mk_pow;
        local ratio = irr_mul(lo, invhi);
        local lg = integ_func(K_LN, integ_abs(ratio));
        cur_i = integ_div(lg, sq);
    } else {
        return 0;
    }
    if cur_i == 0 or err != "" { return 0; }
    local m = 2;
    until m > $k {
        mk_var $v;
        local x2 = mk_var;
        local two2 = irr_num(2, 1);
        mk_mul two2, x2;
        local tx2 = mk_mul;
        mk_add tx2, $b;
        local top2 = mk_add;
        mk_num m - 1, 1;
        local km = mk_num;
        local kd = integ_simp(irr_mul(km, $d));
        mk_pow $f, 1 - m;
        local fp = mk_pow;
        local t1 = integ_div(integ_simp(irr_mul(top2, fp)), kd);
        mk_num 2 * (2 * m - 3), 1;
        local cn = mk_num;
        local c2 = integ_div(cn, kd);
        local t2 = integ_simp(irr_mul(c2, cur_i));
        cur_i = integ_simp(irr_add(t1, t2));
        if cur_i == 0 or err != "" { return 0; }
        m++;
    }
    return cur_i;
}

func irr_int_quad(f, b, c, bn, cn, k, v) {
    mk_num 2, 1;
    local half = integ_div($bn, mk_num);
    local out = 0;
    if $k == 1 {
        local lg = integ_func(K_LN, $f);
        out = integ_simp(irr_mul(half, lg));
    } else {
        mk_pow $f, 1 - $k;
        local fp = mk_pow;
        mk_num 1 - $k, 1;
        local den = mk_num;
        local t = integ_simp(irr_mul(half, integ_div(fp, den)));
        out = t;
    }
    local bhalf = integ_div(irr_mul($bn, $b), irr_num(2, 1));
    local d0 = integ_simp(irr_add($cn, irr_neg(bhalf)));
    mk_num 4, 1;
    local four = mk_num;
    local disc = integ_simp(irr_add(irr_mul(four, $c), irr_neg(irr_mul($b, $b))));
    local iq = irr_int_quad_i($f, $b, disc, $k, $v);
    if iq != 0 and d0 != 0 {
        local t2 = integ_simp(irr_mul(d0, iq));
        if out == 0 {
            out = t2;
        } else {
            out = integ_simp(irr_add(out, t2));
        }
    }
    return out;
}

func irr_int_quart(f, b, c, a3, a2, a1, a0, k, v) {
    if $k != 1 {
        return 0;
    }
    sign_of $c;
    if sign_of <= 0 or sign_of == 3 {
        return 0;
    }
    mk_var $v;
    local x = mk_var;
    mk_num 4, 1;
    local four = mk_num;
    mk_num 2, 1;
    local two = mk_num;
    local t = integ_func(K.Sqrt, $c);
    local twoT = irr_mul(two, t);
    local s2 = irr_add(twoT, irr_neg($b));
    sign_of s2;
    local ss2 = sign_of;
    local s2_neg = 0;
    if ss2 == 0 or ss2 == 3 {
        return 0;
    } elif ss2 == -1 {
        s2_neg = 1;
    } elif ss2 == 4 {
        eval_expr s2;
        if err != "" or not is_finite_num(eval_expr) { err = ""; return 0; }
        if eval_expr < -1e-12 { s2_neg = 1; }
        elif eval_expr <= 1e-12 { return 0; }
    }
    if s2_neg == 1 {
        local b2 = irr_mul($b, $b);
        local fourc = irr_mul(four, $c);
        local delta = integ_simp(irr_add(b2, irr_neg(fourc)));
        sign_of $b;
        local sb = sign_of;
        if sb <= 0 or sb == 3 { return 0; }
        sign_of delta;
        local sd = sign_of;
        if sd <= 0 or sd == 3 { return 0; }
        if sd == 4 {
            eval_expr delta;
            if err != "" or not is_finite_num(eval_expr) or eval_expr <= 1e-12 { err = ""; return 0; }
        }
        local sqd = integ_func(K.Sqrt, delta);
        local r1 = integ_div(irr_add($b, irr_neg(sqd)), two);
        local r2 = integ_div(irr_add($b, sqd), two);
        mk_pow x, 2;
        local x2s = mk_pow;
        local f1 = irr_add(x2s, r1);
        local f2 = irr_add(x2s, r2);
        local A1 = integ_div(irr_add($a1, irr_neg(irr_mul($a3, r1))), sqd);
        local A2 = integ_div(irr_add(irr_mul($a3, r2), irr_neg($a1)), sqd);
        local B1 = integ_div(irr_add($a0, irr_neg(irr_mul($a2, r1))), sqd);
        local B2 = integ_div(irr_add(irr_mul($a2, r2), irr_neg($a0)), sqd);
        local sr1 = integ_func(K.Sqrt, r1);
        local sr2 = integ_func(K.Sqrt, r2);
        local l1 = integ_simp(irr_mul(integ_div(A1, two), integ_func(K.Ln, f1)));
        local l2 = integ_simp(irr_mul(integ_div(A2, two), integ_func(K.Ln, f2)));
        local at1s = integ_simp(irr_mul(integ_div(B1, sr1), integ_func(K.Atan, integ_div(x, sr1))));
        local at2s = integ_simp(irr_mul(integ_div(B2, sr2), integ_func(K.Atan, integ_div(x, sr2))));
        return integ_simp(irr_add(irr_add(l1, l2), irr_add(at1s, at2s)));
    }
    local s = integ_func(K.Sqrt, s2);
    local Dq = irr_add(twoT, $b);
    sign_of Dq;
    local sdq = sign_of;
    if sdq <= 0 or sdq == 3 {
        return 0;
    }
    if sdq == 4 {
        eval_expr Dq;
        if err != "" or not is_finite_num(eval_expr) or eval_expr <= 1e-12 { err = ""; return 0; }
    }
    local sq = integ_func(K.Sqrt, Dq);
    mk_pow x, 2;
    local x2 = mk_pow;
    local sx = irr_mul(s, x);
    local q1 = irr_add(irr_add(x2, sx), t);
    local q2 = irr_add(irr_add(x2, irr_neg(sx)), t);
    mk_pow q2, -1;
    local invq2 = mk_pow;
    mk_mul q1, invq2;
    local ratio = mk_mul;
    local lnratio = integ_func(K.Ln, integ_abs(ratio));
    local fourst = irr_mul(four, irr_mul(s, t));
    local log1 = integ_div(lnratio, fourst);
    local arg1 = integ_div(irr_add(irr_mul(two, x), s), sq);
    local arg2 = integ_div(irr_add(irr_mul(two, x), irr_neg(s)), sq);
    local at1 = integ_func(K.Atan, arg1);
    local at2 = integ_func(K.Atan, arg2);
    local atanSum = irr_add(at1, at2);
    local atcoef = irr_mul(two, irr_mul(t, sq));
    local int1 = irr_add(log1, integ_div(atanSum, atcoef));
    local lcoef2 = irr_mul(four, s);
    local x2b = irr_add(x2, $b);
    local denx = irr_mul(s, sq);
    local atx = integ_func(K.Atan, integ_div(x2b, denx));
    local intx = integ_div(atx, denx);
    local intx2 = irr_add(irr_neg(integ_div(lnratio, lcoef2)), integ_div(atanSum, irr_mul(two, sq)));
    local alpha = integ_div($a3, four);
    local lnf = integ_func(K.Ln, integ_abs($f));
    local out = integ_simp(irr_mul(alpha, lnf));
    out = irr_add(out, irr_mul($a2, intx2));
    local twoB = irr_mul(two, $b);
    local a2b = irr_mul(alpha, twoB);
    local bodd = irr_add($a1, irr_neg(a2b));
    out = irr_add(out, irr_mul(bodd, intx));
    out = irr_add(out, irr_mul($a0, int1));
    return integ_simp(out);
}

func irr_int_factors(v) {
    local out = 0;
    local col = 1;
    local i = 1;
    until i > length(irr_fac) {
        local f = irr_fac[i];
        local k = 1;
        until k > irr_fmult[i] {
            local term = 0;
            if irr_fdeg[i] == 1 {
                term = irr_int_lin(f, irr_soln[col], k);
                col++;
            } elif irr_fdeg[i] == 2 {
                term = irr_int_quad(f, irr_fb[i], irr_fc[i], irr_soln[col], irr_soln[col + 1], k, $v);
                col = col + 2;
            } else {
                term = irr_int_quart(f, irr_fb[i], irr_fc[i], irr_soln[col + 3], irr_soln[col + 2], irr_soln[col + 1], irr_soln[col], k, $v);
                col = col + 4;
            }
            if term != 0 {
                if out == 0 {
                    out = term;
                } else {
                    out = integ_simp(irr_add(out, term));
                }
            }
            k++;
        }
        i++;
    }
    return out;
}

# Shared partial-fraction setup for integrate and apart.
#
# It decomposes e = poly + sum_c soln[c]*x^colx[c] / fac[colfi[c]]^colk[c]
# over Q.  The polynomial part is left in irr_part_ast (0 when there is none)
# and irr_mode selects how it is built: 1 integrates it (integrate), 0 keeps
# it as a plain polynomial (apart).  irr_part_ok reports success.
func irr_setup_partial(e, v) {
    irr_part_ok = 0;
    irr_part_ast = 0;
    err = "";
    if irf_collect($e) == 0 {
        return 0;
    }
    ir_num = irf_num;
    ir_den = irf_den;
    if ir_load_poly(ir_num, $v, 1) == 0 {
        return 0;
    }
    if ir_load_poly(ir_den, $v, 2) == 0 {
        return 0;
    }
    if ir_qdeg < 1 or ir_qdeg > 10 {
        return 0;
    }
    local qlead = ir_qn[ir_qdeg + 1];
    if nd_kind[qlead] != K.Num or is_zero(qlead) {
        return 0;
    }
    irr_qleadn = nd_num[qlead];
    irr_qleadd = nd_den[qlead];
    # Solve preparation keeps a variable list; reset the polynomial arena so
    # that factoring the denominator only sees its own (univariate) variables.
    poly_reset;
    err = "";
    local qorig = irr_build_q_up();
    if qorig == 0 {
        return 0;
    }
    local qmon = irr_up_scale(qorig, irr_qleadd, irr_qleadn);
    if qmon == 0 {
        return 0;
    }
    local qast = ir_poly_ast(0, $v);
    if irr_collect_factors(qast, $v) == 0 {
        return 0;
    }
    local part = 0;
    if ir_pdeg >= ir_qdeg {
        local allnum = 1;
        local k = 0;
        until k > ir_pdeg {
            if nd_kind[ir_pn[k + 1]] != K.Num {
                allnum = 0;
            }
            k++;
        }
        if allnum == 1 {
            upoly_new ir_pdeg + 1;
            local pup = upoly_new;
            k = 0;
            until k > ir_pdeg {
                up_set pup, k, nd_num[ir_pn[k + 1]], nd_den[ir_pn[k + 1]];
                k++;
            }
            local quot = irr_up_divrem(pup, qorig);
            local rem = irr_divrem;
            if poly_ok == false or err != "" {
                err = "";
                return 0;
            }
            if quot == 0 or upoly_deg(rem) >= ir_qdeg {
                return 0;
            }
            if irr_mode == 1 {
                part = irr_int_poly(quot, $v);
            } else {
                part = irr_ast_from_upoly(quot, $v);
            }
            irr_src_from_upoly(rem);
        } else {
            delete irr_ac;
            delete irr_bc;
            k = 0;
            until k > ir_pdeg {
                add ir_pn[k + 1] to irr_ac;
                k++;
            }
            k = 0;
            until k > ir_qdeg {
                add ir_qn[k + 1] to irr_bc;
                k++;
            }
            if irr_mode == 1 {
                part = irr_ast_div($v);
            } else {
                part = irr_ast_div_quot($v);
            }
            if part == 0 {
                return 0;
            }
        }
    } else {
        irr_src_from_irp;
    }
    delete irr_colid;
    delete irr_colx;
    delete irr_colfi;
    delete irr_colk;
    local nv = 0;
    local i = 1;
    until i > length(irr_fac) {
        local fid = irr_fid[i];
        local k = 1;
        until k > irr_fmult[i] {
            local div = irr_up_pow(fid, k);
            if div == 0 {
                return 0;
            }
            upoly_exact_quot qmon, div;
            local quot = upoly_exact_quot;
            if quot == 0 {
                err = "";
                return 0;
            }
            local basis = irr_up_scale(quot, irr_qleadn, irr_qleadd);
            if basis == 0 {
                return 0;
            }
            # One unknown per numerator coefficient: a linear factor needs one,
            # a quadratic two, an irreducible quartic four.  The column order
            # matches how irr_int_quad reads (bn, cn) and irr_int_quart reads
            # (a3, a2, a1, a0).
            if irr_fdeg[i] == 1 {
                add basis to irr_colid;
                add 0 to irr_colx;
                add i to irr_colfi;
                add k to irr_colk;
                nv++;
            } elif irr_fdeg[i] == 2 {
                add basis to irr_colid;
                add 1 to irr_colx;
                add i to irr_colfi;
                add k to irr_colk;
                nv++;
                add basis to irr_colid;
                add 0 to irr_colx;
                add i to irr_colfi;
                add k to irr_colk;
                nv++;
            } else {
                add basis to irr_colid;
                add 0 to irr_colx;
                add i to irr_colfi;
                add k to irr_colk;
                nv++;
                add basis to irr_colid;
                add 1 to irr_colx;
                add i to irr_colfi;
                add k to irr_colk;
                nv++;
                add basis to irr_colid;
                add 2 to irr_colx;
                add i to irr_colfi;
                add k to irr_colk;
                nv++;
                add basis to irr_colid;
                add 3 to irr_colx;
                add i to irr_colfi;
                add k to irr_colk;
                nv++;
            }
            k++;
        }
        i++;
    }
    if nv != ir_qdeg {
        return 0;
    }
    if irr_build_system(nv) == 0 {
        return 0;
    }
    if irr_solve(nv) == 0 {
        err = "";
        return 0;
    }
    irr_part_ast = part;
    irr_part_ok = 1;
    return 1;
}

func integ_rational_partial(e, v) {
    irr_mode = 1;
    if irr_setup_partial($e, $v) == 0 {
        return 0;
    }
    local out = irr_part_ast;
    local rint = irr_int_factors($v);
    if rint != 0 {
        if out == 0 {
            out = rint;
        } else {
            out = integ_simp(irr_add(out, rint));
        }
    }
    return out;
}

# ---- extended log-derivative search --------------------------------------
# Handles integrands that are c*U'/U for a denominator factor U, including
# nested logarithms such as U = ln(ln(x)) and sums such as U = x + ln(x).
# The implementation is deliberately bounded: a small candidate list, exact
# simplification, and a constant-multiple check.

list ild_cand;
list ild_stk;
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

proc ild_walk e {
    delete ild_stk;
    local sp = 0;
    sp++;
    add $e to ild_stk;
    until sp == 0 {
        local n = ild_stk[sp];
        sp--;
        local k = nd_kind[n];
        if k != K.Num and k != K.Var {
            ild_add n;
        }
        if k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
            sp++;
            if sp > length(ild_stk) { add nd_b[n] to ild_stk; } else { ild_stk[sp] = nd_b[n]; }
            sp++;
            if sp > length(ild_stk) { add nd_a[n] to ild_stk; } else { ild_stk[sp] = nd_a[n]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Abs or k == K.Exp or k == K.Ln or k == K.Log or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
            sp++;
            if sp > length(ild_stk) { add nd_a[n] to ild_stk; } else { ild_stk[sp] = nd_a[n]; }
        }
    }
}

list ild_div_terms;

func ild_div_var(e, v) {
    if $e == 0 { return 0; }
    delete ild_stk;
    delete ild_div_terms;
    local sp = 1;
    add $e to ild_stk;
    until sp == 0 {
        local cur = ild_stk[sp];
        sp--;
        if nd_kind[cur] == K.Add {
            sp++;
            if sp > length(ild_stk) { add nd_b[cur] to ild_stk; } else { ild_stk[sp] = nd_b[cur]; }
            sp++;
            if sp > length(ild_stk) { add nd_a[cur] to ild_stk; } else { ild_stk[sp] = nd_a[cur]; }
        } else {
            add cur to ild_div_terms;
        }
    }
    mk_var $v;
    local x = mk_var;
    local out = 0;
    local i = 1;
    until i > length(ild_div_terms) {
        local q = integ_div(ild_div_terms[i], x);
        if q != 0 {
            if out == 0 { out = q; }
            else {
                mk_add out, q;
                out = mk_add;
            }
        }
        i++;
    }
    return out;
}

proc ild_factor_walk e {
    delete ild_stk;
    local sp = 1;
    add $e to ild_stk;
    until sp == 0 {
        local cur = ild_stk[sp];
        sp--;
        local k = nd_kind[cur];
        if k == K.Mul {
            sp++;
            if sp > length(ild_stk) { add nd_b[cur] to ild_stk; } else { ild_stk[sp] = nd_b[cur]; }
            sp++;
            if sp > length(ild_stk) { add nd_a[cur] to ild_stk; } else { ild_stk[sp] = nd_a[cur]; }
        } elif k == K.Pow and nd_den[cur] == 1 and nd_num[cur] > 0 {
            sp++;
            if sp > length(ild_stk) { add nd_a[cur] to ild_stk; } else { ild_stk[sp] = nd_a[cur]; }
        } else {
            ild_add cur;
        }
    }
}

proc ild_add_denominator e, v {
    if irf_collect($e) == 0 {
        return 0;
    }
    local d = irf_den;
    ild_add d;
    ild_factor_walk d;
    if nd_kind[d] == K.Add and ild_has_var(d, $v) == 1 {
        local u = ild_div_var(d, $v);
        if u != 0 {
            ild_add u;
        }
    }
    return 1;
}

func integ_ld_try(e, u, v) {
    local du = integ_diff($u, $v);
    if du == 0 {
        return 0;
    }
    mk_mul $e, $u;
    local eu = mk_mul;
    mk_neg du;
    local ndu = mk_neg;
    mk_add eu, ndu;
    local sum = mk_add;
    local lhs = integ_simp(sum);
    if err != "" {
        err = "";
        return 0;
    }
    if is_zero(lhs) == 0 {
        return 0;
    }
    local au = integ_abs($u);
    local out = integ_simp(integ_func(K.Ln, au));
    if err != "" {
        err = "";
        return 0;
    }
    return out;
}

func integ_log_deriv_ext(e, v) {
    delete ild_cand;
    ild_add_denominator $e, $v;
    ild_walk $e;
    local i = 1;
    until i > length(ild_cand) {
        err = "";
        local r = integ_ld_try($e, ild_cand[i], $v);
        if r != 0 {
            return r;
        }
        i++;
    }
    return 0;
}

# ---- exponential-rational ansatz ----------------------------------------
# For e^(a*x) * (p*x+q)/(x+c)^2, try S = B/(x+c) with
#   S' + a*S = (p*x+q)/(x+c)^2,
# which gives A=0, B=p/a, q = B*(a*c-1).

var ier_found = 0;
var ier_a = 0;

func ier_lin_coef(arg, v) {
    poly_reset;
    err = "";
    if solve_prep_single($arg, $v) == 0 or err != "" {
        err = "";
        return 0;
    }
    if solve_deg != 1 {
        return 0;
    }
    local a = solve_poly_coef(1);
    local b = solve_poly_coef(0);
    if ild_has_var(a, $v) != 0 or ild_has_var(b, $v) != 0 {
        return 0;
    }
    if is_zero(b) == 0 {
        return 0;
    }
    ier_a = a;
    return 1;
}

list ier_stk;
list ier_facs;

func ier_remove(e, v) {
    delete ier_stk;
    delete ier_facs;
    local sp = 1;
    add $e to ier_stk;
    until sp == 0 {
        local cur = ier_stk[sp];
        sp--;
        local k = nd_kind[cur];
        if k == K.Mul {
            sp++;
            if sp > length(ier_stk) { add nd_b[cur] to ier_stk; } else { ier_stk[sp] = nd_b[cur]; }
            sp++;
            if sp > length(ier_stk) { add nd_a[cur] to ier_stk; } else { ier_stk[sp] = nd_a[cur]; }
        } elif ier_found == 0 and k == K.Exp and ier_lin_coef(nd_a[cur], $v) == 1 {
            ier_found = 1;
        } elif ier_found == 0 and k == K.PowE and nd_kind[nd_a[cur]] == K.E and ier_lin_coef(nd_b[cur], $v) == 1 {
            ier_found = 1;
        } else {
            add cur to ier_facs;
        }
    }
    if ier_found == 0 {
        return $e;
    }
    if length(ier_facs) == 0 {
        mk_num 1, 1;
        return mk_num;
    }
    local out = ier_facs[1];
    local i = 2;
    until i > length(ier_facs) {
        mk_mul out, ier_facs[i];
        if err != "" or mk_mul == 0 { return 0; }
        out = mk_mul;
        i++;
    }
    return out;
}

func ier_remove_num(e, v) {
    return ier_remove($e, $v);
}

func integ_exp_rat(e, v) {
    ier_found = 0;
    ier_a = 0;
    if irf_collect($e) == 0 {
        return 0;
    }
    local num0 = irf_num;
    local den0 = irf_den;
    local num = ier_remove_num(num0, $v);
    if ier_found == 0 {
        return 0;
    }
    local rest = integ_div(num, den0);
    if ir_load_poly(num, $v, 1) == 0 {
        return 0;
    }
    if ir_pdeg > 1 {
        return 0;
    }
    local p = 0;
    local q = 0;
    if ir_pdeg == 1 {
        p = ir_pn[2];
    } else {
        mk_num 0, 1;
        p = mk_num;
    }
    q = ir_pn[1];
    if ir_load_poly(den0, $v, 2) == 0 {
        return 0;
    }
    if ir_qdeg != 2 {
        return 0;
    }
    local q2 = ir_qn[3];
    local q1 = ir_qn[2];
    local q0 = ir_qn[1];
    if is_zero(q2) == 1 {
        return 0;
    }
    if is_one(q2) == 0 {
        q1 = integ_div(q1, q2);
        q0 = integ_div(q0, q2);
        p = integ_div(p, q2);
        q = integ_div(q, q2);
        if err != "" or q1 == 0 or q0 == 0 or p == 0 or q == 0 {
            err = "";
            return 0;
        }
    }
    mk_num 2, 1;
    local two = mk_num;
    local c = integ_div(q1, two);
    # Recompute after possible normalisation.
    mk_mul c, c;
    local c2 = mk_mul;
    mk_neg c2;
    local nc2 = mk_neg;
    mk_add q0, nc2;
    local chk0 = mk_add;
    local chk = integ_simp(chk0);
    if err != "" {
        err = "";
        return 0;
    }
    if is_zero(chk) == 0 {
        return 0;
    }
    if is_zero(ier_a) == 1 {
        return 0;
    }
    local B = integ_div(p, ier_a);
    mk_mul ier_a, c;
    local ac = mk_mul;
    mk_num 1, 1;
    local one = mk_num;
    mk_neg one;
    local none = mk_neg;
    mk_add ac, none;
    local cond = mk_add;
    mk_mul B, cond;
    local rhs = mk_mul;
    mk_neg rhs;
    local nrhs = mk_neg;
    mk_add q, nrhs;
    local dq = mk_add;
    local diff = integ_simp(dq);
    if err != "" {
        err = "";
        return 0;
    }
    if is_zero(diff) == 0 {
        return 0;
    }
    mk_var $v;
    local x = mk_var;
    mk_add x, c;
    local denS = mk_add;
    local S = integ_div(B, denS);
    mk_mul ier_a, x;
    local exparg = mk_mul;
    local efac = integ_func(K.Exp, exparg);
    mk_mul efac, S;
    local prod = mk_mul;
    local out = integ_simp(prod);
    if err != "" {
        err = "";
        return 0;
    }
    return out;
}
