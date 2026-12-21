# Complex numbers on the canonical rectangular form a + b*i.
#
# `i` is a first-class atom (K.I).  Ordinary Add/Mul/Pow nodes already combine
# like terms and reduce i^n, but (a+b*i)*(c+d*i), 1/(a+b*i), sqrt(i), exp(i*x)
# and friends still need distribution / branch-aware formulas.  cx_pair() is
# an iterative post-order pass that turns any expression built from arithmetic
# and elementary functions into an (a,b) pair of real ASTs; cx_build() writes
# that pair back as the canonical a + b*i.  This is the internal complex(a,b)
# representation the rest of the CAS sees as ordinary nodes.

list cx_scan_stk;

func cx_bad_num(x) {
    return $x == "NaN" or $x == "Infinity" or $x == "-Infinity" or ($x != 0 and abs($x) / 10 == abs($x));
}

func cx_is_const_real(root) {
    if $root == 0 { return false; }
    local k = nd_kind[$root];
    if k == K.Num or k == K.Float or k == K.Big or k == K.BigFloat or k == K.Pi or k == K.E or k == K.EulerGamma { return true; }
    if k == K.Var { return is_big($root); }
    if k == K.RootOf { return nd_num[$root] <= nd_den[$root]; }
    if k == K.I or k == K.Inf or k == K.UN { return false; }
    if not arena_has_big and ("V" in nd_sig[$root]) { return false; }
    local se = err;
    local r = vm_alg_run(74, 4, $root, 0);
    err = se;
    return r == 1;
}

func cx_real_sign(id) {
    if $id == 0 { return 4; }
    sign_of $id;
    local s = sign_of;
    if s != 4 { return s; }
    if err != "" { return 4; }
    if cx_is_const_real($id) == false { return 4; }
    return vm_alg_run(70, $id, 0, 0);
}

func cx_is_neg_real(id) {
    return cx_real_sign($id) == -1;
}

func cx_is_special_unknown(id) {
    if $id == 0 or nd_kind[$id] != K.Unknown { return false; }
    local nm = nd_txt[$id];
    return nm == "re" or nm == "im" or nm == "conj" or nm == "arg";
}

# True when `id` itself is a node that produces a complex result even though
# no K.I appears syntactically (sqrt(-4), ln(-1), (-1)^(1/2)).
func cx_special_node(id) {
    if $id == 0 { return false; }
    local k = nd_kind[$id];
    if k == K.RootOf { return nd_num[$id] > nd_den[$id]; }
    if k == K.Unknown {
        if cx_is_special_unknown($id) { return true; }
        local unm = "#" & nd_txt[$id];
        if unm == "#acosh" or unm == "#atanh" {
            local se_u = err;
            local ru = vm_alg_run(74, 5, $id, 0);
            err = se_u;
            return ru == 1;
        }
        return false;
    }
    if k == K.Sqrt {
        local c = nd_a[$id];
        return cx_is_neg_real(c);
    }
    if k == K.Ln or k == K.Log {
        local c = nd_a[$id];
        return cx_is_neg_real(c);
    }
    if k == K.Asin or k == K.Acos {
        local c = nd_a[$id];
        if sg_is_out_of_unit(c) { return true; }
        if cx_is_const_real(c) {
            local prev_err = err;
            mk_mul c, c;
            local cc = mk_mul;
            local neg_disc = false;
            if err == "" and cc != 0 {
                mk_neg cc;
                local ncc = mk_neg;
                mk_num 1, 1;
                mk_add mk_num, ncc;
                if err == "" and mk_add != 0 {
                    neg_disc = (cx_real_sign(mk_add) == -1);
                }
            }
            err = prev_err;
            if neg_disc { return true; }
        }
        return false;
    }
    if k == K.PowE {
        local b = nd_a[$id];
        local e = nd_b[$id];
        if cx_is_neg_real(b) == false { return false; }
        if is_int_node(e) { return false; }
        if nd_kind[e] == K.Float and nd_num[e] == round(nd_num[e]) { return false; }
        if nd_kind[e] == K.Num and nd_den[e] != 1 { return true; }
        return cx_is_const_real(e);
    }
    return false;
}

func cx_has_i(root) {
    if $root == 0 or (not arena_has_i and not (K.RootOf in nd_kind)) { return false; }
    delete cx_scan_stk;
    local sp = 1;
    add $root to cx_scan_stk;
    until sp == 0 {
        local x = cx_scan_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.I or (k == K.RootOf and nd_num[x] > nd_den[x]) { return true; }
        if k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(cx_scan_stk) { add nd_b[x] to cx_scan_stk; } else { cx_scan_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(cx_scan_stk) { add nd_a[x] to cx_scan_stk; } else { cx_scan_stk[sp] = nd_a[x]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Exp or k == K.Ln or k == K.Log or k == K.Abs or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown or k == K.Approx {
            sp++;
            if sp > length(cx_scan_stk) { add nd_a[x] to cx_scan_stk; } else { cx_scan_stk[sp] = nd_a[x]; }
        } elif k == K.Psi {
            sp++;
            if sp > length(cx_scan_stk) { add nd_b[x] to cx_scan_stk; } else { cx_scan_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(cx_scan_stk) { add nd_a[x] to cx_scan_stk; } else { cx_scan_stk[sp] = nd_a[x]; }
        }
    }
    return false;
}

func cx_needs(root) {
    if $root == 0 { return false; }
    local sg_cn = nd_sig[$root];
    if not arena_has_i and not (K.RootOf in nd_kind) and not ("F" in sg_cn) and not ("G" in sg_cn) and not ("Q" in sg_cn) and not ("R" in sg_cn) { return false; }
    delete cx_scan_stk;
    local sp = 1;
    add $root to cx_scan_stk;
    until sp == 0 {
        local x = cx_scan_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.I or (k == K.RootOf and nd_num[x] > nd_den[x]) { return true; }
        if cx_special_node(x) { return true; }
        if k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(cx_scan_stk) { add nd_b[x] to cx_scan_stk; } else { cx_scan_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(cx_scan_stk) { add nd_a[x] to cx_scan_stk; } else { cx_scan_stk[sp] = nd_a[x]; }
        } elif k == K.Pow or k == K.Sqrt or k == K.Exp or k == K.Ln or k == K.Log or k == K.Abs or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown or k == K.Approx {
            sp++;
            if sp > length(cx_scan_stk) { add nd_a[x] to cx_scan_stk; } else { cx_scan_stk[sp] = nd_a[x]; }
        } elif k == K.Psi {
            sp++;
            if sp > length(cx_scan_stk) { add nd_b[x] to cx_scan_stk; } else { cx_scan_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(cx_scan_stk) { add nd_a[x] to cx_scan_stk; } else { cx_scan_stk[sp] = nd_a[x]; }
        }
    }
    return false;
}

# ---------------------------------------------------------------- pair algebra
# Pair operations and AST walker live in lang/alg.sl (op 7 & op 8).
var cx_or = 0;
var cx_oi = 0;
var cx_arg_ok = false;
var cx_pr = 0;
var cx_pi = 0;
var cx_pok = false;

func cx_neg_clean(x) {
    mk_neg $x;
    local r = mk_neg;
    if nd_kind[$x] == K.Add and r != 0 and err == "" {
        mk_num -1, 1;
        local m1 = mk_num;
        expand_mul m1, $x;
        if err == "" and expand_mul != 0 {
            return expand_mul;
        }
        err = "";
    }
    return r;
}

func cx_trig_node(kind, arg) {
    mk_func $kind, $arg;
    local r = mk_func;
    trig_simplify r;
    if err == "" and trig_simplify != 0 { r = trig_simplify; }
    return r;
}

func cx_arg(ar, ai) {
    cx_arg_ok = false;
    return vm_alg_run(8, $ar, $ai, 0);
}

proc cx_pair root {
    cx_pok = false;
    cx_pr = 0;
    cx_pi = 0;
    if $root == 0 { return 0; }
    local ok = vm_alg_run(7, $root, 0, 0);
    if err != "" or ok == 0 {
        cx_pok = false;
    }
}

func cx_build(re, im) {
    if is_zero($im) {
        return $re;
    }
    mk_var "i";
    local iv = mk_var;
    local term = iv;
    if not is_one($im) {
        mk_mul $im, iv;
        term = mk_mul;
    }
    if is_zero($re) {
        return term;
    }
    mk_add $re, term;
    return mk_add;
}

func cx_normalize(root) {
    if $root == 0 { return 0; }
    if cx_needs($root) == false { return $root; }
    cx_pair $root;
    if err != "" or cx_pok == false {
        return $root;
    }
    local pr = cx_pr;
    local pi = cx_pi;
    rules_simplify pr;
    if err == "" and rules_simplify != 0 { pr = rules_simplify; } else { err = ""; }
    rules_simplify pi;
    if err == "" and rules_simplify != 0 { pi = rules_simplify; } else { err = ""; }
    return cx_build(pr, pi);
}

func cx_approx_part(p) {
    if is_zero($p) { return $p; }
    ap_scalar $p;
    if err != "" or ap_scalar == 0 {
        err = "";
        return -1;
    }
    return ap_scalar;
}

func cx_approx_node(root) {
    local z = $root;
    if z == 0 { return 0; }
    if K.RootOf in nd_kind {
        local rz = vm_alg_run(64, z, 0, 0);
        if err != "" { return 0; }
        if rz != 0 { z = rz; }
    }
    specfunc_fold_gamma_nodes z;
    if err == "" and specfunc_fold_gamma_nodes != 0 { z = specfunc_fold_gamma_nodes; }
    if err != "" { return 0; }
    local zn = cx_normalize(z);
    if zn == 0 or err != "" { return 0; }
    cx_pair zn;
    if cx_pok == false { return 0; }
    local ra = cx_approx_part(cx_pr);
    if ra == -1 { return 0; }
    local rb = cx_approx_part(cx_pi);
    if rb == -1 { return 0; }
    return cx_build(ra, rb);
}
