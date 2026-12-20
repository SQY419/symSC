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
list cx_nr_stk;
list cx_ev_node;
list cx_ev_state;
list cx_ev_val;
list cx_ev_rad;

func cx_bad_num(x) {
    return $x == "NaN" or $x == "Infinity" or $x == "-Infinity" or ($x != 0 and abs($x) / 10 == abs($x));
}

func cx_is_const_real(root) {
    if $root == 0 { return false; }
    delete cx_nr_stk;
    local sp = 1;
    add $root to cx_nr_stk;
    until sp == 0 {
        local x = cx_nr_stk[sp];
        sp--;
        if x == 0 { return false; }
        local k = nd_kind[x];
        if k == K.Num or k == K.Float or k == K.Big or k == K.BigFloat or k == K.Pi or k == K.E or k == K.EulerGamma {
            # valid real constant atom
        } elif k == K.Var and is_big(x) {
            # valid big integer constant
        } elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(cx_nr_stk) { add nd_b[x] to cx_nr_stk; } else { cx_nr_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(cx_nr_stk) { add nd_a[x] to cx_nr_stk; } else { cx_nr_stk[sp] = nd_a[x]; }
        } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Sgn {
            sp++;
            if sp > length(cx_nr_stk) { add nd_a[x] to cx_nr_stk; } else { cx_nr_stk[sp] = nd_a[x]; }
        } elif k == K.Unknown and is_known_specfunc(nd_txt[x]) {
            local fnm = "#" & nd_txt[x];
            local ca = nd_a[x];
            if fnm == "#acosh" {
                if (nd_kind[ca] == K.Num and nd_num[ca] < nd_den[ca]) or (nd_kind[ca] == K.Float and nd_num[ca] < 1) { return false; }
            } elif fnm == "#atanh" {
                if (nd_kind[ca] == K.Num and abs(nd_num[ca]) >= nd_den[ca]) or (nd_kind[ca] == K.Float and abs(nd_num[ca]) >= 1) { return false; }
            }
            sp++;
            if sp > length(cx_nr_stk) { add ca to cx_nr_stk; } else { cx_nr_stk[sp] = ca; }
        } elif k == K.Psi {
            sp++;
            if sp > length(cx_nr_stk) { add nd_b[x] to cx_nr_stk; } else { cx_nr_stk[sp] = nd_b[x]; }
            sp++;
            if sp > length(cx_nr_stk) { add nd_a[x] to cx_nr_stk; } else { cx_nr_stk[sp] = nd_a[x]; }
        } else {
            return false;
        }
    }
    return true;
}

func cx_real_sign(id) {
    if $id == 0 { return 4; }
    sign_of $id;
    local s = sign_of;
    if s != 4 { return s; }
    if err != "" { return 4; }
    if cx_is_const_real($id) == false { return 4; }
    delete cx_ev_node;
    delete cx_ev_state;
    delete cx_ev_val;
    delete cx_ev_rad;
    local sp = 1;
    local rp = 0;
    add $id to cx_ev_node;
    add 0 to cx_ev_state;
    local ok = true;
    local eps = 0.000000000001;
    until sp == 0 or not ok {
        local n = cx_ev_node[sp];
        local st = cx_ev_state[sp];
        sp--;
        local k = nd_kind[n];
        if st == 0 {
            sp++;
            if sp > length(cx_ev_node) { add n to cx_ev_node; add 1 to cx_ev_state; }
            else { cx_ev_node[sp] = n; cx_ev_state[sp] = 1; }
            if k == K.Add or k == K.Mul or k == K.PowE {
                sp++;
                if sp > length(cx_ev_node) { add nd_b[n] to cx_ev_node; add 0 to cx_ev_state; }
                else { cx_ev_node[sp] = nd_b[n]; cx_ev_state[sp] = 0; }
                sp++;
                if sp > length(cx_ev_node) { add nd_a[n] to cx_ev_node; add 0 to cx_ev_state; }
                else { cx_ev_node[sp] = nd_a[n]; cx_ev_state[sp] = 0; }
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Sgn or (k == K.Unknown and is_known_specfunc(nd_txt[n])) {
                sp++;
                if sp > length(cx_ev_node) { add nd_a[n] to cx_ev_node; add 0 to cx_ev_state; }
                else { cx_ev_node[sp] = nd_a[n]; cx_ev_state[sp] = 0; }
            } elif k == K.Psi {
                sp++;
                if sp > length(cx_ev_node) { add nd_b[n] to cx_ev_node; add 0 to cx_ev_state; }
                else { cx_ev_node[sp] = nd_b[n]; cx_ev_state[sp] = 0; }
                sp++;
                if sp > length(cx_ev_node) { add nd_a[n] to cx_ev_node; add 0 to cx_ev_state; }
                else { cx_ev_node[sp] = nd_a[n]; cx_ev_state[sp] = 0; }
            }
        } else {
            local v = 0;
            local r = 0;
            if k == K.Num {
                v = nd_num[n] / nd_den[n];
                if nd_den[n] == 1 { r = 0; } else { r = eps * abs(v); }
            } elif k == K.Float {
                v = nd_num[n];
                if cx_bad_num(v) { ok = false; } else { r = eps * abs(v); }
            } elif k == K.Big or (k == K.Var and is_big(n)) {
                v = nd_txt[n] + 0;
                if cx_bad_num(v) { ok = false; } else { r = eps * abs(v); }
            } elif k == K.BigFloat {
                v = nd_num[n] * antiln(nd_den[n] * ln(10));
                if cx_bad_num(v) or (nd_num[n] != 0 and v == 0) { ok = false; } else { r = eps * abs(v); }
            } elif k == K.Pi {
                v = 3.141592653589793;
                r = 0.00000000000001;
            } elif k == K.E {
                v = 2.718281828459045;
                r = 0.00000000000001;
            } elif k == K.EulerGamma {
                v = 0.5772156649015329;
                r = 0.00000000000001;
            } elif k == K.Add or k == K.Mul or k == K.PowE {
                if rp < 2 { ok = false; }
                else {
                    local vb = cx_ev_val[rp];
                    local rb = cx_ev_rad[rp];
                    rp--;
                    local va = cx_ev_val[rp];
                    local ra = cx_ev_rad[rp];
                    rp--;
                    if k == K.Add {
                        v = va + vb;
                        r = ra + rb + eps * (abs(va) + abs(vb) + abs(v));
                    } elif k == K.Mul {
                        v = va * vb;
                        if va != 0 and vb != 0 and v == 0 { ok = false; }
                        else { r = abs(va) * rb + abs(vb) * ra + ra * rb + eps * abs(v); }
                    } elif k == K.PowE {
                        local eb = nd_b[n];
                        if nd_kind[eb] == K.Num and nd_den[eb] == 1 {
                            local e = nd_num[eb];
                            if e == 0 {
                                v = 1;
                                r = 0;
                            } elif e < 0 and abs(va) <= ra {
                                ok = false;
                            } else {
                                pow_value va, e;
                                v = pow_value;
                                if err != "" { err = ""; ok = false; }
                                elif e > 0 {
                                    pow_value (abs(va) + ra), e;
                                    local up = pow_value;
                                    local loa = abs(va) - ra;
                                    if loa < 0 { loa = 0; }
                                    pow_value loa, e;
                                    local lo = pow_value;
                                    r = (up - lo) + eps * abs(v);
                                } else {
                                    pow_value (abs(va) - ra), e;
                                    local up = abs(pow_value);
                                    pow_value (abs(va) + ra), e;
                                    local lo = abs(pow_value);
                                    r = (up - lo) + eps * abs(v);
                                }
                            }
                        } elif va - ra <= 0 {
                            ok = false;
                        } else {
                            pow_real_value va, vb;
                            v = pow_real_value;
                            if err != "" { err = ""; ok = false; }
                            else {
                                local lna = ln(va + ra);
                                local lnb = ln(va - ra);
                                local mln = abs(lna);
                                if abs(lnb) > mln { mln = abs(lnb); }
                                local dest = abs(vb) * (ra / (va - ra)) + rb * mln;
                                if dest > 0.5 { ok = false; }
                                else { r = abs(v) * (2 * dest + eps) + eps * abs(v); }
                            }
                        }
                    }
                }
            } else {
                if rp < 1 { ok = false; }
                else {
                    local va = cx_ev_val[rp];
                    local ra = cx_ev_rad[rp];
                    rp--;
                    if k == K.Pow {
                        local e = nd_num[n];
                        if e == 0 {
                            v = 1;
                            r = 0;
                        } elif e < 0 and abs(va) <= ra {
                            ok = false;
                        } else {
                            pow_value va, e;
                            v = pow_value;
                            if err != "" { err = ""; ok = false; }
                            elif e > 0 {
                                pow_value (abs(va) + ra), e;
                                local up = pow_value;
                                local loa = abs(va) - ra;
                                if loa < 0 { loa = 0; }
                                pow_value loa, e;
                                local lo = pow_value;
                                r = (up - lo) + eps * abs(v);
                            } else {
                                pow_value (abs(va) - ra), e;
                                local up = abs(pow_value);
                                pow_value (abs(va) + ra), e;
                                local lo = abs(pow_value);
                                r = (up - lo) + eps * abs(v);
                            }
                        }
                    } elif k == K.Sgn {
                        if abs(va) <= ra { ok = false; }
                        elif va > 0 { v = 1; r = 0; }
                        else { v = -1; r = 0; }
                    } elif k == K.Sqrt {
                        if va - ra < 0 { ok = false; }
                        else {
                            v = sqrt(va);
                            r = sqrt(va + ra) - sqrt(va - ra) + eps * v;
                        }
                    } elif k == K.Abs {
                        v = abs(va);
                        r = ra + eps * v;
                    } elif k == K.Exp {
                        v = antiln(va);
                        if v == 0 or ra > 0.5 { ok = false; }
                        else { r = antiln(va + ra) - antiln(va - ra) + eps * v; }
                    } elif k == K.Ln {
                        if va - ra <= 0 { ok = false; }
                        else {
                            v = ln(va);
                            r = ln(va + ra) - ln(va - ra) + eps * (abs(v) + 1);
                        }
                    } elif k == K.Log {
                        if va - ra <= 0 { ok = false; }
                        else {
                            v = log(va);
                            r = log(va + ra) - log(va - ra) + eps * (abs(v) + 1);
                        }
                    } elif k == K.Sin or k == K.Cos {
                        eval_func k, va;
                        v = eval_func;
                        if err != "" { err = ""; ok = false; }
                        else { r = ra + 0.0000000001; }
                    } elif k == K.Tan {
                        eval_func k, va;
                        v = eval_func;
                        if err != "" or cx_bad_num(v) or abs(v) > 100000000 { err = ""; ok = false; }
                        else {
                            local d_est = (1 + (abs(v) + 1) * (abs(v) + 1)) * ra;
                            if d_est > 0.5 { ok = false; }
                            else { r = d_est + 0.0000000001 * (1 + v * v); }
                        }
                    } elif k == K.Asin or k == K.Acos {
                        if abs(va) + ra >= 1 { ok = false; }
                        else {
                            eval_func k, va;
                            v = eval_func;
                            if err != "" { err = ""; ok = false; }
                            else { r = ra / sqrt(1 - (abs(va) + ra) * (abs(va) + ra)) + 0.0000000001; }
                        }
                    } elif k == K.Atan {
                        eval_func k, va;
                        v = eval_func;
                        if err != "" { err = ""; ok = false; }
                        else { r = ra + 0.0000000001; }
                    } else {
                        ok = false;
                    }
                }
            }
            if ok and (cx_bad_num(v) or cx_bad_num(r)) {
                ok = false;
            }
            if ok {
                rp++;
                if rp > length(cx_ev_val) { add v to cx_ev_val; add r to cx_ev_rad; }
                else { cx_ev_val[rp] = v; cx_ev_rad[rp] = r; }
            }
        }
    }
    delete cx_ev_node;
    delete cx_ev_state;
    if ok and rp == 1 {
        local fv = cx_ev_val[1];
        local fr = cx_ev_rad[1];
        delete cx_ev_val;
        delete cx_ev_rad;
        if fv + fr < 0 { return -1; }
        if fv - fr > 0 { return 1; }
        return 4;
    }
    delete cx_ev_val;
    delete cx_ev_rad;
    ap_bf_eval $id;
    local bf = ap_bf_eval;
    if err != "" {
        err = "";
        return 4;
    }
    if bf != 0 and nd_kind[bf] == K.BigFloat and not cx_bad_num(nd_num[bf]) {
        if nd_num[bf] < 0 { return -1; }
        if nd_num[bf] > 0 { return 1; }
    }
    return 4;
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
    if k == K.Unknown { return cx_is_special_unknown($id); }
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
    if $root == 0 { return false; }
    delete cx_scan_stk;
    local sp = 1;
    add $root to cx_scan_stk;
    until sp == 0 {
        local x = cx_scan_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.I { return true; }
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
    delete cx_scan_stk;
    local sp = 1;
    add $root to cx_scan_stk;
    until sp == 0 {
        local x = cx_scan_stk[sp];
        sp--;
        local k = nd_kind[x];
        if k == K.I { return true; }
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
