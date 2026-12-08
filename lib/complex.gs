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
        return nd_kind[c] == K.Num and nd_num[c] < 0;
    }
    if k == K.Ln or k == K.Log {
        local c = nd_a[$id];
        return nd_kind[c] == K.Num and nd_num[c] < 0;
    }
    if k == K.PowE {
        local b = nd_a[$id];
        local e = nd_b[$id];
        return nd_kind[b] == K.Num and nd_num[b] < 0 and nd_kind[e] == K.Num and nd_den[e] != 1;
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
        }
    }
    return false;
}

func cx_zero() {
    mk_num 0, 1;
    return mk_num;
}

func cx_one() {
    mk_num 1, 1;
    return mk_num;
}

func cx_pi_node() {
    mk_var "pi";
    return mk_var;
}

func cx_half() {
    mk_num 1, 2;
    return mk_num;
}

# ---------------------------------------------------------------- pair algebra
var cx_or = 0;
var cx_oi = 0;

proc cx_pair_add ar, ai, br, bi {
    mk_add $ar, $br;
    cx_or = mk_add;
    mk_add $ai, $bi;
    cx_oi = mk_add;
    cx_pair_add = true;
}

proc cx_pair_neg ar, ai {
    mk_neg $ar;
    cx_or = mk_neg;
    mk_neg $ai;
    cx_oi = mk_neg;
    cx_pair_neg = true;
}

proc cx_pair_mul ar, ai, br, bi {
    # (ar+ai*i)(br+bi*i) = (ar*br-ai*bi) + (ar*bi+ai*br)i
    mk_mul $ar, $br;
    local p1 = mk_mul;
    mk_mul $ai, $bi;
    local p2 = mk_mul;
    mk_neg p2;
    local np2 = mk_neg;
    mk_add p1, np2;
    local re = mk_add;
    mk_mul $ar, $bi;
    local p3 = mk_mul;
    mk_mul $ai, $br;
    local p4 = mk_mul;
    mk_add p3, p4;
    local im = mk_add;
    cx_or = re;
    cx_oi = im;
    cx_pair_mul = true;
}

proc cx_pair_inv ar, ai {
    # (a-bi)/(a^2+b^2)
    mk_pow $ar, 2;
    local a2 = mk_pow;
    mk_pow $ai, 2;
    local b2 = mk_pow;
    mk_add a2, b2;
    local den = mk_add;
    if is_zero(den) {
        cx_pair_inv = false;
    } else {
        mk_pow den, -1;
        local inv = mk_pow;
        mk_mul $ar, inv;
        cx_or = mk_mul;
        mk_mul $ai, inv;
        local im = mk_mul;
        mk_neg im;
        cx_oi = mk_neg;
        cx_pair_inv = true;
    }
}

proc cx_pair_pow ar, ai, e {
    local n = $e;
    local br = $ar;
    local bi = $ai;
    if n < 0 {
        cx_pair_inv br, bi;
        if cx_pair_inv == false {
            cx_pair_pow = false;
        } else {
            br = cx_or;
            bi = cx_oi;
            n = 0 - n;
        }
    }
    if err == "" {
        local rr = cx_one();
        local ri = cx_zero();
        until n <= 0 or err != "" {
            if n % 2 == 1 {
                cx_pair_mul rr, ri, br, bi;
                rr = cx_or;
                ri = cx_oi;
            }
            n = floor(n / 2);
            if n > 0 {
                cx_pair_mul br, bi, br, bi;
                br = cx_or;
                bi = cx_oi;
            }
        }
        cx_or = rr;
        cx_oi = ri;
        cx_pair_pow = true;
    } else {
        cx_pair_pow = false;
    }
}

proc cx_pair_sqrt ar, ai {
    cx_pair_sqrt = false;
    if is_zero($ai) {
        sign_of $ar;
        local s = sign_of;
        if s == 1 or s == 2 {
            mk_func K.Sqrt, $ar;
            cx_or = mk_func;
            cx_oi = cx_zero();
            cx_pair_sqrt = true;
        } elif s == -1 or s == 3 {
            cx_or = cx_zero();
            mk_neg $ar;
            local na = mk_neg;
            mk_func K.Sqrt, na;
            cx_oi = mk_func;
            cx_pair_sqrt = true;
        } elif s == 0 {
            cx_or = cx_zero();
            cx_oi = cx_zero();
            cx_pair_sqrt = true;
        }
    } else {
        sign_of $ai;
        local sb = sign_of;
        if sb == 1 or sb == 2 or sb == -1 or sb == 3 {
            mk_pow $ar, 2;
            local a2 = mk_pow;
            mk_pow $ai, 2;
            local b2 = mk_pow;
            mk_add a2, b2;
            local r2 = mk_add;
            mk_func K.Sqrt, r2;
            local r = mk_func;
            mk_add r, $ar;
            local re2 = mk_add;
            mk_neg $ar;
            local na = mk_neg;
            mk_add r, na;
            local im2 = mk_add;
            mk_mul re2, cx_half();
            local hre = mk_mul;
            mk_mul im2, cx_half();
            local him = mk_mul;
            mk_func K.Sqrt, hre;
            local re = mk_func;
            mk_func K.Sqrt, him;
            local im = mk_func;
            if sb == -1 or sb == 3 {
                mk_neg im;
                im = mk_neg;
            }
            cx_or = re;
            cx_oi = im;
            cx_pair_sqrt = true;
        }
    }
}

func cx_trig_node(kind, arg) {
    mk_func $kind, $arg;
    local r = mk_func;
    trig_simplify r;
    if err == "" and trig_simplify != 0 { r = trig_simplify; }
    return r;
}

proc cx_sinh_cosh b {
    mk_func K.Exp, $b;
    local eb = mk_func;
    mk_neg $b;
    local nb = mk_neg;
    mk_func K.Exp, nb;
    local enb = mk_func;
    mk_add eb, enb;
    local sum = mk_add;
    mk_neg enb;
    local nen = mk_neg;
    mk_add eb, nen;
    local dif = mk_add;
    mk_mul sum, cx_half();
    cx_ch = mk_mul;
    mk_mul dif, cx_half();
    cx_sh = mk_mul;
    cx_sh_ok = true;
}

var cx_ch = 0;
var cx_sh = 0;
var cx_sh_ok = false;

proc cx_pair_exp ar, ai {
    mk_func K.Exp, $ar;
    local ea = mk_func;
    local cb = cx_trig_node(K.Cos, $ai);
    local sb = cx_trig_node(K.Sin, $ai);
    mk_mul ea, cb;
    cx_or = mk_mul;
    mk_mul ea, sb;
    cx_oi = mk_mul;
    cx_pair_exp = true;
}

var cx_arg_ok = false;

func cx_arg(ar, ai) {
    cx_arg_ok = false;
    sign_of $ar;
    local sa = sign_of;
    sign_of $ai;
    local sb = sign_of;
    if is_zero($ai) {
        if is_zero($ar) {
            return 0;
        } elif sa == 1 or sa == 2 {
            cx_arg_ok = true;
            return cx_zero();
        } elif sa == -1 or sa == 3 {
            cx_arg_ok = true;
            return cx_pi_node();
        }
    } elif is_zero($ar) {
        if sb == 1 or sb == 2 {
            local p = cx_pi_node();
            mk_mul p, cx_half();
            cx_arg_ok = true;
            return mk_mul;
        } elif sb == -1 or sb == 3 {
            local p = cx_pi_node();
            mk_mul p, cx_half();
            local h = mk_mul;
            mk_neg h;
            cx_arg_ok = true;
            return mk_neg;
        }
    } else {
        mk_pow $ar, -1;
        local inv = mk_pow;
        mk_mul $ai, inv;
        local ratio = mk_mul;
        local av = cx_trig_node(K.Atan, ratio);
        if sa == 1 or sa == 2 {
            cx_arg_ok = true;
            return av;
        } elif sa == -1 or sa == 3 {
            local p = cx_pi_node();
            if sb == 1 or sb == 2 {
                mk_add av, p;
                cx_arg_ok = true;
                return mk_add;
            } elif sb == -1 or sb == 3 {
                mk_neg p;
                local np = mk_neg;
                mk_add av, np;
                cx_arg_ok = true;
                return mk_add;
            }
        }
    }
    return 0;
}

proc cx_pair_ln ar, ai {
    mk_pow $ar, 2;
    local a2 = mk_pow;
    mk_pow $ai, 2;
    local b2 = mk_pow;
    mk_add a2, b2;
    local r2 = mk_add;
    mk_func K.Sqrt, r2;
    local mod = mk_func;
    mk_func K.Ln, mod;
    local re = mk_func;
    if nd_kind[re] == K.UN {
        cx_pair_ln = false;
    } else {
        local im = cx_arg($ar, $ai);
        if cx_arg_ok == false {
            cx_pair_ln = false;
        } else {
            cx_or = re;
            cx_oi = im;
            cx_pair_ln = true;
        }
    }
}

proc cx_pair_sin ar, ai {
    cx_sinh_cosh $ai;
    if cx_sh_ok == false {
        cx_pair_sin = false;
    } else {
        local sa = cx_trig_node(K.Sin, $ar);
        local ca = cx_trig_node(K.Cos, $ar);
        mk_mul sa, cx_ch;
        cx_or = mk_mul;
        mk_mul ca, cx_sh;
        cx_oi = mk_mul;
        cx_pair_sin = true;
    }
}

proc cx_pair_cos ar, ai {
    cx_sinh_cosh $ai;
    if cx_sh_ok == false {
        cx_pair_cos = false;
    } else {
        local sa = cx_trig_node(K.Sin, $ar);
        local ca = cx_trig_node(K.Cos, $ar);
        mk_mul ca, cx_ch;
        cx_or = mk_mul;
        mk_mul sa, cx_sh;
        local im = mk_mul;
        mk_neg im;
        cx_oi = mk_neg;
        cx_pair_cos = true;
    }
}

proc cx_pair_tan ar, ai {
    cx_pair_sin $ar, $ai;
    if cx_pair_sin == false {
        cx_pair_tan = false;
    } else {
        local sr = cx_or;
        local si = cx_oi;
        cx_pair_cos $ar, $ai;
        if cx_pair_cos == false {
            cx_pair_tan = false;
        } else {
            local cr = cx_or;
            local ci = cx_oi;
            cx_pair_inv cr, ci;
            if cx_pair_inv == false {
                cx_pair_tan = false;
            } else {
                cx_pair_mul sr, si, cx_or, cx_oi;
                cx_pair_tan = true;
            }
        }
    }
}

proc cx_pair_abs ar, ai {
    mk_pow $ar, 2;
    local a2 = mk_pow;
    mk_pow $ai, 2;
    local b2 = mk_pow;
    mk_add a2, b2;
    local r2 = mk_add;
    mk_func K.Sqrt, r2;
    cx_or = mk_func;
    cx_oi = cx_zero();
    cx_pair_abs = true;
}

proc cx_pair_general_pow ar, ai, br, bi {
    cx_pair_ln $ar, $ai;
    if cx_pair_ln == false {
        cx_pair_general_pow = false;
    } else {
        local lr = cx_or;
        local li = cx_oi;
        cx_pair_mul $br, $bi, lr, li;
        if cx_pair_mul == false {
            cx_pair_general_pow = false;
        } else {
            cx_pair_exp cx_or, cx_oi;
            cx_pair_general_pow = cx_pair_exp;
        }
    }
}

# --------------------------------------------------------------- pair walker
list cx_pa;
list cx_pb;
list cx_pokv;
list cx_ph;
list cx_ps;
list cx_pnode;
list cx_pstate;
var cx_psp = 0;
var cx_pr = 0;
var cx_pi = 0;
var cx_pok = false;

proc cx_pair_push id, st {
    cx_psp++;
    if cx_psp > length(cx_pnode) {
        add $id to cx_pnode;
        add $st to cx_pstate;
    } else {
        cx_pnode[cx_psp] = $id;
        cx_pstate[cx_psp] = $st;
    }
}

func is_unary_complex_kind(k) {
    return $k == K.Pow or $k == K.Sqrt or $k == K.Exp or $k == K.Ln or $k == K.Log or $k == K.Abs or $k == K.Sgn or ($k >= K.Sin and $k <= K.Atan) or $k == K.Unknown or $k == K.Approx;
}

proc cx_pair root {
    cx_pok = false;
    cx_pr = 0;
    cx_pi = 0;
    if $root == 0 { return 0; }
    delete cx_pa;
    delete cx_pb;
    delete cx_pokv;
    delete cx_ph;
    delete cx_ps;
    delete cx_pnode;
    delete cx_pstate;
    local z = 1;
    until z > node_count {
        add 0 to cx_pa;
        add 0 to cx_pb;
        add false to cx_pokv;
        add false to cx_ph;
        add false to cx_ps;
        z++;
    }
    cx_psp = 0;
    cx_pair_push $root, 0;
    until cx_psp == 0 or err != "" {
        local n = cx_pnode[cx_psp];
        local st = cx_pstate[cx_psp];
        cx_psp--;
        local k = nd_kind[n];
        if st == 0 {
            cx_pair_push n, 1;
            if k == K.Add or k == K.Mul or k == K.PowE {
                cx_pair_push nd_b[n], 0;
                cx_pair_push nd_a[n], 0;
            } elif is_unary_complex_kind(k) {
                cx_pair_push nd_a[n], 0;
            }
        } else {
            local ok = false;
            local ar = 0;
            local ai = 0;
            local h = false;
            local sp = false;
            if k == K.I {
                h = true;
                ok = true;
                ar = cx_zero();
                ai = cx_one();
            } elif k == K.Num or k == K.Var or k == K.Pi or k == K.E or k == K.Float or k == K.Big or k == K.BigFloat or k == K.UN or k == K.Inf or k == K.Bool or k == K.Nil {
                ok = true;
                ar = n;
                ai = cx_zero();
            } else {
                if k == K.Add or k == K.Mul or k == K.PowE {
                    h = cx_ph[nd_a[n]] or cx_ph[nd_b[n]];
                    sp = cx_ps[nd_a[n]] or cx_ps[nd_b[n]];
                } elif is_unary_complex_kind(k) {
                    h = cx_ph[nd_a[n]];
                    sp = cx_ps[nd_a[n]];
                }
                if sp == false and cx_special_node(n) {
                    sp = true;
                }
                if h == false and sp == false {
                    # A purely real subtree is an opaque real leaf.
                    ok = true;
                    ar = n;
                    ai = cx_zero();
                } elif k == K.Add {
                    if cx_pokv[nd_a[n]] and cx_pokv[nd_b[n]] {
                        cx_pair_add cx_pa[nd_a[n]], cx_pb[nd_a[n]], cx_pa[nd_b[n]], cx_pb[nd_b[n]];
                        ar = cx_or; ai = cx_oi; ok = true;
                    }
                } elif k == K.Mul {
                    if cx_pokv[nd_a[n]] and cx_pokv[nd_b[n]] {
                        cx_pair_mul cx_pa[nd_a[n]], cx_pb[nd_a[n]], cx_pa[nd_b[n]], cx_pb[nd_b[n]];
                        ar = cx_or; ai = cx_oi; ok = true;
                    }
                } elif k == K.Pow {
                    if cx_pokv[nd_a[n]] {
                        cx_pair_pow cx_pa[nd_a[n]], cx_pb[nd_a[n]], nd_num[n];
                        if cx_pair_pow {
                            ar = cx_or; ai = cx_oi; ok = true;
                        }
                    }
                } elif k == K.PowE {
                    if cx_pokv[nd_a[n]] and cx_pokv[nd_b[n]] {
                        local be = nd_b[n];
                        if nd_kind[be] == K.Num and nd_den[be] == 1 {
                            cx_pair_pow cx_pa[nd_a[n]], cx_pb[nd_a[n]], nd_num[be];
                            if cx_pair_pow { ar = cx_or; ai = cx_oi; ok = true; }
                        } else {
                            cx_pair_general_pow cx_pa[nd_a[n]], cx_pb[nd_a[n]], cx_pa[be], cx_pb[be];
                            if cx_pair_general_pow { ar = cx_or; ai = cx_oi; ok = true; }
                        }
                    }
                } elif k == K.Sqrt {
                    if cx_pokv[nd_a[n]] {
                        cx_pair_sqrt cx_pa[nd_a[n]], cx_pb[nd_a[n]];
                        if cx_pair_sqrt { ar = cx_or; ai = cx_oi; ok = true; }
                    }
                } elif k == K.Exp {
                    if cx_pokv[nd_a[n]] {
                        cx_pair_exp cx_pa[nd_a[n]], cx_pb[nd_a[n]];
                        if cx_pair_exp { ar = cx_or; ai = cx_oi; ok = true; }
                    }
                } elif k == K.Ln {
                    if cx_pokv[nd_a[n]] {
                        cx_pair_ln cx_pa[nd_a[n]], cx_pb[nd_a[n]];
                        if cx_pair_ln { ar = cx_or; ai = cx_oi; ok = true; }
                    }
                } elif k == K.Log {
                    if cx_pokv[nd_a[n]] {
                        cx_pair_ln cx_pa[nd_a[n]], cx_pb[nd_a[n]];
                        if cx_pair_ln {
                            mk_num 10, 1;
                            local ten = mk_num;
                            mk_func K.Ln, ten;
                            local ln10 = mk_func;
                            mk_pow ln10, -1;
                            local inv = mk_pow;
                            mk_mul cx_or, inv;
                            ar = mk_mul;
                            mk_mul cx_oi, inv;
                            ai = mk_mul;
                            ok = true;
                        }
                    }
                } elif k == K.Sin {
                    if cx_pokv[nd_a[n]] {
                        cx_pair_sin cx_pa[nd_a[n]], cx_pb[nd_a[n]];
                        if cx_pair_sin { ar = cx_or; ai = cx_oi; ok = true; }
                    }
                } elif k == K.Cos {
                    if cx_pokv[nd_a[n]] {
                        cx_pair_cos cx_pa[nd_a[n]], cx_pb[nd_a[n]];
                        if cx_pair_cos { ar = cx_or; ai = cx_oi; ok = true; }
                    }
                } elif k == K.Tan {
                    if cx_pokv[nd_a[n]] {
                        cx_pair_tan cx_pa[nd_a[n]], cx_pb[nd_a[n]];
                        if cx_pair_tan { ar = cx_or; ai = cx_oi; ok = true; }
                    }
                } elif k == K.Abs {
                    if cx_pokv[nd_a[n]] {
                        cx_pair_abs cx_pa[nd_a[n]], cx_pb[nd_a[n]];
                        if cx_pair_abs { ar = cx_or; ai = cx_oi; ok = true; }
                    }
                } elif k == K.Unknown and cx_is_special_unknown(n) and cx_pokv[nd_a[n]] {
                    local cr = cx_pa[nd_a[n]];
                    local ci = cx_pb[nd_a[n]];
                    local nm = nd_txt[n];
                    if nm == "re" {
                        ar = cr; ai = cx_zero(); ok = true;
                    } elif nm == "im" {
                        ar = ci; ai = cx_zero(); ok = true;
                    } elif nm == "conj" {
                        ar = cr; mk_neg ci; ai = mk_neg; ok = true;
                    } elif nm == "arg" {
                        local av = cx_arg(cr, ci);
                        if cx_arg_ok {
                            ar = av; ai = cx_zero(); ok = true;
                        }
                    }
                }
            }
            cx_pa[n] = ar;
            cx_pb[n] = ai;
            cx_pokv[n] = ok;
            cx_ph[n] = h;
            cx_ps[n] = sp;
        }
    }
    if err == "" and cx_pokv[$root] {
        cx_pr = cx_pa[$root];
        cx_pi = cx_pb[$root];
        cx_pok = true;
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
    return cx_build(cx_pr, cx_pi);
}

func cx_approx_part(p) {
    if is_zero($p) { return $p; }
    local ap = new_node(K.Approx, $p, 0, 0, 1, "");
    if ap == 0 { return -1; }
    approx_pass ap;
    if err != "" or approx_pass == 0 {
        err = "";
        return -1;
    }
    return approx_pass;
}

func cx_approx_node(root) {
    local z = cx_normalize($root);
    if z == 0 or err != "" { return 0; }
    cx_pair z;
    if cx_pok == false { return 0; }
    local ra = cx_approx_part(cx_pr);
    if ra == -1 { return 0; }
    local rb = cx_approx_part(cx_pi);
    if rb == -1 { return 0; }
    return cx_build(ra, rb);
}
