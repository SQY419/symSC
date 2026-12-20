# Structural rule engine for simplification.
# Rule table:
#   1. Pow(Sqrt(?u), n) : n even -> ?u^(n/2)
#   2. Pow(Sqrt(?u), n) : n odd, n > 1 -> ?u^((n-1)/2) * Sqrt(?u)
#   3. Sqrt(Pow(?u, 2)) -> Abs(?u)
#   4. Ln(Exp(?u)) -> ?u
#   5. Exp(Ln(?u)) -> ?u
#   6. Abs(Abs(?u)) -> Abs(?u)
#   7. Sqrt(polynomial square) -> Abs(square root)
# Rule 1/2 are applied only for integer n; negative odd n is left alone
# to avoid a rewrite loop on 1/sqrt(u).

var rs_changed = false;

list rs_val;
list rs_stk_node;
list rs_stk_state;
var rs_sp = 0;

proc rs_push id, state {
    rs_sp++;
    if rs_sp > length(rs_stk_node) {
        add $id to rs_stk_node;
        add $state to rs_stk_state;
    } else {
        rs_stk_node[rs_sp] = $id;
        rs_stk_state[rs_sp] = $state;
    }
}

proc rule_sqrt_power node {
    if $node == 0 or nd_kind[$node] != K.Pow or nd_kind[nd_a[$node]] != K.Sqrt {
        rule_sqrt_power = 0;
    } else {
        local base = nd_a[$node];
        local u = nd_a[base];
        local e = nd_num[$node];
        if e == 0 or e == 1 {
            rule_sqrt_power = 0;
        } elif e % 2 == 0 {
            mk_pow u, e / 2;
            rule_sqrt_power = mk_pow;
        } elif e > 1 {
            mk_pow u, (e - 1) / 2;
            local p = mk_pow;
            mk_mul p, base;
            rule_sqrt_power = mk_mul;
        } else {
            rule_sqrt_power = 0;
        }
    }
}

proc rule_sqrt_square node {
    if $node == 0 or nd_kind[$node] != K.Sqrt {
        rule_sqrt_square = 0;
    } else {
        local ch = nd_a[$node];
        if nd_kind[ch] == K.Pow and nd_num[ch] == 2 and not arena_may_be_complex(nd_a[ch]) {
            mk_func K.Abs, nd_a[ch];
            rule_sqrt_square = mk_func;
        } else {
            rule_sqrt_square = 0;
        }
    }
}


proc rule_sqrt_neg_square node {
    if $node == 0 or nd_kind[$node] != K.Sqrt {
        rule_sqrt_neg_square = 0;
    } else {
        local ch = nd_a[$node];
        if nd_kind[ch] == K.Pow and nd_num[ch] == -2 and nd_den[ch] == 1 and not arena_may_be_complex(nd_a[ch]) {
            mk_func K.Abs, nd_a[ch];
            local a = mk_func;
            mk_pow a, -1;
            rule_sqrt_neg_square = mk_pow;
        } else {
            rule_sqrt_neg_square = 0;
        }
    }
}

proc rule_sqrt_product_square node {
    if $node == 0 or nd_kind[$node] != K.Sqrt {
        rule_sqrt_product_square = 0;
    } else {
        local ch = nd_a[$node];
        if nd_kind[ch] != K.Mul {
            rule_sqrt_product_square = 0;
        } else {
            local a = nd_a[ch];
            local b = nd_b[ch];
            local c = 0;
            local u = 0;
            if nd_kind[a] == K.Num and nd_kind[b] == K.Pow and nd_num[b] == 2 and nd_den[b] == 1 {
                c = a;
                u = nd_a[b];
            } elif nd_kind[b] == K.Num and nd_kind[a] == K.Pow and nd_num[a] == 2 and nd_den[a] == 1 {
                c = b;
                u = nd_a[a];
            }
            if c == 0 or nd_num[c] < 0 or arena_may_be_complex(u) {
                rule_sqrt_product_square = 0;
            } else {
                mk_func K.Sqrt, c;
                local coef = mk_func;
                mk_func K.Abs, u;
                local ab = mk_func;
                mk_mul coef, ab;
                rule_sqrt_product_square = mk_mul;
            }
        }
    }
}

proc rule_sqrt_square_poly node {
    rule_sqrt_square_poly = 0;
    if $node != 0 and nd_kind[$node] == K.Sqrt and nd_kind[nd_a[$node]] == K.Add {
        local root = sqt_sqrt_poly(nd_a[$node]);
        if root != 0 and not arena_may_be_complex(nd_a[$node]) {
            rule_sqrt_square_poly = root;
        }
    }
}

var rd_b = 0;
var rd_bd = 1;
var rd_d = 0;

func rule_surd_term(t) {
    rd_b = 0;
    rd_bd = 1;
    rd_d = 0;
    if nd_kind[$t] == K.Sqrt and nd_kind[nd_a[$t]] == K.Num and nd_den[nd_a[$t]] == 1 {
        rd_b = 1;
        rd_d = nd_num[nd_a[$t]];
        return true;
    }
    if nd_kind[$t] == K.Mul {
        local a = nd_a[$t];
        local b = nd_b[$t];
        if nd_kind[a] == K.Num and nd_den[a] <= 1000000 and nd_kind[b] == K.Sqrt and nd_kind[nd_a[b]] == K.Num and nd_den[nd_a[b]] == 1 {
            rd_b = nd_num[a];
            rd_bd = nd_den[a];
            rd_d = nd_num[nd_a[b]];
            return true;
        }
        if nd_kind[b] == K.Num and nd_den[b] <= 1000000 and nd_kind[a] == K.Sqrt and nd_kind[nd_a[a]] == K.Num and nd_den[nd_a[a]] == 1 {
            rd_b = nd_num[b];
            rd_bd = nd_den[b];
            rd_d = nd_num[nd_a[a]];
            return true;
        }
    }
    return false;
}

proc rule_sqrt_denest node {
    rule_sqrt_denest = 0;
    if $node == 0 or nd_kind[$node] != K.Sqrt {
        rule_sqrt_denest = 0;
    } else {
        local ch = nd_a[$node];
        if nd_kind[ch] != K.Add {
            rule_sqrt_denest = 0;
        } else {
            local t1 = nd_a[ch];
            local t2 = nd_b[ch];
            local an = 0;
            local ad = 1;
            local bn = 0;
            local bd = 1;
            local dv = 0;
            local ok = false;
            if nd_kind[t1] == K.Num and nd_den[t1] <= 1000000 and rule_surd_term(t2) {
                an = nd_num[t1];
                ad = nd_den[t1];
                bn = rd_b;
                bd = rd_bd;
                dv = rd_d;
                ok = true;
            } elif nd_kind[t2] == K.Num and nd_den[t2] <= 1000000 and rule_surd_term(t1) {
                an = nd_num[t2];
                ad = nd_den[t2];
                bn = rd_b;
                bd = rd_bd;
                dv = rd_d;
                ok = true;
            }
            if ok == false or dv <= 1 or an <= 0 or bn == 0 {
                rule_sqrt_denest = 0;
            } else {
                local g = gcd_i(ad, bd);
                local qa_s = int_str(ad / g);
                local qb_s = int_str(bd / g);
                bi_mul_str qa_s, int_str(bd);
                local l_s = bi_norm(bi_mul_str);
                if length(l_s) > 8 {
                    rule_sqrt_denest = 0;
                } else {
                    bi_mul_str int_str(an), qb_s;
                    local av_s = bi_norm(bi_mul_str);
                    bi_mul_str int_str(bn), qa_s;
                    local bv_s = bi_norm(bi_mul_str);
                    local dv_s = int_str(dv);
                    bi_mul_str av_s, av_s;
                    local a2_s = bi_mul_str;
                    bi_mul_str bv_s, bv_s;
                    local b2_s = bi_mul_str;
                    bi_mul_str b2_s, dv_s;
                    local b2d_s = bi_mul_str;
                    bi_sub_str a2_s, b2d_s;
                    local delta_s = bi_norm(bi_sub_str);
                    if length(delta_s) > 0 and delta_s[1] == "-" {
                        rule_sqrt_denest = 0;
                    } else {
                        bi_root_str delta_s, 2;
                        local r_s = bi_norm(bi_root_str);
                        if length(bi_root_str) == 0 {
                            rule_sqrt_denest = 0;
                        } else {
                            bi_mul_str r_s, r_s;
                            local r2_s = bi_norm(bi_mul_str);
                            if ("#" & r2_s) != ("#" & delta_s) {
                                rule_sqrt_denest = 0;
                            } else {
                                bi_add_str av_s, r_s;
                                local un_s = bi_norm(bi_add_str);
                                bi_sub_str av_s, r_s;
                                local vn_s = bi_norm(bi_sub_str);
                                if (length(un_s) > 0 and un_s[1] == "-") or (length(vn_s) > 0 and vn_s[1] == "-") or ("#" & vn_s) == "#0" {
                                    rule_sqrt_denest = 0;
                                } else {
                                    if bn < 0 and bi_cmp_str(un_s, vn_s) < 0 {
                                        local tt_s = un_s;
                                        un_s = vn_s;
                                        vn_s = tt_s;
                                    }
                                    bi_mul_str "2", l_s;
                                    local den2_s = bi_norm(bi_mul_str);
                                    frac_node un_s, den2_s;
                                    local unode = frac_node;
                                    mk_func K.Sqrt, unode;
                                    local su = mk_func;
                                    frac_node vn_s, den2_s;
                                    local vnode = frac_node;
                                    mk_func K.Sqrt, vnode;
                                    local sv = mk_func;
                                    if bn < 0 {
                                        mk_neg sv;
                                        local ns = mk_neg;
                                        mk_add su, ns;
                                        rule_sqrt_denest = mk_add;
                                    } else {
                                        mk_add su, sv;
                                        rule_sqrt_denest = mk_add;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

var rule_pi_n = 0;
var rule_pi_d = 1;

func rule_is_pi_node(node) {
    if $node == 0 { return false; }
    return nd_kind[$node] == K.Pi or (nd_kind[$node] == K.Var and nd_txt[$node] == "pi");
}

func rule_pi_coeff(node) {
    rule_pi_n = 0;
    rule_pi_d = 1;
    if $node == 0 { return false; }
    if rule_is_pi_node($node) {
        rule_pi_n = 1;
        rule_pi_d = 1;
        return true;
    }
    if nd_kind[$node] == K.Num and nd_num[$node] == 0 {
        rule_pi_n = 0;
        rule_pi_d = 1;
        return true;
    }
    if nd_kind[$node] == K.Mul {
        local a = nd_a[$node];
        local b = nd_b[$node];
        if rule_is_pi_node(a) and nd_kind[b] == K.Num {
            rule_pi_n = nd_num[b];
            rule_pi_d = nd_den[b];
            return true;
        }
        if rule_is_pi_node(b) and nd_kind[a] == K.Num {
            rule_pi_n = nd_num[a];
            rule_pi_d = nd_den[a];
            return true;
        }
    }
    return false;
}

func rule_is_pos_real(node) {
    if $node == 0 or cx_needs($node) { return false; }
    if is_big($node) {
        return length(nd_txt[$node]) > 0 and nd_txt[$node][1] != "-";
    }
    if nd_kind[$node] == K.BigFloat {
        return nd_num[$node] > 0;
    }
    sign_of $node;
    return sign_of == 1;
}

func rule_principal_ln_exp(z) {
    if $z == 0 { return 0; }
    if not cx_needs($z) { return $z; }
    cx_pair $z;
    if err != "" or cx_pok == false {
        err = "";
        return 0;
    }
    local re = cx_pr;
    local im = cx_pi;
    if cx_needs(re) or cx_needs(im) { return 0; }
    if is_zero(im) { return re; }
    if rule_pi_coeff(im) {
        local p = rule_pi_n;
        local q = rule_pi_d;
        local r = p % (2 * q);
        if r < 0 { r += 2 * q; }
        if r > q { r -= 2 * q; }
        if r == 0 { return re; }
        mk_var "pi";
        local pv = mk_var;
        local new_im = pv;
        if r == -1 and q == 1 {
            mk_neg pv;
            new_im = mk_neg;
        } elif not (r == 1 and q == 1) {
            mk_num r, q;
            mk_mul mk_num, pv;
            new_im = mk_mul;
        }
        return cx_build(re, new_im);
    }
    if nd_kind[im] == K.Num or nd_kind[im] == K.Float {
        local yv = nd_num[im];
        if nd_kind[im] == K.Num { yv = nd_num[im] / nd_den[im]; }
        if not is_finite_num(yv) { return 0; }
        if yv > -3.141592653589793 and yv <= 3.141592653589793 {
            return cx_build(re, im);
        }
        local k = floor((yv + 3.141592653589793) / 6.283185307179586);
        if (yv - 6.283185307179586 * k) <= -3.141592653589793 { k--; }
        mk_var "pi";
        local pv = mk_var;
        mk_num -2 * k, 1;
        mk_mul mk_num, pv;
        local shift = mk_mul;
        mk_add im, shift;
        return cx_build(re, mk_add);
    }
    return 0;
}

proc rule_log_rewrite node {
    rule_log_rewrite = 0;
    if $node == 0 {
        rule_log_rewrite = 0;
    } else {
        local k = nd_kind[$node];
        if k != K.Ln and k != K.Log {
            rule_log_rewrite = 0;
        } else {
            local ch = nd_a[$node];
            local ck = nd_kind[ch];
            if ck == K.Num and nd_num[ch] == 1 and nd_den[ch] == 1 {
                mk_num 0, 1;
                rule_log_rewrite = mk_num;
            } elif k == K.Ln and ck == K.E {
                mk_num 1, 1;
                rule_log_rewrite = mk_num;
            } elif k == K.Log and ck == K.Num and nd_num[ch] == 10 and nd_den[ch] == 1 {
                mk_num 1, 1;
                rule_log_rewrite = mk_num;
            } elif ck == K.Mul {
                if rule_is_pos_real(nd_a[ch]) and rule_is_pos_real(nd_b[ch]) {
                    mk_func k, nd_a[ch];
                    local la = mk_func;
                    mk_func k, nd_b[ch];
                    local lb = mk_func;
                    mk_add la, lb;
                    rule_log_rewrite = mk_add;
                } else {
                    rule_log_rewrite = 0;
                }
            } elif ck == K.Pow {
                local e = nd_num[ch];
                if nd_den[ch] == 1 and e != 0 and rule_is_pos_real(nd_a[ch]) {
                    mk_func k, nd_a[ch];
                    local lg = mk_func;
                    mk_num e, 1;
                    local en = mk_num;
                    mk_mul en, lg;
                    rule_log_rewrite = mk_mul;
                } else {
                    rule_log_rewrite = 0;
                }
            } elif ck == K.PowE and k == K.Ln and nd_kind[nd_a[ch]] == K.E {
                rule_log_rewrite = rule_principal_ln_exp(nd_b[ch]);
            } elif ck == K.PowE and k == K.Log and nd_kind[nd_a[ch]] == K.Num and nd_num[nd_a[ch]] == 10 and nd_den[nd_a[ch]] == 1 {
                if not cx_needs(nd_b[ch]) {
                    rule_log_rewrite = nd_b[ch];
                } else {
                    rule_log_rewrite = 0;
                }
            } elif ck == K.PowE and rule_is_pos_real(nd_a[ch]) and as_expr_is_real(nd_b[ch]) {
                mk_func k, nd_a[ch];
                local lg2 = mk_func;
                mk_mul nd_b[ch], lg2;
                rule_log_rewrite = mk_mul;
            } else {
                rule_log_rewrite = 0;
            }
        }
    }
}

proc rule_ln_exp node {
    if $node != 0 and nd_kind[$node] == K.Ln and nd_kind[nd_a[$node]] == K.Exp {
        rule_ln_exp = rule_principal_ln_exp(nd_a[nd_a[$node]]);
    } else {
        rule_ln_exp = 0;
    }
}

# e^(sum of log terms) -> product of powers.  This is the inverse of
# pow2exp and keeps the default display in power form:
#   e^(1/3*(ln(a)+ln(b)+ln(c))) -> a^(1/3)*b^(1/3)*c^(1/3)
list rx_terms;
list rx_stk;
var rx_core = 0;
var rx_has_log = false;

func rx_log_term(t) {
    rx_core = 0;
    if nd_kind[$t] == K.Ln {
        rx_core = $t;
        return true;
    }
    if nd_kind[$t] == K.Num {
        return true;
    }
    if nd_kind[$t] == K.Mul {
        local a = nd_a[$t];
        local b = nd_b[$t];
        if nd_kind[a] == K.Num and nd_kind[b] == K.Ln {
            rx_core = b;
            return true;
        }
        if nd_kind[b] == K.Num and nd_kind[a] == K.Ln {
            rx_core = a;
            return true;
        }
    }
    return false;
}

proc rule_exp_ln node {
    rule_exp_ln = 0;
    if $node == 0 { return 0; }
    local k = nd_kind[$node];
    local ebase = 0;
    local ex = 0;
    if k == K.Exp {
        local ch = nd_a[$node];
        if nd_kind[ch] == K.Ln {
            rule_exp_ln = nd_a[ch];
            return 0;
        }
        mk_var "e";
        ebase = mk_var;
        ex = ch;
    } elif k == K.PowE and nd_kind[nd_a[$node]] == K.E {
        ebase = nd_a[$node];
        ex = nd_b[$node];
    } else {
        return 0;
    }
    expand_expr ex;
    if err != "" { err = ""; return 0; }
    if expand_expr != 0 { ex = expand_expr; }
    if ex == 0 or nd_kind[ex] != K.Add { return 0; }
    delete rx_terms;
    delete rx_stk;
    local sp = 1;
    add ex to rx_stk;
    until sp == 0 {
        local n = rx_stk[sp];
        sp--;
        if nd_kind[n] == K.Add {
            sp++;
            if sp > length(rx_stk) { add nd_b[n] to rx_stk; } else { rx_stk[sp] = nd_b[n]; }
            sp++;
            if sp > length(rx_stk) { add nd_a[n] to rx_stk; } else { rx_stk[sp] = nd_a[n]; }
        } else {
            add n to rx_terms;
        }
    }
    rx_has_log = false;
    local i = 1;
    until i > length(rx_terms) {
        if rx_log_term(rx_terms[i]) == false {
            return 0;
        }
        if rx_core != 0 { rx_has_log = true; }
        i++;
    }
    if rx_has_log == false { return 0; }
    local acc = 0;
    i = 1;
    until i > length(rx_terms) {
        mk_pow_expr ebase, rx_terms[i];
        local f = mk_pow_expr;
        if err != "" { err = ""; return 0; }
        if f == 0 { return 0; }
        if acc == 0 {
            acc = f;
        } else {
            mk_mul acc, f;
            acc = mk_mul;
        }
        i++;
    }
    rule_exp_ln = acc;
}

list rna_terms;
list rna_stk;

# Distribute a leading -1 over an Add: -(a + b) -> -a - b.
# This is needed outside the polynomial expansion path (e.g. terms with sin),
# where simplify otherwise leaves the parenthesized sum untouched.
proc rule_neg_add node {
    rule_neg_add = 0;
    if $node == 0 or nd_kind[$node] != K.Mul { return 0; }
    local a = nd_a[$node];
    local b = nd_b[$node];
    local other = 0;
    if nd_kind[a] == K.Num and nd_num[a] == -1 and nd_den[a] == 1 {
        other = b;
    } elif nd_kind[b] == K.Num and nd_num[b] == -1 and nd_den[b] == 1 {
        other = a;
    }
    if other == 0 or nd_kind[other] != K.Add { return 0; }
    delete rna_terms;
    delete rna_stk;
    add other to rna_stk;
    until length(rna_stk) == 0 {
        local t = rna_stk[length(rna_stk)];
        delete rna_stk[length(rna_stk)];
        local tk = nd_kind[t];
        if tk == K.Add {
            add nd_a[t] to rna_stk;
            add nd_b[t] to rna_stk;
        } else {
            add t to rna_terms;
        }
    }
    local acc = 0;
    local i = 1;
    until i > length(rna_terms) or err != "" {
        mk_neg rna_terms[i];
        local nt = mk_neg;
        if acc == 0 {
            acc = nt;
        } else {
            mk_add acc, nt;
            acc = mk_add;
        }
        i++;
    }
    rule_neg_add = acc;
}

proc rule_abs_abs node {
    if $node != 0 and nd_kind[$node] == K.Abs and nd_kind[nd_a[$node]] == K.Abs {
        rule_abs_abs = nd_a[$node];
    } else {
        rule_abs_abs = 0;
    }
}

proc rules_apply node {
    local r = 0;
    if $node != 0 and err == "" {
        local rk = nd_kind[$node];
        if rk == K.Sqrt {
            rule_sqrt_square $node;
            r = rule_sqrt_square;
            if r == 0 and err == "" {
                rule_sqrt_neg_square $node;
                r = rule_sqrt_neg_square;
            }
            if r == 0 and err == "" {
                rule_sqrt_product_square $node;
                r = rule_sqrt_product_square;
            }
            if r == 0 and err == "" {
                rule_sqrt_denest $node;
                r = rule_sqrt_denest;
            }
            if r == 0 and err == "" {
                rule_sqrt_square_poly $node;
                r = rule_sqrt_square_poly;
            }
        } elif rk == K.Pow {
            if nd_kind[nd_a[$node]] == K.Sqrt {
                rule_sqrt_power $node;
                r = rule_sqrt_power;
            }
        } elif rk == K.Mul {
            rule_mul_specfunc $node;
            r = rule_mul_specfunc;
            if r == 0 and err == "" {
                rule_neg_add $node;
                r = rule_neg_add;
            }
        } elif rk == K.Ln {
            rule_ln_exp $node;
            r = rule_ln_exp;
            if r == 0 and err == "" {
                rule_log_rewrite $node;
                r = rule_log_rewrite;
            }
        } elif rk == K.Log {
            rule_log_rewrite $node;
            r = rule_log_rewrite;
        } elif rk == K.Exp or (rk == K.PowE and nd_kind[nd_a[$node]] == K.E) {
            rule_exp_ln $node;
            r = rule_exp_ln;
        } elif rk == K.Abs {
            rule_abs_abs $node;
            r = rule_abs_abs;
        }
    }
    rules_apply = r;
}

var rs_active = 0;
var rs_arena_gen = -1;

proc rules_pass root {
    if $root == 0 or err != "" {
        rules_pass = 0;
    } else {
        rs_active = 1;
        if rs_arena_gen != arena_gen {
            delete rs_val;
            rs_arena_gen = arena_gen;
        }
        until length(rs_val) >= node_count {
            add 0 to rs_val;
        }
        rs_sp = 0;
        rs_push $root, 0;
        until rs_sp == 0 or err != "" {
            local n = rs_stk_node[rs_sp];
            local st = rs_stk_state[rs_sp];
            rs_sp--;
            if st == 0 {
                rs_val[n] = 0;
                rs_push n, 1;
                if nd_kind[n] == K.Add or nd_kind[n] == K.Mul or nd_kind[n] == K.PowE or nd_kind[n] == K.Cmp {
                    rs_push nd_b[n], 0;
                    rs_push nd_a[n], 0;
                } elif nd_kind[n] == K.Pow {
                    rs_push nd_a[n], 0;
                } elif (nd_kind[n] >= K.Sin and nd_kind[n] <= K.Atan) or nd_kind[n] == K.Sgn or nd_kind[n] == K.Approx or nd_kind[n] == K.Unknown {
                    rs_push nd_a[n], 0;
                } elif nd_kind[n] == K.Psi {
                    rs_push nd_b[n], 0;
                    rs_push nd_a[n], 0;
                } elif is_container(n) {
                    local ci = nd_den[n];
                    until ci < 1 {
                        rs_push ct_elems[nd_num[n] + ci - 1], 0;
                        ci--;
                    }
                }
            } else {
                local k = nd_kind[n];
                local r = n;
                if k == K.Add {
                    mk_add rs_val[nd_a[n]], rs_val[nd_b[n]];
                    r = mk_add;
                } elif k == K.Mul {
                    mk_mul rs_val[nd_a[n]], rs_val[nd_b[n]];
                    r = mk_mul;
                } elif ((k == K.Unknown and not is_known_specfunc(nd_txt[n])) or k == K.Sqrt) and is_bigfrac(nd_a[n]) {
                    r = n;
                } elif k == K.Pow and nd_kind[nd_a[n]] == K.Big and nd_num[n] < 0 {
                    r = n;
                } elif k == K.Pow {
                    mk_pow rs_val[nd_a[n]], nd_num[n];
                    r = mk_pow;
                } elif k == K.PowE {
                    mk_pow_expr rs_val[nd_a[n]], rs_val[nd_b[n]];
                    r = mk_pow_expr;
                } elif k == K.Cmp {
                    if rs_val[nd_a[n]] == nd_a[n] and rs_val[nd_b[n]] == nd_b[n] {
                        r = n;
                    } else {
                        mk_cmp rs_val[nd_a[n]], rs_val[nd_b[n]], nd_num[n];
                        r = mk_cmp;
                    }
                } elif k == K.Bool {
                    r = n;
                } elif k == K.Num or k == K.Var or k == K.Pi or k == K.E or k == K.EulerGamma or k == K.Float or k == K.UN or k == K.Inf or k == K.Big or k == K.BigFloat or k == K.I or k == K.Bool or k == K.Nil {
                    r = n;
                } elif is_container(n) {
                    ctb_begin k;
                    local ci = 1;
                    until ci > nd_den[n] or err != "" {
                        local elem = ct_elems[nd_num[n] + ci - 1];
                        local sv = rs_val[elem];
                        if sv == 0 { sv = elem; }
                        ctb_add sv;
                        ci++;
                    }
                    if err != "" {
                        ctb_depth--;
                        r = 0;
                    } else {
                        ctb_end;
                        r = ctb_out;
                    }
                } elif k == K.Unknown {
                    mk_genfunc nd_txt[n], rs_val[nd_a[n]];
                    r = mk_genfunc;
                } elif k == K.Psi {
                    psi_make rs_val[nd_a[n]], rs_val[nd_b[n]];
                    r = psi_make;
                } else {
                    mk_func k, rs_val[nd_a[n]];
                    r = mk_func;
                }
                if err == "" and r != 0 {
                    rules_apply r;
                    local rep = rules_apply;
                    if rep != 0 and nd_sig[rep] != nd_sig[r] {
                        r = rep;
                        rs_changed = true;
                    }
                }
                if err == "" and r != 0 {
                    rs_val[n] = r;
                }
            }
        }
        if err != "" {
            rules_pass = 0;
        } else {
            rules_pass = rs_val[$root];
        }
        rs_active = 0;
    }
}

proc rules_simplify root {
    local cur = $root;
    local rounds = 0;
    local did = true;
    until did == false or rounds >= 8 or err != "" {
        rs_changed = false;
        rules_pass cur;
        local next = rules_pass;
        did = rs_changed;
        cur = next;
        rounds++;
    }
    if err == "" and arena_has_trig {
        trig_simplify cur;
        if err == "" { cur = trig_simplify; }
    }
    if err != "" {
        rules_simplify = 0;
    } else {
        rules_simplify = cur;
    }
}
