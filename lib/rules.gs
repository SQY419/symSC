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
        if nd_kind[ch] == K.Pow and nd_num[ch] == 2 {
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
        if nd_kind[ch] == K.Pow and nd_num[ch] == -2 and nd_den[ch] == 1 {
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
            if c == 0 or nd_num[c] < 0 {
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
        if root != 0 {
            mk_func K.Abs, root;
            rule_sqrt_square_poly = mk_func;
        }
    }
}

var rd_b = 0;
var rd_d = 0;

func rule_surd_term(t) {
    rd_b = 0;
    rd_d = 0;
    if nd_kind[$t] == K.Sqrt and nd_kind[nd_a[$t]] == K.Num and nd_den[nd_a[$t]] == 1 {
        rd_b = 1;
        rd_d = nd_num[nd_a[$t]];
        return true;
    }
    if nd_kind[$t] == K.Mul {
        local a = nd_a[$t];
        local b = nd_b[$t];
        if nd_kind[a] == K.Num and nd_den[a] == 1 and nd_kind[b] == K.Sqrt and nd_kind[nd_a[b]] == K.Num and nd_den[nd_a[b]] == 1 {
            rd_b = nd_num[a];
            rd_d = nd_num[nd_a[b]];
            return true;
        }
        if nd_kind[b] == K.Num and nd_den[b] == 1 and nd_kind[a] == K.Sqrt and nd_kind[nd_a[a]] == K.Num and nd_den[nd_a[a]] == 1 {
            rd_b = nd_num[b];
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
            local av = 0;
            local bv = 0;
            local dv = 0;
            local ok = false;
            if nd_kind[t1] == K.Num and nd_den[t1] == 1 and rule_surd_term(t2) {
                av = nd_num[t1];
                bv = rd_b;
                dv = rd_d;
                ok = true;
            } elif nd_kind[t2] == K.Num and nd_den[t2] == 1 and rule_surd_term(t1) {
                av = nd_num[t2];
                bv = rd_b;
                dv = rd_d;
                ok = true;
            }
            if ok == false or dv <= 1 {
                rule_sqrt_denest = 0;
            } else {
                local delta = av * av - bv * bv * dv;
                if delta < 0 {
                    rule_sqrt_denest = 0;
                } else {
                    local r = sqrt(delta);
                    if round(r) != r {
                        rule_sqrt_denest = 0;
                    } else {
                        local un = av + r;
                        local vn = av - r;
                        local ud = 2;
                        local vd = 2;
                        if un < 0 or vn < 0 {
                            rule_sqrt_denest = 0;
                        } else {
                            if bv < 0 and un < vn {
                                local tt = un;
                                un = vn;
                                vn = tt;
                            }
                            mk_num un, ud;
                            local unode = mk_num;
                            mk_func K.Sqrt, unode;
                            local su = mk_func;
                            mk_num vn, vd;
                            local vnode = mk_num;
                            mk_func K.Sqrt, vnode;
                            local sv = mk_func;
                            if bv < 0 {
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
                mk_func k, nd_a[ch];
                local la = mk_func;
                mk_func k, nd_b[ch];
                local lb = mk_func;
                mk_add la, lb;
                rule_log_rewrite = mk_add;
            } elif ck == K.Pow {
                local e = nd_num[ch];
                if nd_den[ch] == 1 and e != 0 {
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
                rule_log_rewrite = nd_b[ch];
            } elif ck == K.PowE and k == K.Log and nd_kind[nd_a[ch]] == K.Num and nd_num[nd_a[ch]] == 10 and nd_den[nd_a[ch]] == 1 {
                rule_log_rewrite = nd_b[ch];
            } else {
                rule_log_rewrite = 0;
            }
        }
    }
}

proc rule_ln_exp node {
    if $node != 0 and nd_kind[$node] == K.Ln and nd_kind[nd_a[$node]] == K.Exp {
        rule_ln_exp = nd_a[nd_a[$node]];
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

proc rule_abs_abs node {
    if $node != 0 and nd_kind[$node] == K.Abs and nd_kind[nd_a[$node]] == K.Abs {
        rule_abs_abs = nd_a[$node];
    } else {
        rule_abs_abs = 0;
    }
}

proc rules_try rid, node {
    local r = 0;
    if $rid == 1 {
        rule_sqrt_power $node;
        r = rule_sqrt_power;
    } elif $rid == 2 {
        rule_sqrt_square $node;
        r = rule_sqrt_square;
    } elif $rid == 3 {
        rule_ln_exp $node;
        r = rule_ln_exp;
    } elif $rid == 4 {
        rule_exp_ln $node;
        r = rule_exp_ln;
    } elif $rid == 5 {
        rule_abs_abs $node;
        r = rule_abs_abs;
    } elif $rid == 6 {
        rule_sqrt_neg_square $node;
        r = rule_sqrt_neg_square;
    } elif $rid == 7 {
        rule_sqrt_product_square $node;
        r = rule_sqrt_product_square;
    } elif $rid == 8 {
        rule_sqrt_denest $node;
        r = rule_sqrt_denest;
    } elif $rid == 9 {
        rule_log_rewrite $node;
        r = rule_log_rewrite;
    } elif $rid == 10 {
        rule_sqrt_square_poly $node;
        r = rule_sqrt_square_poly;
    }
    rules_try = r;
}

proc rules_apply node {
    local r = 0;
    local rid = 1;
    until rid > 10 or r != 0 or err != "" {
        rules_try rid, $node;
        r = rules_try;
        rid++;
    }
    rules_apply = r;
}

proc rules_pass root {
    if $root == 0 or err != "" {
        rules_pass = 0;
    } else {
        delete rs_val;
        local i = 1;
        until i > node_count {
            add 0 to rs_val;
            i++;
        }
        delete rs_stk_node;
        delete rs_stk_state;
        rs_sp = 0;
        rs_push $root, 0;
        until rs_sp == 0 or err != "" {
            local n = rs_stk_node[rs_sp];
            local st = rs_stk_state[rs_sp];
            rs_sp--;
            if st == 0 {
                rs_push n, 1;
                if nd_kind[n] == K.Add or nd_kind[n] == K.Mul or nd_kind[n] == K.PowE {
                    rs_push nd_b[n], 0;
                    rs_push nd_a[n], 0;
                } elif nd_kind[n] == K.Pow {
                    rs_push nd_a[n], 0;
                } elif nd_kind[n] >= K.Sin and nd_kind[n] <= K.Atan {
                    rs_push nd_a[n], 0;
                } elif nd_kind[n] == K.Unknown {
                    rs_push nd_a[n], 0;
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
                } elif (k == K.Unknown or k == K.Sqrt) and is_bigfrac(nd_a[n]) {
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
                    mk_cmp rs_val[nd_a[n]], rs_val[nd_b[n]], nd_num[n];
                    r = mk_cmp;
                } elif k == K.Bool {
                    r = n;
                } elif k == K.Num or k == K.Var or k == K.Pi or k == K.E or k == K.Float or k == K.UN or k == K.Inf or k == K.Big or k == K.Vec or k == K.List or k == K.BigFloat or k == K.I or k == K.Bool or k == K.Nil {
                    r = n;
                } elif k == K.Unknown {
                    mk_genfunc nd_txt[n], rs_val[nd_a[n]];
                    r = mk_genfunc;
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
    if err == "" {
        trig_simplify cur;
        if err == "" { cur = trig_simplify; }
    }
    if err != "" {
        rules_simplify = 0;
    } else {
        rules_simplify = cur;
    }
}
