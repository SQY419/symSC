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

proc rules_apply node {
    rules_apply = 0;
    if $node == 0 or err != "" { return 0; }
    local rk = nd_kind[$node];
    if rk != K.Sqrt and rk != K.Pow and rk != K.Mul and rk != K.Ln and rk != K.Log and rk != K.Exp and rk != K.Abs and not (rk == K.PowE and nd_kind[nd_a[$node]] == K.E) {
        return 0;
    }
    if rk == K.Pow and nd_kind[nd_a[$node]] != K.Sqrt and nd_kind[nd_a[$node]] != K.Abs { return 0; }
    if rk == K.Abs and nd_kind[nd_a[$node]] != K.Abs { return 0; }
    if rk == K.Mul {
        rule_mul_specfunc $node;
        if rule_mul_specfunc != 0 {
            rules_apply = rule_mul_specfunc;
            return 0;
        }
        local ma = nd_a[$node];
        local mb = nd_b[$node];
        if not ((nd_kind[ma] == K.Num and nd_num[ma] == -1 and nd_den[ma] == 1 and nd_kind[mb] == K.Add) or (nd_kind[mb] == K.Num and nd_num[mb] == -1 and nd_den[mb] == 1 and nd_kind[ma] == K.Add)) {
            return 0;
        }
    }
    rules_apply = vm_ineq(45, $node, 0);
}

var rs_active = 0;
var rs_arena_gen = -1;

proc rules_pass root {
    if $root == 0 or err != "" {
        rules_pass = 0;
    } elif rs_active != 0 {
        rules_pass = $root;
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
                    local pb = rs_val[nd_a[n]];
                    if nd_num[n] <= 0 and as_cnt > 0 and not cx_needs(pb) {
                        sign_of pb;
                        if sign_of == 0 {
                            mk_undef;
                            r = mk_undef;
                        } else {
                            mk_pow pb, nd_num[n];
                            r = mk_pow;
                        }
                    } else {
                        mk_pow pb, nd_num[n];
                        r = mk_pow;
                    }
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
                } elif k == K.Num or k == K.Var or k == K.Pi or k == K.E or k == K.EulerGamma or k == K.RootOf or k == K.Float or k == K.UN or k == K.Inf or k == K.Big or k == K.BigFloat or k == K.I or k == K.Bool or k == K.Nil {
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
    if rs_active != 0 {
        rules_simplify = $root;
        return 0;
    }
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
