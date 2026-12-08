# pow2exp: rewrite every power a^b as e^(b*ln(a)).
#
# The rewrite is structural and keeps the exponential form: building the
# result through mk_pow_expr would immediately collapse e^(b*ln(a)) back to
# a^b (the arena does that on purpose), so the e^(...) node is created
# directly here.

list p2e_val;
list p2e_node;
list p2e_state;

# Build e^ex without folding it back to a power.
func p2e_make_exp(ex) {
    if $ex == 0 { return 0; }
    if is_zero($ex) {
        mk_num 1, 1;
        return mk_num;
    }
    mk_var "e";
    local en = mk_var;
    local id = new_node(K.PowE, en, $ex, 0, 1, "");
    if id != 0 {
        nd_sig[id] = "Q(" & nd_sig[en] & "," & nd_sig[$ex] & ")";
        nd_deg[id] = 0;
    }
    return id;
}

func pow2exp_rewrite(root) {
    if $root == 0 {
        return 0;
    }
    delete p2e_val;
    delete p2e_node;
    delete p2e_state;
    local i = 1;
    until i > node_count {
        add 0 to p2e_val;
        i++;
    }
    local sp = 1;
    add $root to p2e_node;
    add 0 to p2e_state;
    until sp == 0 or err != "" {
        local n = p2e_node[sp];
        local st = p2e_state[sp];
        sp--;
        if st == 0 {
            sp++;
            if sp > length(p2e_node) { add n to p2e_node; add 1 to p2e_state; }
            else { p2e_node[sp] = n; p2e_state[sp] = 1; }
            local k0 = nd_kind[n];
            if k0 == K.Add or k0 == K.Mul or k0 == K.PowE {
                sp++;
                if sp > length(p2e_node) { add nd_b[n] to p2e_node; add 0 to p2e_state; }
                else { p2e_node[sp] = nd_b[n]; p2e_state[sp] = 0; }
                sp++;
                if sp > length(p2e_node) { add nd_a[n] to p2e_node; add 0 to p2e_state; }
                else { p2e_node[sp] = nd_a[n]; p2e_state[sp] = 0; }
            } elif k0 == K.Pow or k0 == K.Sqrt or k0 == K.Exp or k0 == K.Ln or k0 == K.Abs or (k0 >= K.Sin and k0 <= K.Atan) or k0 == K.Unknown {
                sp++;
                if sp > length(p2e_node) { add nd_a[n] to p2e_node; add 0 to p2e_state; }
                else { p2e_node[sp] = nd_a[n]; p2e_state[sp] = 0; }
            }
        } else {
            local k = nd_kind[n];
            local r = n;
            if k == K.Add {
                mk_add p2e_val[nd_a[n]], p2e_val[nd_b[n]];
                r = mk_add;
            } elif k == K.Mul {
                mk_mul p2e_val[nd_a[n]], p2e_val[nd_b[n]];
                r = mk_mul;
            } elif k == K.Pow {
                local b = p2e_val[nd_a[n]];
                if b != 0 and is_zero(b) == false and is_one(b) == false {
                    if nd_num[n] == 0 {
                        mk_num 1, 1;
                        r = mk_num;
                    } elif nd_num[n] == 1 and nd_den[n] == 1 {
                        r = b;
                    } else {
                        mk_num nd_num[n], nd_den[n];
                        local en = mk_num;
                        mk_func K.Ln, b;
                        local lb = mk_func;
                        mk_mul en, lb;
                        local ex = mk_mul;
                        r = p2e_make_exp(ex);
                    }
                }
            } elif k == K.PowE {
                local b2 = p2e_val[nd_a[n]];
                local e2 = p2e_val[nd_b[n]];
                if b2 == 0 or e2 == 0 {
                    r = n;
                } elif nd_kind[b2] == K.E {
                    mk_pow_expr b2, e2;
                    r = mk_pow_expr;
                } elif is_one(b2) {
                    mk_num 1, 1;
                    r = mk_num;
                } elif is_zero(e2) {
                    mk_num 1, 1;
                    r = mk_num;
                } elif is_one(e2) {
                    r = b2;
                } else {
                    mk_func K.Ln, b2;
                    local lb3 = mk_func;
                    mk_mul e2, lb3;
                    local ex2 = mk_mul;
                    r = p2e_make_exp(ex2);
                }
            } elif k == K.Sqrt {
                local b3 = p2e_val[nd_a[n]];
                if b3 != 0 and is_one(b3) == false {
                    mk_num 1, 2;
                    local half = mk_num;
                    mk_func K.Ln, b3;
                    local lb4 = mk_func;
                    mk_mul half, lb4;
                    local ex3 = mk_mul;
                    r = p2e_make_exp(ex3);
                }
            } elif k == K.Exp or k == K.Ln or k == K.Abs or (k >= K.Sin and k <= K.Atan) {
                mk_func k, p2e_val[nd_a[n]];
                r = mk_func;
            } elif k == K.Unknown {
                mk_genfunc nd_txt[n], p2e_val[nd_a[n]];
                r = mk_genfunc;
            }
            if err != "" {
                return 0;
            }
            p2e_val[n] = r;
        }
    }
    if err != "" {
        return 0;
    }
    return p2e_val[$root];
}
