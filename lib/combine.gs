# Combine factors with equal bases, including general (rational) powers.
# This turns a^(1/3)*b^2/(a*b^(2/3)) into b^(4/3)/a^(2/3).

list cp_node;
list cp_exp;
list cp_base;
list cp_pexp;
var cp_sp = 0;
list cpr_stk;
list cpr_mode;

func cp_is_int(node) {
    return $node != 0 and nd_kind[$node] == K.Num and nd_den[$node] == 1;
}

func cp_is_pos_real(node) {
    if $node == 0 { return false; }
    local k0 = nd_kind[$node];
    if k0 == K.Num or k0 == K.Float or k0 == K.BigFloat { return nd_num[$node] > 0; }
    if k0 == K.Big { return length(nd_txt[$node]) > 0 and nd_txt[$node][1] != "-" and nd_txt[$node] != "0"; }
    if k0 == K.Pi or k0 == K.E or k0 == K.EulerGamma { return true; }
    delete cpr_stk;
    delete cpr_mode;
    add $node to cpr_stk;
    add 1 to cpr_mode;
    local sp = 1;
    until sp == 0 {
        local x = cpr_stk[sp];
        local m = cpr_mode[sp];
        sp--;
        if x == 0 { return false; }
        local k = nd_kind[x];
        if m == 1 {
            if k == K.Num or k == K.Float or k == K.BigFloat {
                if nd_num[x] <= 0 { return false; }
            } elif k == K.Big {
                if length(nd_txt[x]) == 0 or nd_txt[x][1] == "-" or nd_txt[x] == "0" { return false; }
            } elif k == K.Pi or k == K.E or k == K.EulerGamma {
            } elif k == K.Mul {
                sp++;
                if sp > length(cpr_stk) { add nd_b[x] to cpr_stk; add 1 to cpr_mode; }
                else { cpr_stk[sp] = nd_b[x]; cpr_mode[sp] = 1; }
                sp++;
                if sp > length(cpr_stk) { add nd_a[x] to cpr_stk; add 1 to cpr_mode; }
                else { cpr_stk[sp] = nd_a[x]; cpr_mode[sp] = 1; }
            } elif k == K.Pow {
                sp++;
                if sp > length(cpr_stk) { add nd_a[x] to cpr_stk; add 1 to cpr_mode; }
                else { cpr_stk[sp] = nd_a[x]; cpr_mode[sp] = 1; }
            } elif k == K.PowE {
                sp++;
                if sp > length(cpr_stk) { add nd_b[x] to cpr_stk; add 0 to cpr_mode; }
                else { cpr_stk[sp] = nd_b[x]; cpr_mode[sp] = 0; }
                sp++;
                if sp > length(cpr_stk) { add nd_a[x] to cpr_stk; add 1 to cpr_mode; }
                else { cpr_stk[sp] = nd_a[x]; cpr_mode[sp] = 1; }
            } elif k == K.Exp {
                sp++;
                if sp > length(cpr_stk) { add nd_a[x] to cpr_stk; add 0 to cpr_mode; }
                else { cpr_stk[sp] = nd_a[x]; cpr_mode[sp] = 0; }
            } elif k == K.Sqrt {
                sp++;
                if sp > length(cpr_stk) { add nd_a[x] to cpr_stk; add 1 to cpr_mode; }
                else { cpr_stk[sp] = nd_a[x]; cpr_mode[sp] = 1; }
            } elif k == K.Add {
                sign_of x;
                if sign_of != 1 { return false; }
                sp++;
                if sp > length(cpr_stk) { add nd_b[x] to cpr_stk; add 0 to cpr_mode; }
                else { cpr_stk[sp] = nd_b[x]; cpr_mode[sp] = 0; }
                sp++;
                if sp > length(cpr_stk) { add nd_a[x] to cpr_stk; add 0 to cpr_mode; }
                else { cpr_stk[sp] = nd_a[x]; cpr_mode[sp] = 0; }
            } else {
                return false;
            }
        } else {
            if k == K.Num or k == K.Float or k == K.BigFloat or k == K.Big or k == K.Pi or k == K.E or k == K.EulerGamma or k == K.Bool {
            } elif k == K.Add or k == K.Mul {
                sp++;
                if sp > length(cpr_stk) { add nd_b[x] to cpr_stk; add 0 to cpr_mode; }
                else { cpr_stk[sp] = nd_b[x]; cpr_mode[sp] = 0; }
                sp++;
                if sp > length(cpr_stk) { add nd_a[x] to cpr_stk; add 0 to cpr_mode; }
                else { cpr_stk[sp] = nd_a[x]; cpr_mode[sp] = 0; }
            } elif k == K.Pow {
                if nd_num[x] < 0 and is_zero(nd_a[x]) { return false; }
                sp++;
                if sp > length(cpr_stk) { add nd_a[x] to cpr_stk; add 0 to cpr_mode; }
                else { cpr_stk[sp] = nd_a[x]; cpr_mode[sp] = 0; }
            } elif k == K.PowE {
                sp++;
                if sp > length(cpr_stk) { add nd_b[x] to cpr_stk; add 0 to cpr_mode; }
                else { cpr_stk[sp] = nd_b[x]; cpr_mode[sp] = 0; }
                sp++;
                if sp > length(cpr_stk) { add nd_a[x] to cpr_stk; add 1 to cpr_mode; }
                else { cpr_stk[sp] = nd_a[x]; cpr_mode[sp] = 1; }
            } elif k == K.Sqrt {
                sp++;
                if sp > length(cpr_stk) { add nd_a[x] to cpr_stk; add 1 to cpr_mode; }
                else { cpr_stk[sp] = nd_a[x]; cpr_mode[sp] = 1; }
            } elif k == K.Sin or k == K.Cos or k == K.Tan or k == K.Atan or k == K.Exp or k == K.Abs or k == K.Sgn {
                sp++;
                if sp > length(cpr_stk) { add nd_a[x] to cpr_stk; add 0 to cpr_mode; }
                else { cpr_stk[sp] = nd_a[x]; cpr_mode[sp] = 0; }
            } else {
                return false;
            }
        }
    }
    return true;
}

proc cp_push node, exp {
    cp_sp++;
    if cp_sp > length(cp_node) {
        add $node to cp_node;
        add $exp to cp_exp;
    } else {
        cp_node[cp_sp] = $node;
        cp_exp[cp_sp] = $exp;
    }
}

proc cp_add base, ex {
    local i = 1;
    until i > length(cp_base) or nd_sig[cp_base[i]] == nd_sig[$base] {
        i++;
    }
    if i <= length(cp_base) {
        mk_add cp_pexp[i], $ex;
        cp_pexp[i] = mk_add;
    } else {
        add $base to cp_base;
        add $ex to cp_pexp;
    }
}

proc combine_powers root {
    combine_powers = $root;
    if $root == 0 or err != "" {
        combine_powers = 0;
    } else {
        delete cp_base;
        delete cp_pexp;
        delete cp_node;
        delete cp_exp;
        cp_sp = 0;
        mk_num 1, 1;
        cp_push $root, mk_num;
        until cp_sp == 0 or err != "" {
            local n = cp_node[cp_sp];
            local ex = cp_exp[cp_sp];
            cp_sp--;
            local k = nd_kind[n];
            if k == K.Mul {
                if cp_is_int(ex) or (cp_is_pos_real(nd_a[n]) and cp_is_pos_real(nd_b[n])) {
                    cp_push nd_b[n], ex;
                    cp_push nd_a[n], ex;
                } else {
                    cp_add n, ex;
                }
            } elif k == K.Pow {
                local b = nd_a[n];
                if cp_is_int(ex) or cp_is_pos_real(b) {
                    mk_num nd_num[n], 1;
                    local en = mk_num;
                    mk_mul ex, en;
                    local ne = mk_mul;
                    if nd_kind[b] == K.Mul or nd_kind[b] == K.PowE or nd_kind[b] == K.Pow {
                        cp_push b, ne;
                    } else {
                        cp_add b, ne;
                    }
                } else {
                    cp_add n, ex;
                }
            } elif k == K.PowE {
                local b = nd_a[n];
                local e = nd_b[n];
                if is_one(ex) or cp_is_int(ex) or cp_is_pos_real(b) {
                    mk_mul ex, e;
                    local ne = mk_mul;
                    if nd_kind[b] == K.Mul or nd_kind[b] == K.PowE or nd_kind[b] == K.Pow {
                        cp_push b, ne;
                    } else {
                        cp_add b, ne;
                    }
                } else {
                    cp_add n, ex;
                }
            } else {
                cp_add n, ex;
            }
        }
        if err != "" {
            combine_powers = 0;
        } else {
            local out = 0;
            local i = 1;
            until i > length(cp_base) or err != "" {
                local ex = cp_pexp[i];
                if is_zero(ex) {
                    i++;
                } else {
                    local f = cp_base[i];
                    if is_one(ex) {
                        f = cp_base[i];
                    } else {
                        mk_pow_expr cp_base[i], ex;
                        f = mk_pow_expr;
                    }
                    if out == 0 {
                        out = f;
                    } else {
                        mk_mul out, f;
                        out = mk_mul;
                    }
                    i++;
                }
            }
            if err != "" {
                combine_powers = 0;
            } elif out == 0 {
                mk_num 1, 1;
                combine_powers = mk_num;
            } else {
                combine_powers = out;
            }
        }
    }
}
