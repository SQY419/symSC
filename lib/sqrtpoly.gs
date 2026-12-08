# Perfect-square polynomial extraction for sqrt.
#
# The module keeps its own sparse multivariate polynomial state so that the
# structural rule engine can call it without disturbing the polynomial arena
# used by integrate/solve.  It answers the question
#
#     is this polynomial exactly q(x)^2 ?
#
# and returns q when it is.  Terms are rational coefficients plus an exponent
# vector; polynomial IDs index flat coefficient/exponent lists.

var sqt_nv = 0;
var sqt_pcount = 0;
var sqt_ok = true;
var sqt_max_terms = 512;
var sqt_max_deg = 64;
var sqt_qn = 0;
var sqt_qd = 1;
var sqt_mon_q = 0;
var sqt_mon_r = 0;
var sqt_mon_p = 0;
var sqt_mon_hasr = false;
list sqt_min;

list sqt_names;
list sqt_start;
list sqt_len;
list sqt_tn;
list sqt_td;
list sqt_te;
list sqt_exp;
list sqt_vars;
list sqt_stk;
list sqt_val;
list sqt_stk_node;
list sqt_stk_state;

func sqt_new() {
    sqt_pcount++;
    add length(sqt_tn) + 1 to sqt_start;
    add 0 to sqt_len;
    if sqt_pcount > 20000 {
        sqt_ok = false;
    }
    return sqt_pcount;
}

func sqt_isqrt(v) {
    if $v < 0 {
        return -1;
    }
    local r = floor(sqrt($v));
    if r * r != $v {
        return -1;
    }
    return r;
}

func sqt_sqrt_rat(n, d) {
    sqt_qn = 0;
    sqt_qd = 1;
    if $n < 0 or $d <= 0 {
        return 0;
    }
    local an = sqt_isqrt($n);
    local ad = sqt_isqrt($d);
    if an < 0 or ad < 0 {
        return 0;
    }
    rat_norm an, ad;
    if rok == false {
        return 0;
    }
    sqt_qn = rn;
    sqt_qd = rd;
    return 1;
}

proc sqt_zero_exp {
    delete sqt_exp;
    local v = 1;
    until v > sqt_nv {
        add 0 to sqt_exp;
        v++;
    }
    sqt_zero_exp = 0;
}

func sqt_add_term(pid, n, d) {
    if $n == 0 {
        return 0;
    }
    if sqt_len[$pid] >= sqt_max_terms {
        sqt_ok = false;
        return 0;
    }
    local found = 0;
    local i = 1;
    until i > sqt_len[$pid] or found != 0 {
        local pos = sqt_start[$pid] + i - 1;
        local same = true;
        local v = 1;
        until v > sqt_nv or same == false {
            if sqt_te[(pos - 1) * sqt_nv + v] != sqt_exp[v] {
                same = false;
            } else {
                v++;
            }
        }
        if same {
            found = i;
        }
        i++;
    }
    if found > 0 {
        local pos = sqt_start[$pid] + found - 1;
        rat_add sqt_tn[pos], sqt_td[pos], $n, $d;
        if rok == false {
            sqt_ok = false;
        } else {
            sqt_tn[pos] = rn;
            sqt_td[pos] = rd;
        }
    } else {
        add $n to sqt_tn;
        add $d to sqt_td;
        local v = 1;
        until v > sqt_nv {
            add sqt_exp[v] to sqt_te;
            v++;
        }
        sqt_len[$pid] = sqt_len[$pid] + 1;
    }
    return 1;
}

func sqt_set_term_exp(pid, i) {
    local pos = sqt_start[$pid] + $i - 1;
    local v = 1;
    until v > sqt_nv {
        sqt_exp[v] = sqt_te[(pos - 1) * sqt_nv + v];
        v++;
    }
    return 1;
}

func sqt_const(n, d) {
    local out = sqt_new();
    sqt_zero_exp;
    local dummy = sqt_add_term(out, $n, $d);
    return out;
}

func sqt_var(idx) {
    local out = sqt_new();
    sqt_zero_exp;
    if $idx >= 1 {
        sqt_exp[$idx] = 1;
    }
    local dummy = sqt_add_term(out, 1, 1);
    return out;
}

func sqt_term_from_exp(n, d) {
    local out = sqt_new();
    local dummy = sqt_add_term(out, $n, $d);
    return out;
}

func sqt_copy(p) {
    local out = sqt_new();
    local i = 1;
    until i > sqt_len[$p] {
        local pos = sqt_start[$p] + i - 1;
        local dummy = sqt_set_term_exp($p, i);
        local dummy2 = sqt_add_term(out, sqt_tn[pos], sqt_td[pos]);
        i++;
    }
    return out;
}

func sqt_add(a, b) {
    local out = sqt_new();
    local i = 1;
    until i > sqt_len[$a] {
        local pos = sqt_start[$a] + i - 1;
        local dummy = sqt_set_term_exp($a, i);
        local dummy2 = sqt_add_term(out, sqt_tn[pos], sqt_td[pos]);
        i++;
    }
    i = 1;
    until i > sqt_len[$b] {
        local pos = sqt_start[$b] + i - 1;
        local dummy = sqt_set_term_exp($b, i);
        local dummy2 = sqt_add_term(out, sqt_tn[pos], sqt_td[pos]);
        i++;
    }
    return out;
}

func sqt_neg(a) {
    local out = sqt_new();
    local i = 1;
    until i > sqt_len[$a] {
        local pos = sqt_start[$a] + i - 1;
        local dummy = sqt_set_term_exp($a, i);
        local dummy2 = sqt_add_term(out, 0 - sqt_tn[pos], sqt_td[pos]);
        i++;
    }
    return out;
}

func sqt_sub(a, b) {
    local nb = sqt_neg($b);
    return sqt_add($a, nb);
}

func sqt_scale(a, n, d) {
    local out = sqt_new();
    local i = 1;
    until i > sqt_len[$a] {
        local pos = sqt_start[$a] + i - 1;
        local dummy = sqt_set_term_exp($a, i);
        rat_mul sqt_tn[pos], sqt_td[pos], $n, $d;
        if rok == false {
            sqt_ok = false;
        } else {
            local dummy2 = sqt_add_term(out, rn, rd);
        }
        i++;
    }
    return out;
}

func sqt_mul(a, b) {
    local out = sqt_new();
    local i = 1;
    until i > sqt_len[$a] {
        local pa = sqt_start[$a] + i - 1;
        local j = 1;
        until j > sqt_len[$b] {
            local pb = sqt_start[$b] + j - 1;
            local good = true;
            local v = 1;
            until v > sqt_nv {
                local e = sqt_te[(pa - 1) * sqt_nv + v] + sqt_te[(pb - 1) * sqt_nv + v];
                if e > sqt_max_deg {
                    good = false;
                } else {
                    sqt_exp[v] = e;
                }
                v++;
            }
            if good {
                rat_mul sqt_tn[pa], sqt_td[pa], sqt_tn[pb], sqt_td[pb];
                if rok == false {
                    sqt_ok = false;
                } else {
                    local dummy = sqt_add_term(out, rn, rd);
                }
            } else {
                sqt_ok = false;
            }
            j++;
        }
        i++;
    }
    return out;
}

func sqt_pow(a, e) {
    if $e == 0 {
        return sqt_const(1, 1);
    }
    local out = sqt_const(1, 1);
    local base = sqt_copy($a);
    local k = $e;
    until k == 0 or sqt_ok == false {
        if k % 2 == 1 {
            out = sqt_mul(out, base);
        }
        k = floor(k / 2);
        if k > 0 {
            base = sqt_mul(base, base);
        }
    }
    return out;
}

func sqt_is_zero(p) {
    local i = 1;
    until i > sqt_len[$p] {
        local pos = sqt_start[$p] + i - 1;
        if sqt_tn[pos] != 0 {
            return false;
        }
        i++;
    }
    return true;
}

func sqt_leading(p) {
    local best = 0;
    local i = 1;
    until i > sqt_len[$p] {
        local pos = sqt_start[$p] + i - 1;
        if sqt_tn[pos] != 0 {
            if best == 0 {
                best = i;
            } else {
                local bpos = sqt_start[$p] + best - 1;
                local greater = false;
                local v = 1;
                until v > sqt_nv or greater {
                    local e = sqt_te[(pos - 1) * sqt_nv + v];
                    local b = sqt_te[(bpos - 1) * sqt_nv + v];
                    if e > b {
                        greater = true;
                    } elif e < b {
                        v = sqt_nv + 1;
                    } else {
                        v++;
                    }
                }
                if greater {
                    best = i;
                }
            }
        }
        i++;
    }
    return best;
}

func sqt_var_index(name) {
    local i = 1;
    until i > length(sqt_vars) {
        if sqt_vars[i] == $name {
            return i;
        }
        i++;
    }
    return 0;
}

func sqt_collect(root) {
    delete sqt_vars;
    delete sqt_stk;
    local sp = 0;
    sp++;
    add $root to sqt_stk;
    until sp == 0 or sqt_ok == false {
        local n = sqt_stk[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Var {
            local name = nd_txt[n];
            local found = false;
            local i = 1;
            until i > length(sqt_vars) or found {
                if sqt_vars[i] == name {
                    found = true;
                } else {
                    i++;
                }
            }
            if found == false {
                add name to sqt_vars;
            }
        } elif k == K.Add or k == K.Mul {
            sp++;
            if sp > length(sqt_stk) {
                add nd_b[n] to sqt_stk;
            } else {
                sqt_stk[sp] = nd_b[n];
            }
            sp++;
            if sp > length(sqt_stk) {
                add nd_a[n] to sqt_stk;
            } else {
                sqt_stk[sp] = nd_a[n];
            }
        } elif k == K.Pow {
            sp++;
            if sp > length(sqt_stk) {
                add nd_a[n] to sqt_stk;
            } else {
                sqt_stk[sp] = nd_a[n];
            }
        } elif k == K.Num {
        } else {
            sqt_ok = false;
        }
    }
    if sqt_ok == false {
        return 0;
    }
    local i = 2;
    until i > length(sqt_vars) {
        local x = sqt_vars[i];
        local j = i;
        until j <= 1 or sqt_vars[j - 1] <= x {
            sqt_vars[j] = sqt_vars[j - 1];
            j--;
        }
        sqt_vars[j] = x;
        i++;
    }
    return 1;
}

func sqt_load(root) {
    sqt_ok = true;
    sqt_pcount = 0;
    delete sqt_start;
    delete sqt_len;
    delete sqt_tn;
    delete sqt_td;
    delete sqt_te;
    local dummy = sqt_collect($root);
    if sqt_ok == false {
        return 0;
    }
    sqt_nv = length(sqt_vars);
    if sqt_nv > 8 {
        return 0;
    }
    delete sqt_names;
    local vi0 = 1;
    until vi0 > sqt_nv {
        add sqt_vars[vi0] to sqt_names;
        vi0++;
    }
    sqt_zero_exp;
    delete sqt_val;
    local i = 1;
    until i > node_count {
        add 0 to sqt_val;
        i++;
    }
    delete sqt_stk_node;
    delete sqt_stk_state;
    local sp = 0;
    sp++;
    add $root to sqt_stk_node;
    add 0 to sqt_stk_state;
    until sp == 0 or sqt_ok == false or err != "" {
        local n = sqt_stk_node[sp];
        local st = sqt_stk_state[sp];
        sp--;
        if st == 0 {
            sp++;
            if sp > length(sqt_stk_node) {
                add n to sqt_stk_node;
                add 1 to sqt_stk_state;
            } else {
                sqt_stk_node[sp] = n;
                sqt_stk_state[sp] = 1;
            }
            local k = nd_kind[n];
            if k == K.Add or k == K.Mul {
                sp++;
                if sp > length(sqt_stk_node) {
                    add nd_b[n] to sqt_stk_node;
                    add 0 to sqt_stk_state;
                } else {
                    sqt_stk_node[sp] = nd_b[n];
                    sqt_stk_state[sp] = 0;
                }
                sp++;
                if sp > length(sqt_stk_node) {
                    add nd_a[n] to sqt_stk_node;
                    add 0 to sqt_stk_state;
                } else {
                    sqt_stk_node[sp] = nd_a[n];
                    sqt_stk_state[sp] = 0;
                }
            } elif k == K.Pow {
                sp++;
                if sp > length(sqt_stk_node) {
                    add nd_a[n] to sqt_stk_node;
                    add 0 to sqt_stk_state;
                } else {
                    sqt_stk_node[sp] = nd_a[n];
                    sqt_stk_state[sp] = 0;
                }
            }
        } else {
            local k = nd_kind[n];
            local p = 0;
            if k == K.Num {
                p = sqt_const(nd_num[n], nd_den[n]);
            } elif k == K.Var {
                local vi = sqt_var_index(nd_txt[n]);
                if vi == 0 {
                    sqt_ok = false;
                } else {
                    p = sqt_var(vi);
                }
            } elif k == K.Add {
                p = sqt_add(sqt_val[nd_a[n]], sqt_val[nd_b[n]]);
            } elif k == K.Mul {
                p = sqt_mul(sqt_val[nd_a[n]], sqt_val[nd_b[n]]);
            } elif k == K.Pow {
                if nd_den[n] != 1 or nd_num[n] < 0 {
                    sqt_ok = false;
                } else {
                    p = sqt_pow(sqt_val[nd_a[n]], nd_num[n]);
                }
            } else {
                sqt_ok = false;
            }
            if sqt_ok {
                sqt_val[n] = p;
            }
        }
    }
    if sqt_ok == false or err != "" {
        return 0;
    }
    return sqt_val[$root];
}

func sqt_build_ast(p) {
    local sum = 0;
    local i = 1;
    until i > sqt_len[$p] or err != "" {
        local pos = sqt_start[$p] + i - 1;
        local cn = sqt_tn[pos];
        local cd = sqt_td[pos];
        if cn != 0 {
            local mono = 0;
            local v = 1;
            until v > sqt_nv {
                local e = sqt_te[(pos - 1) * sqt_nv + v];
                if e > 0 {
                    mk_var sqt_names[v];
                    local vn = mk_var;
                    local f = vn;
                    if e > 1 {
                        mk_pow vn, e;
                        f = mk_pow;
                    }
                    if mono == 0 {
                        mono = f;
                    } else {
                        mk_mul mono, f;
                        mono = mk_mul;
                    }
                }
                v++;
            }
            local term = 0;
            if mono == 0 {
                mk_num cn, cd;
                term = mk_num;
            } elif cn == 1 and cd == 1 {
                term = mono;
            } elif cn == -1 and cd == 1 {
                mk_neg mono;
                term = mk_neg;
            } else {
                mk_num cn, cd;
                local c = mk_num;
                mk_mul c, mono;
                term = mk_mul;
            }
            if sum == 0 {
                sum = term;
            } else {
                mk_add sum, term;
                sum = mk_add;
            }
        }
        i++;
    }
    if err != "" {
        return 0;
    }
    if sum == 0 {
        mk_num 0, 1;
        sum = mk_num;
    }
    return sum;
}

func sqt_is_one(p) {
    if sqt_len[$p] != 1 {
        return false;
    }
    local pos = sqt_start[$p];
    if sqt_tn[pos] != 1 or sqt_td[pos] != 1 {
        return false;
    }
    local v = 1;
    until v > sqt_nv {
        if sqt_te[(pos - 1) * sqt_nv + v] != 0 {
            return false;
        }
        v++;
    }
    return true;
}

func sqt_ast_mul(a, b) {
    if $a == 0 {
        return $b;
    }
    if $b == 0 {
        return $a;
    }
    mk_mul $a, $b;
    return mk_mul;
}

func sqt_perfect_root(p) {
    if sqt_ok == false or $p == 0 or sqt_is_zero($p) {
        return 0;
    }
    local lt = sqt_leading($p);
    if lt == 0 {
        return 0;
    }
    local dummy = sqt_set_term_exp($p, lt);
    local v = 1;
    until v > sqt_nv {
        if sqt_exp[v] % 2 != 0 {
            return 0;
        }
        v++;
    }
    local pos = sqt_start[$p] + lt - 1;
    if sqt_sqrt_rat(sqt_tn[pos], sqt_td[pos]) == 0 {
        return 0;
    }
    local qn = sqt_qn;
    local qd = sqt_qd;
    v = 1;
    until v > sqt_nv {
        sqt_exp[v] = sqt_exp[v] / 2;
        v++;
    }
    local q = sqt_term_from_exp(qn, qd);
    if sqt_ok == false {
        return 0;
    }
    local q2 = sqt_mul(q, q);
    local r = sqt_sub($p, q2);
    local steps = 0;
    local bad = false;
    until sqt_is_zero(r) or steps >= 32 or sqt_ok == false or bad {
        if sqt_is_zero(r) {
            steps = 32;
        } else {
            local lr = sqt_leading(r);
            local lq = sqt_leading(q);
            if lr == 0 or lq == 0 {
                bad = true;
            } else {
                local pr = sqt_start[r] + lr - 1;
                local pq = sqt_start[q] + lq - 1;
                local diffok = true;
                v = 1;
                until v > sqt_nv {
                    local er = sqt_te[(pr - 1) * sqt_nv + v];
                    local eq = sqt_te[(pq - 1) * sqt_nv + v];
                    if er < eq {
                        diffok = false;
                    } else {
                        sqt_exp[v] = er - eq;
                    }
                    v++;
                }
                if diffok == false {
                    bad = true;
                } else {
                    rat_mul 2, 1, sqt_tn[pq], sqt_td[pq];
                    if rok == false {
                        sqt_ok = false;
                    } else {
                        local dcn = rn;
                        local dcd = rd;
                        rat_div sqt_tn[pr], sqt_td[pr], dcn, dcd;
                        if rok == false {
                            sqt_ok = false;
                        } else {
                            local t = sqt_term_from_exp(rn, rd);
                            local twoqt = sqt_mul(q, t);
                            twoqt = sqt_scale(twoqt, 2, 1);
                            local qnew = sqt_add(q, t);
                            local t2 = sqt_mul(t, t);
                            r = sqt_sub(r, twoqt);
                            r = sqt_sub(r, t2);
                            q = qnew;
                        }
                    }
                }
            }
        }
        steps++;
    }
    if sqt_ok == false or bad or sqt_is_zero(r) == false {
        return 0;
    }
    local check = sqt_sub($p, sqt_mul(q, q));
    if sqt_is_zero(check) == false {
        return 0;
    }
    return q;
}

func sqt_monomial(p) {
    sqt_mon_q = 0;
    sqt_mon_r = 0;
    sqt_mon_p = 0;
    sqt_mon_hasr = false;
    delete sqt_min;
    local first = true;
    local i = 1;
    until i > sqt_len[$p] {
        local pos = sqt_start[$p] + i - 1;
        if sqt_tn[pos] != 0 {
            local v = 1;
            if first {
                until v > sqt_nv {
                    add sqt_te[(pos - 1) * sqt_nv + v] to sqt_min;
                    v++;
                }
                first = false;
            } else {
                until v > sqt_nv {
                    local e = sqt_te[(pos - 1) * sqt_nv + v];
                    if e < sqt_min[v] {
                        sqt_min[v] = e;
                    }
                    v++;
                }
            }
        }
        i++;
    }
    if first {
        return 0;
    }
    local nonzero = false;
    local v = 1;
    until v > sqt_nv {
        if sqt_min[v] > 0 {
            nonzero = true;
        }
        v++;
    }
    if nonzero == false {
        return 0;
    }
    sqt_zero_exp;
    v = 1;
    until v > sqt_nv {
        local e = floor(sqt_min[v] / 2);
        if e > 0 {
            sqt_exp[v] = e;
        }
        v++;
    }
    sqt_mon_q = sqt_term_from_exp(1, 1);
    sqt_zero_exp;
    v = 1;
    until v > sqt_nv {
        local e = sqt_min[v] % 2;
        if e > 0 {
            sqt_exp[v] = e;
            sqt_mon_hasr = true;
        }
        v++;
    }
    if sqt_mon_hasr {
        sqt_mon_r = sqt_term_from_exp(1, 1);
    } else {
        sqt_mon_r = sqt_const(1, 1);
    }
    local out = sqt_new();
    i = 1;
    until i > sqt_len[$p] {
        local pos = sqt_start[$p] + i - 1;
        if sqt_tn[pos] != 0 {
            v = 1;
            until v > sqt_nv {
                sqt_exp[v] = sqt_te[(pos - 1) * sqt_nv + v] - sqt_min[v];
                v++;
            }
            local dummy = sqt_add_term(out, sqt_tn[pos], sqt_td[pos]);
        }
        i++;
    }
    sqt_mon_p = out;
    return 1;
}

func sqt_sqrt_poly(root) {
    local olderr = err;
    sqt_ok = true;
    local p = sqt_load($root);
    if sqt_ok == false or err != "" or p == 0 or sqt_is_zero(p) {
        err = olderr;
        return 0;
    }
    local q = sqt_perfect_root(p);
    if q != 0 {
        local qa = sqt_build_ast(q);
        mk_func K.Abs, qa;
        local out0 = mk_func;
        err = olderr;
        return out0;
    }
    if sqt_ok == false or err != "" {
        err = olderr;
        return 0;
    }
    if sqt_monomial(p) == 0 or sqt_ok == false {
        err = olderr;
        return 0;
    }
    local qout = sqt_mon_q;
    local rmon = sqt_mon_r;
    local prest = sqt_mon_p;
    local hasr = sqt_mon_hasr;
    local qrest = sqt_perfect_root(prest);
    if sqt_ok == false or err != "" {
        err = olderr;
        return 0;
    }
    if qrest != 0 {
        local qoa = sqt_build_ast(qout);
        local qra = sqt_build_ast(qrest);
        local base = sqt_ast_mul(qoa, qra);
        mk_func K.Abs, base;
        local out1 = mk_func;
        if hasr {
            local ra = sqt_build_ast(rmon);
            mk_func K.Sqrt, ra;
            local sr = mk_func;
            out1 = sqt_ast_mul(out1, sr);
        }
        err = olderr;
        return out1;
    }
    if sqt_is_one(qout) == false {
        local qoa = sqt_build_ast(qout);
        mk_func K.Abs, qoa;
        local out2 = mk_func;
        local rad = sqt_build_ast(prest);
        if hasr {
            local ra = sqt_build_ast(rmon);
            rad = sqt_ast_mul(ra, rad);
        }
        mk_func K.Sqrt, rad;
        local sr2 = mk_func;
        out2 = sqt_ast_mul(out2, sr2);
        err = olderr;
        return out2;
    }
    err = olderr;
    return 0;
}
