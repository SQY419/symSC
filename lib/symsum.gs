# Symbolic polynomial summation support for lang/sum.sl.
#
# Native side: polynomial coefficient extraction (reusing solve's prepared
# polynomial state), Bernoulli numbers and Faulhaber coefficients.  The DSL
# script combines coefficients with power-sum formulas and simplifies.

list sym_hp_stk;
list sym_bn;
list sym_bd;
var sym_bern_ready = false;

func sym_comb(n, k) {
    local c = 1;
    local u = $k;
    local diff = $n - $k;
    if u > diff { u = diff; }
    local z = 1;
    until z > u {
        c = floor(c * ($n - u + z) / z);
        z++;
    }
    return c;
}

func sym_bern_init() {
    if sym_bern_ready {
        return 1;
    }
    delete sym_bn;
    delete sym_bd;
    add 1 to sym_bn;
    add 1 to sym_bd;
    local m = 1;
    until m > 16 {
        local sn = 0;
        local sd = 1;
        local k = 0;
        until k >= m {
            rat_mul sym_comb(m + 1, k), 1, sym_bn[k + 1], sym_bd[k + 1];
            if rok == false {
                set_err "符号求和规模超限";
                sym_bern_ready = false;
                return 0;
            }
            rat_add sn, sd, rn, rd;
            if rok == false {
                set_err "符号求和规模超限";
                sym_bern_ready = false;
                return 0;
            }
            sn = rn;
            sd = rd;
            k++;
        }
        rat_mul sn, sd, -1, m + 1;
        if rok == false {
            set_err "符号求和规模超限";
            sym_bern_ready = false;
            return 0;
        }
        add rn to sym_bn;
        add rd to sym_bd;
        m++;
    }
    sym_bern_ready = true;
    return 1;
}

# Coefficient of n^(p+1-j) in sum_{k=1}^{n} k^p.
func sym_faul_coef(p, j) {
    local ok = sym_bern_init();
    if ok == 0 or sym_bern_ready == false {
        return 0;
    }
    rat_mul sym_comb($p + 1, $j), 1, sym_bn[$j + 1], sym_bd[$j + 1];
    if rok == false {
        set_err "符号求和规模超限";
        return 0;
    }
    rat_div rn, rd, $p + 1, 1;
    if rok == false {
        set_err "符号求和规模超限";
        return 0;
    }
    if $j % 2 == 1 {
        rn = -rn;
    }
    mk_num rn, rd;
    return mk_num;
}

# Prepare expr as a polynomial in v.  Returns 0 (without setting err) when it
# is not a polynomial, so sum can fall back to numeric evaluation.
func sym_prep(e, v) {
    local vn = norm_ident($v);
    collect_vars_ast $e;
    pv_add vn;
    poly_from_ast $e;
    if poly_ok == false or err != "" {
        err = "";
        poly_ok = true;
        return 0;
    }
    solve_pid = poly_from_ast;
    solve_vi = pv_index(vn);
    local d = 0;
    local t = 1;
    until t > pt_count {
        if pt_poly[t] == solve_pid and pt_n[t] != 0 {
            local e2 = pt_exp[(t - 1) * pv_count + solve_vi];
            if e2 > d { d = e2; }
        }
        t++;
    }
    solve_deg = d;
    return 1;
}

func sym_deg() {
    return solve_deg;
}

func sym_coef(k) {
    return solve_poly_coef($k);
}

# Power with a Big fallback for numeric bounds.  mk_pow keeps exact small
# integers; when the bound power leaves the safe-integer range, use decimal
# big integers instead of aborting the symbolic sum.
func sym_pow(base, e) {
    local bb = $base;
    local ex = round($e);
    if ex == 0 {
        mk_num 1, 1;
        return mk_num;
    }
    mk_pow bb, ex;
    if err == "" and mk_pow != 0 {
        return mk_pow;
    }
    err = "";
    if nd_kind[bb] == K.Num and nd_den[bb] == 1 {
        bi_pow_str int_str(round(nd_num[bb])), int_str(ex);
        mk_big bi_pow_str;
        return mk_big;
    }
    if nd_kind[bb] == K.Big {
        bi_pow_str nd_txt[bb], int_str(ex);
        mk_big bi_pow_str;
        return mk_big;
    }
    return 0;
}
# Native numeric path for polynomial sums with integer bounds.  Faulhaber
# terms are evaluated with decimal big integers and accumulated as a big
# rational, avoiding the generic AST adder when powers leave the safe range.
proc sym_acc_power p, xstr, cn, cd, sign {
    local xs = $xstr;
    local xneg = 0;
    if length(xs) > 0 and xs[1] == "-" {
        xneg = 1;
        xs = substr(xs, 2, length(xs));
    }
    local j = 0;
    until j > $p {
        local e = sym_faul_coef($p, j);
        local fn = nd_num[e];
        local fd = nd_den[e];
        local exp = $p + 1 - j;
        bi_pow_str xs, exp;
        local pw = bi_pow_str;
        if xneg == 1 and exp % 2 == 1 {
            bi_neg_str pw;
            pw = bi_neg_str;
        }
        bi_mul_str pw, $cn;
        local tn = bi_mul_str;
        bi_mul_str tn, fn;
        tn = bi_mul_str;
        local td = $cd * fd;
        if $sign < 0 {
            bi_neg_str tn;
            tn = bi_neg_str;
        }
        br_add_lcm br_n, br_d, tn, "" & td;
        j++;
    }
}
# Add c * sum_{x=b}^{e} x^p to the big-rational accumulator.  Negative
# bounds are reduced to positive power sums so the decimal power routine never
# sees a negative base.
proc sym_acc_power_bounds p, b, e, cn, cd {
    local sgn = 1;
    if $p % 2 == 1 { sgn = -1; }
    local es = int_str(round($e));
    if $b >= 0 {
        sym_acc_power $p, es, $cn, $cd, 1;
        if $b > 0 {
            local bm = int_str(round($b) - 1);
            sym_acc_power $p, bm, $cn, $cd, -1;
        }
    } elif $e < 0 {
        local m1 = int_str(0 - round($b));
        local m2 = int_str(0 - round($e) - 1);
        sym_acc_power $p, m1, $cn, $cd, sgn;
        sym_acc_power $p, m2, $cn, $cd, 0 - sgn;
    } else {
        local m1 = int_str(0 - round($b));
        sym_acc_power $p, m1, $cn, $cd, sgn;
        sym_acc_power $p, es, $cn, $cd, 1;
    }
}

func symsum_numeric(e, b, en, v) {
    if nd_kind[$b] != K.Num or nd_kind[$en] != K.Num or nd_den[$b] != 1 or nd_den[$en] != 1 {
        return 0;
    }
    local ok = sym_prep($e, $v);
    if ok == 0 {
        return 0;
    }
    local d = sym_deg();
    if d > 16 {
        return 0;
    }
    local k = 0;
    until k > d {
        local c = sym_coef(k);
        if is_zero(c) == false {
            if nd_kind[c] != K.Num {
                return 0;
            }
        }
        k++;
    }
    local bv = round(nd_num[$b]);
    local ev = round(nd_num[$en]);
    br_n = "0";
    br_d = "1";
    br_ops = 0;
    k = 0;
    until k > d {
        local c = sym_coef(k);
        if is_zero(c) == false {
            local cn = nd_num[c];
            local cd = nd_den[c];
            if k == 0 {
                local cnt = ev - bv + 1;
                bi_mul_str int_str(round(cn)), int_str(round(cnt));
                local tn = bi_mul_str;
                br_add_lcm br_n, br_d, tn, int_str(round(cd));
            } else {
                sym_acc_power_bounds k, bv, ev, cn, cd;
            }
        }
        k++;
    }
    br_finalize;
    br_node;
    return br_node;
}
func sym_power_diff(p, b, e) {
    br_n = "0";
    br_d = "1";
    br_ops = 0;
    sym_acc_power_bounds $p, $b, $e, 1, 1;
    br_finalize;
    br_node;
    return br_node;
}

# Integer bounds with symbolic coefficients: keep each c_k * (S_k(e)-S_k(b-1))
# as a term; the power-sum value itself is computed with big integers.
func symsum_mixed(e, b, en, v) {
    if nd_kind[$b] != K.Num or nd_kind[$en] != K.Num or nd_den[$b] != 1 or nd_den[$en] != 1 {
        return 0;
    }
    local ok = sym_prep($e, $v);
    if ok == 0 {
        return 0;
    }
    local d = sym_deg();
    if d > 16 {
        return 0;
    }
    local bv = round(nd_num[$b]);
    local ev = round(nd_num[$en]);
    mk_num 0, 1;
    local total = mk_num;
    local k = 0;
    until k > d {
        local c = sym_coef(k);
        if is_zero(c) == false {
            local val = 0;
            if k == 0 {
                local cnt = ev - bv + 1;
                mk_num round(cnt), 1;
                val = mk_num;
            } else {
                val = sym_power_diff(k, bv, ev);
            }
            if val == 0 {
                return 0;
            }
            mk_mul c, val;
            local term = mk_mul;
            mk_add total, term;
            total = mk_add;
        }
        k++;
    }
    return total;
}

func sym_simp(e) {
    local cur = $e;
    expand_expr cur;
    if err == "" {
        cur = expand_expr;
        rules_simplify cur;
        if err == "" {
            cur = rules_simplify;
        }
    }
    if err != "" {
        err = "";
        return $e;
    }
    return cur;
}

# Try a symbolic polynomial sum.  Returns the result node, or 0 when the term
# is not polynomial (numeric bounds may then fall back to the loop).
func symsum_try(e, b, en, v) {
    local b_is_int = (nd_kind[$b] == K.Num and nd_den[$b] == 1) or nd_kind[$b] == K.Big;
    local e_is_int = (nd_kind[$en] == K.Num and nd_den[$en] == 1) or nd_kind[$en] == K.Big;
    local symbolic = true;
    if b_is_int and e_is_int {
        symbolic = false;
    }
    if nd_kind[$b] == K.Num and nd_den[$b] != 1 {
        return 0;
    }
    if nd_kind[$en] == K.Num and nd_den[$en] != 1 {
        return 0;
    }
    local bb = $b;
    local ee = $en;
    local bs = "";
    local es = "";
    if symbolic == false {
        bs = nt_dec(bb);
        es = nt_dec(ee);
        if nt_cmp(bs, es) > 0 {
            bb = $en;
            ee = $b;
            local ts = bs;
            bs = es;
            es = ts;
        }
        if nt_cmp(bs, "0") < 0 {
            return 0;
        }
    }
    local both_small = (symbolic == false and nd_kind[bb] == K.Num and nd_kind[ee] == K.Num);
    if both_small and sym_has_powe($e) == 1 {
        return 0;
    }
    if both_small and sym_has_powe($e) == 0 {
        local num = symsum_numeric($e, bb, ee, $v);
        if err == "" and num != 0 {
            return num;
        }
        err = "";
        local mix = symsum_mixed($e, bb, ee, $v);
        if err == "" and mix != 0 {
            return mix;
        }
        err = "";
    }
    local r = vm_symsum($e, bb, ee, $v);
    if err != "" or r == 0 {
        if symbolic {
            err = "";
            set_err "符号求和只支持多项式";
        } else {
            err = "";
        }
        return 0;
    }
    return r;
}



# Split a product into one r^x factor and the remaining polynomial factor.
# Used for arithmetic-geometric sums such as x*2^x and x^2*2^x.
var sum_exp_base = 0;
var sum_exp_poly = 0;
list sum_exp_stack;
list sum_exp_factors;

func sum_split_exp(e, v) {
    sum_exp_base = 0;
    sum_exp_poly = 0;
    delete sum_exp_stack;
    delete sum_exp_factors;
    local sp = 0;
    local guard = 0;
    sp++;
    if sp > length(sum_exp_stack) { add $e to sum_exp_stack; } else { sum_exp_stack[sp] = $e; }
    until sp == 0 or guard > 200 {
        guard++;
        local x = sum_exp_stack[sp];
        sp--;
        if nd_kind[x] == K.Mul {
            sp++;
            if sp > length(sum_exp_stack) { add nd_b[x] to sum_exp_stack; } else { sum_exp_stack[sp] = nd_b[x]; }
            sp++;
            if sp > length(sum_exp_stack) { add nd_a[x] to sum_exp_stack; } else { sum_exp_stack[sp] = nd_a[x]; }
        } else {
            add x to sum_exp_factors;
        }
    }
    local base = 0;
    local fi = 1;
    until fi > length(sum_exp_factors) {
        local f = sum_exp_factors[fi];
        if nd_kind[f] == K.PowE and is_helper_var(nd_b[f], $v) == 1 and has_helper_var(nd_a[f], $v) == 0 {
            if base != 0 {
                return 0;
            }
            base = nd_a[f];
        }
        fi++;
    }
    if base == 0 {
        return 0;
    }
    local poly = 0;
    mk_num 1, 1;
    poly = mk_num;
    fi = 1;
    until fi > length(sum_exp_factors) {
        local f = sum_exp_factors[fi];
        if nd_kind[f] == K.PowE and is_helper_var(nd_b[f], $v) == 1 and has_helper_var(nd_a[f], $v) == 0 {
            # skip the exponential factor
        } else {
            mk_mul poly, f;
            poly = mk_mul;
        }
        fi++;
    }
    local ok = sym_prep(poly, $v);
    if err != "" or ok == 0 {
        err = "";
        return 0;
    }
    sum_exp_base = base;
    sum_exp_poly = poly;
    return 1;
}



func is_helper_var(e, v) {
    return nd_kind[$e] == K.Var and nd_txt[$e] == $v;
}

func has_helper_var(e, v) {
    delete sum_exp_stack;
    local sp = 0;
    local guard = 0;
    sp++;
    if sp > length(sum_exp_stack) { add $e to sum_exp_stack; } else { sum_exp_stack[sp] = $e; }
    until sp == 0 or guard > 200 {
        guard++;
        local x = sum_exp_stack[sp];
        sp--;
        if nd_kind[x] == K.Var and nd_txt[x] == $v {
            return 1;
        }
        if nd_kind[x] == K.Mul or nd_kind[x] == K.Add {
            sp++;
            if sp > length(sum_exp_stack) { add nd_b[x] to sum_exp_stack; } else { sum_exp_stack[sp] = nd_b[x]; }
            sp++;
            if sp > length(sum_exp_stack) { add nd_a[x] to sum_exp_stack; } else { sum_exp_stack[sp] = nd_a[x]; }
        } elif nd_kind[x] == K.Pow or nd_kind[x] == K.Sqrt {
            sp++;
            if sp > length(sum_exp_stack) { add nd_a[x] to sum_exp_stack; } else { sum_exp_stack[sp] = nd_a[x]; }
        }
    }
    return 0;
}




func sym_has_exp(e, v) {
    if nd_kind[$e] == K.Add {
        if sym_has_exp(nd_a[$e], $v) == 1 {
            return 1;
        }
        return sym_has_exp(nd_b[$e], $v);
    }
    return sum_split_exp($e, $v);
}

func sym_has_powe(e) {
    local k = nd_kind[$e];
    if k == K.PowE {
        return 1;
    }
    if k == K.Add or k == K.Mul {
        if sym_has_powe(nd_a[$e]) == 1 {
            return 1;
        }
        return sym_has_powe(nd_b[$e]);
    }
    if k == K.Pow or k == K.Sqrt {
        return sym_has_powe(nd_a[$e]);
    }
    return 0;
}
