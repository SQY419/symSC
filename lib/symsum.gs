# Symbolic polynomial summation support for lang/sum.sl.
#
# Native side: polynomial coefficient extraction (reusing solve's prepared
# polynomial state), Bernoulli numbers and Faulhaber coefficients.  The DSL
# script combines coefficients with power-sum formulas and simplifies.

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
var sym_tmp_v = "";

func sym_op(a, b, c) {
    if $a == 1 { br_n = "0"; br_d = "1"; br_ops = 0; return 1; }
    if $a == 2 { br_add_lcm br_n, br_d, $b, ($c & ""); return 1; }
    if $a == 3 { br_finalize; br_node; return br_node; }
    if $a == 4 { return int_str(round($b)); }
    if $a == 5 {
        local xs5 = $b & "";
        local neg5 = 0;
        if length(xs5) > 0 and xs5[1] == "-" {
            neg5 = 1;
            xs5 = substr(xs5, 2, length(xs5));
        }
        bi_pow_str xs5, $c;
        local pw5 = bi_pow_str;
        if neg5 == 1 and ($c % 2) == 1 {
            bi_neg_str pw5;
            pw5 = bi_neg_str;
        }
        return pw5;
    }
    if $a == 6 { bi_neg_str ($b & ""); return bi_neg_str; }
    if $a == 7 { return sym_tmp_v; }
    return round($b);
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
        sym_tmp_v = $v;
        local num = vm_alg_run(53, $e, bb, ee);
        if err == "" and num != 0 {
            return num;
        }
        err = "";
        sym_tmp_v = $v;
        local mix = vm_alg_run(54, $e, bb, ee);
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
