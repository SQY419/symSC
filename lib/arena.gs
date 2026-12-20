func new_node(kind, a, b, num, den, txt) {
    if node_count >= MAX_NODES {
        set_err "表达式过大";
        return 0;
    }
    node_count++;
    if $kind == K.Big { arena_has_big = true; }
    elif $kind == K.BigFloat { arena_has_bf = true; }
    elif $kind == K.I { arena_has_i = true; }
    elif ($kind >= K.Sin and $kind <= K.Tan) or ($kind >= K.Asin and $kind <= K.Atan) { arena_has_trig = true; }
    add $kind to nd_kind;
    add $a to nd_a;
    add $b to nd_b;
    add $num to nd_num;
    add $den to nd_den;
    add $txt to nd_txt;
    add "" to nd_sig;
    add 0 to nd_deg;
    return node_count;
}

list bound_vars;
list amc_stk;
list ahf_stk;
list abs_ac_stk;

proc bound_push name {
    add norm_ident($name) to bound_vars;
}

proc bound_pop {
    if length(bound_vars) > 0 {
        delete bound_vars[length(bound_vars)];
    }
}

func is_bound_var(name) {
    local nm = norm_ident($name);
    local i = length(bound_vars);
    until i < 1 {
        if bound_vars[i] == nm { return true; }
        i--;
    }
    return false;
}

var arena_gen = 0;
var arena_has_big = false;
var arena_has_bf = false;
var arena_has_i = false;
var arena_has_trig = false;

proc reset_nodes {
    arena_gen++;
    arena_has_big = false;
    arena_has_bf = false;
    arena_has_i = false;
    arena_has_trig = false;
    delete bound_vars;
    delete ct_elems;
    delete nd_kind;
    delete nd_a;
    delete nd_b;
    delete nd_num;
    delete nd_den;
    delete nd_txt;
    delete nd_sig;
    delete nd_deg;
    add 0 to nd_kind;
    add 0 to nd_a;
    add 0 to nd_b;
    add 0 to nd_num;
    add 1 to nd_den;
    add "" to nd_txt;
    add "" to nd_sig;
    add 0 to nd_deg;
    node_count = 1;
}

proc mk_bigfloat text {
    local s = $text;
    local slen = length(s);
    if slen == 0 {
        set_err "数值格式错误";
        mk_bigfloat = 0;
    } else {
        local ep = 0;
        local i = 1;
        until i > slen {
            if s[i] == "e" or s[i] == "E" { ep = i; i = slen + 1; }
            else { i++; }
        }
        local mant = s;
        local ex_str = "0";
        local ex = 0;
        local ok = true;
        if ep > 0 {
            mant = substr(s, 1, ep - 1);
            local es = substr(s, ep + 1, slen);
            local elen = length(es);
            local sg = 1;
            local p = 1;
            if elen > 0 and (es[1] == "+" or es[1] == "-") {
                if es[1] == "-" { sg = 0 - 1; }
                p = 2;
            }
            if p > elen {
                set_err "数值指数格式错误";
                ok = false;
            } else {
                local pi = p;
                until pi > elen or ok == false {
                    if not is_digit_char(es[pi]) {
                        set_err "数值指数格式错误";
                        ok = false;
                    }
                    pi++;
                }
                if ok {
                    local es_norm = bi_norm(substr(es, p, elen));
                    if not unlimited_mode and length(es_norm) > MAX_OUTPUT {
                        set_err "数值指数溢出";
                        ok = false;
                    } else {
                        if es_norm == "0" {
                            ex_str = "0";
                        } elif sg < 0 {
                            ex_str = "-" & es_norm;
                        } else {
                            ex_str = es_norm;
                        }
                        ex = ex_str + 0;
                    }
                }
            }
        }
        if ok {
            local neg = false;
            local p = 1;
            local mlen = length(mant);
            if mlen > 0 and mant[1] == "-" { neg = true; p = 2; }
            elif mlen > 0 and mant[1] == "+" { p = 2; }
            local m = 0;
            local sig = 0;
            local ex_adj = 0;
            local dot = false;
            local has_dig = false;
            until p > mlen or ok == false {
                local c = mant[p];
                if c == "." {
                    if dot {
                        set_err "数值格式错误";
                        ok = false;
                    } else {
                        dot = true;
                    }
                } elif is_digit_char(c) {
                    has_dig = true;
                    local d = digit_value(c);
                    if sig == 0 {
                        if d == 0 {
                            if dot { ex_adj--; }
                        } else {
                            m = d;
                            sig = 1;
                            if dot { ex_adj--; }
                        }
                    } else {
                        if not dot { ex_adj++; }
                        if sig < 17 {
                            m = m * 10 + d;
                            sig++;
                        }
                    }
                } else {
                    set_err "数值格式错误";
                    ok = false;
                }
                p++;
            }
            if ok and not has_dig {
                set_err "数值格式错误";
                ok = false;
            }
            if ok {
                if m == 0 {
                    ex = 0;
                } else {
                    local k = 1;
                    until k >= sig {
                        m = m / 10;
                        k++;
                    }
                    if neg { m = 0 - m; }
                    local dex = ex_adj;
                    local guard = 0;
                    until abs(m) < 10 or not is_finite_num(m) or guard > 32 {
                        m = m / 10;
                        dex++;
                        guard++;
                    }
                    guard = 0;
                    until abs(m) >= 1 or m == 0 or not is_finite_num(m) or guard > 32 {
                        m = m * 10;
                        dex--;
                        guard++;
                    }
                    if dex != 0 {
                        bi_add_str ex_str, int_str(dex);
                        ex_str = bi_norm(bi_add_str);
                    }
                    ex = ex_str + 0;
                    if not is_finite_num(m) {
                        set_err "数值超出表示范围";
                        ok = false;
                    }
                }
            }
        }
        if ok == false {
            mk_bigfloat = 0;
        } else {
            local txt = "";
            if m == 0 {
                txt = "0";
            } else {
                txt = fmt_dec(m) & "e" & big_exp_str(ex_str);
            }
            mk_bigfloat = new_node(K.BigFloat, 0, 0, m, ex, txt);
            if mk_bigfloat != 0 {
                nd_sig[mk_bigfloat] = "BF" & txt;
                nd_deg[mk_bigfloat] = 0;
            }
        }
    }
}

proc mk_num n, d {
    rat_norm $n, $d;
    if rok == false {
        mk_num = 0;
    } elif rn == 0 {
        mk_num = new_node(K.Num, 0, 0, 0, 1, "");
        if mk_num != 0 {
            nd_sig[mk_num] = "N0/1";
            nd_deg[mk_num] = 0;
        }
    } else {
        mk_num = new_node(K.Num, 0, 0, rn, rd, "");
        if mk_num != 0 {
            nd_sig[mk_num] = "N" & rat_str(rn, rd);
            nd_deg[mk_num] = 0;
        }
    }
}

proc mk_big text {
    local t = bi_norm($text);
    if is_safe_int_str(t) {
        mk_num (t + 0), 1;
        mk_big = mk_num;
        return 0;
    }
    mk_big = new_node(K.Big, 0, 0, 0, 1, t);
    if mk_big != 0 {
        nd_sig[mk_big] = "B" & nd_txt[mk_big];
        nd_deg[mk_big] = 0;
    }
}

proc mk_nil {
    mk_nil = new_node(K.Nil, 0, 0, 0, 1, "");
    if mk_nil != 0 {
        nd_sig[mk_nil] = "NIL";
        nd_deg[mk_nil] = 0;
    }
}

proc mk_bool v {
    local btxt = "False";
    local bnum = 0;
    if $v != 0 { btxt = "True"; bnum = 1; }
    local id = new_node(K.Bool, 0, 0, bnum, 1, btxt);
    if id != 0 {
        nd_sig[id] = "L" & bnum;
        nd_deg[id] = 0;
    }
    mk_bool = id;
}

# Booleans and nil take part in arithmetic as 1 / 0 / 0; outside arithmetic
# they keep their own identity (True / False / nil).
func num_coerce(id) {
    if $id == 0 { return $id; }
    local k = nd_kind[$id];
    if k == K.Bool { mk_num nd_num[$id], 1; return mk_num; }
    if k == K.Nil { mk_num 0, 1; return mk_num; }
    return $id;
}

func cmp_bi_signed(a, b) {
    local sa = bi_norm($a);
    local sb = bi_norm($b);
    if ("#" & sa) == ("#" & sb) { return 0; }
    local na = length(sa) > 0 and sa[1] == "-";
    local nb = length(sb) > 0 and sb[1] == "-";
    if na and not nb { return -1; }
    if not na and nb { return 1; }
    if na and nb {
        bi_cmp_abs_str substr(sa, 2, length(sa)), substr(sb, 2, length(sb));
        return 0 - bi_cmp_abs_str;
    }
    bi_cmp_abs_str sa, sb;
    return bi_cmp_abs_str;
}

var cmp_rn = "0";
var cmp_rd = "1";
var cmp_rok = false;

proc cmp_rat_extract id {
    cmp_rok = false;
    cmp_rn = "0";
    cmp_rd = "1";
    if $id != 0 {
        local k = nd_kind[$id];
        if k == K.Num {
            cmp_rn = "" & nd_num[$id];
            cmp_rd = "" & nd_den[$id];
            cmp_rok = true;
        } elif is_big($id) {
            cmp_rn = bi_norm(nd_txt[$id]);
            cmp_rd = "1";
            cmp_rok = true;
        } elif k == K.Pow and is_big(nd_a[$id]) {
            local e = nd_num[$id];
            if e >= 0 {
                bi_pow_str nd_txt[nd_a[$id]], e;
                cmp_rn = bi_pow_str;
                cmp_rd = "1";
                cmp_rok = true;
            } else {
                bi_pow_str nd_txt[nd_a[$id]], 0 - e;
                if bi_pow_str != "0" {
                    cmp_rn = "1";
                    cmp_rd = bi_pow_str;
                    cmp_rok = true;
                }
            }
        } elif is_bigfrac($id) {
            bigfrac_text $id;
            local bf = bigfrac_text;
            local sl = find_char(bf, "/");
            if sl > 0 {
                cmp_rn = substr(bf, 1, sl - 1);
                cmp_rd = substr(bf, sl + 1, length(bf));
            } else {
                cmp_rn = bf;
                cmp_rd = "1";
            }
            cmp_rn = bi_norm(cmp_rn);
            cmp_rd = bi_norm(cmp_rd);
            if cmp_rd != "0" {
                cmp_rok = true;
            }
        }
        if cmp_rok and length(cmp_rd) > 0 and cmp_rd[1] == "-" {
            bi_neg_str cmp_rn;
            cmp_rn = bi_neg_str;
            cmp_rd = substr(cmp_rd, 2, length(cmp_rd));
        }
    }
}

func arena_has_float(root) {
    if $root == 0 { return false; }
    delete ahf_stk;
    local sp = 1;
    add $root to ahf_stk;
    until sp == 0 {
        local x = ahf_stk[sp];
        sp--;
        if x != 0 {
            local k = nd_kind[x];
            if k == K.Float or k == K.BigFloat { return true; }
            if k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
                sp++;
                if sp > length(ahf_stk) { add nd_b[x] to ahf_stk; } else { ahf_stk[sp] = nd_b[x]; }
                sp++;
                if sp > length(ahf_stk) { add nd_a[x] to ahf_stk; } else { ahf_stk[sp] = nd_a[x]; }
            } elif k == K.Pow or k == K.Sqrt or k == K.Exp or k == K.Ln or k == K.Log or k == K.Abs or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown or k == K.Approx {
                sp++;
                if sp > length(ahf_stk) { add nd_a[x] to ahf_stk; } else { ahf_stk[sp] = nd_a[x]; }
            } elif k == K.Psi {
                sp++;
                if sp > length(ahf_stk) { add nd_b[x] to ahf_stk; } else { ahf_stk[sp] = nd_b[x]; }
                sp++;
                if sp > length(ahf_stk) { add nd_a[x] to ahf_stk; } else { ahf_stk[sp] = nd_a[x]; }
            }
        }
    }
    return false;
}

func arena_may_be_complex(root) {
    if $root == 0 { return false; }
    delete amc_stk;
    local sp = 1;
    add $root to amc_stk;
    until sp == 0 {
        local x = amc_stk[sp];
        sp--;
        if x != 0 {
            local k = nd_kind[x];
            if k == K.I { return true; }
            if k == K.Unknown and (nd_txt[x] == "re" or nd_txt[x] == "im" or nd_txt[x] == "conj" or nd_txt[x] == "arg") {
                return true;
            }
            if k == K.Sqrt or k == K.Ln or k == K.Log {
                local c = nd_a[x];
                if (nd_kind[c] == K.Num and nd_num[c] < 0) or (nd_kind[c] == K.Float and nd_num[c] < 0) or (nd_kind[c] == K.BigFloat and nd_num[c] < 0) or (is_big(c) and length(nd_txt[c]) > 0 and nd_txt[c][1] == "-") {
                    return true;
                }
            }
            if k == K.Asin or k == K.Acos {
                local c = nd_a[x];
                if nd_kind[c] == K.Num and abs(nd_num[c]) > nd_den[c] {
                    return true;
                }
                if nd_kind[c] == K.Float and abs(nd_num[c]) > 1 {
                    return true;
                }
            }
            if k == K.PowE {
                local b = nd_a[x];
                local e = nd_b[x];
                if ((nd_kind[b] == K.Num and nd_num[b] < 0) or (nd_kind[b] == K.Float and nd_num[b] < 0) or (is_big(b) and length(nd_txt[b]) > 0 and nd_txt[b][1] == "-")) and not is_int_node(e) {
                    return true;
                }
            }
            if k == K.Add or k == K.Mul or k == K.PowE or k == K.Cmp {
                sp++;
                if sp > length(amc_stk) { add nd_b[x] to amc_stk; } else { amc_stk[sp] = nd_b[x]; }
                sp++;
                if sp > length(amc_stk) { add nd_a[x] to amc_stk; } else { amc_stk[sp] = nd_a[x]; }
            } elif k == K.Pow or k == K.Sqrt or k == K.Exp or k == K.Ln or k == K.Log or k == K.Abs or k == K.Sgn or (k >= K.Sin and k <= K.Atan) or k == K.Unknown or k == K.Approx {
                sp++;
                if sp > length(amc_stk) { add nd_a[x] to amc_stk; } else { amc_stk[sp] = nd_a[x]; }
            } elif k == K.Psi {
                sp++;
                if sp > length(amc_stk) { add nd_b[x] to amc_stk; } else { amc_stk[sp] = nd_b[x]; }
                sp++;
                if sp > length(amc_stk) { add nd_a[x] to amc_stk; } else { amc_stk[sp] = nd_a[x]; }
            }
        }
    }
    return false;
}

proc mk_cmp_node a, b, op {
    local id = new_node(K.Cmp, $a, $b, $op, 1, "");
    if id != 0 {
        nd_sig[id] = "C" & $op & "(" & nd_sig[$a] & "," & nd_sig[$b] & ")";
        nd_deg[id] = 0;
    }
    mk_cmp_node = id;
}

func cmp_is_atom(id) {
    if $id == 0 { return false; }
    local k = nd_kind[$id];
    return k == K.Num or k == K.Float or is_big($id) or k == K.BigFloat or k == K.Inf or k == K.Pi or k == K.E or k == K.EulerGamma or k == K.I or k == K.Bool or k == K.Nil;
}

proc cmp_float_to_rat id {
    cmp_rok = false;
    cmp_rn = "0";
    cmp_rd = "1";
    if $id == 0 { return 0; }
    local k = nd_kind[$id];
    if k == K.Float and is_finite_num(nd_num[$id]) {
        ap_float_to_frac nd_num[$id];
        if length(ap_fn_str) <= 450 and length(ap_fd_str) <= 450 {
            cmp_rn = ap_fn_str;
            cmp_rd = ap_fd_str;
            cmp_rok = true;
        }
    } elif k == K.BigFloat {
        bf_parts $id, 1;
        if is_safe_int_str(bf_es1) {
            local exi = bf_es1 + 0;
            if abs(exi) <= 400 and is_finite_num(bf_m1) {
                ap_float_to_frac bf_m1;
                local sh = exi - (length(ap_fd_str) - 1);
                if sh >= 0 {
                    cmp_rn = bi_norm(ap_fn_str & fmt_zeros(sh));
                    cmp_rd = "1";
                } else {
                    cmp_rn = bi_norm(ap_fn_str);
                    cmp_rd = "1" & fmt_zeros(0 - sh);
                }
                cmp_rok = true;
            }
        }
    }
}

func cmp_eval_ord(op, ord) {
    if $op == 0 { if $ord < 0 { return 1; } return 0; }
    if $op == 1 { if $ord > 0 { return 1; } return 0; }
    if $op == 2 or $op == 7 { if $ord == 0 { return 1; } return 0; }
    if $op == 3 { if $ord <= 0 { return 1; } return 0; }
    if $op == 4 { if $ord >= 0 { return 1; } return 0; }
    if $op == 5 { if $ord != 0 { return 1; } return 0; }
    return 0;
}

proc mk_cmp a, b, op {
    if $a == 0 or $b == 0 or err != "" {
        mk_cmp = 0;
    } elif $op == 7 {
        mk_cmp_node $a, $b, 7;
        mk_cmp = mk_cmp_node;
    } elif $op == 6 {
        if (nd_kind[$a] == K.Bool and nd_num[$a] == 0) or (nd_kind[$b] == K.Bool and nd_num[$b] == 0) {
            mk_bool 0;
            mk_cmp = mk_bool;
        } elif nd_kind[$a] == K.Bool and nd_num[$a] == 1 {
            mk_cmp = $b;
        } elif nd_kind[$b] == K.Bool and nd_num[$b] == 1 {
            mk_cmp = $a;
        } else {
            mk_cmp_node $a, $b, 6;
            mk_cmp = mk_cmp_node;
        }
    } elif nd_kind[$a] == K.UN or nd_kind[$b] == K.UN or is_container($a) or is_container($b) or arena_may_be_complex($a) or arena_may_be_complex($b) {
        if ($op == 2 or $op == 5) and nd_kind[$a] != K.UN and nd_kind[$b] != K.UN and nd_sig[$a] == nd_sig[$b] {
            if $op == 2 { mk_bool 1; } else { mk_bool 0; }
            mk_cmp = mk_bool;
        } else {
            mk_cmp_node $a, $b, $op;
            mk_cmp = mk_cmp_node;
        }
    } elif nd_kind[$a] == K.Bool or nd_kind[$b] == K.Bool or nd_kind[$a] == K.Nil or nd_kind[$b] == K.Nil {
        if ($op == 2 or $op == 5) and nd_kind[$a] == nd_kind[$b] {
            local eqv = 0;
            if nd_kind[$a] == K.Nil or nd_num[$a] == nd_num[$b] { eqv = 1; }
            if $op == 5 { eqv = 1 - eqv; }
            mk_bool eqv;
            mk_cmp = mk_bool;
        } elif ($op == 2 or $op == 5) and cmp_is_atom($a) and cmp_is_atom($b) {
            if $op == 5 { mk_bool 1; } else { mk_bool 0; }
            mk_cmp = mk_bool;
        } else {
            mk_cmp_node $a, $b, $op;
            mk_cmp = mk_cmp_node;
        }
    } elif nd_kind[$a] == K.Inf or nd_kind[$b] == K.Inf {
        if nd_kind[$a] == K.Inf and nd_kind[$b] == K.Inf {
            local sa = nd_num[$a];
            local sb = nd_num[$b];
            local ord0 = 0;
            if sa < sb { ord0 = -1; } elif sa > sb { ord0 = 1; }
            mk_bool cmp_eval_ord($op, ord0);
            mk_cmp = mk_bool;
        } else {
            local other = $b;
            local si = 1;
            if nd_kind[$a] == K.Inf {
                si = nd_num[$a];
                other = $b;
            } else {
                si = 0 - nd_num[$b];
                other = $a;
            }
            local fin_ok = false;
            cmp_rat_extract other;
            if cmp_rok or nd_kind[other] == K.BigFloat {
                fin_ok = true;
            } else {
                eval_expr other;
                if err == "" and is_finite_num(eval_expr) {
                    fin_ok = true;
                } elif err == "数值结果不是有限数" {
                    err = "";
                    ap_bf_eval other;
                    if err == "" and ap_bf_eval != 0 {
                        fin_ok = true;
                    } else {
                        err = "";
                    }
                } else {
                    err = "";
                }
            }
            if fin_ok {
                local ord1 = 1;
                if si < 0 { ord1 = -1; }
                mk_bool cmp_eval_ord($op, ord1);
                mk_cmp = mk_bool;
            } else {
                mk_cmp_node $a, $b, $op;
                mk_cmp = mk_cmp_node;
            }
        }
    } else {
        cmp_rat_extract $a;
        local ok_a = cmp_rok;
        local an = cmp_rn;
        local ad = cmp_rd;
        cmp_rat_extract $b;
        local ok_b = cmp_rok;
        local bn = cmp_rn;
        local bd = cmp_rd;
        if ok_a and not ok_b and (nd_kind[$b] == K.Float or nd_kind[$b] == K.BigFloat) {
            cmp_float_to_rat $b;
            ok_b = cmp_rok;
            bn = cmp_rn;
            bd = cmp_rd;
        } elif ok_b and not ok_a and (nd_kind[$a] == K.Float or nd_kind[$a] == K.BigFloat) {
            cmp_float_to_rat $a;
            ok_a = cmp_rok;
            an = cmp_rn;
            ad = cmp_rd;
        }
        if ok_a and ok_b {
            bi_mul_str an, bd;
            local p1 = bi_mul_str;
            bi_mul_str bn, ad;
            local p2 = bi_mul_str;
            local c = cmp_bi_signed(p1, p2);
            mk_bool cmp_eval_ord($op, c);
            mk_cmp = mk_bool;
        } elif nd_sig[$a] == nd_sig[$b] {
            mk_bool cmp_eval_ord($op, 0);
            mk_cmp = mk_bool;
        } else {
            local decided = false;
            local res = 0;
            mk_neg $b;
            local nb = mk_neg;
            local diff = 0;
            if err == "" and nb != 0 {
                mk_add $a, nb;
                diff = mk_add;
            }
            if err != "" or diff == 0 {
                err = "";
            } else {
                if rs_active == 0 {
                    rules_simplify diff;
                    if err == "" and rules_simplify != 0 {
                        diff = rules_simplify;
                    } else {
                        err = "";
                    }
                }
                if is_zero(diff) and not (arena_has_float($a) and not arena_has_float($b)) and not (arena_has_float($b) and not arena_has_float($a)) {
                    decided = true;
                    res = cmp_eval_ord($op, 0);
                } elif nd_kind[diff] == K.BigFloat and nd_num[diff] != 0 {
                    decided = true;
                    if nd_num[diff] > 0 { res = cmp_eval_ord($op, 1); } else { res = cmp_eval_ord($op, -1); }
                } elif is_big(diff) {
                    decided = true;
                    local c = cmp_bi_signed(nd_txt[diff], "0");
                    res = cmp_eval_ord($op, c);
                } else {
                    local cs = cx_real_sign(diff);
                    if err != "" { err = ""; cs = 4; }
                    if cs == 1 or cs == -1 or cs == 0 {
                        decided = true;
                        res = cmp_eval_ord($op, cs);
                    } else {
                        ev_strict_underflow = true;
                        eval_expr diff;
                        ev_strict_underflow = false;
                        if err == "数值结果不是有限数" {
                            err = "";
                            ap_bf_eval $a;
                            local bfa = ap_bf_eval;
                            local bfb = 0;
                            if err == "" and bfa != 0 {
                                ap_bf_eval $b;
                                bfb = ap_bf_eval;
                            }
                            if err == "" and bfa != 0 and bfb != 0 and nd_kind[bfa] == K.BigFloat and nd_kind[bfb] == K.BigFloat and is_finite_num(nd_num[bfa]) and is_finite_num(nd_num[bfb]) {
                                local ma = nd_num[bfa];
                                local mb = nd_num[bfb];
                                local ord = 0;
                                if ma > 0 and mb <= 0 { ord = 1; }
                                elif ma < 0 and mb >= 0 { ord = -1; }
                                elif ma == 0 and mb < 0 { ord = 1; }
                                elif ma == 0 and mb > 0 { ord = -1; }
                                elif ma != 0 and mb != 0 {
                                    local ea = bf_txt_exp_str(nd_txt[bfa]);
                                    local eb = bf_txt_exp_str(nd_txt[bfb]);
                                    local ec = cmp_bi_signed(ea, eb);
                                    if ec != 0 {
                                        if ma > 0 { ord = ec; } else { ord = 0 - ec; }
                                    } elif abs(ma - mb) > 0.0000000001 * (abs(ma) + abs(mb)) {
                                        if ma > mb { ord = 1; } else { ord = -1; }
                                    }
                                }
                                if ord != 0 {
                                    decided = true;
                                    res = cmp_eval_ord($op, ord);
                                }
                            } else {
                                err = "";
                            }
                        } else {
                            err = "";
                        }
                    }
                }
            }
            if decided {
                mk_bool res;
                mk_cmp = mk_bool;
            } else {
                mk_cmp_node $a, $b, $op;
                mk_cmp = mk_cmp_node;
            }
        }
    }
}

proc mk_inf sign {
    mk_inf = new_node(K.Inf, 0, 0, $sign, 1, "");
    if mk_inf != 0 {
        if $sign < 0 { nd_sig[mk_inf] = "INF-"; } else { nd_sig[mk_inf] = "INF+"; }
        nd_deg[mk_inf] = 0;
    }
}

proc mk_genfunc name, ch {
    local nm = norm_ident($name);
    if is_known_specfunc(nm) {
        specfunc_make nm, $ch;
        mk_genfunc = specfunc_make;
    } else {
        mk_genfunc = new_node(K.Unknown, $ch, 0, 0, 1, nm);
        if mk_genfunc != 0 {
            nd_sig[mk_genfunc] = "G" & nm & "(" & nd_sig[$ch] & ")";
            nd_deg[mk_genfunc] = 1;
        }
    }
}

func is_container(id) {
    return $id != 0 and (nd_kind[$id] == K.Vec or nd_kind[$id] == K.List);
}

func container_count(id) {
    if not is_container($id) { return 0; }
    return nd_den[$id];
}

func container_item(id, i) {
    if not is_container($id) or $i < 1 or $i > nd_den[$id] { return 0; }
    return ct_elems[nd_num[$id] + $i - 1];
}

func is_matrix(id) {
    if $id == 0 or nd_kind[$id] != K.Vec or nd_den[$id] == 0 { return false; }
    local first = ct_elems[nd_num[$id]];
    if first == 0 or nd_kind[first] != K.Vec { return false; }
    local cols = nd_den[first];
    if cols <= 0 { return false; }
    local i = 2;
    until i > nd_den[$id] {
        local e = ct_elems[nd_num[$id] + i - 1];
        if e == 0 or nd_kind[e] != K.Vec or nd_den[e] != cols { return false; }
        i++;
    }
    return true;
}

var ct_kind = 0;
var ct_start = 1;
var ct_count = 0;

func container_index(id, idx) {
    if not is_container($id) {
        set_err "对象不可索引";
        return 0;
    }
    local ix = $idx;
    if not is_int_node(ix) and is_bigfrac(ix) {
        normalize_big_fraction ix;
        if normalize_big_fraction != 0 and err == "" {
            ix = normalize_big_fraction;
        }
    }
    if not is_int_node(ix) {
        set_err "索引必须是整数";
        return 0;
    }
    local k = 0;
    if nd_kind[ix] == K.Num {
        k = nd_num[ix];
    } else {
        local t = bi_norm(nd_txt[ix]);
        if length(t) > 15 or t[1] == "-" {
            set_err "索引越界";
            return 0;
        }
        k = t + 0;
    }
    if k < 1 or k > nd_den[$id] {
        set_err "索引越界";
        return 0;
    }
    return ct_elems[nd_num[$id] + k - 1];
}

proc mk_container {
    mk_container = new_node(ct_kind, 0, 0, ct_start, ct_count, "");
    if mk_container != 0 {
        local s = "";
        if ct_kind == K.Vec { s = "V["; } else { s = "L{"; }
        local i = 1;
        until i > ct_count {
            if i > 1 { s &= ","; }
            s &= nd_sig[ct_elems[ct_start + i - 1]];
            i++;
        }
        if ct_kind == K.Vec { s &= "]"; } else { s &= "}"; }
        nd_sig[mk_container] = s;
        nd_deg[mk_container] = 0;
    }
}

list ctb_kind;
list ctb_data;
list ctb_idx;
var ctb_depth = 0;
var ctb_out = 0;

proc ctb_begin kind {
    ctb_depth++;
    if ctb_depth > length(ctb_kind) {
        add $kind to ctb_kind;
        add "" to ctb_data;
        add 1 to ctb_idx;
    } else {
        ctb_kind[ctb_depth] = $kind;
        ctb_data[ctb_depth] = "";
        ctb_idx[ctb_depth] = 1;
    }
}

proc ctb_add id {
    if $id == 0 {
        set_err "容器元素无效";
    } else {
        ctb_data[ctb_depth] &= $id & ",";
    }
}

proc ctb_end {
    ct_kind = ctb_kind[ctb_depth];
    ct_start = length(ct_elems) + 1;
    ct_count = 0;
    local data = ctb_data[ctb_depth];
    local p = 1;
    local n = 0;
    until p > length(data) {
        local c = data[p];
        if c == "," {
            add n to ct_elems;
            ct_count++;
            n = 0;
        } else {
            n = n * 10 + digit_value(c);
        }
        p++;
    }
    mk_container;
    ctb_out = mk_container;
    ctb_depth--;
}

proc ctb_begin_any id {
    ctb_begin nd_kind[$id];
}

proc mk_undef {
    mk_undef = new_node(K.UN, 0, 0, 0, 1, "");
    if mk_undef != 0 {
        nd_sig[mk_undef] = "UNDEF";
        nd_deg[mk_undef] = 0;
    }
}

proc mk_var name {
    local nm = norm_ident($name);
    if is_bound_var(nm) {
        mk_var = new_node(K.Var, 0, 0, 0, 1, nm);
        if mk_var != 0 {
            nd_sig[mk_var] = "V" & nm;
            nd_deg[mk_var] = 1;
        }
    } elif nm == "undef" {
        mk_undef;
        mk_var = mk_undef;
    } elif nm == "oo" or nm == "inf" or nm == "infinity" {
        mk_inf 1;
        mk_var = mk_inf;
    } elif nm == "true" {
        mk_bool 1;
        mk_var = mk_bool;
    } elif nm == "false" {
        mk_bool 0;
        mk_var = mk_bool;
    } elif nm == "nil" {
        mk_nil;
        mk_var = mk_nil;
    } elif nm == "i" {
        # The imaginary unit is a first-class atom.  Keeping it out of the
        # ordinary variable namespace means solve/factor never mistake it for
        # an unknown, while still letting every existing tree walker see it.
        mk_var = new_node(K.I, 0, 0, 0, 1, "");
        if mk_var != 0 {
            nd_sig[mk_var] = "I";
            nd_deg[mk_var] = 0;
        }
    } elif nm == "pi" {
        mk_var = new_node(K.Pi, 0, 0, 0, 1, "");
        if mk_var != 0 {
            nd_sig[mk_var] = "PI";
        }
    } elif nm == "e" {
        mk_var = new_node(K.E, 0, 0, 0, 1, "");
        if mk_var != 0 {
            nd_sig[mk_var] = "E";
        }
    } elif nm == "euler_gamma" or nm == "eulergamma" {
        mk_var = new_node(K.EulerGamma, 0, 0, 0, 1, "");
        if mk_var != 0 {
            nd_sig[mk_var] = "EULERGAMMA";
            nd_deg[mk_var] = 0;
        }
    } else {
        mk_var = new_node(K.Var, 0, 0, 0, 1, nm);
        if mk_var != 0 {
            nd_sig[mk_var] = "V" & nm;
            nd_deg[mk_var] = 1;
        }
    }
}

proc new_func_raw kind, ch {
    new_func_raw = new_node($kind, $ch, 0, 0, 1, "");
    if new_func_raw != 0 {
        nd_sig[new_func_raw] = "F" & $kind & "(" & nd_sig[$ch] & ")";
        nd_deg[new_func_raw] = 1;
    }
}

var lp_base = 0;
var lp_exp = 0;
var lp_ok = false;

proc log_power_parts ex {
    lp_ok = false;
    lp_base = 0;
    lp_exp = 0;
    if nd_kind[$ex] == K.Ln {
        lp_base = nd_a[$ex];
        mk_num 1, 1;
        lp_exp = mk_num;
        lp_ok = true;
    } elif nd_kind[$ex] == K.Mul {
        local a = nd_a[$ex];
        local b = nd_b[$ex];
        if nd_kind[a] == K.Ln and nd_kind[b] != K.Ln {
            lp_base = nd_a[a];
            lp_exp = b;
            lp_ok = true;
        } elif nd_kind[b] == K.Ln and nd_kind[a] != K.Ln {
            lp_base = nd_a[b];
            lp_exp = a;
            lp_ok = true;
        }
    }
}

list cn_stk;
var cn_sp = 0;

proc cont_norm_sq c {
    delete cn_stk;
    cn_sp = 0;
    cn_sp++; add $c to cn_stk;
    mk_num 0, 1;
    local sum = mk_num;
    until cn_sp == 0 or err != "" {
        local x = cn_stk[cn_sp];
        cn_sp--;
        if is_container(x) {
            local i = nd_den[x];
            until i < 1 {
                cn_sp++;
                if cn_sp > length(cn_stk) { add ct_elems[nd_num[x] + i - 1] to cn_stk; }
                else { cn_stk[cn_sp] = ct_elems[nd_num[x] + i - 1]; }
                i--;
            }
        } else {
            mk_func K.Abs, x;
            if err == "" and mk_func != 0 {
                local ax = cx_normalize(mk_func);
                if err == "" and ax != 0 {
                    mk_pow ax, 2;
                    local p2 = mk_pow;
                    if err == "" and p2 != 0 {
                        mk_add sum, p2;
                        sum = mk_add;
                    }
                }
            }
        }
    }
    if err != "" { cont_norm_sq = 0; } else { cont_norm_sq = sum; }
}

proc cont_norm c {
    cont_norm_sq $c;
    if err != "" or cont_norm_sq == 0 {
        cont_norm = 0;
    } else {
        mk_func K.Sqrt, cont_norm_sq;
        cont_norm = mk_func;
    }
}

proc cont_unitv c {
    cont_norm $c;
    local nv = cont_norm;
    if err != "" or nv == 0 {
        cont_unitv = 0;
    } elif is_zero(nv) {
        set_err "零向量没有单位向量";
        cont_unitv = 0;
    } else {
        mk_pow nv, -1;
        local inv = mk_pow;
        if err != "" or inv == 0 {
            cont_unitv = 0;
        } else {
            ctb_begin nd_kind[$c];
            until ctb_idx[ctb_depth] > nd_den[$c] or err != "" {
                mk_mul ct_elems[nd_num[$c] + ctb_idx[ctb_depth] - 1], inv;
                ctb_add mk_mul;
                ctb_idx[ctb_depth]++;
            }
            if err != "" {
                ctb_depth--;
                cont_unitv = 0;
            } else {
                ctb_end;
                cont_unitv = ctb_out;
            }
        }
    }
}

proc cont_map_func kind, c {
    ctb_begin nd_kind[$c];
    until ctb_idx[ctb_depth] > nd_den[$c] or err != "" {
        local x = ct_elems[nd_num[$c] + ctb_idx[ctb_depth] - 1];
        if is_container(x) {
            cont_map_func $kind, x;
            ctb_add cont_map_func;
        } else {
            mk_func $kind, x;
            local r = mk_func;
            if err == "" and r != 0 {
                rules_simplify r;
                if err == "" and rules_simplify != 0 { r = rules_simplify; }
            }
            ctb_add r;
        }
        ctb_idx[ctb_depth]++;
    }
    if err != "" {
        ctb_depth--;
        cont_map_func = 0;
    } else {
        ctb_end;
        cont_map_func = ctb_out;
    }
}

proc mk_func kind, ch {
    if $ch == 0 {
        mk_func = 0;
    } elif nd_kind[$ch] == K.UN {
        mk_undef;
        mk_func = mk_undef;
    } elif nd_kind[$ch] == K.Nil and $kind == K.Length {
        mk_num 0, 1;
        mk_func = mk_num;
    } elif nd_kind[$ch] == K.Bool or nd_kind[$ch] == K.Nil {
        local cc = num_coerce($ch);
        mk_func $kind, cc;
    } elif is_container($ch) {
        if $kind == K.Length {
            mk_num nd_den[$ch], 1;
            mk_func = mk_num;
        } elif $kind == K.UnitV {
            cont_unitv $ch;
            mk_func = cont_unitv;
        } elif $kind == K.Abs {
            cont_norm $ch;
            mk_func = cont_norm;
        } elif $kind == K.Approx {
            new_func_raw K.Approx, $ch;
            mk_func = new_func_raw;
        } elif $kind == K.Transpose {
            cont_transpose $ch;
            mk_func = cont_transpose;
        } elif $kind == K.Det {
            cont_det $ch;
            mk_func = cont_det;
        } else {
            cont_map_func $kind, $ch;
            mk_func = cont_map_func;
        }
    } elif $kind == K.Sgn and nd_kind[$ch] == K.Inf {
        if nd_num[$ch] < 0 { mk_num -1, 1; } else { mk_num 1, 1; }
        mk_func = mk_num;
    } elif nd_kind[$ch] == K.Inf {
        local sg = nd_num[$ch];
        if $kind == K.Abs {
            mk_inf 1;
            mk_func = mk_inf;
        } elif $kind == K.Exp {
            if sg < 0 { mk_num 0, 1; mk_func = mk_num; }
            else { mk_inf 1; mk_func = mk_inf; }
        } elif $kind == K.Ln or $kind == K.Log or $kind == K.Sqrt {
            if sg < 0 { mk_undef; mk_func = mk_undef; }
            else { mk_inf 1; mk_func = mk_inf; }
        } elif $kind == K.Atan {
            mk_var "pi";
            local pv = mk_var;
            mk_num 1, 2;
            local half = mk_num;
            mk_mul pv, half;
            if sg < 0 { mk_neg mk_mul; mk_func = mk_neg; } else { mk_func = mk_mul; }
        } elif $kind == K.Sin or $kind == K.Cos or $kind == K.Tan or $kind == K.Asin or $kind == K.Acos {
            mk_undef;
            mk_func = mk_undef;
        } elif $kind == K.Length {
            set_err "length 需要列表或向量";
            mk_func = 0;
        } elif $kind == K.Transpose {
            set_err "transpose 需要矩阵";
            mk_func = 0;
        } elif $kind == K.Det {
            set_err "det 需要方阵";
            mk_func = 0;
        } elif $kind == K.UnitV {
            set_err "unitv 需要向量";
            mk_func = 0;
        } else {
            mk_func = $ch;
        }
    } elif $kind == K.Sgn {
        if nd_kind[$ch] == K.Inf {
            mk_inf nd_num[$ch];
            mk_func = mk_inf;
        } elif nd_kind[$ch] == K.Num or nd_kind[$ch] == K.Float or nd_kind[$ch] == K.BigFloat {
            if nd_num[$ch] > 0 { mk_num 1, 1; } elif nd_num[$ch] < 0 { mk_num -1, 1; } else { mk_num 0, 1; }
            mk_func = mk_num;
        } elif is_big($ch) {
            local bt = bi_norm(nd_txt[$ch]);
            if ("#" & bt) == "#0" { mk_num 0, 1; } elif length(bt) > 0 and bt[1] == "-" { mk_num -1, 1; } else { mk_num 1, 1; }
            mk_func = mk_num;
        } elif arena_may_be_complex($ch) {
            mk_genfunc "sgn", $ch;
            mk_func = mk_genfunc;
        } else {
            sign_of $ch;
            if sign_of == 1 { mk_num 1, 1; mk_func = mk_num; }
            elif sign_of == -1 { mk_num -1, 1; mk_func = mk_num; }
            elif sign_of == 0 { mk_num 0, 1; mk_func = mk_num; }
            else { mk_genfunc "sgn", $ch; mk_func = mk_genfunc; }
        }
    } elif $kind == K.Abs {
        # Pull a numeric factor out of Abs(c*u) = |c|*Abs(u).  This also
        # handles the common Abs(-x) -> Abs(x) case without relying on sign_of.
        if nd_kind[$ch] == K.Num {
            if nd_num[$ch] < 0 {
                mk_num 0 - nd_num[$ch], nd_den[$ch];
                mk_func = mk_num;
            } else {
                mk_func = $ch;
            }
        } elif nd_kind[$ch] == K.Float {
            if nd_num[$ch] < 0 {
                mk_func = new_float(0 - nd_num[$ch]);
            } else {
                mk_func = $ch;
            }
        } elif is_big($ch) {
            local bt = bi_norm(nd_txt[$ch]);
            if ("#" & bt) == "#0" {
                mk_num 0, 1;
                mk_func = mk_num;
            } elif length(bt) > 0 and bt[1] == "-" {
                mk_big substr(bt, 2, length(bt));
                mk_func = mk_big;
            } else {
                mk_func = $ch;
            }
        } elif nd_kind[$ch] == K.BigFloat {
            local bm = nd_num[$ch];
            local be = nd_den[$ch];
            if bm == 0 {
                mk_num 0, 1;
                mk_func = mk_num;
            } elif bm < 0 {
                local btxt = nd_txt[$ch];
                if length(btxt) > 1 and btxt[1] == "-" {
                    local ptxt = substr(btxt, 2, length(btxt));
                    local bid = new_node(K.BigFloat, 0, 0, 0 - bm, be, ptxt);
                    if bid != 0 {
                        nd_sig[bid] = "BF" & ptxt;
                        nd_deg[bid] = 0;
                    }
                    mk_func = bid;
                } else {
                    mk_bigfloat (fmt_dec(0 - bm) & "e" & big_exp_str(be));
                    mk_func = mk_bigfloat;
                }
            } else {
                mk_func = $ch;
            }
        } elif nd_kind[$ch] == K.I {
            mk_num 1, 1;
            mk_func = mk_num;
        } elif nd_kind[$ch] == K.Mul {
            local aa = nd_a[$ch];
            local bb = nd_b[$ch];
            if nd_kind[aa] == K.Num {
                local cc = nd_num[aa];
                if cc < 0 { cc = 0 - cc; }
                mk_num cc, nd_den[aa];
                local ac = mk_num;
                add ac to abs_ac_stk;
                mk_func K.Abs, bb;
                local ar = mk_func;
                ac = abs_ac_stk[length(abs_ac_stk)];
                delete abs_ac_stk[length(abs_ac_stk)];
                if is_one(ac) { mk_func = ar; } else { mk_mul ac, ar; mk_func = mk_mul; }
            } elif nd_kind[bb] == K.Num {
                local cc = nd_num[bb];
                if cc < 0 { cc = 0 - cc; }
                mk_num cc, nd_den[bb];
                local ac = mk_num;
                add ac to abs_ac_stk;
                mk_func K.Abs, aa;
                local ar = mk_func;
                ac = abs_ac_stk[length(abs_ac_stk)];
                delete abs_ac_stk[length(abs_ac_stk)];
                if is_one(ac) { mk_func = ar; } else { mk_mul ac, ar; mk_func = mk_mul; }
            } elif arena_may_be_complex($ch) {
                new_func_raw K.Abs, $ch;
                mk_func = new_func_raw;
            } else {
                sign_of $ch;
                if sign_of == 1 or sign_of == 2 { mk_func = $ch; }
                elif sign_of == -1 or sign_of == 3 { mk_neg $ch; mk_func = mk_neg; }
                elif sign_of == 0 { mk_num 0, 1; mk_func = mk_num; }
                else { new_func_raw K.Abs, $ch; mk_func = new_func_raw; }
            }
        } elif arena_may_be_complex($ch) {
            new_func_raw K.Abs, $ch;
            mk_func = new_func_raw;
        } else {
            sign_of $ch;
            if sign_of == 1 or sign_of == 2 { mk_func = $ch; }
            elif sign_of == -1 or sign_of == 3 { mk_neg $ch; mk_func = mk_neg; }
            elif sign_of == 0 { mk_num 0, 1; mk_func = mk_num; }
            else { new_func_raw K.Abs, $ch; mk_func = new_func_raw; }
        }
    } elif $kind == K.Ln and nd_kind[$ch] == K.E {
        mk_num 1, 1;
        mk_func = mk_num;
    } elif $kind == K.Ln and is_one($ch) {
        mk_num 0, 1;
        mk_func = mk_num;
    } elif $kind == K.Ln and is_zero($ch) {
        mk_undef;
        mk_func = mk_undef;
    } elif $kind == K.Ln and nd_kind[$ch] == K.PowE and nd_kind[nd_a[$ch]] == K.E {
        if not arena_may_be_complex(nd_b[$ch]) {
            mk_func = nd_b[$ch];
        } else {
            new_func_raw K.Ln, $ch;
            mk_func = new_func_raw;
        }
    } elif $kind == K.Exp and nd_kind[$ch] == K.Num and nd_num[$ch] == 0 {
        mk_num 1, 1;
        mk_func = mk_num;
    } elif $kind == K.Exp and nd_kind[$ch] == K.Num and nd_num[$ch] == 1 and nd_den[$ch] == 1 {
        mk_var "e";
        mk_func = mk_var;
    } elif $kind == K.Exp and nd_kind[$ch] == K.Ln {
        mk_func = nd_a[$ch];
    } elif $kind == K.Exp {
        log_power_parts $ch;
        if lp_ok {
            mk_pow_expr lp_base, lp_exp;
            mk_func = mk_pow_expr;
        } else {
            new_func_raw K.Exp, $ch;
            mk_func = new_func_raw;
            # Keep exp(u) internally, but give it the same structural
            # signature as e^u so simplify combines exp(x) and e^x.
            if mk_func != 0 {
                nd_sig[mk_func] = "Q(E," & nd_sig[$ch] & ")";
                nd_deg[mk_func] = 0;
            }
        }
    } elif $kind == K.Sqrt and nd_kind[$ch] == K.Num {
        local n = nd_num[$ch];
        local d = nd_den[$ch];
        if n == 0 {
            mk_num 0, 1;
            mk_func = mk_num;
        } elif n < 0 {
            new_func_raw K.Sqrt, $ch;
            mk_func = new_func_raw;
        } elif n == 1 and d == 1 {
            mk_num 1, 1;
            mk_func = mk_num;
        } elif n > MAX_SQRT or d > MAX_SQRT {
            new_func_raw K.Sqrt, $ch;
            mk_func = new_func_raw;
        } else {
            local kn = 1;
            local rn = n;
            if n >= 4 {
                local k = floor(sqrt(n));
                until k < 2 or n % (k * k) == 0 {
                    k--;
                }
                if k >= 2 {
                    kn = k;
                    rn = n / (k * k);
                }
            }
            local kd = 1;
            local rd = d;
            if d >= 4 {
                local q = floor(sqrt(d));
                until q < 2 or d % (q * q) == 0 {
                    q--;
                }
                if q >= 2 {
                    kd = q;
                    rd = d / (q * q);
                }
            }
            # Rationalize the denominator: sqrt(rn/rd) = sqrt(rn*rd)/rd.
            if rd > 1 {
                rn = rn * rd;
                kd = kd * rd;
                rd = 1;
            }
            if kn == 1 and kd == 1 {
                new_func_raw K.Sqrt, $ch;
                mk_func = new_func_raw;
            } elif rn == 1 and rd == 1 {
                mk_num kn, kd;
                mk_func = mk_num;
            } else {
                mk_num rn, rd;
                local inner = mk_num;
                new_func_raw K.Sqrt, inner;
                local rad = new_func_raw;
                mk_num kn, kd;
                local coef = mk_num;
                if is_one(coef) {
                    mk_func = rad;
                } else {
                    mk_mul coef, rad;
                    mk_func = mk_mul;
                }
            }
        }
    } elif $kind == K.Sqrt and nd_kind[$ch] == K.Sqrt {
        local inner = nd_a[$ch];
        mk_num 1, 4;
        mk_pow_expr inner, mk_num;
        mk_func = mk_pow_expr;
    } elif $kind == K.Sqrt and (nd_kind[$ch] == K.Pow or nd_kind[$ch] == K.PowE) {
        sqrt_factor $ch;
        mk_func = sqrt_factor;
    } elif $kind == K.Sqrt and (is_bigfrac($ch) or is_big($ch)) {
        local bf = "";
        if is_big($ch) {
            bf = nd_txt[$ch];
        } else {
            bigfrac_text $ch;
            bf = bigfrac_text;
        }
        local sl = find_char(bf, "/");
        if sl > 0 {
            local nn = substr(bf, 1, sl - 1);
            local dd = substr(bf, sl + 1, length(bf));
            if length(nn) > 0 and nn[1] == "-" {
                new_func_raw K.Sqrt, $ch;
                mk_func = new_func_raw;
            } else {
                bi_mul_str nn, dd;
                mk_big bi_mul_str;
                local sn_node = mk_big;
                new_func_raw K.Sqrt, sn_node;
                local rad = new_func_raw;
                mk_big dd;
                local dn_node = mk_big;
                mk_pow dn_node, -1;
                local inv = mk_pow;
                mk_mul rad, inv;
                mk_func = mk_mul;
            }
        } else {
            if length(bf) > 0 and bf[1] == "-" {
                new_func_raw K.Sqrt, $ch;
                mk_func = new_func_raw;
            } else {
                bi_root_str bf, 2;
                if length(bi_root_str) > 0 {
                    mk_big bi_root_str;
                    mk_func = mk_big;
                } else {
                    mk_big bf;
                    new_func_raw K.Sqrt, mk_big;
                    mk_func = new_func_raw;
                }
            }
        }
    } elif $kind == K.Sqrt and nd_kind[$ch] == K.Mul {
        sqrt_product $ch;
        mk_func = sqrt_product;
    } elif $kind == K.Sqrt and nd_kind[$ch] == K.Add {
        sqrt_sum_sqfactor $ch;
        mk_func = sqrt_sum_sqfactor;
    } elif $kind == K.Length {
        set_err "length 需要列表或向量";
        mk_func = 0;
    } elif ($kind == K.Transpose or $kind == K.Det or $kind == K.UnitV) and cmp_is_atom($ch) {
        if $kind == K.Transpose { set_err "transpose 需要矩阵"; }
        elif $kind == K.Det { set_err "det 需要方阵"; }
        else { set_err "unitv 需要向量"; }
        mk_func = 0;
    } else {
        new_func_raw $kind, $ch;
        mk_func = new_func_raw;
    }
}

list sq_facs;
list sq_stk;
list sq_rem_facs;
var sq_sp = 0;

# Extract largest integer square factor k^2 > 1 dividing all integer-coeff terms
# of a K.Add radicand, e.g. sqrt(-4*a^2 + 8) -> 2*sqrt(-a^2 + 2).
proc sqrt_sum_sqfactor s {
    delete sq_facs;
    delete sq_stk;
    local sp = 1;
    add $s to sq_stk;
    local ok = true;
    until sp == 0 or not ok {
        local cur = sq_stk[sp];
        sp--;
        if nd_kind[cur] == K.Add {
            sp++;
            if sp > length(sq_stk) { add nd_b[cur] to sq_stk; } else { sq_stk[sp] = nd_b[cur]; }
            sp++;
            if sp > length(sq_stk) { add nd_a[cur] to sq_stk; } else { sq_stk[sp] = nd_a[cur]; }
        } else {
            add cur to sq_facs;
            if length(sq_facs) > 24 { ok = false; }
        }
    }
    local g = 0;
    local i = 1;
    until i > length(sq_facs) or not ok or g == 1 {
        local t = sq_facs[i];
        local c = 1;
        if nd_kind[t] == K.Num and nd_den[t] == 1 {
            c = abs(nd_num[t]);
        } elif nd_kind[t] == K.Mul and nd_kind[nd_a[t]] == K.Num and nd_den[nd_a[t]] == 1 {
            c = abs(nd_num[nd_a[t]]);
        } else {
            c = 1;
        }
        if c == 0 {
            ok = false;
        } elif g == 0 {
            g = c;
        } else {
            g = gcd_i(g, c);
        }
        i++;
    }
    local k = 1;
    if ok and g >= 4 and g <= 1000000 {
        local rem = g;
        local d = 2;
        until d * d > rem {
            local d2 = d * d;
            until rem % d2 != 0 {
                rem = rem / d2;
                k = k * d;
            }
            if d == 2 { d = 3; } else { d = d + 2; }
        }
    }
    if k >= 2 {
        local k2 = k * k;
        local acc = 0;
        i = 1;
        until i > length(sq_facs) {
            local t2 = sq_facs[i];
            local nt = 0;
            if nd_kind[t2] == K.Num {
                mk_num (nd_num[t2] / k2), 1;
                nt = mk_num;
            } else {
                local q = nd_num[nd_a[t2]] / k2;
                if q == 1 {
                    nt = nd_b[t2];
                } elif q == -1 {
                    mk_neg nd_b[t2];
                    nt = mk_neg;
                } else {
                    mk_num q, 1;
                    mk_mul mk_num, nd_b[t2];
                    nt = mk_mul;
                }
            }
            if acc == 0 { acc = nt; }
            else { mk_add acc, nt; acc = mk_add; }
            i++;
        }
        new_func_raw K.Sqrt, acc;
        local sq = new_func_raw;
        mk_num k, 1;
        mk_mul mk_num, sq;
        sqrt_sum_sqfactor = mk_mul;
    } else {
        new_func_raw K.Sqrt, $s;
        sqrt_sum_sqfactor = new_func_raw;
    }
}

proc sqrt_factor f {
    local k = nd_kind[$f];
    if k == K.Pow {
        local e = nd_num[$f];
        if e % 2 == 0 and not arena_may_be_complex(nd_a[$f]) {
            mk_func K.Abs, nd_a[$f];
            local ab = mk_func;
            mk_pow ab, e / 2;
            sqrt_factor = mk_pow;
        } else {
            new_func_raw K.Sqrt, $f;
            sqrt_factor = new_func_raw;
        }
    } elif k == K.PowE {
        local en = nd_b[$f];
        local base = nd_a[$f];
        if nd_kind[en] == K.Num and nd_num[en] % 2 == 0 and not arena_may_be_complex(base) {
            if nd_den[en] == 1 {
                mk_func K.Abs, base;
                local ab = mk_func;
                mk_pow ab, nd_num[en] / 2;
                sqrt_factor = mk_pow;
            } else {
                sign_of base;
                if sign_of == 1 or sign_of == 2 {
                    mk_num nd_num[en] / 2, nd_den[en];
                    mk_pow_expr base, mk_num;
                    sqrt_factor = mk_pow_expr;
                } else {
                    new_func_raw K.Sqrt, $f;
                    sqrt_factor = new_func_raw;
                }
            }
        } else {
            new_func_raw K.Sqrt, $f;
            sqrt_factor = new_func_raw;
        }
    } elif k == K.Sqrt {
        local inner = nd_a[$f];
        mk_num 1, 4;
        mk_pow_expr inner, mk_num;
        sqrt_factor = mk_pow_expr;
    } else {
        new_func_raw K.Sqrt, $f;
        sqrt_factor = new_func_raw;
    }
}

proc sqrt_product ch {
    delete sq_facs;
    delete sq_stk;
    delete sq_rem_facs;
    sq_sp = 0;
    sq_sp++; add $ch to sq_stk;
    until sq_sp == 0 {
        local x = sq_stk[sq_sp];
        sq_sp--;
        if nd_kind[x] == K.Mul {
            sq_sp++;
            if sq_sp > length(sq_stk) { add nd_b[x] to sq_stk; } else { sq_stk[sq_sp] = nd_b[x]; }
            sq_sp++;
            if sq_sp > length(sq_stk) { add nd_a[x] to sq_stk; } else { sq_stk[sq_sp] = nd_a[x]; }
        } else {
            add x to sq_facs;
        }
    }
    local out = 0;
    local i = 1;
    until i > length(sq_facs) or err != "" {
        local f = sq_facs[i];
        local fk = nd_kind[f];
        if fk == K.Num and nd_num[f] >= 0 {
            mk_func K.Sqrt, f;
            local r = mk_func;
            if out == 0 { out = r; } else { mk_mul out, r; out = mk_mul; }
        } elif fk == K.Pow and nd_num[f] % 2 == 0 and not arena_may_be_complex(nd_a[f]) {
            sqrt_factor f;
            local r = sqrt_factor;
            if out == 0 { out = r; } else { mk_mul out, r; out = mk_mul; }
        } elif fk == K.PowE and nd_kind[nd_b[f]] == K.Num and nd_num[nd_b[f]] % 2 == 0 and not arena_may_be_complex(nd_a[f]) {
            sign_of nd_a[f];
            if sign_of == 1 or sign_of == 2 {
                sqrt_factor f;
                local r = sqrt_factor;
                if out == 0 { out = r; } else { mk_mul out, r; out = mk_mul; }
            } else {
                add f to sq_rem_facs;
            }
        } else {
            add f to sq_rem_facs;
        }
        i++;
    }
    if err != "" {
        sqrt_product = 0;
    } else {
        if length(sq_rem_facs) > 0 {
            local rem = 0;
            if out == 0 {
                new_func_raw K.Sqrt, $ch;
                rem = new_func_raw;
            } else {
                local prod = sq_rem_facs[1];
                local j = 2;
                until j > length(sq_rem_facs) or err != "" {
                    mk_mul prod, sq_rem_facs[j];
                    prod = mk_mul;
                    j++;
                }
                if err != "" {
                    rem = 0;
                } elif nd_kind[prod] == K.Sqrt or nd_kind[prod] == K.Pow or nd_kind[prod] == K.PowE {
                    sqrt_factor prod;
                    rem = sqrt_factor;
                } elif nd_kind[prod] == K.Num {
                    mk_func K.Sqrt, prod;
                    rem = mk_func;
                } else {
                    new_func_raw K.Sqrt, prod;
                    rem = new_func_raw;
                }
            }
            if rem == 0 or err != "" {
                out = 0;
            } elif out == 0 {
                out = rem;
            } else {
                mk_mul out, rem;
                out = mk_mul;
            }
        }
        if err != "" { sqrt_product = 0; }
        elif out == 0 { mk_num 1, 1; sqrt_product = mk_num; }
        else { sqrt_product = out; }
    }
}

func is_int_node(id) {
    return $id != 0 and ((nd_kind[$id] == K.Num and nd_den[$id] == 1) or is_big($id));
}

func int_text(id) {
    if is_big($id) { return nd_txt[$id]; }
    return nd_num[$id];
}

func is_big_digits(t) {
    local len = length($t);
    if len == 0 { return false; }
    local i = 1;
    if $t[1] == "-" {
        if len < 2 { return false; }
        i = 2;
    }
    until i > len {
        if not is_digit_char($t[i]) { return false; }
        i++;
    }
    return true;
}

func is_big(id) {
    if $id == 0 { return false; }
    local k = nd_kind[$id];
    if k == K.Big { return true; }
    if k != K.Var { return false; }
    local t = nd_txt[$id];
    if length(t) == 0 { return false; }
    local c1 = t[1];
    if c1 != "-" and not is_digit_char(c1) { return false; }
    return is_big_digits(t);
}

func is_zero(id) {
    if $id == 0 { return false; }
    local k = nd_kind[$id];
    if k == K.Num or k == K.Float or k == K.BigFloat { return nd_num[$id] == 0; }
    if k == K.Nil { return true; }
    if k == K.Bool { return nd_num[$id] == 0; }
    if k != K.Big and k != K.Var { return false; }
    return is_big($id) and ("#" & nd_txt[$id]) == "#0";
}

func is_one(id) {
    if $id == 0 { return false; }
    local k = nd_kind[$id];
    if k == K.Num or k == K.Float { return nd_num[$id] == 1 and nd_den[$id] == 1; }
    if k == K.Bool { return nd_num[$id] == 1; }
    if k == K.BigFloat { return nd_num[$id] == 1 and nd_den[$id] == 0; }
    if k != K.Big and k != K.Var { return false; }
    return is_big($id) and ("#" & nd_txt[$id]) == "#1";
}

func new_float(value) {
    if not is_finite_num($value) {
        set_err "数值不是有限数";
        return 0;
    }
    local s = fmt_dec($value);
    local id = new_node(K.Float, 0, 0, $value, 1, s);
    if id != 0 {
        nd_sig[id] = "D" & s;
        nd_deg[id] = 0;
    }
    return id;
}

func is_num_like(id) {
    return $id != 0 and (nd_kind[$id] == K.Num or nd_kind[$id] == K.Float);
}

func num_value(id) {
    if $id != 0 and nd_kind[$id] == K.Float {
        return nd_num[$id];
    }
    return nd_num[$id] / nd_den[$id];
}

func float_pow_value(base, e) {
    local k = abs($e);
    local acc = 1;
    local i = 1;
    until i > k {
        acc *= $base;
        i++;
    }
    if $e < 0 {
        if $base == 0 {
            set_err "零的负次幂无定义";
            return 0;
        }
        return 1 / acc;
    }
    return acc;
}

var nq_out = 1;
var nq_in = 1;
var nq_q = 1;
list eq_p;
list eq_b;

proc extract_qth n, q {
    nq_out = 1;
    nq_in = 1;
    nq_q = $q;
    delete eq_p;
    delete eq_b;
    local x = $n;
    local p = 2;
    local g = $q;
    until p * p > x or p > 100000 {
        local c = 0;
        until x % p != 0 {
            x = x / p;
            c++;
        }
        if c > 0 {
            local a = floor(c / $q);
            local b = c - a * $q;
            local k = 0;
            until k >= a { nq_out = nq_out * p; k++; }
            if b > 0 {
                add p to eq_p;
                add b to eq_b;
                g = gcd_i(g, b);
            }
        }
        p++;
    }
    if x > 1 {
        # A leftover prime has exponent 1; it stays inside unless q == 1.
        local a = floor(1 / $q);
        local b = 1 - a * $q;
        local k = 0;
        until k >= a { nq_out = nq_out * x; k++; }
        if b > 0 {
            add x to eq_p;
            add b to eq_b;
            g = gcd_i(g, b);
        }
    }
    if g > 1 and length(eq_p) > 0 {
        nq_q = floor($q / g);
        local i = 1;
        until i > length(eq_p) {
            local pb = floor(eq_b[i] / g);
            local pk = 0;
            until pk >= pb { nq_in = nq_in * eq_p[i]; pk++; }
            i++;
        }
    } else {
        local i = 1;
        until i > length(eq_p) {
            local pk = 0;
            until pk >= eq_b[i] { nq_in = nq_in * eq_p[i]; pk++; }
            i++;
        }
    }
}

proc mk_pow_expr base, e {
    if $base == 0 or $e == 0 or err != "" {
        mk_pow_expr = 0;
    } else {
        local ebase = num_coerce($base);
        local eexp = num_coerce($e);
        if ebase == 0 or eexp == 0 or err != "" {
            mk_pow_expr = 0;
        } elif nd_kind[ebase] == K.UN or nd_kind[eexp] == K.UN {
            mk_undef;
            mk_pow_expr = mk_undef;
        } elif nd_kind[eexp] == K.Num and nd_num[eexp] == 1 and nd_den[eexp] == 1 {
            mk_pow_expr = ebase;
        } elif (nd_kind[ebase] == K.E or nd_kind[ebase] == K.Pi) and nd_kind[eexp] == K.Num and nd_num[eexp] == 0 {
            mk_num 1, 1;
            mk_pow_expr = mk_num;
        } elif nd_kind[ebase] == K.E {
            if nd_kind[eexp] == K.Inf {
                if nd_num[eexp] > 0 { mk_inf 1; mk_pow_expr = mk_inf; }
                else { mk_num 0, 1; mk_pow_expr = mk_num; }
                return 0;
            }
            log_power_parts eexp;
            if lp_ok {
                mk_pow_expr lp_base, lp_exp;
                mk_pow_expr = mk_pow_expr;
            } else {
                local qid = new_node(K.PowE, ebase, eexp, 0, 1, "");
                if qid != 0 {
                    nd_sig[qid] = "Q(" & nd_sig[ebase] & "," & nd_sig[eexp] & ")";
                    nd_deg[qid] = 0;
                }
                mk_pow_expr = qid;
            }
        } elif nd_kind[ebase] == K.Inf {
            if nd_kind[eexp] == K.Inf {
                if nd_num[ebase] > 0 and nd_num[eexp] > 0 {
                    mk_inf 1; mk_pow_expr = mk_inf;
                } elif nd_num[ebase] > 0 {
                    mk_num 0, 1; mk_pow_expr = mk_num;
                } else {
                    mk_undef; mk_pow_expr = mk_undef;
                }
            } elif nd_kind[eexp] == K.Num {
                if nd_num[eexp] > 0 {
                    if nd_num[ebase] < 0 and nd_den[eexp] > 1 {
                        mk_undef;
                        mk_pow_expr = mk_undef;
                    } elif nd_num[ebase] < 0 and nd_den[eexp] == 1 and (nd_num[eexp] % 2) == 0 {
                        mk_inf 1;
                        mk_pow_expr = mk_inf;
                    } else {
                        mk_pow_expr = ebase;
                    }
                } elif nd_num[eexp] == 0 { mk_undef; mk_pow_expr = mk_undef; }
                else { mk_num 0, 1; mk_pow_expr = mk_num; }
            } else {
                mk_undef; mk_pow_expr = mk_undef;
            }
        } elif nd_kind[eexp] == K.Inf and (nd_kind[ebase] == K.Num or nd_kind[ebase] == K.Float or nd_kind[ebase] == K.Big or nd_kind[ebase] == K.BigFloat or nd_kind[ebase] == K.Pi or nd_kind[ebase] == K.E) {
            local b_neg = false;
            local b_eq1 = false;
            local b_gt1 = false;
            local bk = nd_kind[ebase];
            if bk == K.Num {
                if nd_num[ebase] < 0 { b_neg = true; }
                elif nd_num[ebase] == nd_den[ebase] { b_eq1 = true; }
                elif nd_num[ebase] > nd_den[ebase] { b_gt1 = true; }
            } elif bk == K.Float {
                local bv = nd_num[ebase];
                if bv < 0 { b_neg = true; }
                elif bv == 1 { b_eq1 = true; }
                elif bv > 1 { b_gt1 = true; }
            } elif bk == K.Big {
                local bt = bi_norm(nd_txt[ebase]);
                if length(bt) > 0 and bt[1] == "-" { b_neg = true; }
                elif bt == "1" { b_eq1 = true; }
                elif bt != "0" { b_gt1 = true; }
            } elif bk == K.BigFloat {
                if nd_num[ebase] < 0 { b_neg = true; }
                elif nd_num[ebase] != 0 {
                    bf_parts ebase, 1;
                    local c = cmp_bi_signed(bf_es1, "0");
                    if c > 0 { b_gt1 = true; }
                    elif c == 0 and nd_num[ebase] == 1 { b_eq1 = true; }
                    elif c == 0 and nd_num[ebase] > 1 { b_gt1 = true; }
                }
            } else {
                b_gt1 = true;
            }
            local esg = nd_num[eexp];
            if b_neg or b_eq1 {
                mk_undef; mk_pow_expr = mk_undef;
            } elif esg > 0 {
                if b_gt1 { mk_inf 1; mk_pow_expr = mk_inf; }
                else { mk_num 0, 1; mk_pow_expr = mk_num; }
            } else {
                if b_gt1 { mk_num 0, 1; mk_pow_expr = mk_num; }
                else { mk_inf 1; mk_pow_expr = mk_inf; }
            }
        } elif nd_kind[eexp] == K.Num and nd_num[eexp] == 1 and nd_den[eexp] == 2 {
            mk_func K.Sqrt, ebase;
            mk_pow_expr = mk_func;
        } elif is_zero(ebase) and (nd_kind[eexp] == K.Num or nd_kind[eexp] == K.Float) {
            # Numeric zero base: 0^p is 0 for p>0, undefined for p<=0.
            # A symbolic exponent (0^x) cannot be folded without assumptions.
            local ev = 0;
            if nd_kind[eexp] == K.Num {
                ev = nd_num[eexp] / nd_den[eexp];
            } else {
                ev = nd_num[eexp];
            }
            if ev > 0 {
                mk_num 0, 1;
                mk_pow_expr = mk_num;
            } else {
                mk_undef;
                mk_pow_expr = mk_undef;
            }
        } elif is_zero(ebase) and as_cnt > 0 and not arena_may_be_complex(eexp) {
            sign_of eexp;
            if sign_of == 1 {
                mk_num 0, 1;
                mk_pow_expr = mk_num;
            } elif sign_of == -1 or sign_of == 0 or sign_of == 3 {
                mk_undef;
                mk_pow_expr = mk_undef;
            } else {
                local zid = new_node(K.PowE, ebase, eexp, 0, 1, "");
                if zid != 0 {
                    nd_sig[zid] = "Q(" & nd_sig[ebase] & "," & nd_sig[eexp] & ")";
                    nd_deg[zid] = 0;
                }
                mk_pow_expr = zid;
            }
        } elif nd_kind[ebase] == K.Num and nd_num[ebase] == -1 and nd_den[ebase] == 1 and as_cnt > 0 and (nd_kind[eexp] != K.Num or nd_den[eexp] != 1) {
            local par1 = as_int_parity(eexp);
            if par1 == 2 {
                mk_num 1, 1;
                mk_pow_expr = mk_num;
            } elif par1 == 3 {
                mk_num -1, 1;
                mk_pow_expr = mk_num;
            } else {
                local pid1 = new_node(K.PowE, ebase, eexp, 0, 1, "");
                if pid1 != 0 {
                    nd_sig[pid1] = "Q(" & nd_sig[ebase] & "," & nd_sig[eexp] & ")";
                    nd_deg[pid1] = 0;
                }
                mk_pow_expr = pid1;
            }
        } elif is_one(ebase) {
            mk_num 1, 1;
            mk_pow_expr = mk_num;
        } elif nd_kind[eexp] == K.Num and nd_den[eexp] == 1 {
            mk_pow ebase, nd_num[eexp];
            mk_pow_expr = mk_pow;
        } elif is_one(eexp) {
            mk_pow_expr = ebase;
        } elif nd_kind[ebase] == K.PowE {
            local can_merge = nd_kind[eexp] == K.Num and nd_den[eexp] == 1;
            if not can_merge and not arena_may_be_complex(nd_a[ebase]) {
                sign_of nd_a[ebase];
                if sign_of == 1 { can_merge = true; }
            }
            if can_merge {
                mk_mul nd_b[ebase], eexp;
                local ne = mk_mul;
                mk_pow_expr nd_a[ebase], ne;
                mk_pow_expr = mk_pow_expr;
            } else {
                local id = new_node(K.PowE, ebase, eexp, 0, 1, "");
                if id != 0 {
                    nd_sig[id] = "Q(" & nd_sig[ebase] & "," & nd_sig[eexp] & ")";
                    nd_deg[id] = 0;
                }
                mk_pow_expr = id;
            }
        } elif nd_kind[ebase] == K.Pow {
            local ubase = nd_a[ebase];
            local is_int_outer = (nd_kind[eexp] == K.Num and nd_den[eexp] == 1);
            local can_m = is_int_outer;
            if not can_m and not arena_may_be_complex(ubase) {
                if nd_num[ebase] % 2 == 0 {
                    mk_func K.Abs, ubase;
                    ubase = mk_func;
                    can_m = true;
                } else {
                    sign_of ubase;
                    if sign_of == 1 or (sign_of == 2 and nd_num[ebase] > 0) {
                        can_m = true;
                    } elif as_cnt > 0 and nd_kind[eexp] == K.Num and nd_den[eexp] % 2 != 0 and (nd_num[ebase] % nd_den[eexp]) == 0 and as_expr_is_real(ubase) {
                        can_m = true;
                    }
                }
            }
            if not can_m {
                local id = new_node(K.PowE, ebase, eexp, 0, 1, "");
                if id != 0 {
                    nd_sig[id] = "Q(" & nd_sig[ebase] & "," & nd_sig[eexp] & ")";
                    nd_deg[id] = 0;
                }
                mk_pow_expr = id;
            } else {
                mk_num nd_num[ebase], 1;
                local e0 = mk_num;
                mk_mul e0, eexp;
                local ne = mk_mul;
                mk_pow_expr ubase, ne;
                mk_pow_expr = mk_pow_expr;
            }
        } elif nd_kind[ebase] == K.Big and nd_kind[eexp] == K.Num and nd_den[eexp] > 1 {
            local q = nd_den[eexp];
            local p = nd_num[eexp];
            local btxt = bi_norm(nd_txt[ebase]);
            local is_neg_big = length(btxt) > 1 and btxt[1] == "-";
            local abs_txt = btxt;
            if is_neg_big { abs_txt = substr(btxt, 2, length(btxt)); }
            bi_root_str abs_txt, q;
            local rt = bi_root_str;
            if is_neg_big {
                mk_num -1, 1;
                local neg1 = mk_num;
                local sign_pow = new_node(K.PowE, neg1, eexp, 0, 1, "");
                if sign_pow != 0 {
                    nd_sig[sign_pow] = "Q(" & nd_sig[neg1] & "," & nd_sig[eexp] & ")";
                    nd_deg[sign_pow] = 0;
                }
                local mag = 0;
                if length(rt) > 0 {
                    local rb = 0;
                    if length(rt) <= 15 {
                        mk_num (rt + 0), 1;
                        rb = mk_num;
                    } else {
                        mk_big rt;
                        rb = mk_big;
                    }
                    mk_pow rb, p;
                    mag = mk_pow;
                } else {
                    mk_big abs_txt;
                    local ab = mk_big;
                    mag = new_node(K.PowE, ab, eexp, 0, 1, "");
                    if mag != 0 {
                        nd_sig[mag] = "Q(" & nd_sig[ab] & "," & nd_sig[eexp] & ")";
                        nd_deg[mag] = 0;
                    }
                }
                mk_mul sign_pow, mag;
                mk_pow_expr = mk_mul;
            } elif length(rt) > 0 {
                local rb = 0;
                if length(rt) <= 15 {
                    mk_num (rt + 0), 1;
                    rb = mk_num;
                } else {
                    mk_big rt;
                    rb = mk_big;
                }
                mk_pow rb, p;
                mk_pow_expr = mk_pow;
            } else {
                local id = new_node(K.PowE, ebase, eexp, 0, 1, "");
                if id != 0 {
                    nd_sig[id] = "Q(" & nd_sig[ebase] & "," & nd_sig[eexp] & ")";
                    nd_deg[id] = 0;
                }
                mk_pow_expr = id;
            }
        } elif nd_kind[ebase] == K.Num and nd_den[ebase] == 1 and nd_num[ebase] > 1 and nd_kind[eexp] == K.Num and nd_den[eexp] > 1 {
            local q = nd_den[eexp];
            local p = nd_num[eexp];
            # Pull the integer part of the exponent out of a numeric base:
            # 28^(-2/3) -> 28^(-1)*28^(1/3), 28^(4/3) -> 28*28^(1/3).
            # This keeps denominators radical-free and lets terms with
            # different-looking powers of the same radicand combine.
            local kint = floor(p / q);
            local rpart = p - kint * q;
            if kint != 0 and abs(kint) <= MAX_EXP and nd_num[ebase] <= 1000000 {
                mk_pow ebase, kint;
                local fac = mk_pow;
                if err != "" or fac == 0 {
                    mk_pow_expr = 0;
                } elif rpart == 0 {
                    mk_pow_expr = fac;
                } else {
                    mk_num rpart, q;
                    local re = mk_num;
                    mk_pow_expr ebase, re;
                    local rad = mk_pow_expr;
                    if err != "" or rad == 0 {
                        mk_pow_expr = 0;
                    } elif is_one(rad) {
                        mk_pow_expr = fac;
                    } else {
                        mk_mul fac, rad;
                        mk_pow_expr = mk_mul;
                    }
                }
            } else {
                extract_qth nd_num[ebase], q;
                local out = nq_out;
                local inside = nq_in;
                local qq = nq_q;
                local res = 0;
                if out != 1 {
                    mk_num out, 1;
                    local ob = mk_num;
                    mk_pow ob, p;
                    res = mk_pow;
                }
                if inside != 1 {
                    mk_num inside, 1;
                    local ib = mk_num;
                    mk_num p, qq;
                    local ie = mk_num;
                    local inn = 0;
                    if err == "" and ie != 0 and ib != 0 {
                        if nd_den[ie] == 1 {
                            mk_pow ib, nd_num[ie];
                            inn = mk_pow;
                        } elif nd_num[ie] == 1 and nd_den[ie] == 2 {
                            new_func_raw K.Sqrt, ib;
                            inn = new_func_raw;
                        } else {
                            inn = new_node(K.PowE, ib, ie, 0, 1, "");
                            if inn != 0 {
                                nd_sig[inn] = "Q(" & nd_sig[ib] & "," & nd_sig[ie] & ")";
                                nd_deg[inn] = 0;
                            }
                        }
                    }
                    if err != "" or inn == 0 {
                        res = 0;
                    } elif res == 0 {
                        res = inn;
                    } else {
                        mk_mul res, inn;
                        res = mk_mul;
                    }
                }
                if err != "" {
                    mk_pow_expr = 0;
                } elif res == 0 {
                    mk_num 1, 1;
                    mk_pow_expr = mk_num;
                } else {
                    mk_pow_expr = res;
                }
            }
        } elif nd_kind[ebase] == K.Num and nd_den[ebase] == 1 and nd_num[ebase] > 1 {
            # Pull a square base out, so 4^e becomes 2^(2e).  This is a
            # structural rewrite, not a special case for 4.
            local cur_b = nd_num[ebase];
            local mult_e = 1;
            local rt = floor(sqrt(cur_b));
            until rt * rt != cur_b or rt <= 1 {
                cur_b = rt;
                mult_e = mult_e * 2;
                rt = floor(sqrt(cur_b));
            }
            if mult_e > 1 {
                mk_num mult_e, 1;
                local me = mk_num;
                mk_mul eexp, me;
                local ne = mk_mul;
                mk_num cur_b, 1;
                local rbase = mk_num;
                if nd_kind[ne] == K.Num and nd_den[ne] == 1 {
                    mk_pow rbase, nd_num[ne];
                    mk_pow_expr = mk_pow;
                } elif nd_kind[ne] == K.Num and nd_num[ne] == 1 and nd_den[ne] == 2 {
                    mk_func K.Sqrt, rbase;
                    mk_pow_expr = mk_func;
                } else {
                    local id = new_node(K.PowE, rbase, ne, 0, 1, "");
                    if id != 0 {
                        nd_sig[id] = "Q(" & nd_sig[rbase] & "," & nd_sig[ne] & ")";
                        nd_deg[id] = 0;
                    }
                    mk_pow_expr = id;
                }
            } else {
                local id = new_node(K.PowE, ebase, eexp, 0, 1, "");
                if id != 0 {
                    nd_sig[id] = "Q(" & nd_sig[ebase] & "," & nd_sig[eexp] & ")";
                    nd_deg[id] = 0;
                }
                mk_pow_expr = id;
            }
        } else {
            local id = new_node(K.PowE, ebase, eexp, 0, 1, "");
            if id != 0 {
                nd_sig[id] = "Q(" & nd_sig[ebase] & "," & nd_sig[eexp] & ")";
                nd_deg[id] = 0;
            }
            mk_pow_expr = id;
        }
    }
}
