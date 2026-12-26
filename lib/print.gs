var pr_out = 0;
var cas_last_root = 0;
var cas_have_root = false;

list pr_parts;

list pr_terms;
list pr_ops;
list pr_facs;
list pr_num_keep;
list pr_num_facs;
list pr_den_facs;
list pr_stk;
var pr_sp = 0;

list pr_t_type;
list pr_t_node;
list pr_t_text;
list pr_t_prec;
var pr_t_sp = 0;

func pr_func_name(k) {
    if $k == K.Sin {
        return "sin";
    } elif $k == K.Cos {
        return "cos";
    } elif $k == K.Tan {
        return "tan";
    } elif $k == K.Exp {
        return "exp";
    } elif $k == K.Ln {
        return "ln";
    } elif $k == K.Log {
        return "log";
    } elif $k == K.Sqrt {
        return "sqrt";
    } elif $k == K.Abs {
        return "abs";
    } elif $k == K.Asin {
        return "asin";
    } elif $k == K.Acos {
        return "acos";
    } elif $k == K.Atan {
        return "atan";
    }
    return "f";
}

func pr_node_prec(id) {
    if $id == 0 {
        return 4;
    } elif nd_kind[$id] == K.Num and nd_den[$id] != 1 {
        return 2;
    } elif nd_kind[$id] == K.Add {
        return 1;
    } elif nd_kind[$id] == K.Mul {
        return 2;
    } elif nd_kind[$id] == K.Pow {
        if nd_num[$id] < 0 { return 2; }
        return 3;
    } elif nd_kind[$id] == K.PowE {
        return 3;
    } elif nd_kind[$id] == K.Cmp {
        return 1;
    } elif nd_kind[$id] == K.UN or nd_kind[$id] == K.Inf or nd_kind[$id] == K.Unknown or nd_kind[$id] == K.Psi or nd_kind[$id] == K.RootOf {
        return 4;
    }
    return 4;
}

proc pr_emit text {
    if $text != "" {
        add $text to pr_parts;
    }
}

proc pr_task typ, node, text, prec {
    pr_t_sp++;
    if pr_t_sp > length(pr_t_type) {
        add $typ to pr_t_type;
        add $node to pr_t_node;
        add $text to pr_t_text;
        add $prec to pr_t_prec;
    } else {
        pr_t_type[pr_t_sp] = $typ;
        pr_t_node[pr_t_sp] = $node;
        pr_t_text[pr_t_sp] = $text;
        pr_t_prec[pr_t_sp] = $prec;
    }
}

proc pr_text text {
    pr_task 1, 0, $text, 0;
}

proc pr_node id, prec {
    if $id == 0 {
        pr_text "0";
    } elif $prec > pr_node_prec($id) {
        pr_text ")";
        pr_task 0, $id, "", 0;
        pr_text "(";
    } else {
        pr_task 0, $id, "", $prec;
    }
}

func pr_is_neg(id) {
    if $id == 0 {
        return false;
    }
    if nd_kind[$id] == K.Num or nd_kind[$id] == K.Float or nd_kind[$id] == K.BigFloat {
        return nd_num[$id] < 0;
    }
    if nd_kind[$id] == K.Big {
        return length(nd_txt[$id]) > 0 and nd_txt[$id][1] == "-";
    }
    if nd_kind[$id] == K.Mul {
        local x = $id;
        until nd_kind[x] != K.Mul {
            x = nd_a[x];
        }
        local k = nd_kind[x];
        if (k == K.Num or k == K.Float or k == K.BigFloat) and nd_num[x] < 0 { return true; }
        if k == K.Big and length(nd_txt[x]) > 0 and nd_txt[x][1] == "-" { return true; }
        return false;
    }
    return false;
}

proc pr_abs id {
    if pr_is_neg($id) {
        local flipped = pr_flip_float($id);
        if flipped != $id {
            pr_abs = flipped;
        } else {
            mk_neg $id;
            pr_abs = mk_neg;
        }
    } else {
        pr_abs = $id;
    }
}

# Negative Float coefficients are ordinary factors, not the rational leading
# coefficient handled by mk_neg.  Flipping the Float directly avoids printing
# "- -1.2*i" for a numeric complex root.
list pfx_stk;

func pr_flip_float(id) {
    if $id == 0 or nd_kind[$id] != K.Mul {
        return $id;
    }
    delete pfx_stk;
    local sp = 1;
    add $id to pfx_stk;
    local out = 0;
    local found = false;
    until sp == 0 {
        local f = pfx_stk[sp];
        sp--;
        if nd_kind[f] == K.Mul {
            sp++;
            if sp > length(pfx_stk) { add nd_b[f] to pfx_stk; } else { pfx_stk[sp] = nd_b[f]; }
            sp++;
            if sp > length(pfx_stk) { add nd_a[f] to pfx_stk; } else { pfx_stk[sp] = nd_a[f]; }
        } elif found == false and nd_kind[f] == K.Float and nd_num[f] < 0 {
            out = new_float(0 - nd_num[f]);
            found = true;
        } elif out == 0 {
            out = f;
        } else {
            mk_mul out, f;
            out = mk_mul;
        }
    }
    if found == false or out == 0 {
        return $id;
    }
    return out;
}

proc pr_push_stk id {
    pr_sp++;
    if pr_sp > length(pr_stk) {
        add $id to pr_stk;
    } else {
        pr_stk[pr_sp] = $id;
    }
}

proc pr_flat_add root {
    delete pr_terms;
    delete pr_ops;
    delete pr_stk;
    pr_sp = 0;
    pr_push_stk $root;
    until pr_sp == 0 {
        local x = pr_stk[pr_sp];
        pr_sp--;
        if nd_kind[x] == K.Add {
            pr_push_stk nd_b[x];
            pr_push_stk nd_a[x];
        } else {
            local neg = pr_is_neg(x);
            local t = x;
            if neg {
                pr_abs x;
                t = pr_abs;
            }
            add t to pr_terms;
            if length(pr_terms) == 1 {
                if neg {
                    add "-" to pr_ops;
                } else {
                    add "" to pr_ops;
                }
            } else {
                if neg {
                    add " - " to pr_ops;
                } else {
                    add " + " to pr_ops;
                }
            }
        }
    }
}

proc pr_flat_mul root {
    delete pr_facs;
    delete pr_stk;
    pr_sp = 0;
    pr_push_stk $root;
    until pr_sp == 0 {
        local x = pr_stk[pr_sp];
        pr_sp--;
        if nd_kind[x] == K.Mul {
            pr_push_stk nd_b[x];
            pr_push_stk nd_a[x];
        } else {
            add x to pr_facs;
        }
    }
}

proc pr_pow_operand id {
    local k = nd_kind[$id];
    local parens = false;
    if k == K.Num and (nd_den[$id] != 1 or nd_num[$id] < 0) {
        parens = true;
    } elif k == K.Float and nd_num[$id] < 0 {
        parens = true;
    } elif k == K.Big and length(nd_txt[$id]) > 0 and nd_txt[$id][1] == "-" {
        parens = true;
    } elif k == K.BigFloat {
        parens = true;
    } elif k == K.Inf and nd_num[$id] < 0 {
        parens = true;
    } elif k == K.Unknown and ("#" & nd_txt[$id]) == "#factorial" {
        parens = true;
    }
    if parens {
        pr_text ")";
        pr_task 0, $id, "", 0;
        pr_text "(";
    } else {
        pr_node $id, 4;
    }
}

func pr_cmp_op_str(op) {
    if $op == 0 { return " < "; }
    if $op == 1 { return " > "; }
    if $op == 2 { return " == "; }
    if $op == 3 { return " <= "; }
    if $op == 4 { return " >= "; }
    if $op == 5 { return " != "; }
    if $op == 7 { return " = "; }
    return " and ";
}

proc pr_handle id {
    if $id == 0 {
        pr_emit "0";
    } elif nd_kind[$id] == K.Num {
        pr_emit rat_str(nd_num[$id], nd_den[$id]);
    } elif nd_kind[$id] == K.Float {
        pr_emit nd_txt[$id];
    } elif nd_kind[$id] == K.Var {
        pr_emit nd_txt[$id];
    } elif nd_kind[$id] == K.I {
        pr_emit "i";
    } elif nd_kind[$id] == K.Pi {
        pr_emit "pi";
    } elif nd_kind[$id] == K.E {
        pr_emit "e";
    } elif nd_kind[$id] == K.EulerGamma {
        pr_emit "euler_gamma";
    } elif nd_kind[$id] == K.Nil {
        pr_emit "nil";
    } elif nd_kind[$id] == K.Bool {
        pr_emit nd_txt[$id];
    } elif nd_kind[$id] == K.Cmp {
        if nd_num[$id] == 6 {
            local rb = nd_b[$id];
            local l_end = nd_a[$id];
            until nd_kind[l_end] != K.Cmp or nd_num[l_end] != 6 {
                l_end = nd_b[l_end];
            }
            if nd_kind[rb] == K.Cmp and nd_num[rb] < 6 and nd_kind[l_end] == K.Cmp and nd_num[l_end] < 6 and ("#" & nd_sig[nd_b[l_end]]) == ("#" & nd_sig[nd_a[rb]]) {
                pr_node nd_b[rb], 2;
                pr_text pr_cmp_op_str(nd_num[rb]);
                pr_node nd_a[$id], 1;
            } else {
                pr_node rb, 1;
                pr_text " and ";
                pr_node nd_a[$id], 1;
            }
        } else {
            pr_node nd_b[$id], 2;
            pr_text pr_cmp_op_str(nd_num[$id]);
            pr_node nd_a[$id], 2;
        }
    } elif nd_kind[$id] == K.UN {
        pr_emit "undef";
    } elif nd_kind[$id] == K.Big {
        pr_emit nd_txt[$id];
    } elif nd_kind[$id] == K.BigFloat {
        pr_emit nd_txt[$id];
    } elif nd_kind[$id] == K.Inf {
        if nd_num[$id] < 0 { pr_emit "-oo"; } else { pr_emit "oo"; }
    } elif nd_kind[$id] == K.Psi {
        pr_text ")";
        pr_node nd_b[$id], 0;
        pr_text ", ";
        pr_node nd_a[$id], 0;
        pr_text "Psi(";
    } elif nd_kind[$id] == K.RootOf {
        pr_text ")";
        pr_node nd_b[$id], 0;
        pr_text ", ";
        pr_node nd_a[$id], 0;
        pr_text "rootOf(";
    } elif nd_kind[$id] == K.Unknown {
        local ua = nd_a[$id];
        if nd_txt[$id] == "hold" and ua != 0 and nd_kind[ua] == K.Var and length(nd_txt[ua]) >= 3 and substr(nd_txt[ua], 1, 3) == "__h" and nd_num[ua] > 0 and nd_num[ua] <= length(hold_raw_txt) {
            pr_emit "hold(" & hold_raw_txt[nd_num[ua]] & ")";
        } elif ("#" & nd_txt[$id]) == "#__rodefer" and ua != 0 and nd_kind[ua] == K.Vec and nd_den[ua] == 2 {
            pr_text ")";
            pr_node ct_elems[nd_num[ua] + 1], 0;
            pr_text ", ";
            pr_node ct_elems[nd_num[ua]], 0;
            pr_text "rootOf(";
        } elif ("#" & nd_txt[$id]) == "#factorial" and ua != 0 {
            local uk = nd_kind[ua];
            local nopar = (uk == K.Var or uk == K.Pi or uk == K.E or (uk == K.Num and nd_den[ua] == 1 and nd_num[ua] >= 0) or (uk == K.Big and length(nd_txt[ua]) > 0 and nd_txt[ua][1] != "-") or (uk >= K.Sin and uk <= K.Atan) or (uk == K.Unknown and ("#" & nd_txt[ua]) != "#factorial") or uk == K.Psi or uk == K.EulerGamma or uk == K.RootOf);
            if nopar {
                pr_text "!";
                pr_node ua, 4;
            } else {
                pr_text ")!";
                pr_node ua, 0;
                pr_text "(";
            }
        } else {
            pr_text ")";
            pr_node ua, 0;
            pr_text nd_txt[$id] & "(";
        }
    } elif nd_kind[$id] == K.Sgn {
        pr_text ")";
        pr_node nd_a[$id], 0;
        pr_text "sgn(";
    } elif nd_kind[$id] == K.Approx {
        pr_text ")";
        pr_node nd_a[$id], 0;
        pr_text "approx(";
    } elif nd_kind[$id] == K.Exp {
        pr_pow_operand nd_a[$id];
        pr_text "e^";
    } elif nd_kind[$id] >= K.Sin and nd_kind[$id] <= K.Atan {
        pr_text ")";
        pr_node nd_a[$id], 0;
        pr_text pr_func_name(nd_kind[$id]) & "(";
    } elif nd_kind[$id] == K.Pow {
        local e = nd_num[$id];
        if e < 0 {
            pr_emit "1/";
            if abs(e) == 1 {
                pr_pow_operand nd_a[$id];
            } else {
                pr_text int_str(abs(e));
                pr_text "^";
                pr_pow_operand nd_a[$id];
            }
        } else {
            pr_text int_str(e);
            pr_text "^";
            pr_pow_operand nd_a[$id];
        }
    } elif nd_kind[$id] == K.PowE {
        pr_pow_operand nd_b[$id];
        pr_text "^";
        pr_pow_operand nd_a[$id];
    } elif nd_kind[$id] == K.Add {
        pr_flat_add $id;
        local i = length(pr_terms);
        until i < 1 {
            pr_node pr_terms[i], 2;
            if pr_ops[i] != "" {
                pr_text pr_ops[i];
            }
            i--;
        }
    } elif nd_kind[$id] == K.Mul {
        pr_flat_mul $id;
        delete pr_num_facs;
        delete pr_den_facs;
        local fi = 1;
        until fi > length(pr_facs) {
            local f = pr_facs[fi];
            if nd_kind[f] == K.Pow and nd_num[f] < 0 {
                local eabs = 0 - nd_num[f];
                if eabs == 1 {
                    add nd_a[f] to pr_den_facs;
                } else {
                    local rp = new_node(K.Pow, nd_a[f], 0, eabs, 1, "");
                    if rp != 0 {
                        nd_sig[rp] = "P(" & nd_sig[nd_a[f]] & "," & eabs & ")";
                        nd_deg[rp] = nd_deg[nd_a[f]] * eabs;
                        add rp to pr_den_facs;
                    }
                }
            } elif nd_kind[f] == K.PowE and nd_kind[nd_b[f]] == K.Num and nd_num[nd_b[f]] < 0 {
                if nd_num[nd_b[f]] == -1 and nd_den[nd_b[f]] == 1 {
                    add nd_a[f] to pr_den_facs;
                } else {
                    mk_num 0 - nd_num[nd_b[f]], nd_den[nd_b[f]];
                    local epos = mk_num;
                    local rq = new_node(K.PowE, nd_a[f], epos, 0, 1, "");
                    if rq != 0 {
                        add rq to pr_den_facs;
                    }
                }
            } else {
                add f to pr_num_facs;
            }
            fi++;
        }
        if length(pr_den_facs) > 0 {
            # A rational numerator coefficient is folded into the printed
            # denominator so nested fractions read as one quotient:
            # (1/3*(x+1))/a prints as (x + 1)/(3*a).
            local coef_n = 1;
            local coef_d = 1;
            local coef_ok = true;
            delete pr_num_keep;
            local nf = 1;
            until nf > length(pr_num_facs) {
                local cf = pr_num_facs[nf];
                if coef_ok and nd_kind[cf] == K.Num {
                    local ann = abs(nd_num[cf]);
                    local andd = nd_den[cf];
                    if (ann > 0 and abs(coef_n) > floor(MAX_SAFE / ann)) or (andd > 0 and coef_d > floor(MAX_SAFE / andd)) {
                        coef_ok = false;
                    } else {
                        coef_n = coef_n * nd_num[cf];
                        coef_d = coef_d * nd_den[cf];
                    }
                } else {
                    add cf to pr_num_keep;
                }
                nf++;
            }
            if coef_ok and coef_d > 1 {
                local cg = gcd_i(coef_n, coef_d);
                if cg > 1 {
                    coef_n = floor(coef_n / cg);
                    coef_d = floor(coef_d / cg);
                }
            }
            if coef_ok and coef_d > 1 and abs(coef_n) <= MAX_SAFE and coef_d <= MAX_SAFE {
                local num2 = 0;
                if coef_n != 1 or length(pr_num_keep) == 0 {
                    mk_num coef_n, 1;
                    num2 = mk_num;
                }
                local kk = 1;
                until kk > length(pr_num_keep) {
                    if num2 == 0 {
                        num2 = pr_num_keep[kk];
                    } else {
                        mk_mul num2, pr_num_keep[kk];
                        num2 = mk_mul;
                    }
                    kk++;
                }
                local den2 = 0;
                mk_num coef_d, 1;
                den2 = mk_num;
                kk = 1;
                until kk > length(pr_den_facs) {
                    mk_mul den2, pr_den_facs[kk];
                    den2 = mk_mul;
                    kk++;
                }
                delete pr_num_facs;
                delete pr_den_facs;
                add num2 to pr_num_facs;
                add den2 to pr_den_facs;
            }
            local num = 0;
            if length(pr_num_facs) == 0 {
                mk_num 1, 1;
                num = mk_num;
            } else {
                num = pr_num_facs[1];
                local k = 2;
                until k > length(pr_num_facs) {
                    mk_mul num, pr_num_facs[k];
                    num = mk_mul;
                    k++;
                }
            }
            local den = pr_den_facs[1];
            k = 2;
            until k > length(pr_den_facs) {
                mk_mul den, pr_den_facs[k];
                den = mk_mul;
                k++;
            }
            # numerator / denominator; pull a negative numerator factor out
            # front so -(x + 2)/(x^2 + 1) reads without inner parentheses.
            local neg = false;
            if pr_is_neg(num) {
                neg = true;
                pr_abs num;
                num = pr_abs;
            }
            # A power such as x^2 or (x^2 + 1)^2 needs no extra parentheses
            # in the denominator, so print it at the power precedence.
            pr_node den, 3;
            pr_text "/";
            pr_pow_operand num;
            if neg {
                pr_text "-";
            }
        } else {
            local has_big_fac = false;
            local has_num_part = false;
            local n = length(pr_facs);
            local bi = 1;
            until bi > n {
                local pfk = nd_kind[pr_facs[bi]];
                if pfk == K.Big {
                    has_big_fac = true;
                    if length(nd_txt[pr_facs[bi]]) > 0 and nd_txt[pr_facs[bi]][1] == "-" { has_num_part = true; }
                } elif pfk == K.Num {
                    has_num_part = true;
                }
                bi++;
            }
            if has_big_fac and has_num_part {
                local lead_n = "1";
                local lead_d = "1";
                delete pr_num_keep;
                bi = 1;
                until bi > n {
                    local bf = pr_facs[bi];
                    if nd_kind[bf] == K.Num {
                        rs_mul lead_n, lead_d, ("" & nd_num[bf]), ("" & nd_den[bf]);
                        lead_n = rs_n;
                        lead_d = rs_d;
                    } elif nd_kind[bf] == K.Big {
                        rs_mul lead_n, lead_d, bi_norm(nd_txt[bf]), "1";
                        lead_n = rs_n;
                        lead_d = rs_d;
                    } else {
                        add bf to pr_num_keep;
                    }
                    bi++;
                }
                if length(lead_n) > 0 and lead_n[1] == "-" {
                    pr_emit "-";
                    lead_n = substr(lead_n, 2, length(lead_n));
                }
                local lead_txt = lead_n;
                if ("[" & lead_d) != "[1" {
                    lead_txt = lead_n & "/" & lead_d;
                }
                local nk_cnt = length(pr_num_keep);
                if nk_cnt == 0 {
                    pr_emit lead_txt;
                } else {
                    if ("[" & lead_txt) != "[1" {
                        pr_emit (lead_txt & "*");
                    }
                    local i = nk_cnt;
                    until i < 1 {
                        pr_node pr_num_keep[i], 2;
                        if i > 1 {
                            pr_text "*";
                        }
                        i--;
                    }
                }
            } else {
                local start = 1;
                if n > 0 and nd_kind[pr_facs[1]] == K.Num {
                    if nd_num[pr_facs[1]] < 0 {
                        pr_emit "-";
                        mk_num -nd_num[pr_facs[1]], nd_den[pr_facs[1]];
                        pr_facs[1] = mk_num;
                    }
                    if n > 1 and nd_num[pr_facs[1]] == 1 and nd_den[pr_facs[1]] == 1 {
                        start = 2;
                    }
                }
                local i = n;
                until i < start {
                    pr_node pr_facs[i], 2;
                    if i > start {
                        pr_text "*";
                    }
                    i--;
                }
                if n == 1 and start == 2 {
                    pr_emit "1";
                }
            }
        }
    } elif nd_kind[$id] == K.Vec or nd_kind[$id] == K.List {
        local cn = nd_den[$id];
        local start = nd_num[$id];
        if nd_kind[$id] == K.List {
            pr_text "}";
        } else {
            pr_text "]";
        }
        local ci = cn;
        until ci < 1 {
            if ci < cn { pr_text ", "; }
            pr_node ct_elems[start + ci - 1], 0;
            ci--;
        }
        if nd_kind[$id] == K.List {
            pr_text "{";
        } else {
            pr_text "[";
        }
    } else {
        pr_emit "?";
    }
}

proc pr_expr root {
    cas_last_root = $root;
    cas_have_root = true;
    delete pr_parts;
    delete pr_t_type;
    delete pr_t_node;
    delete pr_t_text;
    delete pr_t_prec;
    pr_t_sp = 0;
    pr_node $root, 0;
    until pr_t_sp == 0 {
        local typ = pr_t_type[pr_t_sp];
        local node = pr_t_node[pr_t_sp];
        local text = pr_t_text[pr_t_sp];
        pr_t_sp--;
        if typ == 1 {
            pr_emit text;
        } else {
            pr_handle node;
        }
    }
    local buf = "";
    local i = 1;
    until i > length(pr_parts) or length(buf) > MAX_OUTPUT {
        buf &= pr_parts[i];
        i++;
    }
    if length(buf) > MAX_OUTPUT {
        buf = substr(buf, 1, MAX_OUTPUT) & "...";
    }
    pr_out = buf;
    pr_expr = 0;
}
