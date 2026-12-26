list os_type;
list os_prec;
list os_text;
var os_count = 0;

list out_stack;
list out_cmp_acc;
list out_cmp_node;
var out_count = 0;

list cs_type;
list cs_start;
list cs_data;
list cs_index;
list pc_base;
var fa_data = 0;
var fa_base = 0;
var fa_name = 0;
list fa_args;
var fa_active = false;
var fa_bvar = "";
list fa_sdata;
list fa_sbase;
list fa_sname;
list fa_sbvar;
var fa_depth = 0;
var cs_depth = 0;
var parse_raw_mode = false;
list raw_dens;
var soft_unsolved_sum = false;

proc flush_container_ops {
    local done = false;
    until os_count == 0 or done {
        local tt = os_type[os_count];
        if tt == 5 or tt == 6 {
            done = true;
        } else {
            pop_apply;
            if err != "" { done = true; }
        }
    }
}

proc open_container kind {
    cs_depth++;
    if cs_depth > length(cs_type) {
        add $kind to cs_type;
        add 0 to cs_start;
        add 0 to pc_base;
        add "" to cs_data;
        add false to cs_index;
    } else {
        cs_type[cs_depth] = $kind;
        cs_start[cs_depth] = 0;
        pc_base[cs_depth] = 0;
        cs_data[cs_depth] = "";
        cs_index[cs_depth] = false;
    }
    cs_start[cs_depth] = length(ct_elems) + 1;
    pc_base[cs_depth] = out_count;
    cs_data[cs_depth] = "";
    if $kind == K.Vec {
        push_os 5, 0, "";
    } else {
        push_os 6, 0, "";
    }
}

proc container_element {
    if cs_depth == 0 {
        set_err "列表元素不在列表内";
    } else {
        flush_container_ops;
        if os_count == 0 or (os_type[os_count] != 5 and os_type[os_count] != 6) {
            set_err "列表括号不匹配";
        } elif out_count <= pc_base[cs_depth] {
            set_err "列表元素为空";
        } else {
            local v = out_stack[out_count];
            out_count--;
            cs_data[cs_depth] &= v & ",";
            pc_base[cs_depth] = out_count;
        }
    }
}

proc close_container want {
    if cs_depth == 0 {
        set_err "列表括号不匹配";
    } else {
        flush_container_ops;
        if os_count == 0 or os_type[os_count] != $want {
            set_err "列表括号不匹配";
        } elif out_count <= pc_base[cs_depth] {
            set_err "列表元素为空";
        } elif out_count > pc_base[cs_depth] + 1 {
            set_err "表达式不完整";
        } else {
            local v = out_stack[out_count];
            out_count--;
            cs_data[cs_depth] &= v & ",";
            pc_base[cs_depth] = out_count;
            ct_kind = cs_type[cs_depth];
            ct_start = length(ct_elems) + 1;
            ct_count = 0;
            local data = cs_data[cs_depth];
            local dp = 1;
            local dn = 0;
            until dp > length(data) {
                local dc = data[dp];
                if dc == "," {
                    add dn to ct_elems;
                    ct_count++;
                    dn = 0;
                } else {
                    dn = dn * 10 + digit_value(dc);
                }
                dp++;
            }
            mk_container;
            if err == "" {
                os_count--;
                push_out mk_container;
                cs_depth--;
            }
        }
    }
}

func func_kind(name) {
    if $name == "sin" {
        return K.Sin;
    } elif $name == "cos" {
        return K.Cos;
    } elif $name == "tan" {
        return K.Tan;
    } elif $name == "csc" {
        return K.Sin;
    } elif $name == "sec" {
        return K.Cos;
    } elif $name == "cot" {
        return K.Tan;
    } elif $name == "exp" {
        return K.Exp;
    } elif $name == "ln" {
        return K.Ln;
    } elif $name == "log" {
        return K.Log;
    } elif $name == "sqrt" {
        return K.Sqrt;
    } elif $name == "abs" {
        return K.Abs;
    } elif $name == "asin" {
        return K.Asin;
    } elif $name == "acos" {
        return K.Acos;
    } elif $name == "atan" or $name == "arctan" {
        return K.Atan;
    } elif $name == "sgn" {
        return K.Sgn;
    } elif $name == "approx" {
        return K.Approx;
    } elif $name == "length" {
        return K.Length;
    } elif $name == "unitv" {
        return K.UnitV;
    } elif $name == "transpose" {
        return K.Transpose;
    } elif $name == "det" {
        return K.Det;
    }
    return -1;
}

proc push_out id {
    out_count++;
    if out_count > length(out_stack) {
        add $id to out_stack;
        add -1 to out_cmp_acc;
        add 0 to out_cmp_node;
    } else {
        out_stack[out_count] = $id;
        out_cmp_acc[out_count] = -1;
        out_cmp_node[out_count] = 0;
    }
}

proc push_os t, prec, text {
    os_count++;
    if os_count > length(os_type) {
        add $t to os_type;
        add $prec to os_prec;
        add $text to os_text;
    } else {
        os_type[os_count] = $t;
        os_prec[os_count] = $prec;
        os_text[os_count] = $text;
    }
}

proc apply_unary {
    if out_count < 1 {
        set_err "一元运算缺少操作数";
    } else {
        local a = out_stack[out_count];
        out_count--;
        if parse_raw_mode {
            local n1 = new_node(K.Num, 0, 0, -1, 1, "");
            if n1 != 0 {
                local r = new_node(K.Mul, n1, a, 0, 1, "");
                if r != 0 { push_out r; }
            }
        } else {
            mk_neg a;
            push_out mk_neg;
        }
    }
}

func cmp_op_code(op) {
    if $op == "<" { return 0; }
    if $op == ">" { return 1; }
    if $op == "==" { return 2; }
    if $op == "<=" { return 3; }
    if $op == ">=" { return 4; }
    if $op == "!=" { return 5; }
    if $op == "=" and cs_depth > 0 { return 7; }
    return -1;
}

proc apply_bin op {
    if out_count < 2 {
        set_err "运算符缺少操作数";
    } else {
        local left_acc = out_cmp_acc[out_count - 1];
        local left_cmp = out_cmp_node[out_count - 1];
        local b = out_stack[out_count];
        out_count--;
        local a = out_stack[out_count];
        out_count--;
        local coc = cmp_op_code($op);
        if parse_raw_mode {
            if $op == "+" {
                local r = new_node(K.Add, a, b, 0, 1, "");
                if r != 0 { push_out r; }
            } elif $op == "-" {
                local n1 = new_node(K.Num, 0, 0, -1, 1, "");
                if n1 != 0 {
                    local nb = new_node(K.Mul, n1, b, 0, 1, "");
                    if nb != 0 {
                        local r = new_node(K.Add, a, nb, 0, 1, "");
                        if r != 0 { push_out r; }
                    }
                }
            } elif $op == "*" {
                local r = new_node(K.Mul, a, b, 0, 1, "");
                if r != 0 { push_out r; }
            } elif $op == "/" {
                add b to raw_dens;
                local m1 = new_node(K.Num, 0, 0, -1, 1, "");
                if m1 != 0 {
                    local inv = new_node(K.PowE, b, m1, 0, 1, "");
                    if inv != 0 {
                        local r = new_node(K.Mul, a, inv, 0, 1, "");
                        if r != 0 { push_out r; }
                    }
                }
            } elif $op == "^" {
                local r = new_node(K.PowE, a, b, 0, 1, "");
                if r != 0 { push_out r; }
            } elif $op == "%" {
                local mv = mod_nodes(a, b);
                if err == "" { push_out mv; }
            } elif $op == "and" {
                mk_cmp_node a, b, 6;
                push_out mk_cmp_node;
            } elif coc >= 0 {
                mk_cmp_node a, b, coc;
                local cres = mk_cmp_node;
                if left_acc == 2 and left_cmp != 0 {
                    mk_cmp_node left_cmp, cres, 6;
                    push_out mk_cmp_node;
                } else {
                    push_out cres;
                }
            } else {
                set_err "未知运算符 " & $op;
            }
        } elif $op == "+" {
            mk_add a, b;
            push_out mk_add;
        } elif $op == "-" {
            mk_neg b;
            local nb = mk_neg;
            mk_add a, nb;
            push_out mk_add;
        } elif $op == "*" {
            mk_mul a, b;
            push_out mk_mul;
        } elif $op == "%" {
            local mv = mod_nodes(a, b);
            if err == "" { push_out mv; }
        } elif $op == "/" {
            if is_big(a) and is_big(b) and nd_txt[b] != "0" {
                bi_div_str nd_txt[a], nd_txt[b];
                local bq = bi_div_q;
                bi_mod_str nd_txt[a], nd_txt[b];
                if bi_div_r == "0" {
                    mk_big bq;
                    push_out mk_big;
                } else {
                    mk_pow b, -1;
                    mk_mul a, mk_pow;
                    push_out mk_mul;
                }
            } elif is_zero(b) {
                if nd_kind[a] == K.Num and nd_num[a] != 0 {
                    if nd_num[a] < 0 { mk_inf -1; } else { mk_inf 1; }
                    push_out mk_inf;
                } elif is_big(a) and nd_txt[a] != "0" {
                    if nd_txt[a][1] == "-" { mk_inf -1; } else { mk_inf 1; }
                    push_out mk_inf;
                } elif (nd_kind[a] == K.Float or nd_kind[a] == K.BigFloat) and nd_num[a] != 0 {
                    if nd_num[a] < 0 { mk_inf -1; } else { mk_inf 1; }
                    push_out mk_inf;
                } elif nd_kind[a] == K.Pi or nd_kind[a] == K.E or nd_kind[a] == K.EulerGamma {
                    mk_inf 1;
                    push_out mk_inf;
                } else {
                    mk_undef;
                    push_out mk_undef;
                }
            } else {
                mk_pow b, -1;
                local inv = mk_pow;
                mk_mul a, inv;
                push_out mk_mul;
            }
        } elif $op == "^" {
            if nd_kind[b] == K.Num and nd_den[b] == 1 {
                local e = nd_num[b];
                if e <= 0 and as_cnt > 0 and not cx_needs(a) {
                    sign_of a;
                    if sign_of == 0 {
                        mk_undef;
                        push_out mk_undef;
                    } else {
                        mk_pow a, e;
                        push_out mk_pow;
                    }
                } else {
                    mk_pow a, e;
                    push_out mk_pow;
                }
            } else {
                mk_pow_expr a, b;
                push_out mk_pow_expr;
            }
        } elif $op == "and" {
            mk_cmp a, b, 6;
            push_out mk_cmp;
        } elif coc >= 0 {
            mk_cmp a, b, coc;
            local cres = mk_cmp;
            if left_acc != -1 {
                if left_acc == 0 or (cres != 0 and nd_kind[cres] == K.Bool and nd_num[cres] == 0) {
                    mk_bool 0;
                    push_out mk_bool;
                } elif left_acc == 1 {
                    push_out cres;
                } elif left_acc == 2 and left_cmp != 0 {
                    if cres != 0 and nd_kind[cres] == K.Bool and nd_num[cres] == 1 {
                        push_out left_cmp;
                    } else {
                        mk_cmp left_cmp, cres, 6;
                        push_out mk_cmp;
                    }
                } else {
                    set_err "不支持连续比较";
                }
            } else {
                push_out cres;
            }
        } else {
            set_err "未知运算符 " & $op;
        }
    }
}

proc apply_func name {
    local k = func_kind($name);
    if out_count < 1 {
        set_err "函数缺少参数";
    } else {
        local a = out_stack[out_count];
        out_count--;
        if parse_raw_mode {
            if $name == "csc" {
                local sn = new_node(K.Sin, a, 0, 0, 1, "");
                if sn != 0 {
                    add sn to raw_dens;
                    local m1 = new_node(K.Num, 0, 0, -1, 1, "");
                    if m1 != 0 {
                        local r = new_node(K.PowE, sn, m1, 0, 1, "");
                        if r != 0 { push_out r; }
                    }
                }
            } elif $name == "sec" {
                local cn = new_node(K.Cos, a, 0, 0, 1, "");
                if cn != 0 {
                    add cn to raw_dens;
                    local m1 = new_node(K.Num, 0, 0, -1, 1, "");
                    if m1 != 0 {
                        local r = new_node(K.PowE, cn, m1, 0, 1, "");
                        if r != 0 { push_out r; }
                    }
                }
            } elif $name == "cot" {
                local sn = new_node(K.Sin, a, 0, 0, 1, "");
                local cn = new_node(K.Cos, a, 0, 0, 1, "");
                if sn != 0 and cn != 0 {
                    add sn to raw_dens;
                    local m1 = new_node(K.Num, 0, 0, -1, 1, "");
                    if m1 != 0 {
                        local inv = new_node(K.PowE, sn, m1, 0, 1, "");
                        if inv != 0 {
                            local r = new_node(K.Mul, cn, inv, 0, 1, "");
                            if r != 0 { push_out r; }
                        }
                    }
                }
            } elif k < 0 {
                local r = new_node(K.Unknown, a, 0, 0, 1, $name);
                if r != 0 { push_out r; }
            } else {
                local r = new_node(k, a, 0, 0, 1, "");
                if r != 0 { push_out r; }
            }
        } elif $name == "csc" {
            mk_func K.Sin, a;
            local cs = mk_func;
            mk_pow cs, -1;
            push_out mk_pow;
        } elif $name == "sec" {
            mk_func K.Cos, a;
            local sc = mk_func;
            mk_pow sc, -1;
            push_out mk_pow;
        } elif $name == "cot" {
            mk_func K.Cos, a;
            local ct = mk_func;
            mk_func K.Sin, a;
            local st = mk_func;
            mk_pow st, -1;
            local si = mk_pow;
            mk_mul ct, si;
            push_out mk_mul;
        } elif k < 0 {
            mk_genfunc $name, a;
            push_out mk_genfunc;
        } else {
            mk_func k, a;
            push_out mk_func;
        }
    }
}

proc pop_apply {
    if os_count > 0 {
        local t = os_type[os_count];
        local prec = os_prec[os_count];
        local text = os_text[os_count];
        os_count--;
        if t == 1 {
            apply_bin text;
        } elif t == 2 {
            apply_unary;
        } elif t == 4 {
            apply_func text;
        } else {
            set_err "括号不匹配";
        }
    }
}

proc open_index {
    cs_depth++;
    if cs_depth > length(cs_type) {
        add K.Vec to cs_type;
        add 0 to cs_start;
        add 0 to pc_base;
        add "" to cs_data;
        add true to cs_index;
    } else {
        cs_type[cs_depth] = K.Vec;
        cs_start[cs_depth] = 0;
        pc_base[cs_depth] = out_count - 1;
        cs_data[cs_depth] = "";
        cs_index[cs_depth] = true;
    }
    pc_base[cs_depth] = out_count - 1;
    push_os 7, 0, "";
}

proc flush_index_ops {
    local done = false;
    until os_count == 0 or done {
        if os_type[os_count] == 7 {
            done = true;
        } else {
            pop_apply;
            if err != "" { done = true; }
        }
    }
}

proc close_index {
    if cs_depth == 0 {
        set_err "索引括号不匹配";
    } else {
        flush_index_ops;
        if os_count == 0 or os_type[os_count] != 7 {
            set_err "索引括号不匹配";
        } elif out_count != pc_base[cs_depth] + 2 {
            set_err "索引只能有一个表达式";
        } else {
            local idx = out_stack[out_count];
            out_count--;
            local base = out_stack[out_count];
            out_count--;
            local ixv = container_index(base, idx);
            if err == "" {
                os_count--;
                push_out ixv;
                cs_depth--;
            }
        }
    }
}

proc flush_fa_ops {
    local done = false;
    until os_count == 0 or done {
        if os_type[os_count] == 8 {
            done = true;
        } else {
            pop_apply;
            if err != "" { done = true; }
        }
    }
}

func fa_peek_bound_var(start_p) {
    local dep = 0;
    local commas = 0;
    local vstart = 0;
    local vend = 0;
    local q = $start_p;
    local stop = false;
    until q > token_count or stop {
        local qt = tk_type[q];
        if qt == T.End {
            stop = true;
        } elif qt == T.LP or qt == T.LBracket or qt == T.LBrace {
            dep++;
        } elif qt == T.RP or qt == T.RBracket or qt == T.RBrace {
            if dep == 0 {
                if commas == 1 { vend = q; }
                stop = true;
            } else {
                dep--;
            }
        } elif qt == T.Comma and dep == 0 {
            commas++;
            if commas == 1 {
                vstart = q + 1;
            } elif commas == 2 {
                vend = q;
                stop = true;
            }
        }
        q++;
    }
    if vstart > 0 and vend == vstart + 1 and tk_type[vstart] == T.Ident {
        return norm_ident(tk_text[vstart]);
    }
    return "";
}

func is_const_non_int_node(id) {
    if $id == 0 { return true; }
    local k = nd_kind[$id];
    if k == K.Float or k == K.BigFloat or k == K.Vec or k == K.List or k == K.Cmp or k == K.Bool or k == K.Nil or k == K.UN {
        return true;
    }
    if k == K.Num and nd_den[$id] != 1 {
        return true;
    }
    return false;
}

proc fa_begin fname, bvar {
    fa_depth++;
    if fa_depth > length(fa_sdata) {
        add fa_data to fa_sdata;
        add fa_base to fa_sbase;
        add fa_name to fa_sname;
        add fa_bvar to fa_sbvar;
    } else {
        fa_sdata[fa_depth] = fa_data;
        fa_sbase[fa_depth] = fa_base;
        fa_sname[fa_depth] = fa_name;
        fa_sbvar[fa_depth] = fa_bvar;
    }
    fa_data = "";
    fa_base = out_count;
    fa_name = $fname;
    fa_bvar = $bvar;
    if fa_bvar != "" {
        bound_push fa_bvar;
    }
    fa_active = true;
    push_os 8, 6, $fname;
}

proc fa_add {
    flush_fa_ops;
    if os_count == 0 or os_type[os_count] != 8 {
        set_err "makelist 参数错误";
    } elif out_count <= fa_base {
        set_err "makelist 参数为空";
    } else {
        local was_nonempty = length(fa_data) > 0;
        local v = out_stack[out_count];
        out_count--;
        fa_data &= v & ",";
        fa_base = out_count;
        if was_nonempty and length(fa_bvar) > 0 {
            bound_pop;
            fa_bvar = "";
        }
    }
}

proc close_makelist {
    flush_fa_ops;
    if os_count == 0 or os_type[os_count] != 8 {
        set_err "makelist 括号不匹配";
    } elif fa_data != "" and out_count <= fa_base {
        set_err "makelist 参数为空";
    } elif out_count > fa_base + 1 {
        set_err "表达式不完整";
    } else {
        if out_count > fa_base {
            local v = out_stack[out_count];
            out_count--;
            fa_data &= v & ",";
        }
        delete fa_args;
        local data = fa_data;
        local dp = 1;
        local dn = 0;
        until dp > length(data) {
            local dc = data[dp];
            if dc == "," {
                add dn to fa_args;
                dn = 0;
            } else {
                dn = dn * 10 + digit_value(dc);
            }
            dp++;
        }
        if fa_name == "makelist" {
            if length(fa_args) != 4 {
                set_err "makelist 需要 4 个参数";
            } else {
                do_makelist fa_args[1], fa_args[2], fa_args[3], fa_args[4];
                if err == "" {
                    os_count--;
                    push_out do_makelist;
                    fa_active = false;
                }
            }
        } elif fa_name == "cross" {
            if length(fa_args) != 2 {
                set_err "cross 需要 2 个参数";
            } else {
                cont_cross fa_args[1], fa_args[2];
                if err == "" {
                    os_count--;
                    push_out cont_cross;
                    fa_active = false;
                }
            }
        } elif fa_name == "dot" {
            if length(fa_args) != 2 {
                set_err "dot 需要 2 个参数";
            } else {
                cont_dot fa_args[1], fa_args[2];
                if err == "" {
                    os_count--;
                    push_out cont_dot;
                    fa_active = false;
                }
            }
        } elif fa_name == "mod" {
            if length(fa_args) != 2 {
                set_err "mod 需要 2 个参数";
            } else {
                local mv = mod_nodes(fa_args[1], fa_args[2]);
                if err == "" {
                    os_count--;
                    push_out mv;
                    fa_active = false;
                }
            }
        } elif fa_name == "cat" {
            if length(fa_args) != 2 {
                set_err "cat 需要 2 个参数";
            } elif nd_kind[fa_args[1]] == K.Nil {
                os_count--;
                push_out fa_args[2];
                fa_active = false;
            } elif nd_kind[fa_args[2]] == K.Nil {
                os_count--;
                push_out fa_args[1];
                fa_active = false;
            } else {
                cont_cat fa_args[1], fa_args[2];
                if err == "" {
                    os_count--;
                    push_out cont_cat;
                    fa_active = false;
                }
            }
        } elif fa_name == "psi" {
            if length(fa_args) == 1 or length(fa_args) == 2 {
                local ord = 0;
                if length(fa_args) == 2 {
                    ord = fa_args[2];
                } else {
                    mk_num 0, 1;
                    ord = mk_num;
                }
                psi_make fa_args[1], ord;
                if err == "" {
                    os_count--;
                    push_out psi_make;
                    fa_active = false;
                }
            } else {
                set_err "Psi 需要 1 或 2 个参数";
            }
        } elif fa_name == "rootof" {
            if length(fa_args) != 2 {
                set_err "rootOf 需要系数向量和根序号";
            } else {
                rootof_make fa_args[1], fa_args[2];
                if err == "" {
                    os_count--;
                    push_out rootof_make;
                    fa_active = false;
                }
            }
        } elif fa_name == "sum" or fa_name == "prod" {
            if length(fa_args) == 1 {
                if fa_name == "sum" { cont_sum fa_args[1]; }
                else { cont_prod fa_args[1]; }
                if err == "" {
                    os_count--;
                    if fa_name == "sum" { push_out cont_sum; }
                    else { push_out cont_prod; }
                    fa_active = false;
                }
            } elif length(fa_args) == 4 {
                sum_range fa_args[1], fa_args[2], fa_args[3], fa_args[4], fa_name == "prod";
                if err == "" {
                    os_count--;
                    push_out sum_range;
                    fa_active = false;
                } elif (err == "sum 范围必须是整数" or err == "符号求和只支持多项式") and nd_kind[fa_args[2]] == K.Var and not is_const_non_int_node(fa_args[3]) and not is_const_non_int_node(fa_args[4]) {
                    soft_unsolved_sum = true;
                }
            } else {
                set_err "sum/prod 需要 1 或 4 个参数";
            }
        } else {
            set_err "未知多参数函数";
        }
    }
    if fa_depth > 0 {
        if fa_bvar != "" {
            bound_pop;
        }
        local closed_depth = fa_depth;
        fa_depth--;
        if fa_depth > 0 {
            fa_data = fa_sdata[closed_depth];
            fa_base = fa_sbase[closed_depth];
            fa_name = fa_sname[closed_depth];
            fa_bvar = fa_sbvar[closed_depth];
            fa_active = true;
        } else {
            fa_bvar = "";
            fa_active = false;
        }
    }
}

func is_atom_prev(t) {
    return $t == T.Num or $t == T.Ident or $t == T.RP or $t == T.RBracket or $t == T.RBrace;
}

func is_unary_context(t) {
    return $t == T.End or $t == T.Op or $t == T.LP or $t == T.Comma or $t == T.LBracket or $t == T.LBrace;
}

list pt_bv_stk;
var parse_depth = 0;

proc parse_tokens {
    parse_depth++;
    add length(bound_vars) to pt_bv_stk;
    delete os_type;
    delete os_prec;
    delete os_text;
    os_count = 0;
    delete out_stack;
    delete out_cmp_acc;
    delete out_cmp_node;
    out_count = 0;
    parse_ok = true;
    cs_depth = 0;
    fa_active = false;
    fa_bvar = "";
    fa_depth = 0;
    if parse_raw_mode {
        delete raw_dens;
    }
    soft_unsolved_sum = false;
    local p = 1;
    local prev = T.End;
    until tk_type[p] == T.End or parse_ok == false or err != "" {
        local t = tk_type[p];
        if t == T.Sci {
            mk_bigfloat tk_text[p];
            if err == "" {
                push_out mk_bigfloat;
                p++;
                prev = t;
            } else {
                parse_ok = false;
            }
        } elif t == T.Num {
            local bnode = 0;
            if tk_big[p] == true or length(tk_text[p]) > 15 {
                bnode = mk_big_decimal(tk_text[p]);
            } else {
                mk_num tk_num[p], tk_den[p];
                bnode = mk_num;
            }
            if err != "" {
                parse_ok = false;
            } else {
                push_out bnode;
                p++;
                prev = t;
            }
        } elif t == T.Ident {
            local name = norm_ident(tk_text[p]);
            local bound = bind_lookup(name);
            if bound != 0 {
                push_out bound;
                p++;
                prev = t;
            } elif name == "and" {
                local pop_a = true;
                until os_count == 0 or pop_a == false or err != "" {
                    local tta = os_type[os_count];
                    if tta == 1 or tta == 2 {
                        pop_apply;
                    } else {
                        pop_a = false;
                    }
                }
                if err == "" and parse_ok {
                    push_os 1, 0, "and";
                    p++;
                    prev = T.Op;
                }
            } elif (name == "makelist" or name == "cross" or name == "dot" or name == "sum" or name == "prod" or name == "cat" or name == "mod" or name == "psi" or name == "rootof") and tk_type[p + 1] == T.LP {
                local bv = "";
                if name == "makelist" or name == "sum" or name == "prod" {
                    bv = fa_peek_bound_var(p + 2);
                }
                fa_begin name, bv;
                p += 2;
                prev = T.LP;
            } elif tk_type[p + 1] == T.LP {
                push_os 4, 6, name;
                p++;
                prev = T.Ident;
            } elif func_kind(name) >= 0 or is_known_specfunc(name) or name == "rootof" {
                set_err "函数 " & name & " 需要括号";
                parse_ok = false;
            } else {
                mk_var name;
                if err != "" {
                    parse_ok = false;
                } else {
                    push_out mk_var;
                    p++;
                    prev = t;
                }
            }
        } elif t == T.Op {
            local op = tk_text[p];
            if ("#" & op) == "#!" {
                if is_unary_context(prev) or out_count < 1 {
                    set_err "一元运算缺少操作数";
                    parse_ok = false;
                } else {
                    local fa = out_stack[out_count];
                    out_count--;
                    if parse_raw_mode {
                        local fn = new_node(K.Unknown, fa, 0, 0, 1, "factorial");
                        if fn != 0 { push_out fn; }
                    } else {
                        mk_genfunc "factorial", fa;
                        if err == "" and mk_genfunc != 0 { push_out mk_genfunc; }
                    }
                    if err == "" {
                        p++;
                        prev = T.RP;
                    } else {
                        parse_ok = false;
                    }
                }
            } elif op == "-" and is_unary_context(prev) {
                push_os 2, 4, "-";
                p++;
                prev = t;
            } elif op == "+" and is_unary_context(prev) {
                p++;
                prev = T.Op;
            } else {
                local prec = 2;
                if op == "*" or op == "/" or op == "%" {
                    prec = 3;
                } elif op == "^" {
                    prec = 5;
                } elif cmp_op_code(op) >= 0 {
                    prec = 1;
                }
                local popping = true;
                until os_count == 0 or popping == false or err != "" {
                    local tt = os_type[os_count];
                    if tt == 1 or tt == 2 {
                        local tp = os_prec[os_count];
                        if tp > prec or (tp == prec and op != "^") {
                            if prec == 1 and tt == 1 and tp == 1 and out_count >= 2 {
                                local chain_rhs = out_stack[out_count];
                                pop_apply;
                                if err == "" and out_count >= 1 {
                                    local res1 = out_stack[out_count];
                                    local acc1 = 2;
                                    local cmp1 = 0;
                                    if res1 != 0 and nd_kind[res1] == K.Bool {
                                        acc1 = nd_num[res1];
                                    } elif res1 != 0 and nd_kind[res1] == K.Cmp {
                                        cmp1 = res1;
                                    }
                                    out_stack[out_count] = chain_rhs;
                                    out_cmp_acc[out_count] = acc1;
                                    out_cmp_node[out_count] = cmp1;
                                }
                            } else {
                                pop_apply;
                            }
                        } else {
                            popping = false;
                        }
                    } else {
                        popping = false;
                    }
                }
                if err == "" and parse_ok {
                    push_os 1, prec, op;
                    p++;
                    prev = t;
                }
            }
        } elif t == T.LP {
            push_os 3, 0, "(";
            p++;
            prev = t;
        } elif t == T.RP {
            local found = false;
            local is_make = false;
            until os_count == 0 or found {
                local ot = os_type[os_count];
                if ot == 3 or ot == 8 {
                    found = true;
                    if ot == 8 { is_make = true; }
                } else {
                    pop_apply;
                    if err != "" {
                        found = true;
                        parse_ok = false;
                    }
                }
            }
            if found == false {
                set_err "括号不匹配";
                parse_ok = false;
            } elif parse_ok and is_make {
                close_makelist;
                if err == "" {
                    p++;
                    prev = t;
                } else {
                    parse_ok = false;
                }
            } elif parse_ok {
                os_count--;
                if os_count > 0 and os_type[os_count] == 4 {
                    local fname = os_text[os_count];
                    os_count--;
                    apply_func fname;
                }
                if err == "" {
                    p++;
                    prev = t;
                } else {
                    parse_ok = false;
                }
            }
        } elif t == T.LBracket {
            if is_atom_prev(prev) {
                open_index;
            } else {
                open_container K.Vec;
            }
            p++;
            prev = t;
        } elif t == T.LBrace {
            if tk_type[p + 1] == T.RBrace {
                ctb_begin K.List;
                ctb_end;
                push_out ctb_out;
                p += 2;
                prev = T.RBrace;
            } else {
                open_container K.List;
                p++;
                prev = t;
            }
        } elif t == T.RBracket {
            if cs_depth > 0 and cs_index[cs_depth] {
                close_index;
            } else {
                close_container 5;
            }
            if err == "" { p++; prev = t; } else { parse_ok = false; }
        } elif t == T.RBrace {
            close_container 6;
            if err == "" { p++; prev = t; } else { parse_ok = false; }
        } elif t == T.Comma {
            local si = os_count;
            local delim = 0;
            until si < 1 or delim != 0 {
                local sot = os_type[si];
                if sot == 3 or sot == 5 or sot == 6 or sot == 7 or sot == 8 {
                    delim = sot;
                }
                si--;
            }
            if delim == 8 {
                fa_add;
                if err == "" { p++; prev = t; } else { parse_ok = false; }
            } elif delim == 7 {
                set_err "索引只能有一个表达式";
                parse_ok = false;
            } elif delim == 5 or delim == 6 {
                container_element;
                if err == "" { p++; prev = t; } else { parse_ok = false; }
            } else {
                set_err "函数只接受一个参数";
                parse_ok = false;
            }
        } else {
            set_err "无法解析的记号";
            parse_ok = false;
        }
    }
    if parse_ok and err == "" {
        if cs_depth > 0 {
            set_err "列表括号未闭合";
            parse_ok = false;
        }
    }
    if parse_ok and err == "" {
        until os_count == 0 or parse_ok == false or err != "" {
            if os_type[os_count] == 3 or os_type[os_count] == 4 {
                set_err "括号或函数未闭合";
                parse_ok = false;
            } else {
                pop_apply;
                if err != "" {
                    parse_ok = false;
                }
            }
        }
    }
    if parse_ok and err == "" {
        if out_count != 1 {
            set_err "表达式不完整";
            parse_ok = false;
        } else {
            parse_root = out_stack[1];
        }
    }
    local bv_base = 0;
    if length(pt_bv_stk) > 0 {
        bv_base = pt_bv_stk[length(pt_bv_stk)];
        delete pt_bv_stk[length(pt_bv_stk)];
    }
    until length(bound_vars) <= bv_base {
        bound_pop;
    }
    fa_depth = 0;
    fa_active = false;
    fa_bvar = "";
    if parse_depth > 0 { parse_depth--; }
}

func mk_big_decimal(t) {
    local s = $t;
    local dot = 0;
    local i = 1;
    until i > length(s) {
        if s[i] == "." {
            dot = i;
            i = length(s) + 1;
        } else { i++; }
    }
    if dot == 0 {
        mk_big s;
        return mk_big;
    }
    local ip = substr(s, 1, dot - 1);
    local fp = substr(s, dot + 1, length(s));
    local digits = ip & fp;
    local st = 1;
    until st >= length(digits) or digits[st] != "0" { st++; }
    digits = substr(digits, st, length(digits));
    if digits == "" or digits == "0" {
        mk_num 0, 1;
        return mk_num;
    }
    local k = length(fp);
    local den = "1";
    local z = 1;
    until z > k { den = den & "0"; z++; }
    local guard = 0;
    until guard >= k + 1 {
        local lg = length(digits);
        local ld = length(den);
        local lastn = digits[lg];
        local lastd = den[ld];
        local evenn = lastn == "0" or lastn == "2" or lastn == "4" or lastn == "6" or lastn == "8";
        local evend = lastd == "0" or lastd == "2" or lastd == "4" or lastd == "6" or lastd == "8";
        local five = lastn == "0" or lastn == "5";
        local fived = lastd == "0" or lastd == "5";
        if evenn and evend {
            bi_div_str digits, "2";
            digits = bi_div_str;
            bi_div_str den, "2";
            den = bi_div_str;
            guard++;
        } elif five and fived {
            bi_div_str digits, "5";
            digits = bi_div_str;
            bi_div_str den, "5";
            den = bi_div_str;
            guard++;
        } else {
            guard = k + 1;
        }
    }
    if length(digits) <= 15 and length(den) <= 15 {
        local nn_val = digits + 0;
        local dd_val = den + 0;
        if nn_val <= MAX_SAFE and dd_val <= MAX_SAFE {
            mk_num nn_val, dd_val;
            return mk_num;
        }
    }
    mk_big digits;
    local nn = mk_big;
    if den == "1" { return nn; }
    mk_big den;
    local dd = mk_big;
    mk_pow dd, -1;
    local inv = mk_pow;
    mk_mul nn, inv;
    return mk_mul;
}

proc parse_text s {
    lex $s;
    if lex_ok == false {
        parse_ok = false;
    } else {
        parse_tokens;
    }
    parse_text = 0;
}
