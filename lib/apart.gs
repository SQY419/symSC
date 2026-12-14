# Partial fraction decomposition: apart(expr[, var]).
# AST assembly lives in lang/alg.sl; content/chain helpers and command glue
# stay native here.

var apart_neg = 0;
var apart_cn = 1;
var apart_cd = 1;

proc apart_set_content fi, kk {
    apart_cn = 1;
    apart_cd = 1;
    local g = 0;
    local L = 1;
    local allnum = 1;
    local c = 1;
    until c > length(irr_soln) {
        if irr_colfi[c] == $fi and irr_colk[c] == $kk {
            local coef = irr_soln[c];
            if is_zero(coef) == false {
                if nd_kind[coef] != K.Num {
                    allnum = 0;
                } else {
                    g = gcd_i(g, nd_num[coef]);
                    local d = nd_den[coef];
                    local g_lcm = gcd_i(L, d);
                    local q_lcm = d / g_lcm;
                    if not safe_mul_ok(L, q_lcm) {
                        allnum = 0;
                    } else {
                        L = L * q_lcm;
                    }
                }
            }
        }
        c++;
    }
    if allnum == 0 or g == 0 or g == L {
        return 0;
    }
    apart_cn = g;
    apart_cd = L;
    return 1;
}

proc apart_chain out, term {
    local id = new_node(K.Add, $out, $term, 0, 1, "");
    if id != 0 {
        local dg = nd_deg[$out];
        if nd_deg[$term] > dg {
            dg = nd_deg[$term];
        }
        nd_deg[id] = dg;
        nd_sig[id] = "A[" & nd_sig[$out] & ";" & nd_sig[$term] & "]";
    }
    apart_chain = id;
}

var apart_root = 0;
var apart_node = 0;
var apart_vname = "x";
var apart_state = 2;

proc apart_prepare etext, vtext {
    apart_state = 2;
    apart_root = 0;
    apart_node = 0;
    apart_vname = "x";
    parse_text $etext;
    if parse_ok == false {
        set_err "无法解析表达式";
        return 0;
    }
    apart_root = parse_root;
    local vname = "x";
    local have = 0;
    if trim($vtext) != "" {
        parse_text trim($vtext);
        if parse_ok == false or nd_kind[parse_root] != K.Var {
            set_err "apart 的变量无效";
            return 0;
        }
        vname = nd_txt[parse_root];
        have = 1;
    }
    if have == 0 {
        collect_vars_ast apart_root;
        if pv_count == 1 {
            vname = pv_name[1];
        }
    }
    apart_vname = vname;
    local r = vm_alg_run(5, apart_root, vname, 0);
    if err != "" {
        return 0;
    }
    if r == 0 {
        apart_state = 1;
        return 0;
    }
    apart_node = r;
    apart_state = 0;
    return 1;
}
