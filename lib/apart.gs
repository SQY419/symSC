# Partial fraction decomposition: apart(expr[, var]).
#
# The coefficient work is shared with the rational integrator: irr_setup_partial
# (lib/integrate.gs) decomposes
#
#   e = poly + sum_c  soln[c]*x^colx[c] / fac[colfi[c]]^colk[c]
#
# over Q and leaves the polynomial part in irr_part_ast.  This module only
# turns the proper part into AST terms; no integration is involved.

list apart_order;
var apart_neg = 0;
var apart_cn = 1;
var apart_cd = 1;

# Rational content of one group's numeric numerator coefficients, kept
# positive.  Dividing it out leaves a primitive numerator, so 1/2*x - 1/2 is
# printed as (x - 1)/(2*(x^2 + 1)) instead of (1/2*x - 1/2)/(x^2 + 1).
# Symbolic coefficients (parameters) leave the content at 1.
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

# Sign of the numerator coefficient at the highest power of x in one
# (factor, multiplicity) group: 1 when that coefficient is negative.
func apart_lead_neg(fi, kk) {
    local lead = -1;
    local c = 1;
    until c > length(irr_soln) {
        if irr_colfi[c] == $fi and irr_colk[c] == $kk {
            if irr_colx[c] > lead and is_zero(irr_soln[c]) == false {
                lead = irr_colx[c];
            }
        }
        c++;
    }
    if lead < 0 {
        return 0;
    }
    c = 1;
    until c > length(irr_soln) {
        if irr_colfi[c] == $fi and irr_colk[c] == $kk and irr_colx[c] == lead {
            sign_of irr_soln[c];
            if sign_of == -1 {
                return 1;
            }
        }
        c++;
    }
    return 0;
}

# Build the numerator of one (factor, multiplicity) group: the columns of that
# group are soln[c]*x^shift, low powers first.
func apart_num_ast(fi, kk, v) {
    apart_neg = 0;
    local num = 0;
    local c = 1;
    until c > length(irr_soln) {
        if irr_colfi[c] == $fi and irr_colk[c] == $kk {
            local coef = irr_soln[c];
            if is_zero(coef) == false {
                if (apart_cn != 1 or apart_cd != 1) and nd_kind[coef] == K.Num {
                    rat_div nd_num[coef], nd_den[coef], apart_cn, apart_cd;
                    if rok == false or err != "" {
                        if err == "" { set_err "部分分式系数溢出"; }
                        return 0;
                    }
                    mk_num rn, rd;
                    if mk_num == 0 or err != "" {
                        if err == "" { set_err "部分分式构造失败"; }
                        return 0;
                    }
                    coef = mk_num;
                }
                local shift = irr_colx[c];
                local term = coef;
                if shift > 0 {
                    mk_var $v;
                    local x = mk_var;
                    mk_pow x, shift;
                    local xp = mk_pow;
                    if x == 0 or xp == 0 or err != "" {
                        if err == "" { set_err "部分分式构造失败"; }
                        return 0;
                    }
                    local mul_node = irr_mul(coef, xp);
                    if mul_node == 0 or err != "" {
                        if err == "" { set_err "部分分式构造失败"; }
                        return 0;
                    }
                    term = integ_simp(mul_node);
                    if term == 0 or err != "" {
                        if err == "" { set_err "部分分式化简失败"; }
                        return 0;
                    }
                }
                if num == 0 {
                    num = term;
                } else {
                    local sum_node = irr_add(num, term);
                    if sum_node == 0 or err != "" {
                        if err == "" { set_err "部分分式累加溢出"; }
                        return 0;
                    }
                    num = integ_simp(sum_node);
                    if num == 0 or err != "" {
                        if err == "" { set_err "部分分式化简失败"; }
                        return 0;
                    }
                }
            }
        }
        c++;
    }
    # Keep the numerator's leading coefficient positive and report that the
    # sign was moved out, so -(x + 2)/(x^2 + 1)^2 reads without "(-x - 2)".
    # The leading coefficient is the one at the highest power of x in this
    # group; a symbolic sign (unknown) leaves the term untouched.
    if num != 0 {
        local lneg = apart_lead_neg($fi, $kk);
        if err != "" { return 0; }
        if lneg == 1 {
            mk_neg num;
            num = mk_neg;
            if num == 0 or err != "" {
                if err == "" { set_err "部分分式构造失败"; }
                return 0;
            }
            apart_neg = 1;
        }
    }
    return num;
}

# Order factors by degree, then by signature: x before x^2 + 1 before a
# quartic, so the decomposition reads from the simplest factor onwards.
proc apart_sort_factors {
    delete apart_order;
    local nf = length(irr_fac);
    local i = 1;
    until i > nf {
        add i to apart_order;
        i++;
    }
    i = 2;
    until i > nf {
        local key = apart_order[i];
        local j = i - 1;
        local placing = true;
        until j < 1 or placing == false {
            local prev = apart_order[j];
            local keep = false;
            local dp = irr_fdeg[prev];
            local dk = irr_fdeg[key];
            if dp < dk {
                keep = true;
            } elif dp == dk and nd_sig[irr_fac[prev]] <= nd_sig[irr_fac[key]] {
                keep = true;
            }
            if keep {
                placing = false;
            } else {
                apart_order[j + 1] = prev;
                j--;
            }
        }
        apart_order[j + 1] = key;
        i++;
    }
}

# Left-associative Add that keeps the caller's term order.  mk_add sorts the
# terms by degree and signature, which is right for simplification but would
# scramble the factor order chosen above.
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

# sum over (factor, multiplicity) of numerator / factor^k.
func apart_ast_factors(v) {
    apart_sort_factors;
    local out = 0;
    local oi = 1;
    until oi > length(apart_order) {
        local fi = apart_order[oi];
        local f = irr_fac[fi];
        local k = 1;
        until k > irr_fmult[fi] {
            apart_set_content fi, k;
            local num = apart_num_ast(fi, k, $v);
            if err != "" { return 0; }
            local neg = apart_neg;
            if num != 0 {
                local den = f;
                if k > 1 {
                    mk_pow f, k;
                    den = mk_pow;
                    if den == 0 or err != "" {
                        if err == "" { set_err "部分分式构造失败"; }
                        return 0;
                    }
                }
                local term = integ_div(num, den);
                if term == 0 or err != "" {
                    if err == "" { set_err "部分分式构造失败"; }
                    return 0;
                }
                if apart_cn != 1 or apart_cd != 1 {
                    mk_num apart_cn, apart_cd;
                    local cf = mk_num;
                    if cf == 0 or err != "" {
                        if err == "" { set_err "部分分式构造失败"; }
                        return 0;
                    }
                    mk_mul cf, term;
                    term = mk_mul;
                    if term == 0 or err != "" {
                        if err == "" { set_err "部分分式构造失败"; }
                        return 0;
                    }
                }
                if neg == 1 {
                    mk_neg term;
                    term = mk_neg;
                    if term == 0 or err != "" {
                        if err == "" { set_err "部分分式构造失败"; }
                        return 0;
                    }
                }
                if out == 0 {
                    out = term;
                } else {
                    apart_chain out, term;
                    out = apart_chain;
                    if out == 0 or err != "" {
                        if err == "" { set_err "部分分式构造失败"; }
                        return 0;
                    }
                }
            }
            k++;
        }
        oi++;
    }
    return out;
}

# Entry point.  Returns the decomposition, or 0 when the input is not a
# rational function over Q that this module can factor.
func apart_run(e, v) {
    irr_mode = 0;
    err = "";
    # Combine sums of fractions first: apart(1/x + 1/(x+1), x) should behave
    # like apart((2*x+1)/(x^2+x), x).
    local src = integ_combine($e);
    if src == 0 or err != "" {
        err = "";
        src = $e;
    }
    if irr_setup_partial(src, $v) == 0 {
        return 0;
    }
    local out = irr_part_ast;
    local frac = apart_ast_factors($v);
    if err != "" {
        return 0;
    }
    if frac != 0 {
        if out == 0 {
            out = frac;
        } else {
            apart_chain out, frac;
            out = apart_chain;
            if out == 0 or err != "" {
                if err == "" { set_err "部分分式构造失败"; }
                return 0;
            }
        }
    }
    if out == 0 {
        mk_num 0, 1;
        out = mk_num;
    }
    return out;
}

# ---- command glue --------------------------------------------------------
#
# apart_state: 0 = apart_node holds the decomposition, 1 = the input is not a
# rational function this module can split (the caller echoes it), 2 = error.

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
        # No variable given: use the only variable the expression mentions.
        collect_vars_ast apart_root;
        if pv_count == 1 {
            vname = pv_name[1];
        }
    }
    apart_vname = vname;
    local r = apart_run(apart_root, vname);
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
