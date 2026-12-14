# Univariate polynomial factorization over Q.
#
# This is a direct GoboScript port of the algorithm in polyfactor1.sb3:
#   * pull out the integer content and positive leading sign
#   * extract x factors
#   * find rational linear factors
#   * for degree > 3, run a shifted Kronecker search (integer arithmetic)
#   * emit primitive integer factors into pf_fcoeffs / pf_fidx
#
# The coefficients are stored high-degree first, matching the reference
# project.  All arithmetic after conversion is over Z; rational content is
# kept separately as an AST node.

# --- polynomial conversion helpers ---------------------------------------

func fac_is_zero(h) {
    return upoly_is_zero($h);
}

func fac_gcd_int(a, b) {
    local x = abs($a);
    local y = abs($b);
    if y == 0 {
        return x;
    }
    until y == 0 {
        local t = x % y;
        x = y;
        y = t;
    }
    return x;
}

func fac_lcm_int(a, b) {
    if $a == 0 or $b == 0 {
        return 0;
    }
    local g = fac_gcd_int($a, $b);
    local q = abs($a) / g;
    if abs($b) > floor(MAX_SAFE / q) {
        set_err "因式分解规模超限";
        return 1;
    }
    return q * abs($b);
}

# Dense univariate polynomial in `vname`; reject any other variable.
func fac_from_ast(e, vname) {
    local vn = norm_ident($vname);
    collect_vars_ast $e;
    local i = 1;
    until i > pv_count {
        if pv_name[i] != vn {
            set_err "因式分解暂只支持一元多项式";
            return 0;
        }
        i++;
    }
    pv_add vn;
    poly_from_ast $e;
    if poly_ok == false or err != "" {
        set_err "因式分解只支持多项式";
        return 0;
    }
    upoly_from_poly poly_from_ast, 128;
    if poly_ok == false or err != "" {
        set_err "因式分解规模超限";
        return 0;
    }
    return upoly_from_poly;
}

func fac_content(h) {
    local d = upoly_deg($h);
    local gn = 0;
    local ld = 1;
    local i = 0;
    until i > d {
        if up_n($h, i) != 0 {
            gn = fac_gcd_int(gn, up_n($h, i));
            ld = fac_lcm_int(ld, up_d($h, i));
        }
        i++;
    }
    if gn == 0 {
        mk_num 0, 1;
        return mk_num;
    }
    local sign = 1;
    if up_n($h, d) < 0 {
        sign = -1;
    }
    if gn > MAX_SAFE or ld > MAX_SAFE {
        frac_node ((sign * gn) & ""), (ld & "");
        return frac_node;
    }
    mk_num sign * gn, ld;
    return mk_num;
}

func fac_primitive(h) {
    local c = fac_content($h);
    local cn = nd_num[c];
    local cd = nd_den[c];
    upoly_copy $h;
    local out = upoly_copy;
    if cn == 0 {
        return out;
    }
    local d = upoly_deg(out);
    local i = 0;
    until i > d {
        rat_div up_n(out, i), up_d(out, i), cn, cd;
        if rok == false {
            set_err "因式分解规模超限";
            return 0;
        }
        up_set out, i, rn, rd;
        i++;
    }
    upoly_trim out;
    return out;
}

# --- work lists and scalar state -----------------------------------------

list pf_coeffs;
list pf_cur;
list pf_div;
list pf_fcoeffs;
list pf_fidx;

var fac_vname = "0";

proc pf_reset {
    delete pf_coeffs;
    delete pf_cur;
    delete pf_div;
    delete pf_fcoeffs;
    delete pf_fidx;
    fac_vname = "0";
}

# --- small list helpers ---------------------------------------------------

proc pf_trim_cur {
    local done = false;
    until done {
        if length(pf_cur) <= 1 {
            done = true;
        } elif pf_cur[1] != 0 {
            done = true;
        } else {
            delete pf_cur[1];
        }
    }
}

# --- output ---------------------------------------------------------------

proc pf_emitcur {
    add length(pf_fcoeffs) + 1 to pf_fidx;
    local i = 1;
    until i > length(pf_cur) {
        add pf_cur[i] to pf_fcoeffs;
        i++;
    }
}

proc pf_emitdiv {
    add length(pf_fcoeffs) + 1 to pf_fidx;
    local i = 1;
    until i > length(pf_div) {
        add pf_div[i] to pf_fcoeffs;
        i++;
    }
}

# --- driver ---------------------------------------------------------------

func pf_factor_primitive() {
    delete pf_fcoeffs;
    delete pf_fidx;
    delete pf_cur;
    local i = 1;
    until i > length(pf_coeffs) {
        add pf_coeffs[i] to pf_cur;
        i++;
    }
    pf_trim_cur;
    if length(pf_cur) <= 1 {
        return 0;
    }
    local again = true;
    until again == false {
        if length(pf_cur) <= 1 {
            again = false;
        } elif pf_cur[length(pf_cur)] != 0 {
            again = false;
        } else {
            delete pf_div;
            add 1 to pf_div;
            add 0 to pf_div;
            pf_emitdiv;
            delete pf_cur[length(pf_cur)];
        }
    }
    if length(pf_cur) <= 1 {
        return 0;
    }
    if length(pf_cur) == 2 {
        pf_emitcur;
        return 0;
    }
    # Bridge to the polynomial-time Berlekamp-Hensel univariate factorizer
    # (lib/mfactor.gs :: ufactor) so composite constants never hit Kronecker's
    # 300,000-combination cutoff or hang the VM.
    MF_ERR = "";
    delete POOL;
    delete COEF;
    local ulen = length(pf_cur);
    p_new ulen;
    local uoff = RES;
    local k = 0;
    until k >= ulen {
        POOL[uoff + k] = pf_cur[ulen - k];
        k++;
    }
    ufactor uoff, ulen;
    if MF_ERR != "" or err != "" {
        delete POOL;
        delete pf_fidx;
        delete pf_fcoeffs;
        return 0;
    }
    local fi = 1;
    until fi > length(UF_OFF) {
        local fo = UF_OFF[fi];
        local fl = u_trim(fo, UF_LEN[fi]);
        local mult = UF_MULT[fi];
        if fl > 1 {
            local sign_flip = 1;
            if POOL[fo + fl - 1] < 0 { sign_flip = -1; }
            local m = 1;
            until m > mult {
                add length(pf_fcoeffs) + 1 to pf_fidx;
                local j = fl - 1;
                until j < 0 {
                    add (POOL[fo + j] * sign_flip) to pf_fcoeffs;
                    j--;
                }
                m++;
            }
        }
        fi++;
    }
    delete POOL;
    return 0;
}

# --- AST construction -----------------------------------------------------

func pf_factor_ast(start, end) {
    local sum = 0;
    local k = 0;
    until $start + k > $end {
        local coef = pf_fcoeffs[$start + k];
        local exp = $end - ($start + k);
        if coef != 0 {
            local term = 0;
            local ac = abs(coef);
            if exp > 0 {
                mk_var fac_vname;
                local vn = mk_var;
                mk_pow vn, exp;
                local p = mk_pow;
                if coef == 1 {
                    term = p;
                } elif coef == -1 {
                    mk_neg p;
                    term = mk_neg;
                } else {
                    local cn = 0;
                    if ac > MAX_SAFE {
                        mk_big (ac & "");
                        cn = mk_big;
                    } else {
                        mk_num ac, 1;
                        cn = mk_num;
                    }
                    mk_mul cn, p;
                    if coef < 0 {
                        mk_neg mk_mul;
                        term = mk_neg;
                    } else {
                        term = mk_mul;
                    }
                }
            } else {
                local cn0 = 0;
                if ac > MAX_SAFE {
                    mk_big (ac & "");
                    cn0 = mk_big;
                } else {
                    mk_num ac, 1;
                    cn0 = mk_num;
                }
                if coef < 0 {
                    mk_neg cn0;
                    term = mk_neg;
                } else {
                    term = cn0;
                }
            }
            if sum == 0 {
                sum = term;
            } else {
                mk_add sum, term;
                sum = mk_add;
            }
        }
        k++;
    }
    if sum == 0 {
        mk_num 0, 1;
        sum = mk_num;
    }
    return sum;
}

func fac_legacy_run(e, vname) {
    local saved_ms = MAX_SAFE;
    MAX_SAFE = 9007199254740991;
    pf_reset;
    fac_vname = norm_ident($vname);
    local h = fac_from_ast($e, $vname);
    if h == 0 {
        MAX_SAFE = saved_ms;
        return 0;
    }
    if fac_is_zero(h) {
        MAX_SAFE = saved_ms;
        mk_num 0, 1;
        return mk_num;
    }
    local hp = fac_primitive(h);
    local d = upoly_deg(hp);
    if d == 0 {
        MAX_SAFE = saved_ms;
        local c0 = fac_content(h);
        if is_one(c0) {
            mk_num 1, 1;
            return mk_num;
        }
        return c0;
    }
    delete pf_coeffs;
    local i = d;
    until i < 0 {
        add up_n(hp, i) to pf_coeffs;
        i--;
    }
    local dummy = pf_factor_primitive();
    MAX_SAFE = saved_ms;
    local nf = length(pf_fidx);
    if nf == 0 {
        set_err "因式分解失败";
        return 0;
    }
    local c = fac_content(h);
    local prod = 0;
    mk_num 1, 1;
    prod = mk_num;
    if is_one(c) == false {
        mk_mul prod, c;
        prod = mk_mul;
    }
    local fi = 1;
    until fi > nf {
        local start = pf_fidx[fi];
        local end = length(pf_fcoeffs);
        if fi < nf {
            end = pf_fidx[fi + 1] - 1;
        }
        local fnode = pf_factor_ast(start, end);
        mk_mul prod, fnode;
        prod = mk_mul;
        fi++;
    }
    return prod;
}

# Public entry point.  Keep the original univariate path byte-for-byte (it is
# also used by solve/integrate), and route genuinely multivariate inputs to
# the ported gobopoly engine.
func factor_run(e, vname, has_var) {
    collect_vars_ast $e;
    if pv_count >= 2 {
        return mf_factor_run($e, $vname, $has_var);
    }
    local tv = $vname;
    if pv_count == 1 and $has_var == 0 {
        tv = pv_name[1];
    }
    local r = fac_legacy_run($e, tv);
    if (r == 0 or err != "") and err != "因式分解的变量无效" and not ($has_var == 1 and err == "因式分解暂只支持一元多项式") {
        err = "";
        return mf_factor_run($e, tv, $has_var);
    }
    return r;
}
