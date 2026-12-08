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
    return abs($a / g * $b);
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
list pf_quo;
list pf_rem;
list pf_cand;
list pf_gy;
list pf_bs;
list pf_nn;
list pf_vals;
list pf_ds;
list pf_dstart;
list pf_dlen;
list pf_pfx;
list pf_cnt;
list pf_bx;
list pf_by;
list pf_fcoeffs;
list pf_fidx;

var pf_okd = 0;
var pf_sft = 0;
var pf_factd = 1;
var fac_vname = "0";

proc pf_reset {
    delete pf_coeffs;
    delete pf_cur;
    delete pf_div;
    delete pf_quo;
    delete pf_rem;
    delete pf_cand;
    delete pf_gy;
    delete pf_bs;
    delete pf_nn;
    delete pf_vals;
    delete pf_ds;
    delete pf_dstart;
    delete pf_dlen;
    delete pf_pfx;
    delete pf_cnt;
    delete pf_bx;
    delete pf_by;
    delete pf_fcoeffs;
    delete pf_fidx;
    pf_okd = 0;
    pf_sft = 0;
    pf_factd = 1;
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

proc pf_trim_quo {
    local done = false;
    until done {
        if length(pf_quo) <= 1 {
            done = true;
        } elif pf_quo[1] != 0 {
            done = true;
        } else {
            delete pf_quo[1];
        }
    }
}

proc pf_trim_rem {
    local done = false;
    until done {
        if length(pf_rem) <= 1 {
            done = true;
        } elif pf_rem[1] != 0 {
            done = true;
        } else {
            delete pf_rem[1];
        }
    }
}

proc pf_trim_cand {
    local done = false;
    until done {
        if length(pf_cand) <= 1 {
            done = true;
        } elif pf_cand[1] != 0 {
            done = true;
        } else {
            delete pf_cand[1];
        }
    }
}

proc pf_trim_gy {
    local done = false;
    until done {
        if length(pf_gy) <= 1 {
            done = true;
        } elif pf_gy[1] != 0 {
            done = true;
        } else {
            delete pf_gy[1];
        }
    }
}

func pf_igcd(a, b) {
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

func pf_comb(nn, kk) {
    local c = 1;
    local u = $kk;
    local diff = $nn - $kk;
    if u > diff {
        u = diff;
    }
    local z = 1;
    until z > u {
        c = floor(c * ($nn - u + z) / z);
        z++;
    }
    return c;
}

# --- polynomial division over Z ------------------------------------------

func pf_pdiv() {
    pf_okd = 0;
    if length(pf_div) == 0 {
        return 0;
    }
    local lcv = pf_div[1];
    if lcv == 0 {
        return 0;
    }
    local lc = length(pf_cur);
    local ld = length(pf_div);
    if lc < ld {
        return 0;
    }
    delete pf_rem;
    local ii = 1;
    until ii > lc {
        add pf_cur[ii] to pf_rem;
        ii++;
    }
    delete pf_quo;
    local qlen = lc - ld + 1;
    local qq = 1;
    until qq > qlen {
        add 0 to pf_quo;
        qq++;
    }
    local done = false;
    until done {
        pf_trim_rem;
        local lr = length(pf_rem);
        if lr < ld {
            done = true;
        } else {
            local r0 = pf_rem[1];
            if r0 % lcv != 0 {
                return 0;
            }
            local qt = floor(r0 / lcv);
            local qpos = lc - lr + 1;
            pf_quo[qpos] = qt;
            local jj = 1;
            until jj > ld {
                pf_rem[jj] = pf_rem[jj] - qt * pf_div[jj];
                jj++;
            }
            pf_trim_rem;
            if length(pf_rem) <= 1 and pf_rem[1] == 0 {
                done = true;
            }
        }
    }
    if length(pf_rem) > 1 {
        return 0;
    }
    if pf_rem[1] != 0 {
        return 0;
    }
    pf_trim_quo;
    if length(pf_quo) == 0 {
        add 0 to pf_quo;
    }
    pf_okd = 1;
    return 1;
}

proc pf_cpquo_cur {
    delete pf_cur;
    local i = 1;
    until i > length(pf_quo) {
        add pf_quo[i] to pf_cur;
        i++;
    }
}

proc pf_cpcand_div {
    delete pf_div;
    local i = 1;
    until i > length(pf_cand) {
        add pf_cand[i] to pf_div;
        i++;
    }
}

func pf_peval(x) {
    local v = 0;
    local i = 1;
    until i > length(pf_cur) {
        v = v * $x + pf_cur[i];
        i++;
    }
    return v;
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

# --- rational linear factors ---------------------------------------------

func pf_find_linear() {
    pf_okd = 0;
    if length(pf_cur) < 2 {
        return 0;
    }
    local a0 = pf_cur[length(pf_cur)];
    local an = pf_cur[1];
    if a0 == 0 {
        return 0;
    }
    delete pf_bx;
    local na = abs(a0);
    local ff = 1;
    until ff * ff > na {
        if na % ff == 0 {
            add ff to pf_bx;
            if ff * ff != na {
                add floor(na / ff) to pf_bx;
            }
        }
        ff++;
    }
    delete pf_by;
    local nb = abs(an);
    local gg = 1;
    until gg * gg > nb {
        if nb % gg == 0 {
            add gg to pf_by;
            if gg * gg != nb {
                add floor(nb / gg) to pf_by;
            }
        }
        gg++;
    }
    local pi = 1;
    until pi > length(pf_bx) {
        local p0 = pf_bx[pi];
        local s = 1;
        until s > 2 {
            local pnum = p0;
            if s == 2 {
                pnum = -pnum;
            }
            if pnum != 0 {
                local qi = 1;
                until qi > length(pf_by) {
                    local qnum = pf_by[qi];
                    if pf_igcd(abs(pnum), qnum) == 1 {
                        delete pf_div;
                        add qnum to pf_div;
                        add -pnum to pf_div;
                        if pf_pdiv() == 1 {
                            return 1;
                        }
                    }
                    qi++;
                }
            }
            s++;
        }
        pi++;
    }
    return 0;
}

# --- Kronecker search (shifted, integer arithmetic) ----------------------

func pf_kron_try(d0) {
    pf_okd = 0;
    local dd0 = $d0;
    local have = 0;
    local bests = 0;
    local bestv = 0;
    local ss = -(dd0 + 2);
    local stop1 = dd0 + 2;
    until ss > stop1 {
        local sumv = 0;
        local bad = 0;
        local si = 0;
        until si > dd0 {
            local v0 = pf_peval(ss + si);
            if v0 == 0 {
                bad = 1;
            }
            sumv = sumv + abs(v0);
            si++;
        }
        if bad == 0 {
            if have == 0 {
                bests = ss;
                bestv = sumv;
                have = 1;
            } elif sumv < bestv {
                bests = ss;
                bestv = sumv;
            }
        }
        ss++;
    }
    if have == 0 {
        return 0;
    }
    pf_sft = bests;
    local factd = 1;
    local z = 2;
    until z > dd0 {
        factd = factd * z;
        z++;
    }
    pf_factd = factd;

    delete pf_bs;
    local ni = 0;
    until ni > dd0 {
        delete pf_bx;
        add 1 to pf_bx;
        local jj1 = 0;
        until jj1 > dd0 {
            if jj1 != ni {
                delete pf_by;
                local oldlen = length(pf_bx);
                local oi = 1;
                until oi > oldlen + 1 {
                    add 0 to pf_by;
                    oi++;
                }
                local ci = 1;
                until ci > oldlen {
                    pf_by[ci] = pf_by[ci] + pf_bx[ci];
                    pf_by[ci + 1] = pf_by[ci + 1] - jj1 * pf_bx[ci];
                    ci++;
                }
                delete pf_bx;
                local cj = 1;
                until cj > oldlen + 1 {
                    add pf_by[cj] to pf_bx;
                    cj++;
                }
            }
            jj1++;
        }
        until length(pf_bx) >= dd0 + 1 {
            insert 0 at pf_bx[1];
        }
        local ck = 1;
        until ck > length(pf_bx) {
            add pf_bx[ck] to pf_bs;
            ck++;
        }
        ni++;
    }

    delete pf_vals;
    delete pf_ds;
    delete pf_dstart;
    delete pf_dlen;
    local nd = 0;
    until nd > dd0 {
        add pf_peval(pf_sft + nd) to pf_vals;
        nd++;
    }
    local soff = 1;
    local vi = 1;
    until vi > dd0 + 1 {
        add soff to pf_dstart;
        local av = abs(pf_vals[vi]);
        delete pf_bx;
        local ff2 = 1;
        until ff2 * ff2 > av {
            if av % ff2 == 0 {
                add ff2 to pf_bx;
                if ff2 * ff2 != av {
                    add floor(av / ff2) to pf_bx;
                }
            }
            ff2++;
        }
        local pc = length(pf_bx);
        add pc * 2 to pf_dlen;
        local gi = 1;
        until gi > pc {
            add pf_bx[gi] to pf_ds;
            add -pf_bx[gi] to pf_ds;
            gi++;
        }
        soff = soff + pc * 2;
        vi++;
    }

    delete pf_pfx;
    add 1 to pf_pfx;
    local acc = 1;
    local pi2 = 1;
    until pi2 > dd0 + 1 {
        acc = acc * pf_dlen[pi2];
        add acc to pf_pfx;
        pi2++;
    }
    local total = 1;
    local ti = 1;
    until ti > dd0 + 1 {
        total = total * pf_dlen[ti];
        ti++;
    }
    if total > 300000 {
        return 0;
    }

    local t0 = 0;
    local found = 0;
    until t0 >= total or found == 1 {
        delete pf_cnt;
        local cj2 = 1;
        until cj2 > dd0 + 1 {
            local dig = floor(t0 / pf_pfx[cj2]) % pf_dlen[cj2];
            add dig + 1 to pf_cnt;
            cj2++;
        }
        delete pf_nn;
        local nz = 0;
        until nz > dd0 {
            add 0 to pf_nn;
            nz++;
        }
        local ii2 = 0;
        until ii2 > dd0 {
            local idx = ii2 + 1;
            local vv1 = pf_ds[pf_dstart[idx] + pf_cnt[idx] - 1];
            local sc = pf_comb(dd0, ii2);
            if (dd0 - ii2) % 2 == 1 {
                sc = -sc;
            }
            local baseoff = ii2 * (dd0 + 1) + 1;
            local ccc = 1;
            until ccc > dd0 + 1 {
                pf_nn[ccc] = pf_nn[ccc] + (vv1 * sc) * pf_bs[baseoff + ccc - 1];
                ccc++;
            }
            ii2++;
        }
        local okint = 1;
        local dj = 1;
        until dj > dd0 + 1 {
            if pf_nn[dj] % factd != 0 {
                okint = 0;
            }
            dj++;
        }
        if okint == 1 {
            delete pf_gy;
            local ej = 1;
            until ej > dd0 + 1 {
                add floor(pf_nn[ej] / factd) to pf_gy;
                ej++;
            }
            pf_trim_gy;
            delete pf_cand;
            add 0 to pf_cand;
            local hh = 1;
            until hh > length(pf_gy) {
                if pf_cand[1] != 0 {
                    delete pf_by;
                    local oldlen = length(pf_cand);
                    local oi = 1;
                    until oi > oldlen + 1 {
                        add 0 to pf_by;
                        oi++;
                    }
                    local ci = 1;
                    until ci > oldlen {
                        pf_by[ci] = pf_by[ci] + pf_cand[ci];
                        pf_by[ci + 1] = pf_by[ci + 1] - pf_sft * pf_cand[ci];
                        ci++;
                    }
                    delete pf_cand;
                    local cj = 1;
                    until cj > oldlen + 1 {
                        add pf_by[cj] to pf_cand;
                        cj++;
                    }
                }
                pf_cand[length(pf_cand)] = pf_cand[length(pf_cand)] + pf_gy[hh];
                hh++;
            }
            pf_trim_cand;
            local nc = length(pf_cand);
            local ncu = length(pf_cur);
            if nc >= 2 and nc < ncu {
                local cg = 0;
                local zz = 1;
                until zz > nc {
                    cg = pf_igcd(cg, pf_cand[zz]);
                    zz++;
                }
                if cg > 1 {
                    local nz2 = 1;
                    until nz2 > nc {
                        pf_cand[nz2] = floor(pf_cand[nz2] / cg);
                        nz2++;
                    }
                }
                if pf_cand[1] < 0 {
                    local fl = 1;
                    until fl > nc {
                        pf_cand[fl] = -pf_cand[fl];
                        fl++;
                    }
                }
                pf_cpcand_div;
                if pf_pdiv() == 1 {
                    found = 1;
                }
            }
        }
        t0++;
    }
    if found == 1 {
        pf_okd = 1;
        return 1;
    }
    return 0;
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
    if length(pf_cur) == 1 {
        return 0;
    }
    local done = false;
    until done {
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
        if length(pf_cur) == 1 {
            done = true;
        } else {
            local got = true;
            until got == false {
                if pf_find_linear() == 0 {
                    got = false;
                } else {
                    pf_emitdiv;
                    pf_cpquo_cur;
                    if length(pf_cur) == 1 {
                        got = false;
                    }
                }
            }
            if length(pf_cur) == 1 {
                done = true;
            } elif length(pf_cur) <= 4 {
                pf_emitcur;
                done = true;
            } else {
                local found = false;
                local d0 = 2;
                local half = floor(length(pf_cur) / 2);
                until d0 > half or found {
                    if pf_kron_try(d0) == 1 {
                        found = true;
                        pf_emitdiv;
                        pf_cpquo_cur;
                        local mm = true;
                        until mm == false {
                            if length(pf_cur) <= 1 or length(pf_cur) < length(pf_div) {
                                mm = false;
                            } elif pf_pdiv() == 0 {
                                mm = false;
                            } else {
                                pf_emitdiv;
                                pf_cpquo_cur;
                            }
                        }
                        if length(pf_cur) == 1 {
                            done = true;
                        }
                        d0 = half + 1;
                    } else {
                        d0++;
                    }
                }
                if found == false and done == false {
                    pf_emitcur;
                    done = true;
                }
            }
        }
    }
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
                    mk_num coef, 1;
                    local cn = mk_num;
                    mk_mul cn, p;
                    term = mk_mul;
                }
            } else {
                mk_num coef, 1;
                term = mk_num;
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
    pf_reset;
    fac_vname = norm_ident($vname);
    local h = fac_from_ast($e, $vname);
    if h == 0 {
        return 0;
    }
    if fac_is_zero(h) {
        mk_num 0, 1;
        return mk_num;
    }
    local c = fac_content(h);
    local hp = fac_primitive(h);
    local prod = 0;
    mk_num 1, 1;
    prod = mk_num;
    if is_one(c) == false {
        mk_mul prod, c;
        prod = mk_mul;
    }
    local d = upoly_deg(hp);
    if d == 0 {
        return prod;
    }
    delete pf_coeffs;
    local i = d;
    until i < 0 {
        add up_n(hp, i) to pf_coeffs;
        i--;
    }
    local dummy = pf_factor_primitive();
    local nf = length(pf_fidx);
    if nf == 0 {
        set_err "因式分解失败";
        return 0;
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
    if pv_count == 1 {
        # With no explicit variable, factor in the polynomial's own variable.
        # With an explicit variable that is absent, let the univariate path
        # report its usual error.
        if $has_var == 0 {
            return fac_legacy_run($e, pv_name[1]);
        }
    }
    return fac_legacy_run($e, $vname);
}
