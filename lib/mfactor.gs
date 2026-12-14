# Multivariate polynomial factorization over Z, ported from the standalone
# gobopoly project (dense Kronecker + Zassenhaus/Berlekamp/Hensel engine).
#
# factor_run() dispatches multivariate inputs here; the original univariate
# implementation in lib/factor.gs remains in place for solve/integrate and
# for backward-compatible univariate factor output.

list POOL = [];
var RES = 0;
var RESLEN = 0;
list COEF = [];
var SIZE = 0;
var PBASE = 1;
var MAXCELLS = 20000;
var NV = 0;
list VN = [];
list MAXD = [];
list KEEP = [];
list NVN = [];
list NMD = [];
list QD = [];
list PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127];
list MF_BIG_PRIMES = [10000019, 10000079, 10000103, 10000121, 10000139, 10000141, 10000169, 10000189, 10000223, 10000229, 10000247, 10000253, 10000261, 10000271, 10000303, 10000339];
list UG_CRT_C = [];
list UG_CAND_V = [];
list FF_BIG_C = [];
list MIND = [];
list ORIG_MIND = [];
list MF_MONO_NAME = [];
list MF_MONO_EXP = [];

var MF_ERR = "";
var MF_DEN = 1;

func mf_bi_modp(a, m) {
    bi_mod_str $a, $m;
    local r = bi_mod_str;
    if length(r) > 0 and r[1] == "-" {
        bi_add_str r, $m;
        r = bi_add_str;
    }
    return r;
}


nowarp proc pool_from_dense {
    RES = length(POOL) + 1;
    RESLEN = SIZE;
    local i = 1;
    until i > SIZE {
        add COEF[i] to POOL;
        i++;
    }
}

proc mf_fail msg {
    if MF_ERR == "" {
        MF_ERR = $msg;
        set_err $msg;
    }
}

# ------------------------------------------------------------
# Univariate polynomials over Z, stored as slices of POOL.
# Slice = (offset, length), coefficients in ascending degree.
# ------------------------------------------------------------

var UT = 0;
var UCONTENT = 0;
var QRES = 0;
var QRESLEN = 0;
var RRES = 0;
var RRESLEN = 0;
var DIVOK = 1;

nowarp proc p_new len {
    local n = $len;
    if n == "" or n < 0 or n > 200000 or length(POOL) + n > 200000 {
        mf_fail "因式分解规模超限";
        n = 0;
    }
    RES = length(POOL) + 1;
    RESLEN = n;
    local i = 0;
    until i >= n { add 0 to POOL; i++; }
}

nowarp proc p_trunc mark {
    until length(POOL) <= $mark {
        delete POOL[length(POOL)];
    }
}

nowarp proc u_copy off, len {
    p_new $len;
    local i = 0;
    until i >= $len {
        POOL[RES + i] = POOL[$off + i];
        i++;
    }
}

func u_trim(off, len) {
    local n = $len;
    until n <= 0 or POOL[$off + n - 1] != 0 { n--; }
    return n;
}

nowarp proc u_prim off, len {
    local n = u_trim($off, $len);
    if n == 0 {
        p_new 0;
        UCONTENT = 0;
    } else {
        local g = 0;
        local i = 0;
        until i >= n {
            local c = POOL[$off + i];
            if c < 0 { c = 0 - c; }
            until c == 0 {
                local t = g % c;
                g = c;
                c = t;
            }
            i++;
        }
        if POOL[$off + n - 1] < 0 { g = 0 - g; }
        UCONTENT = g;
        p_new n;
        i = 0;
        until i >= n {
            POOL[RES + i] = POOL[$off + i] / g;
            i++;
        }
    }
}

nowarp proc u_add a, alen, b, blen {
    local n = $alen;
    if $blen > n { n = $blen; }
    p_new n;
    local i = 0;
    until i >= n {
        local x = 0;
        local y = 0;
        if i < $alen { x = POOL[$a + i]; }
        if i < $blen { y = POOL[$b + i]; }
        POOL[RES + i] = x + y;
        i++;
    }
}

nowarp proc u_sub a, alen, b, blen {
    local n = $alen;
    if $blen > n { n = $blen; }
    p_new n;
    local i = 0;
    until i >= n {
        local x = 0;
        local y = 0;
        if i < $alen { x = POOL[$a + i]; }
        if i < $blen { y = POOL[$b + i]; }
        POOL[RES + i] = x - y;
        i++;
    }
}

nowarp proc u_scale a, alen, k {
    p_new $alen;
    local i = 0;
    until i >= $alen {
        POOL[RES + i] = POOL[$a + i] * $k;
        i++;
    }
}

nowarp proc u_mul a, alen, b, blen {
    local n = $alen + $blen - 1;
    if n <= 0 { n = 0; }
    p_new n;
    local i = 0;
    until i >= $alen {
        local j = 0;
        until j >= $blen {
            local idx = i + j;
            POOL[RES + idx] = POOL[RES + idx] + POOL[$a + i] * POOL[$b + j];
            j++;
        }
        i++;
    }
}

var UD_BIG = 0;
list UD_STR = [];
list UD_R = [];
list UD_B = [];
list UD_Q = [];
list LIF_DEG = [];

nowarp proc u_deriv off, len {
    UD_BIG = 0;
    delete UD_STR;
    local n = u_trim($off, $len);
    if n <= 1 {
        p_new 0;
    } else {
        local ov = 0;
        local i = 1;
        until i >= n or ov == 1 {
            if abs(POOL[$off + i]) > floor(MAX_SAFE / i) { ov = 1; }
            i++;
        }
        if ov == 1 {
            UD_BIG = 1;
            p_new 0;
            i = 1;
            until i >= n {
                bi_mul_str (POOL[$off + i] & ""), (i & "");
                add bi_mul_str to UD_STR;
                i++;
            }
        } else {
            p_new n - 1;
            i = 1;
            until i >= n {
                POOL[RES + i - 1] = POOL[$off + i] * i;
                i++;
            }
        }
    }
}

nowarp proc u_exact_div_big a, alen, b, blen, a_is_str {
    local na = $alen;
    if $a_is_str == 0 { na = u_trim($a, $alen); }
    local nb = u_trim($b, $blen);
    DIVOK = 1;
    if nb == 0 {
        DIVOK = 0;
        p_new 0;
        RRES = RES;
        RRESLEN = 0;
        return 0;
    }
    delete UD_R;
    delete UD_B;
    delete UD_Q;
    local i = 0;
    until i >= na {
        if $a_is_str == 1 { add bi_norm(UD_STR[i + 1]) to UD_R; }
        else { add bi_norm(POOL[$a + i] & "") to UD_R; }
        i++;
    }
    until na <= 0 or ("#" & UD_R[na]) != "#0" { na--; }
    i = 0;
    until i >= nb {
        add bi_norm(POOL[$b + i] & "") to UD_B;
        i++;
    }
    local nq = na - nb + 1;
    if nq < 0 { nq = 0; }
    i = 0;
    until i >= nq { add "0" to UD_Q; i++; }
    local dr = na - 1;
    local leadb = UD_B[nb];
    until dr < nb - 1 {
        GUARD++;
        if GUARD > 200000 { mf_fail "因式分解规模超限"; DIVOK = 0; dr = -1; }
        if dr >= 0 {
            local leadr = UD_R[dr + 1];
            bi_div_str leadr, leadb;
            if ("#" & bi_norm(bi_div_r)) != "#0" {
                DIVOK = 0;
                dr = -1;
            } else {
                local qq_s = bi_div_q;
                local sh = dr - (nb - 1);
                UD_Q[sh + 1] = qq_s;
                local j = 0;
                until j >= nb {
                    bi_mul_str qq_s, UD_B[j + 1];
                    bi_sub_str UD_R[sh + j + 1], bi_mul_str;
                    UD_R[sh + j + 1] = bi_sub_str;
                    j++;
                }
                until dr < 0 or ("#" & UD_R[dr + 1]) != "#0" { dr--; }
            }
        }
    }
    if DIVOK == 1 {
        local rr = na;
        until rr <= 0 or ("#" & UD_R[rr]) != "#0" { rr--; }
        RRESLEN = rr;
        if rr != 0 { DIVOK = 0; }
    }
    if DIVOK == 1 and $a_is_str == 0 {
        p_new nq;
        QRES = RES;
        QRESLEN = nq;
        local max_s = MAX_SAFE & "";
        local min_s = "-" & max_s;
        i = 0;
        until i >= nq or DIVOK == 0 {
            local qs = UD_Q[i + 1];
            if bi_cmp_str(qs, max_s) > 0 or bi_cmp_str(qs, min_s) < 0 {
                DIVOK = 0;
            } else {
                POOL[QRES + i] = qs + 0;
            }
            i++;
        }
    }
}

nowarp proc u_exact_div a, alen, b, blen {
    local na = u_trim($a, $alen);
    local nb = u_trim($b, $blen);
    DIVOK = 1;
    if nb == 0 {
        DIVOK = 0;
        p_new 0;
        RRES = RES;
        RRESLEN = 0;
    } else {
        local max_a = 0;
        local mi = 0;
        until mi >= na {
            local va = abs(POOL[$a + mi]);
            if va > max_a { max_a = va; }
            mi++;
        }
        local max_b = 0;
        mi = 0;
        until mi >= nb {
            local vb = abs(POOL[$b + mi]);
            if vb > max_b { max_b = vb; }
            mi++;
        }
        if max_b > 0 and max_a > floor(MAX_SAFE / (4 * max_b)) {
            u_exact_div_big $a, $alen, $b, $blen, 0;
            return 0;
        }
        local nq = na - nb + 1;
        if nq < 0 { nq = 0; }
        p_new nq;
        QRES = RES;
        QRESLEN = nq;
        u_copy $a, na;
        RRES = RES;
        RRESLEN = na;
        local dr = na - 1;
        local need_big = 0;
        until dr < nb - 1 or need_big == 1 {
            GUARD++;
            if GUARD > 200000 { mf_fail "因式分解规模超限"; dr = -1; }
            if dr < 0 { dr = -1; } else {
                local leadr = POOL[RRES + dr];
                local leadb = POOL[$b + nb - 1];
                if abs(leadr) > MAX_SAFE or leadr % leadb != 0 {
                    if abs(leadr) > MAX_SAFE { need_big = 1; }
                    else { DIVOK = 0; dr = -1; }
                } else {
                    local qq = leadr / leadb;
                    local sh = dr - (nb - 1);
                    POOL[QRES + sh] = qq;
                    local j = 0;
                    until j >= nb or need_big == 1 {
                        local bj = POOL[$b + j];
                        if (abs(qq) > 0 and abs(bj) > floor(MAX_SAFE / (2 * abs(qq)))) or abs(POOL[RRES + sh + j]) > floor(MAX_SAFE / 2) {
                            need_big = 1;
                        } else {
                            POOL[RRES + sh + j] = POOL[RRES + sh + j] - qq * bj;
                        }
                        j++;
                    }
                    if need_big == 0 { dr = u_trim(RRES, dr + 1) - 1; }
                }
            }
        }
        if need_big == 1 {
            u_exact_div_big $a, $alen, $b, $blen, 0;
            return 0;
        }
        if DIVOK == 1 {
            local rr = u_trim(RRES, na);
            RRESLEN = rr;
            if rr != 0 { DIVOK = 0; }
        }
    }
}

nowarp proc u_prem a, alen, b, blen {
    local na = u_trim($a, $alen);
    local nb = u_trim($b, $blen);
    u_copy $a, na;
    RRES = RES;
    RRESLEN = na;
    if nb == 0 {
        DIVOK = 0;
    } else {
        local dr = na - 1;
        until dr < nb - 1 {
            GUARD++;
            if GUARD > 200000 { mf_fail "因式分解规模超限"; dr = -1; }
            if dr < 0 { dr = -1; } else {
                local lc = POOL[$b + nb - 1];
                local lr = POOL[RRES + dr];
                local sh = dr - (nb - 1);
                local j = 0;
                # R = lc*R - lr*x^sh*B
                until j > dr {
                    POOL[RRES + j] = POOL[RRES + j] * lc;
                    j++;
                }
                j = 0;
                until j >= nb {
                    POOL[RRES + sh + j] = POOL[RRES + sh + j] - lr * POOL[$b + j];
                    j++;
                }
                dr = u_trim(RRES, dr + 1) - 1;
            }
        }
        RRESLEN = u_trim(RRES, na);
    }
}

func ipow(a, e) {
    local r = 1;
    local i = 0;
    until i >= $e { r = r * $a; i++; }
    return r;
}

nowarp proc u_gcd a, alen, b, blen {
    local use_str_b = UD_BIG;
    UD_BIG = 0;
    u_prim $a, $alen;
    local ao = RES;
    local al = RESLEN;
    local bo = 0;
    local bl = 0;
    if use_str_b == 1 {
        bl = length(UD_STR);
        until bl <= 0 or ("#" & bi_norm(UD_STR[bl])) != "#0" { bl--; }
    } else {
        u_prim $b, $blen;
        bo = RES;
        bl = RESLEN;
    }
    if al == 0 or bl == 0 {
        if al == 0 { u_copy bo, bl; } else { u_copy ao, al; }
    } elif al == 1 or bl == 1 {
        p_new 1;
        POOL[RES] = 1;
    } else {
        local la = POOL[ao + al - 1];
        if la < 0 { la = 0 - la; }
        local lb = 0;
        local lb_str = "";
        local g_lc = 1;
        if use_str_b == 1 {
            lb_str = bi_norm(UD_STR[bl]);
            if length(lb_str) > 0 and lb_str[1] == "-" { lb_str = substr(lb_str, 2, length(lb_str)); }
            bi_gcd_str (la & ""), lb_str;
            g_lc = bi_gcd_str + 0;
        } else {
            lb = POOL[bo + bl - 1];
            if lb < 0 { lb = 0 - lb; }
            g_lc = gcd_i(la, lb);
        }
        local m_str = "1";
        local best_deg = 1000000;
        local found = 0;
        local pi = 1;
        until pi > length(MF_BIG_PRIMES) or found == 1 or MF_ERR != "" {
            local p = MF_BIG_PRIMES[pi];
            local p_str = p & "";
            local p_ok = 0;
            if use_str_b == 1 {
                if la % p != 0 and ("#" & mf_bi_modp(lb_str, p_str)) != "#0" { p_ok = 1; }
            } else {
                if la % p != 0 and lb % p != 0 { p_ok = 1; }
            }
            if p_ok == 1 {
                if use_str_b == 1 {
                    p_new bl;
                    local bmo = RES;
                    local bi = 0;
                    until bi >= bl {
                        POOL[bmo + bi] = mf_bi_modp(UD_STR[bi + 1], p_str) + 0;
                        bi++;
                    }
                    u_mod_gcd ao, al, bmo, bl, p;
                } else {
                    u_mod_gcd ao, al, bo, bl, p;
                }
                local go = RES;
                local gl = RESLEN;
                local gd = u_trim(go, gl) - 1;
                if gd <= 0 {
                    p_new 1;
                    POOL[RES] = 1;
                    found = 1;
                } else {
                    if gd < best_deg {
                        best_deg = gd;
                        m_str = "1";
                        delete UG_CRT_C;
                        local zi = 0;
                        until zi > gd {
                            add "0" to UG_CRT_C;
                            zi++;
                        }
                    }
                    if gd == best_deg {
                        local glc_mod = modp(g_lc, p);
                        local p_str = p & "";
                        if m_str == "1" {
                            m_str = p_str;
                            local i = 0;
                            until i > gd {
                                UG_CRT_C[i + 1] = modp(POOL[go + i] * glc_mod, p) & "";
                                i++;
                            }
                        } else {
                            local m_mod_p = mf_bi_modp(m_str, p_str) + 0;
                            local inv = inv_mod(m_mod_p, p);
                            local i = 0;
                            until i > gd {
                                local vi = modp(POOL[go + i] * glc_mod, p);
                                local c_mod_p = mf_bi_modp(UG_CRT_C[i + 1], p_str) + 0;
                                local k = modp((vi - c_mod_p) * inv, p);
                                bi_mul_str m_str, k & "";
                                bi_add_str UG_CRT_C[i + 1], bi_mul_str;
                                UG_CRT_C[i + 1] = bi_add_str;
                                i++;
                            }
                            bi_mul_str m_str, p_str;
                            m_str = bi_mul_str;
                        }
                        bi_div_str m_str, "2";
                        local half_m = bi_div_str;
                        delete UG_CAND_V;
                        local fit_safe = 1;
                        local max_s = MAX_SAFE & "";
                        local min_s = "-" & max_s;
                        local i2 = 0;
                        until i2 > gd or fit_safe == 0 {
                            local vs = UG_CRT_C[i2 + 1];
                            if bi_cmp_str(vs, half_m) > 0 {
                                bi_sub_str vs, m_str;
                                vs = bi_sub_str;
                            }
                            if bi_cmp_str(vs, max_s) > 0 or bi_cmp_str(vs, min_s) < 0 {
                                fit_safe = 0;
                            } else {
                                add (vs + 0) to UG_CAND_V;
                            }
                            i2++;
                        }
                        if fit_safe == 1 {
                            p_new gd + 1;
                            local cand = RES;
                            i2 = 0;
                            until i2 > gd {
                                POOL[cand + i2] = UG_CAND_V[i2 + 1];
                                i2++;
                            }
                            u_prim cand, gd + 1;
                            local c2 = RES;
                            local c2l = RESLEN;
                            if c2l > 0 {
                                u_exact_div ao, al, c2, c2l;
                                if DIVOK == 1 and RRESLEN == 0 {
                                    if use_str_b == 1 {
                                        u_exact_div_big 0, bl, c2, c2l, 1;
                                    } else {
                                        u_exact_div bo, bl, c2, c2l;
                                    }
                                    if DIVOK == 1 and RRESLEN == 0 {
                                        u_copy c2, c2l;
                                        found = 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            pi++;
        }
        if found == 0 and MF_ERR == "" {
            mf_fail "因式分解失败";
        }
    }
}

# ------------------------------------------------------------
# Arithmetic modulo a small prime p
# ------------------------------------------------------------

func modp(a, p) {
    local r = $a % $p;
    if r < 0 { r = r + $p; }
    return r;
}

func inv_mod(a, p) {
    local t = 0;
    local nt = 1;
    local r = $p;
    local nr = modp($a, $p);
    until nr == 0 {
        local q = floor(r / nr);
        local tmp = t - q * nt; t = nt; nt = tmp;
        tmp = r - q * nr; r = nr; nr = tmp;
    }
    return modp(t, $p);
}

nowarp proc u_mod_rem a, alen, b, blen, p {
    local na = u_trim($a, $alen);
    local nb = u_trim($b, $blen);
    u_copy $a, na;
    local i = 0;
    until i >= na {
        POOL[RES + i] = modp(POOL[RES + i], $p);
        i++;
    }
    RRES = RES;
    RRESLEN = na;
    if nb == 0 {
        DIVOK = 0;
    } else {
        local dr = u_trim(RRES, na) - 1;
        until dr < nb - 1 {
            GUARD++;
            if GUARD > 200000 { mf_fail "因式分解规模超限"; dr = -1; }
            if dr < 0 { dr = -1; } else {
                local lead = POOL[RRES + dr];
                local invb = inv_mod(POOL[$b + nb - 1], $p);
                local qq = modp(lead * invb, $p);
                local sh = dr - (nb - 1);
                local j = 0;
                until j >= nb {
                    POOL[RRES + sh + j] = modp(POOL[RRES + sh + j] - qq * POOL[$b + j], $p);
                    j++;
                }
                dr = u_trim(RRES, dr + 1) - 1;
            }
        }
        RRESLEN = u_trim(RRES, na);
    }
}

nowarp proc u_mod_div a, alen, b, blen, p {
    local na = u_trim($a, $alen);
    local nb = u_trim($b, $blen);
    u_copy $a, na;
    local ro = RES;
    local i = 0;
    until i >= na {
        POOL[ro + i] = modp(POOL[ro + i], $p);
        i++;
    }
    local nq = na - nb + 1;
    if nq < 0 { nq = 0; }
    p_new nq;
    QRES = RES;
    QRESLEN = nq;
    RRES = ro;
    RRESLEN = na;
    local dr = u_trim(RRES, na) - 1;
    until dr < nb - 1 {
        GUARD++;
        if GUARD > 200000 { mf_fail "因式分解规模超限"; dr = -1; }
        if dr < 0 { dr = -1; } else {
            local lead = POOL[RRES + dr];
            local invb = inv_mod(POOL[$b + nb - 1], $p);
            local qq = modp(lead * invb, $p);
            local sh = dr - (nb - 1);
            POOL[QRES + sh] = qq;
            local j = 0;
            until j >= nb {
                POOL[RRES + sh + j] = modp(POOL[RRES + sh + j] - qq * POOL[$b + j], $p);
                j++;
            }
            dr = u_trim(RRES, dr + 1) - 1;
        }
    }
    RRESLEN = u_trim(RRES, na);
}

nowarp proc u_mod_mul a, alen, b, blen, m, mlen, p {
    local n = $alen + $blen - 1;
    if n <= 0 { n = 0; }
    p_new n;
    local base = RES;
    local i = 0;
    until i >= $alen {
        local j = 0;
        until j >= $blen {
            local idx = base + i + j;
            POOL[idx] = modp(POOL[idx] + POOL[$a + i] * POOL[$b + j], $p);
            j++;
        }
        i++;
    }
    u_mod_rem base, n, $m, $mlen, $p;
}

nowarp proc u_mod_pow a, alen, e, m, mlen, p {
    local bo = 0;
    local bl = 0;
    local ro = 0;
    local rl = 0;
    u_copy $a, $alen;
    bo = RES;
    bl = RESLEN;
    p_new 1;
    POOL[RES] = 1;
    ro = RES;
    rl = 1;
    local ee = $e;
    until ee <= 0 {
        if ee % 2 == 1 {
            u_mod_mul ro, rl, bo, bl, $m, $mlen, $p;
            ro = RRES;
            rl = RRESLEN;
        }
        ee = floor(ee / 2);
        if ee > 0 {
            u_mod_mul bo, bl, bo, bl, $m, $mlen, $p;
            bo = RRES;
            bl = RRESLEN;
        }
    }
    u_copy ro, rl;
}

nowarp proc u_mod_gcd a, alen, b, blen, p {
    u_copy $a, $alen;
    local ao = RES;
    local ii = 0;
    until ii >= RESLEN { POOL[ao + ii] = modp(POOL[ao + ii], $p); ii++; }
    local al = u_trim(ao, RESLEN);
    u_copy $b, $blen;
    local bo = RES;
    ii = 0;
    until ii >= RESLEN { POOL[bo + ii] = modp(POOL[bo + ii], $p); ii++; }
    local bl = u_trim(bo, RESLEN);
    until bl == 0 {
        GUARD++;
        if GUARD > 200000 { mf_fail "因式分解规模超限"; bl = 0; }
        u_mod_rem ao, al, bo, bl, $p;
        ao = bo;
        al = bl;
        bo = RRES;
        bl = RRESLEN;
    }
    if al > 0 {
        local lead = POOL[ao + al - 1];
        local inv = inv_mod(lead, $p);
        local i = 0;
        until i >= al {
            POOL[ao + i] = modp(POOL[ao + i] * inv, $p);
            i++;
        }
    }
    u_copy ao, al;
}


# ------------------------------------------------------------
# Berlekamp factorization over F_p
# ------------------------------------------------------------

list QMAT = [];
list MAT = [];
list PCOL = [];
list BASIS_OFF = [];
list BASIS_LEN = [];
var BR = 0;
var XPOFF = 0;
var XPLEN = 0;
var SEED = 1;
var GUARD = 0;
var JOBGUARD = 0;
var S1OFF = 0;
var S1LEN = 0;
var S2OFF = 0;
var S2LEN = 0;

nowarp proc berlekamp_basis f, flen, p {
    local n = u_trim($f, $flen) - 1;
    BR = 0;
    delete BASIS_OFF;
    delete BASIS_LEN;
    if n <= 0 { BR = 0; } else {
        # xp = x^p mod f
        p_new 2;
        POOL[RES] = 0;
        POOL[RES + 1] = 1;
        u_mod_pow RES, 2, $p, $f, $flen, $p;
        XPOFF = RES;
        XPLEN = RESLEN;
        # Q columns: x^(j*p) mod f
        delete QMAT;
        local i = 0;
        until i >= n * n {
            add 0 to QMAT;
            i++;
        }
        p_new 1;
        POOL[RES] = 1;
        local cur = RES;
        local curlen = 1;
        local j = 0;
        until j >= n {
            i = 0;
            until i >= n {
                local v = 0;
                if i < curlen { v = POOL[cur + i]; }
                QMAT[i * n + j + 1] = modp(v, $p);
                i++;
            }
            u_mod_mul cur, curlen, XPOFF, XPLEN, $f, $flen, $p;
            cur = RRES;
            curlen = RRESLEN;
            j++;
        }
        # RREF of Q - I
        delete MAT;
        i = 0;
        until i >= n * n {
            add QMAT[i + 1] to MAT;
            i++;
        }
        i = 0;
        until i >= n { MAT[i * n + i + 1] = modp(MAT[i * n + i + 1] - 1, $p); i++; }
        delete PCOL;
        local rank = 0;
        local col = 0;
        until col >= n {
            local pr = rank;
            local found = 0;
            until pr >= n {
                if MAT[pr * n + col + 1] != 0 { found = 1; pr = n; } else { pr++; }
            }
            if found == 1 {
                pr = rank;
                until pr >= n {
                    if MAT[pr * n + col + 1] != 0 { pr = n; } else { pr++; }
                }
                pr = rank;
                # locate pivot row again (pr was overwritten); re-scan
                local prow = rank;
                until prow >= n {
                    if MAT[prow * n + col + 1] != 0 { prow = n; } else { prow++; }
                }
                prow = n;
                local rr = rank;
                until rr >= n {
                    if MAT[rr * n + col + 1] != 0 { prow = rr; rr = n; } else { rr++; }
                }
                if prow != rank {
                    local c = 0;
                    until c >= n {
                        local tmp = MAT[rank * n + c + 1];
                        MAT[rank * n + c + 1] = MAT[prow * n + c + 1];
                        MAT[prow * n + c + 1] = tmp;
                        c++;
                    }
                }
                local inv = inv_mod(MAT[rank * n + col + 1], $p);
                local c2 = 0;
                until c2 >= n {
                    MAT[rank * n + c2 + 1] = modp(MAT[rank * n + c2 + 1] * inv, $p);
                    c2++;
                }
                local r2 = 0;
                until r2 >= n {
                    if r2 != rank {
                        local factor = MAT[r2 * n + col + 1];
                        if factor != 0 {
                            c2 = 0;
                            until c2 >= n {
                                MAT[r2 * n + c2 + 1] = modp(MAT[r2 * n + c2 + 1] - factor * MAT[rank * n + c2 + 1], $p);
                                c2++;
                            }
                        }
                    }
                    r2++;
                }
                add col to PCOL;
                rank++;
            }
            col++;
        }
        BR = n - rank;
        # nullspace basis vectors
        col = 0;
        until col >= n {
            local ispiv = 0;
            local q = 1;
            until q > length(PCOL) {
                if PCOL[q] == col { ispiv = 1; q = length(PCOL) + 1; } else { q++; }
            }
            if ispiv == 0 {
                p_new n;
                local vo = RES;
                POOL[vo + col] = 1;
                local r3 = 0;
                until r3 >= rank {
                    POOL[vo + PCOL[r3 + 1]] = modp(0 - MAT[r3 * n + col + 1], $p);
                    r3++;
                }
                add vo to BASIS_OFF;
                add n to BASIS_LEN;
            }
            col++;
        }
    }
}

nowarp proc berlekamp_split f, flen, p {
    local n = u_trim($f, $flen) - 1;
    S1LEN = 0;
    S2LEN = 0;
    local attempt = 1;
    until attempt > 40 {
        SEED = attempt * 7919 + 17;
        p_new n;
        local ao = RES;
        local k = 1;
        until k > BR {
            SEED = (SEED * 1103515245 + 12345) % 1000003;
            local c = SEED % $p;
            if attempt == 1 and k == 1 { c = 1; }
            if c != 0 {
                local i = 0;
                until i >= n {
                    POOL[ao + i] = modp(POOL[ao + i] + c * POOL[BASIS_OFF[k] + i], $p);
                    i++;
                }
            }
            k++;
        }
        local s = 0;
        until s >= $p {
            p_new n;
            local aso = RES;
            local i2 = 0;
            until i2 >= n {
                POOL[aso + i2] = POOL[ao + i2];
                i2++;
            }
            POOL[aso] = modp(POOL[aso] - s, $p);
            u_mod_gcd $f, $flen, aso, n, $p;
            local gl = RESLEN;
            if gl > 1 and gl < n + 1 {
                S1OFF = RES;
                S1LEN = gl;
                u_mod_div $f, $flen, S1OFF, S1LEN, $p;
                S2OFF = QRES;
                S2LEN = QRESLEN;
                attempt = 41;
                s = $p;
            } else {
                s++;
            }
        }
        attempt++;
    }
}


# ------------------------------------------------------------
# Square-free decomposition over Z
# ------------------------------------------------------------

list SQ_OFF = [];
list SQ_LEN = [];
list SQ_MULT = [];

nowarp proc u_sqfree off, len {
    delete SQ_OFF;
    delete SQ_LEN;
    delete SQ_MULT;
    u_prim $off, $len;
    local f = RES;
    local fl = RESLEN;
    u_deriv f, fl;
    local d = RES;
    local dl = RESLEN;
    u_gcd f, fl, d, dl;
    local c = RES;
    local cl = RESLEN;
    u_exact_div f, fl, c, cl;
    local w = QRES;
    local wl = QRESLEN;
    local m = 1;
    until u_trim(w, wl) <= 1 {
        GUARD++;
        if GUARD > 200000 { mf_fail "因式分解规模超限"; wl = 0; }
        u_gcd w, wl, c, cl;
        local y = RES;
        local yl = RESLEN;
        u_exact_div w, wl, y, yl;
        local z = QRES;
        local zl = QRESLEN;
        if u_trim(z, zl) > 1 {
            u_prim z, zl;
            add RES to SQ_OFF;
            add RESLEN to SQ_LEN;
            add m to SQ_MULT;
        }
        w = y;
        wl = yl;
        u_exact_div c, cl, y, yl;
        c = QRES;
        cl = QRESLEN;
        m++;
    }
    if u_trim(w, wl) == 1 {
        # a remaining constant is a unit, nothing to add
    }
}


# ------------------------------------------------------------
# Polynomial inverse modulo (g, p), integer-coefficient
# multiplication modulo an integer M, and Hensel lifting.
# ------------------------------------------------------------

nowarp proc u_mul_p a, alen, b, blen, p {
    u_mul $a, $alen, $b, $blen;
    local o = RES;
    local l = RESLEN;
    local i = 0;
    until i >= l {
        POOL[o + i] = modp(POOL[o + i], $p);
        i++;
    }
    RES = o;
    RESLEN = u_trim(o, l);
}

nowarp proc u_mod_inv a, alen, b, blen, p {
    u_copy $b, $blen;
    local r0 = RES;
    local r0l = RESLEN;
    p_new 0;
    local t0 = RES;
    local t0l = 0;
    u_mod_rem $a, $alen, $b, $blen, $p;
    local r1 = RRES;
    local r1l = RRESLEN;
    p_new 1;
    POOL[RES] = 1;
    local t1 = RES;
    local t1l = 1;
    until r1l == 0 {
        GUARD++;
        if GUARD > 200000 { mf_fail "因式分解规模超限"; r1l = 0; }
        u_mod_div r0, r0l, r1, r1l, $p;
        local q = QRES;
        local ql = QRESLEN;
        local r2 = RRES;
        local r2l = RRESLEN;
        u_mul_p q, ql, t1, t1l, $p;
        local qt = RES;
        local qtl = RESLEN;
        u_sub t0, t0l, qt, qtl;
        local t2 = RES;
        local t2l = RESLEN;
        local ii = 0;
        until ii >= t2l {
            POOL[t2 + ii] = modp(POOL[t2 + ii], $p);
            ii++;
        }
        t2l = u_trim(t2, t2l);
        r0 = r1; r0l = r1l;
        r1 = r2; r1l = r2l;
        t0 = t1; t0l = t1l;
        t1 = t2; t1l = t2l;
    }
    # r0 is a nonzero constant; normalise t0 by it
    local lead = POOL[r0];
    local inv = inv_mod(lead, $p);
    local i2 = 0;
    until i2 >= t0l {
        POOL[t0 + i2] = modp(POOL[t0 + i2] * inv, $p);
        i2++;
    }
    RES = t0;
    RESLEN = u_trim(t0, t0l);
}

nowarp proc u_mul_mod_int a, alen, b, blen, m {
    if $m > 60000000 {
        mf_fail "因式分解规模超限";
        return 0;
    }
    local n = $alen + $blen - 1;
    if n <= 0 { n = 0; }
    p_new n;
    local o = RES;
    local i = 0;
    until i >= $alen {
        local j = 0;
        until j >= $blen {
            local idx = o + i + j;
            POOL[idx] = (POOL[idx] + POOL[$a + i] * POOL[$b + j]) % $m;
            j++;
        }
        i++;
    }
    RES = o;
    RESLEN = n;
}

nowarp proc u_mul_mod_big a, alen, b, blen, m_str {
    local n = $alen + $blen - 1;
    if n <= 0 { n = 0; }
    p_new n;
    local o = RES;
    local i = 0;
    until i >= $alen {
        local ai = POOL[$a + i] & "";
        if bi_norm(ai) != "0" {
            local j = 0;
            until j >= $blen {
                local bj = POOL[$b + j] & "";
                if bi_norm(bj) != "0" {
                    local idx = o + i + j;
                    bi_mul_str ai, bj;
                    bi_add_str POOL[idx] & "", bi_mul_str;
                    POOL[idx] = bi_add_str;
                }
                j++;
            }
        }
        i++;
    }
    i = 0;
    until i >= n {
        local v = mf_bi_modp(POOL[o + i] & "", $m_str);
        if v == "0" { POOL[o + i] = 0; } else { POOL[o + i] = v; }
        i++;
    }
    RES = o;
    RESLEN = n;
}


# ------------------------------------------------------------
# Factor a monic square-free polynomial modulo p.
# ------------------------------------------------------------

list MOD_OFF = [];
list MOD_LEN = [];
var MODN = 0;
list MW_OFF = [];
list MW_LEN = [];

nowarp proc berlekamp_factor_mod f, flen, p {
    delete MOD_OFF;
    delete MOD_LEN;
    delete MW_OFF;
    delete MW_LEN;
    delete QD;
    MODN = 0;
    GUARD = 0;
    u_copy $f, $flen;
    add RES to MW_OFF;
    add RESLEN to MW_LEN;
    add 0 to QD;
    local pending = 1;
    until pending == 0 {
        pending = 0;
        local i = 1;
        until i > length(MW_OFF) {
            if QD[i] == 0 {
                pending = 1;
                local po = MW_OFF[i];
                local pl = MW_LEN[i];
                if u_trim(po, pl) <= 2 {
                    QD[i] = 1;
                } else {
                    berlekamp_basis po, pl, $p;
                    if BR <= 1 {
                        QD[i] = 1;
                    } else {
                        berlekamp_split po, pl, $p;
                        if S1LEN == 0 or S2LEN == 0 {
                            QD[i] = 1;
                        } else {
                            QD[i] = 2;
                            add S1OFF to MW_OFF;
                            add S1LEN to MW_LEN;
                            add 0 to QD;
                            add S2OFF to MW_OFF;
                            add S2LEN to MW_LEN;
                            add 0 to QD;
                        }
                    }
                }
            }
            i++;
        }
    }
    local k = 1;
    until k > length(MW_OFF) {
        if QD[k] == 1 {
            u_copy MW_OFF[k], MW_LEN[k];
            add RES to MOD_OFF;
            add RESLEN to MOD_LEN;
            MODN++;
        }
        k++;
    }
}

# ------------------------------------------------------------
# Hensel lifting of f == a * product(g_i) from mod p to mod M.
# Lifting is done one factor p at a time, so all intermediate
# products stay below 2^53.
# ------------------------------------------------------------

list LIF_OFF = [];
list LIF_LEN = [];
list INV_OFF = [];
list INV_LEN = [];
var HMOD = 0;
var HMOD_BIG = 0;
var HMOD_STR = "0";
var HLIFT = 0;

func pow2(n) {
    local r = 1;
    local i = 0;
    until i >= $n { r = r * 2; i++; }
    return r;
}

nowarp proc hensell f, flen, p {
    GUARD = 0;
    HMOD_BIG = 0;
    HMOD_STR = "0";
    local n = u_trim($f, $flen) - 1;
    local a = POOL[$f + n];
    local aa = a;
    if aa < 0 { aa = 0 - aa; }
    local sum_str = "0";
    local i = 0;
    until i > n {
        local c = POOL[$f + i];
        if c < 0 { c = 0 - c; }
        bi_add_str sum_str, c & "";
        sum_str = bi_add_str;
        i++;
    }
    if n > 60 {
        mf_fail "因式分解规模超限";
        return 0;
    }
    bi_pow_str "2", floor(n / 2);
    local bound_str = bi_pow_str;
    bi_mul_str bound_str, sum_str;
    bound_str = bi_mul_str;
    bi_mul_str (aa & ""), bound_str;
    bi_mul_str "2", bi_mul_str;
    local need_str = bi_mul_str;
    local p_str = $p & "";
    HMOD_STR = p_str;
    local lift_steps = 0;
    until bi_cmp_str(HMOD_STR, need_str) >= 0 or lift_steps > 120 {
        bi_mul_str HMOD_STR, p_str;
        HMOD_STR = bi_mul_str;
        lift_steps++;
    }
    if bi_cmp_str(HMOD_STR, need_str) < 0 {
        mf_fail "因式分解规模超限";
        return 0;
    }
    if bi_cmp_str(HMOD_STR, "60000000") <= 0 {
        HMOD_BIG = 0;
        HMOD = HMOD_STR + 0;
    } else {
        HMOD_BIG = 1;
        HMOD = 0;
    }
    # start with the modular monic factors
    delete LIF_OFF;
    delete LIF_LEN;
    i = 1;
    until i > MODN {
        u_copy MOD_OFF[i], MOD_LEN[i];
        add RES to LIF_OFF;
        add RESLEN to LIF_LEN;
        i++;
    }
    # precompute inverse of G_i = a * prod_{j != i} g_j modulo g_i
    delete INV_OFF;
    delete INV_LEN;
    i = 1;
    until i > MODN {
        p_new 1;
        POOL[RES] = modp(a, $p);
        local cur = RES;
        local curl = 1;
        local j = 1;
        until j > MODN {
            if j != i {
                u_mul_p cur, curl, MOD_OFF[j], MOD_LEN[j], $p;
                cur = RES;
                curl = RESLEN;
            }
            j++;
        }
        u_mod_rem cur, curl, MOD_OFF[i], MOD_LEN[i], $p;
        local remo = RRES;
        local reml = RRESLEN;
        u_mod_inv remo, reml, MOD_OFF[i], MOD_LEN[i], $p;
        add RES to INV_OFF;
        add RESLEN to INV_LEN;
        i++;
    }
    if HMOD_BIG == 0 {
        local m = $p;
        until m >= HMOD {
            GUARD++;
            if GUARD > 200000 { mf_fail "因式分解规模超限"; m = HMOD; }
            local mp = m * $p;
            p_new 1;
            POOL[RES] = modp(a, mp);
            local gpoly = RES;
            local gpl = 1;
            i = 1;
            until i > MODN {
                u_mul_mod_int gpoly, gpl, LIF_OFF[i], LIF_LEN[i], mp;
                gpoly = RES;
                gpl = RESLEN;
                i++;
            }
            p_new n + 1;
            local epoly = RES;
            i = 0;
            until i > n {
                local fi = modp(POOL[$f + i], mp);
                local gi = 0;
                if i < gpl { gi = POOL[gpoly + i]; }
                local d = modp(fi - gi, mp);
                POOL[epoly + i] = d;
                i++;
            }
            p_new n + 1;
            local qpoly = RES;
            i = 0;
            until i > n {
                POOL[qpoly + i] = POOL[epoly + i] / m;
                i++;
            }
            i = 1;
            until i > MODN {
                u_mod_mul qpoly, n + 1, INV_OFF[i], INV_LEN[i], MOD_OFF[i], MOD_LEN[i], $p;
                local de = RRES;
                local dl = RRESLEN;
                local go = LIF_OFF[i];
                local gl = LIF_LEN[i];
                local j2 = 0;
                until j2 >= gl {
                    local dv = 0;
                    if j2 < dl { dv = POOL[de + j2]; }
                    POOL[go + j2] = (POOL[go + j2] + m * dv) % mp;
                    j2++;
                }
                i++;
            }
            m = mp;
        }
        i = 1;
        until i > MODN {
            local o = LIF_OFF[i];
            local l = LIF_LEN[i];
            local j3 = 0;
            until j3 >= l {
                local v = POOL[o + j3] % HMOD;
                if v > HMOD / 2 { v = v - HMOD; }
                POOL[o + j3] = v;
                j3++;
            }
            i++;
        }
    } else {
        local m_str = p_str;
        local a_str = a & "";
        until bi_cmp_str(m_str, HMOD_STR) >= 0 or MF_ERR != "" {
            GUARD++;
            if GUARD > 200000 { mf_fail "因式分解规模超限"; m_str = HMOD_STR; }
            bi_mul_str m_str, p_str;
            local mp_str = bi_mul_str;
            p_new 1;
            POOL[RES] = mf_bi_modp(a_str, mp_str);
            local gpoly = RES;
            local gpl = 1;
            i = 1;
            until i > MODN {
                u_mul_mod_big gpoly, gpl, LIF_OFF[i], LIF_LEN[i], mp_str;
                gpoly = RES;
                gpl = RESLEN;
                i++;
            }
            p_new n + 1;
            local qpoly = RES;
            i = 0;
            until i > n {
                local fi = mf_bi_modp(POOL[$f + i] & "", mp_str);
                local gi = "0";
                if i < gpl { gi = POOL[gpoly + i] & ""; }
                bi_sub_str fi, gi;
                local d = mf_bi_modp(bi_sub_str, mp_str);
                bi_div_str d, m_str;
                POOL[qpoly + i] = mf_bi_modp(bi_div_q, p_str) + 0;
                i++;
            }
            i = 1;
            until i > MODN {
                u_mod_mul qpoly, n + 1, INV_OFF[i], INV_LEN[i], MOD_OFF[i], MOD_LEN[i], $p;
                local de = RRES;
                local dl = RRESLEN;
                local go = LIF_OFF[i];
                local gl = LIF_LEN[i];
                local j2 = 0;
                until j2 >= gl {
                    local dv = 0;
                    if j2 < dl { dv = POOL[de + j2]; }
                    if dv != 0 {
                        bi_mul_str m_str, dv & "";
                        bi_add_str POOL[go + j2] & "", bi_mul_str;
                        local nv = mf_bi_modp(bi_add_str, mp_str);
                        if nv == "0" { POOL[go + j2] = 0; } else { POOL[go + j2] = nv; }
                    }
                    j2++;
                }
                i++;
            }
            m_str = mp_str;
        }
        bi_div_str HMOD_STR, "2";
        local half_h = bi_div_str;
        i = 1;
        until i > MODN {
            local o = LIF_OFF[i];
            local l = LIF_LEN[i];
            local j3 = 0;
            until j3 >= l {
                local v = mf_bi_modp(POOL[o + j3] & "", HMOD_STR);
                if bi_cmp_str(v, half_h) > 0 {
                    bi_sub_str v, HMOD_STR;
                    v = bi_sub_str;
                }
                if v == "0" { POOL[o + j3] = 0; } else { POOL[o + j3] = v; }
                j3++;
            }
            i++;
        }
    }
    HLIFT = 1;
}


# ------------------------------------------------------------
# Recombination: find one non-trivial factor of f from the
# lifted monic factors modulo HMOD.
# ------------------------------------------------------------

var FF_OFF = 0;
var FF_LEN = 0;
var FH_OFF = 0;
var FH_LEN = 0;
var FIND_OK = 0;

func popcount(mask, bits) {
    local c = 0;
    local i = 0;
    local m = $mask;
    until i >= $bits {
        if m % 2 == 1 { c++; }
        m = floor(m / 2);
        i++;
    }
    return c;
}

nowarp proc find_factor f, flen {
    GUARD = 0;
    local n = u_trim($f, $flen) - 1;
    local r = MODN;
    FIND_OK = 0;
    if r > 18 {
        mf_fail "因式分解规模超限";
        return 0;
    }
    delete LIF_DEG;
    local di = 1;
    until di > r {
        add (u_trim(LIF_OFF[di], LIF_LEN[di]) - 1) to LIF_DEG;
        di++;
    }
    local total = 1;
    local i = 0;
    until i >= r { total = total * 2; i++; }
    local mask = 1;
    until mask >= total - 1 {
        GUARD++;
        if GUARD > 200000 { mf_fail "因式分解规模超限"; mask = total; }
        local sdeg = 0;
        local dj = 0;
        until dj >= r {
            if floor(mask / pow2(dj)) % 2 == 1 { sdeg += LIF_DEG[dj + 1]; }
            dj++;
        }
        local pmark = length(POOL);
        if sdeg >= 1 and (2 * sdeg < n or (2 * sdeg == n and mask % 2 == 1)) {
            # H = product of selected lifted factors mod HMOD
            p_new 1;
            POOL[RES] = 1;
            local H = RES;
            local Hl = 1;
            local j = 0;
            until j >= r {
                if floor(mask / pow2(j)) % 2 == 1 {
                    if HMOD_BIG == 0 {
                        u_mul_mod_int H, Hl, LIF_OFF[j + 1], LIF_LEN[j + 1], HMOD;
                    } else {
                        u_mul_mod_big H, Hl, LIF_OFF[j + 1], LIF_LEN[j + 1], HMOD_STR;
                    }
                    H = RES;
                    Hl = RESLEN;
                }
                j++;
            }
            if u_trim(H, Hl) > 1 and u_trim(H, Hl) <= n {
                local deg = u_trim(H, Hl) - 1;
                if deg <= floor(n / 2) {
                    local a = POOL[$f + n];
                    local cand = 0;
                    local candl = 0;
                    if HMOD_BIG == 0 {
                        p_new Hl;
                        local C = RES;
                        local q = 0;
                        until q >= Hl {
                            local v = (a * POOL[H + q]) % HMOD;
                            if v > HMOD / 2 { v = v - HMOD; }
                            POOL[C + q] = v;
                            q++;
                        }
                        u_prim C, Hl;
                        cand = RES;
                        candl = RESLEN;
                    } else {
                        bi_div_str HMOD_STR, "2";
                        local half_h = bi_div_str;
                        local a_str = a & "";
                        delete FF_BIG_C;
                        local g_str = "0";
                        local q = 0;
                        until q >= Hl {
                            bi_mul_str a_str, POOL[H + q] & "";
                            local v = mf_bi_modp(bi_mul_str, HMOD_STR);
                            if bi_cmp_str(v, half_h) > 0 {
                                bi_sub_str v, HMOD_STR;
                                v = bi_sub_str;
                            }
                            add v to FF_BIG_C;
                            if v != "0" {
                                bi_gcd_str g_str, v;
                                g_str = bi_gcd_str;
                            }
                            q++;
                        }
                        if g_str != "0" {
                            local lead_s = FF_BIG_C[Hl];
                            if length(lead_s) > 0 and lead_s[1] == "-" {
                                g_str = "-" & g_str;
                            }
                            p_new Hl;
                            cand = RES;
                            local fit_safe = 1;
                            local max_s = MAX_SAFE & "";
                            local min_s = "-" & max_s;
                            q = 0;
                            until q >= Hl or fit_safe == 0 {
                                bi_div_str FF_BIG_C[q + 1], g_str;
                                local qs = bi_div_q;
                                if bi_cmp_str(qs, max_s) > 0 or bi_cmp_str(qs, min_s) < 0 {
                                    fit_safe = 0;
                                } else {
                                    POOL[cand + q] = qs + 0;
                                }
                                q++;
                            }
                            if fit_safe == 1 {
                                u_prim cand, Hl;
                                cand = RES;
                                candl = RESLEN;
                            } else {
                                candl = 0;
                            }
                        }
                    }
                    local cd = u_trim(cand, candl) - 1;
                    if cd > 0 and cd < n {
                        u_exact_div $f, $flen, cand, candl;
                        if DIVOK == 1 and RRESLEN == 0 {
                            FF_OFF = cand;
                            FF_LEN = candl;
                            FH_OFF = QRES;
                            FH_LEN = QRESLEN;
                            FIND_OK = 1;
                            mask = total;
                        }
                    }
                }
            }
        }
        if FIND_OK == 0 { p_trunc pmark; }
        mask++;
    }
}

# ------------------------------------------------------------
# Complete univariate factorization over Z.
# ------------------------------------------------------------

list UF_OFF = [];
list UF_LEN = [];
list UF_MULT = [];
list WL_OFF = [];
list WL_LEN = [];

nowarp proc ufactor_sqfree off, len, mult {
    GUARD = 0;
    delete WL_OFF;
    delete WL_LEN;
    u_copy $off, $len;
    add RES to WL_OFF;
    add RESLEN to WL_LEN;
    until length(WL_OFF) == 0 {
        GUARD++;
        if GUARD > 200000 { mf_fail "因式分解规模超限"; delete WL_OFF; delete WL_LEN; }
        local k = length(WL_OFF);
        local po = WL_OFF[k];
        local pl = WL_LEN[k];
        delete WL_OFF[k];
        delete WL_LEN[k];
        local deg = u_trim(po, pl) - 1;
        if deg <= 1 {
            u_copy po, pl;
            add RES to UF_OFF;
            add RESLEN to UF_LEN;
            add $mult to UF_MULT;
        } else {
            local a = POOL[po + deg];
            local done = 0;
            local pi = 1;
            repeat length(PRIMES) {
                if done == 0 {
                    local p = PRIMES[pi];
                    if a % p != 0 {
                        # monic reduction f/a modulo p
                        local inv = inv_mod(modp(a, p), p);
                        u_scale po, pl, inv;
                        local fmon = RES;
                        local ml = RESLEN;
                        local q = 0;
                        until q >= ml {
                            POOL[fmon + q] = modp(POOL[fmon + q], p);
                            q++;
                        }
                        u_deriv fmon, ml;
                        local d = RES;
                        local dl = RESLEN;
                        u_mod_gcd fmon, ml, d, dl, p;
                        if u_trim(RES, RESLEN) == 1 {
                            berlekamp_factor_mod fmon, ml, p;
                            if MF_ERR != "" {
                                done = 1;
                            } elif MODN == 1 {
                                u_copy po, pl;
                                add RES to UF_OFF;
                                add RESLEN to UF_LEN;
                                add $mult to UF_MULT;
                                done = 1;
                            } else {
                                hensell po, pl, p;
                                if MF_ERR == "" {
                                    find_factor po, pl;
                                }
                                if MF_ERR != "" {
                                    done = 1;
                                } elif FIND_OK == 1 {
                                    add FH_OFF to WL_OFF;
                                    add FH_LEN to WL_LEN;
                                    add FF_OFF to WL_OFF;
                                    add FF_LEN to WL_LEN;
                                    done = 1;
                                } else {
                                    u_copy po, pl;
                                    add RES to UF_OFF;
                                    add RESLEN to UF_LEN;
                                    add $mult to UF_MULT;
                                    done = 1;
                                }
                            }
                        }
                    }
                }
                pi++;
            }
            if done == 0 {
                mf_fail "因式分解失败";
                done = 1;
            }
        }
    }
}

nowarp proc ufactor off, len {
    GUARD = 0;
    delete UF_OFF;
    delete UF_LEN;
    delete UF_MULT;
    u_sqfree $off, $len;
    local k = 1;
    until k > length(SQ_OFF) or MF_ERR != "" {
        ufactor_sqfree SQ_OFF[k], SQ_LEN[k], SQ_MULT[k];
        k++;
    }
}


# ------------------------------------------------------------
# Dense helpers for multivariate reconstruction
# ------------------------------------------------------------

var DCONTENT = 0;
var LEADIDX = -1;
var QOFF = 0;
var QLEN = 0;
var MDIVOK = 0;
var MVRES_OFF = 0;
var MVRES_LEN = 0;
var MVQ_OFF = 0;
var MVQ_LEN = 0;
var MVOK = 0;
list JOB_OFF = [];
list JOB_LEN = [];
list FAC_OFF = [];
list FAC_LEN = [];
list FAC_MUL = [];
list EXP_OFF = [];
list EXP_LEN = [];

func dense_tdeg_at(idx, b, nv) {
    local c = $idx;
    local s = 0;
    local i = 0;
    until i >= $nv { s += c % $b; c = floor(c / $b); i++; }
    return s;
}

nowarp proc dense_find_lead off, len, b, nv {
    LEADIDX = -1;
    local best = -1;
    local i = 0;
    until i >= $len {
        if POOL[$off + i] != 0 {
            local td = dense_tdeg_at(i, $b, $nv);
            if td > best { best = td; LEADIDX = i; }
            elif td == best and (LEADIDX < 0 or i < LEADIDX) { LEADIDX = i; }
        }
        i++;
    }
}

nowarp proc dense_normalize off, len {
    local i = 0;
    local g = 0;
    until i >= $len {
        local c = POOL[$off + i];
        if c < 0 { c = 0 - c; }
        until c == 0 {
            local t = g % c;
            g = c;
            c = t;
        }
        i++;
    }
    if g == 0 {
        DCONTENT = 0;
    } else {
        dense_find_lead $off, $len, PBASE, NV;
        if POOL[$off + LEADIDX] < 0 { g = 0 - g; }
        DCONTENT = g;
        i = 0;
        until i >= $len {
            POOL[$off + i] = POOL[$off + i] / g;
            i++;
        }
    }
}

nowarp proc dense_copy off, len {
    p_new $len;
    local i = 0;
    until i >= $len {
        POOL[RES + i] = POOL[$off + i];
        i++;
    }
}

nowarp proc dense_is_const off, len, b, nv {
    # result in MDIVOK: 1 means nonconstant
    local i = 1;
    MDIVOK = 0;
    until i >= $len {
        if POOL[$off + i] != 0 { MDIVOK = 1; i = $len; } else { i++; }
    }
}

nowarp proc mv_div aoff, goff {
    GUARD = 0;
    p_new SIZE;
    local R = RES;
    p_new SIZE;
    local Qp = RES;
    local i = 0;
    until i >= SIZE {
        POOL[R + i] = POOL[$aoff + i];
        i++;
    }
    dense_find_lead $goff, SIZE, PBASE, NV;
    local glead = LEADIDX;
    local gv = POOL[$goff + glead];
    MDIVOK = 0;
    local running = 1;
    until running == 0 {
        GUARD++;
        if GUARD > 200000 { mf_fail "因式分解规模超限"; running = 0; }
        dense_find_lead R, SIZE, PBASE, NV;
        if LEADIDX < 0 {
            running = 0;
            MDIVOK = 1;
        } else {
            local ridx = LEADIDX;
            local ok = 1;
            local rd = ridx;
            local gd = glead;
            local shift = 0;
            local p = 1;
            local k = 0;
            until k >= NV {
                local rdig = rd % PBASE;
                local gdig = gd % PBASE;
                if rdig < gdig { ok = 0; k = NV; } else {
                    shift += (rdig - gdig) * p;
                    p = p * PBASE;
                    rd = floor(rd / PBASE);
                    gd = floor(gd / PBASE);
                    k++;
                }
            }
            if ok == 0 {
                running = 0;
                MDIVOK = 0;
            } else {
                local rc = POOL[R + ridx];
                if rc % gv != 0 {
                    running = 0;
                    MDIVOK = 0;
                } else {
                    local qc = rc / gv;
                    POOL[Qp + shift] = POOL[Qp + shift] + qc;
                    local t = 0;
                    until t >= SIZE or running == 0 {
                        if POOL[$goff + t] != 0 {
                            local dst = t + shift;
                            if dst >= SIZE {
                                MDIVOK = 0;
                                running = 0;
                            } else {
                                local td = t;
                                local sd = shift;
                                local k2 = 0;
                                local carry_ok = 1;
                                until k2 >= NV {
                                    local tdig = td % PBASE;
                                    local sdig = sd % PBASE;
                                    if tdig + sdig >= PBASE {
                                        carry_ok = 0;
                                        k2 = NV;
                                    } else {
                                        td = floor(td / PBASE);
                                        sd = floor(sd / PBASE);
                                        k2++;
                                    }
                                }
                                if carry_ok == 0 {
                                    MDIVOK = 0;
                                    running = 0;
                                } else {
                                    POOL[R + dst] = POOL[R + dst] - qc * POOL[$goff + t];
                                }
                            }
                        }
                        t++;
                    }
                }
            }
        }
    }
    QOFF = Qp;
    QLEN = SIZE;
}

nowarp proc dense_from_univ uoff, ulen {
    # D has degree < SIZE; place coefficient of x^e at x^e.
    p_new SIZE;
    local o = RES;
    local i = 0;
    until i >= $ulen {
        POOL[o + i] = POOL[$uoff + i];
        i++;
    }
    MVRES_OFF = o;
    MVRES_LEN = SIZE;
}

nowarp proc find_mv_factor joboff {
    GUARD = 0;
    MVOK = 0;
    local r = length(UF_OFF);
    local copies = 0;
    local i = 1;
    until i > r { copies += UF_MULT[i]; i++; }
    if copies > 18 {
        mf_fail "因式分解规模超限";
        return 0;
    }
    delete EXP_OFF;
    delete EXP_LEN;
    i = 1;
    until i > r {
        local q = 1;
        until q > UF_MULT[i] {
            add UF_OFF[i] to EXP_OFF;
            add UF_LEN[i] to EXP_LEN;
            q++;
        }
        i++;
    }
    local total = 1;
    i = 0;
    until i >= copies { total = total * 2; i++; }
    local mask = 1;
    until mask >= total - 1 {
        local pmark = length(POOL);
        if MVOK == 0 {
            local pc = popcount(mask, copies);
            if pc > 0 and pc <= copies - pc {
                p_new 1;
                POOL[RES] = 1;
                local D = RES;
                local Dl = 1;
                local j = 0;
                until j >= copies {
                    if floor(mask / pow2(j)) % 2 == 1 {
                        u_mul D, Dl, EXP_OFF[j + 1], EXP_LEN[j + 1];
                        D = RES;
                        Dl = RESLEN;
                    }
                    j++;
                }
                Dl = u_trim(D, Dl);
                if Dl > 0 and Dl <= SIZE {
                    dense_from_univ D, Dl;
                    dense_normalize MVRES_OFF, SIZE;
                    if DCONTENT != 0 {
                        dense_is_const MVRES_OFF, SIZE, PBASE, NV;
                        local nonconst = MDIVOK;
                        if nonconst == 1 {
                            mv_div $joboff, MVRES_OFF;
                            if MDIVOK == 1 {
                                dense_is_const QOFF, SIZE, PBASE, NV;
                                if MDIVOK == 1 {
                                    MVQ_OFF = QOFF;
                                    MVQ_LEN = SIZE;
                                    MVOK = 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        if MVOK == 0 { p_trunc pmark; }
        mask++;
    }
}


# ------------------------------------------------------------
# Multivariate factorization driver
# ------------------------------------------------------------

var CONTENT = 0;
var ZERO_POLY = 0;

nowarp proc factor_one joboff, joblen {
    dense_is_const $joboff, $joblen, PBASE, NV;
    if MDIVOK == 0 {
        # constant factor: already represented by CONTENT
    } else {
    ufactor $joboff, $joblen;
    if MF_ERR != "" {
        return 0;
    }
    local copies = 0;
    local i = 1;
    until i > length(UF_OFF) { copies += UF_MULT[i]; i++; }
    if copies <= 1 {
        add $joboff to FAC_OFF;
        add $joblen to FAC_LEN;
        add 1 to FAC_MUL;
    } else {
        find_mv_factor $joboff;
        if MVOK == 1 {
            dense_normalize MVQ_OFF, SIZE;
            CONTENT = CONTENT * DCONTENT;
            add MVQ_OFF to JOB_OFF;
            add SIZE to JOB_LEN;
            add MVRES_OFF to JOB_OFF;
            add SIZE to JOB_LEN;
        } else {
            add $joboff to FAC_OFF;
            add $joblen to FAC_LEN;
            add 1 to FAC_MUL;
        }
    }
    }
}

nowarp proc factor_dense {
    delete FAC_OFF;
    delete FAC_LEN;
    delete FAC_MUL;
    delete JOB_OFF;
    delete JOB_LEN;
    JOBGUARD = 0;
    pool_from_dense;
    dense_normalize RES, SIZE;
    CONTENT = DCONTENT;
    ZERO_POLY = 0;
    if CONTENT == 0 {
        ZERO_POLY = 1;
    } else {
        local job = RES;
        add job to JOB_OFF;
        add SIZE to JOB_LEN;
        local i = 1;
        until i > length(JOB_OFF) {
            JOBGUARD++;
            if JOBGUARD > 200 { mf_fail "因式分解规模超限"; delete JOB_OFF; delete JOB_LEN; }
            if MF_ERR == "" {
                factor_one JOB_OFF[i], JOB_LEN[i];
            }
            i++;
        }
    }
}

# ------------------------------------------------------------
# Adapter: symSC sparse polynomial -> dense integer grid
# ------------------------------------------------------------

# Build COEF / PBASE / SIZE / VN from the sparse polynomial id.  The sparse
# coefficients are rational; multiply the whole polynomial by the lcm of the
# denominators, remember that denominator in MF_DEN, and factor over Z.
nowarp proc mf_build_dense p {
    MF_ERR = "";
    MF_DEN = 1;
    delete VN;
    delete MAXD;
    delete MIND;
    delete ORIG_MIND;
    delete MF_MONO_NAME;
    delete MF_MONO_EXP;
    delete KEEP;
    NV = pv_count;
    if NV > 6 {
        mf_fail "因式分解规模超限";
        return 0;
    }
    local i = 1;
    until i > NV {
        add pv_name[i] to VN;
        add 0 to MAXD;
        add 1000000 to MIND;
        i++;
    }
    local t = 1;
    until t > pt_count {
        if pt_poly[t] == $p and pt_n[t] != 0 {
            local v = 1;
            until v > NV {
                local e = pt_exp[(t - 1) * NV + v];
                if e > MAXD[v] { MAXD[v] = e; }
                if e < MIND[v] { MIND[v] = e; }
                v++;
            }
        }
        t++;
    }
    i = 1;
    until i > NV {
        if MIND[i] == 1000000 { MIND[i] = 0; }
        add MIND[i] to ORIG_MIND;
        if MIND[i] > 0 {
            add VN[i] to MF_MONO_NAME;
            add MIND[i] to MF_MONO_EXP;
        }
        MAXD[i] = MAXD[i] - MIND[i];
        i++;
    }
    # Drop variables that never occur (or became degree 0 after monomial extraction).
    local keepn = 0;
    i = 1;
    until i > NV {
        if MAXD[i] > 0 {
            keepn++;
            add i to KEEP;
        }
        i++;
    }
    if keepn < NV {
        delete NVN;
        delete NMD;
        local j = 1;
        until j > keepn {
            add VN[KEEP[j]] to NVN;
            add MAXD[KEEP[j]] to NMD;
            j++;
        }
        delete VN;
        delete MAXD;
        j = 1;
        until j > keepn {
            add NVN[j] to VN;
            add NMD[j] to MAXD;
            j++;
        }
        NV = keepn;
    }
    local b = 1;
    i = 1;
    until i > NV {
        if MAXD[i] + 1 > b { b = MAXD[i] + 1; }
        i++;
    }
    PBASE = b;
    local sz = 1;
    i = 0;
    until i >= NV {
        if sz > floor(MAXCELLS / b) {
            mf_fail "因式分解规模超限";
            return 0;
        }
        sz = sz * b;
        i++;
    }
    SIZE = sz;
    # Common denominator.
    local L = 1;
    t = 1;
    until t > pt_count {
        if pt_poly[t] == $p and pt_n[t] != 0 {
            local d = pt_d[t];
            local g = gcd_i(L, d);
            local q = d / g;
            if abs(L) > MAX_SAFE / q {
                mf_fail "因式分解规模超限";
                return 0;
            }
            L = L * q;
        }
        t++;
    }
    MF_DEN = L;
    delete COEF;
    i = 0;
    until i >= SIZE {
        add 0 to COEF;
        i++;
    }
    t = 1;
    local maxcode = 0;
    until t > pt_count {
        if pt_poly[t] == $p and pt_n[t] != 0 {
            local code = 0;
            local pw = 1;
            local k = 1;
            until k > NV {
                local src = k;
                if NV != pv_count { src = KEEP[k]; }
                code += (pt_exp[(t - 1) * pv_count + src] - ORIG_MIND[src]) * pw;
                if k < NV and pw > floor(MAXCELLS / b) {
                    mf_fail "因式分解规模超限";
                    return 0;
                }
                pw = pw * b;
                k++;
            }
            if code > maxcode { maxcode = code; }
            local num = pt_n[t] * (L / pt_d[t]);
            if abs(num) > MAX_SAFE {
                mf_fail "因式分解规模超限";
                return 0;
            }
            local idx = code + 1;
            COEF[idx] = COEF[idx] + num;
            if abs(COEF[idx]) > MAX_SAFE {
                mf_fail "因式分解规模超限";
                return 0;
            }
        }
        t++;
    }
    # Kronecker images above this degree make the univariate engine both slow
    # and numerically unsafe; fail before Berlekamp instead of hanging.
    if maxcode > 100 {
        mf_fail "因式分解规模超限";
        return 0;
    }
}

# ------------------------------------------------------------
# Adapter: dense factor slices -> symSC AST
# ------------------------------------------------------------

func mf_max_tdeg(off, len) {
    local best = 0;
    local i = 0;
    until i >= $len {
        if POOL[$off + i] != 0 {
            local td = dense_tdeg_at(i, PBASE, NV);
            if td > best { best = td; }
        }
        i++;
    }
    return best;
}

func mf_term_node(idx, c) {
    local mono = 0;
    local p = 1;
    local k = 0;
    until k >= NV {
        local d = floor($idx / p) - floor($idx / (p * PBASE)) * PBASE;
        if d > 0 {
            mk_var VN[k + 1];
            local vn = mk_var;
            mk_pow vn, d;
            local fac = mk_pow;
            if mono == 0 {
                mono = fac;
            } else {
                mk_mul mono, fac;
                mono = mk_mul;
            }
        }
        p = p * PBASE;
        k++;
    }
    local ac = $c;
    if ac < 0 { ac = 0 - ac; }
    if mono == 0 {
        if ac > MAX_SAFE {
            mk_big ("" & $c);
            return mk_big;
        }
        mk_num $c, 1;
        return mk_num;
    }
    if ac == 1 {
        if $c < 0 {
            mk_neg mono;
            return mk_neg;
        }
        return mono;
    }
    local coef = 0;
    if ac > MAX_SAFE {
        mk_big ("" & $c);
        coef = mk_big;
    } else {
        mk_num $c, 1;
        coef = mk_num;
    }
    mk_mul coef, mono;
    return mk_mul;
}

func mf_factor_node(off, len) {
    local sum = 0;
    local td = mf_max_tdeg($off, $len);
    until td < 0 {
        local i = 0;
        until i >= $len {
            local c = POOL[$off + i];
            if c != 0 and dense_tdeg_at(i, PBASE, NV) == td {
                local term = mf_term_node(i, c);
                if term == 0 {
                    mk_num 0, 1;
                    return 0;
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
        td--;
    }
    if sum == 0 {
        mk_num 1, 1;
        sum = mk_num;
    }
    return sum;
}

func mf_result_ast() {
    if ZERO_POLY == 1 {
        mk_num 0, 1;
        return mk_num;
    }
    local prod = 0;
    local fi = 1;
    until fi > length(FAC_OFF) {
        local node = mf_factor_node(FAC_OFF[fi], FAC_LEN[fi]);
        if node == 0 or err != "" {
            return 0;
        }
        local m = FAC_MUL[fi];
        local q = 1;
        until q > m {
            if prod == 0 {
                prod = node;
            } else {
                mk_mul prod, node;
                prod = mk_mul;
            }
            q++;
        }
        fi++;
    }
    local mi = 1;
    until mi > length(MF_MONO_NAME) {
        mk_var MF_MONO_NAME[mi];
        local mvn = mk_var;
        mk_pow mvn, MF_MONO_EXP[mi];
        local mf = mk_pow;
        if mf == 0 or err != "" {
            return 0;
        }
        if prod == 0 {
            prod = mf;
        } else {
            mk_mul prod, mf;
            prod = mk_mul;
        }
        mi++;
    }
    if CONTENT != 1 or MF_DEN != 1 {
        local cnode = 0;
        if abs(CONTENT) > MAX_SAFE or MF_DEN > MAX_SAFE {
            frac_node ("" & CONTENT), ("" & MF_DEN);
            cnode = frac_node;
        } else {
            mk_num CONTENT, MF_DEN;
            cnode = mk_num;
        }
        if cnode == 0 or err != "" {
            return 0;
        }
        if prod == 0 {
            prod = cnode;
        } else {
            mk_mul cnode, prod;
            prod = mk_mul;
        }
    }
    if prod == 0 {
        mk_num 1, 1;
        prod = mk_num;
    }
    return prod;
}

# ------------------------------------------------------------
# Entry point
# ------------------------------------------------------------

func mf_factor_inner(e, vname, has_var, saved_max_safe) {
    MF_ERR = "";
    MF_DEN = 1;
    delete POOL;
    delete COEF;
    collect_vars_ast $e;
    if $has_var and pv_count > 0 {
        if pv_index(norm_ident($vname)) == 0 {
            set_err "因式分解的变量无效";
            return 0;
        }
    }
    poly_from_ast $e;
    local p = poly_from_ast;
    if poly_ok == false {
        if err == "" { set_err "因式分解只支持多项式"; }
        return 0;
    }
    if err != "" {
        return 0;
    }
    if poly_is_zero(p) {
        MAX_SAFE = $saved_max_safe;
        mk_num 0, 1;
        return mk_num;
    }
    mf_build_dense p;
    if MF_ERR != "" {
        return 0;
    }
    factor_dense;
    if MF_ERR != "" {
        return 0;
    }
    MAX_SAFE = $saved_max_safe;
    local res_ast = mf_result_ast();
    if res_ast == 0 and err == "" {
        set_err "因式分解失败";
    }
    return res_ast;
}

func mf_factor_run(e, vname, has_var) {
    local saved_max_safe = MAX_SAFE;
    MAX_SAFE = 9007199254740991;
    local r = mf_factor_inner($e, $vname, $has_var, saved_max_safe);
    MAX_SAFE = saved_max_safe;
    return r;
}
