# Bounded Buchberger Gröbner basis engine over Q[x1..x4].
# Supports lex (1, default), grevlex (2), grlex (3), 1..4 variables,
# primitive integer coefficients (safe int fast path + bi_* BigInt up to 48 digits),
# Buchberger 1st criterion + Gebauer-Möller pair pruning + circuit breakers.

var gb_nvars = 0;
var gb_order = 1;       # 1=lex, 2=grevlex, 3=grlex
var gb_steps = 0;
var gb_err_flag = 0;
var gb_cur_i = 0;
var gb_cur_j = 0;

list gb_vars;
list gb_p_start;
list gb_p_len;
list gb_p_alive;
list gb_tm;
list gb_tc;
list gb_exp;
list gb_mdeg;
list gb_mhash;
list gb_mtmp;
list gb_raw_m;
list gb_raw_n;
list gb_raw_d;
var gb_cur_n = "1";
var gb_cur_d = "1";
var gb_lcm_d = "1";
var gb_cur_pe = 1;

# Working polynomials: W (current), R (remainder), U (merge scratch)
list gb_wm;
list gb_wc;
list gb_rm;
list gb_rc;
list gb_um;
list gb_uc;

# Critical pair queue & Gebauer-Möller scratch
list gb_qi;
list gb_qj;
list gb_ql;
list gb_qa;
list gb_new_i;
list gb_new_l;
list gb_new_keep;
list gb_out_ids;

proc gb_reset {
    gb_nvars = 0;
    gb_order = 1;
    gb_steps = 0;
    gb_err_flag = 0;
    gb_cur_i = 0;
    gb_cur_j = 0;
    delete gb_vars;
    delete gb_p_start;
    delete gb_p_len;
    delete gb_p_alive;
    delete gb_tm;
    delete gb_tc;
    delete gb_exp;
    delete gb_mdeg;
    delete gb_mhash;
    delete gb_mtmp;
    delete gb_wm;
    delete gb_wc;
    delete gb_rm;
    delete gb_rc;
    delete gb_um;
    delete gb_uc;
    delete gb_qi;
    delete gb_qj;
    delete gb_ql;
    delete gb_qa;
    delete gb_out_ids;
}

proc gb_trip {
    gb_err_flag = 1;
    if err == "" {
        set_err "groebner 规模超限";
    }
}

# ---- Signed decimal integer helpers (fast safe-int path + bi_* fallback) ----

func gb_abs_s(s) {
    if length($s) > 0 and $s[1] == "-" {
        return substr($s, 2, length($s));
    }
    return $s;
}

func gb_chk_digits(s) {
    local l = length($s);
    if l > 0 and $s[1] == "-" { l--; }
    if l > 48 {
        gb_trip;
        return 0;
    }
    return 1;
}

func gb_isub(a, b) {
    if $b == "0" { return $a; }
    if length($a) <= 14 and length($b) <= 14 {
        return (($a + 0) - ($b + 0)) & "";
    }
    bi_sub_str $a, $b;
    local r = bi_norm(bi_sub_str);
    local _ = gb_chk_digits(r);
    return r;
}

func gb_imul(a, b) {
    if $a == "0" or $b == "0" { return "0"; }
    if $a == "1" { return $b; }
    if $b == "1" { return $a; }
    if length($a) <= 7 and length($b) <= 7 {
        return (($a + 0) * ($b + 0)) & "";
    }
    bi_mul_str $a, $b;
    local r = bi_norm(bi_mul_str);
    local _ = gb_chk_digits(r);
    return r;
}

func gb_ineg(a) {
    if $a == "0" { return "0"; }
    if $a[1] == "-" { return substr($a, 2, length($a)); }
    return "-" & $a;
}

func gb_igcd(a, b) {
    local aa = gb_abs_s($a);
    local bb = gb_abs_s($b);
    if aa == "0" { return bb; }
    if bb == "0" { return aa; }
    if aa == "1" or bb == "1" { return "1"; }
    if length(aa) <= 14 and length(bb) <= 14 {
        return gcd_i(aa + 0, bb + 0) & "";
    }
    bi_gcd_str aa, bb;
    return bi_norm(bi_gcd_str);
}

# Exact division a / g where g > 0 divides a.
func gb_idiv_pos(a, g) {
    if $a == "0" or $g == "1" { return $a; }
    if length($a) <= 14 and length($g) <= 14 {
        return round(($a + 0) / ($g + 0)) & "";
    }
    local neg = ($a[1] == "-");
    local aa = gb_abs_s($a);
    bi_div_str aa, $g;
    local q = bi_norm(bi_div_q);
    if neg and q != "0" { return "-" & q; }
    return q;
}

# ---- Flat fixed-stride monomial pool (16+ variables, 65535+ degrees) ---------

func gb_m_intern() {
    local deg = 0;
    local h = 0;
    local v = 1;
    until v > gb_nvars {
        local ev = gb_mtmp[v];
        if ev > 100000 {
            gb_trip;
            return 1;
        }
        deg += ev;
        h = (h * 131 + ev) % 1000000007;
        v++;
    }
    local nm = length(gb_mdeg);
    local id = 1;
    until id > nm {
        if gb_mdeg[id] == deg and gb_mhash[id] == h {
            local base = (id - 1) * gb_nvars;
            local eq = 1;
            v = 1;
            until v > gb_nvars or eq == 0 {
                if gb_exp[base + v] != gb_mtmp[v] { eq = 0; }
                v++;
            }
            if eq == 1 { return id; }
        }
        id++;
    }
    v = 1;
    until v > gb_nvars {
        add gb_mtmp[v] to gb_exp;
        v++;
    }
    add deg to gb_mdeg;
    add h to gb_mhash;
    return nm + 1;
}

func gb_m_cmp(m1, m2) {
    if $m1 == $m2 { return 0; }
    local b1 = ($m1 - 1) * gb_nvars;
    local b2 = ($m2 - 1) * gb_nvars;
    if gb_order == 1 {
        local v = 1;
        until v > gb_nvars {
            local e1 = gb_exp[b1 + v];
            local e2 = gb_exp[b2 + v];
            if e1 != e2 {
                if e1 > e2 { return 1; }
                return -1;
            }
            v++;
        }
        return 0;
    }
    local da = gb_mdeg[$m1];
    local db = gb_mdeg[$m2];
    if da != db {
        if da > db { return 1; }
        return -1;
    }
    if gb_order == 3 {
        local v = 1;
        until v > gb_nvars {
            local e1 = gb_exp[b1 + v];
            local e2 = gb_exp[b2 + v];
            if e1 != e2 {
                if e1 > e2 { return 1; }
                return -1;
            }
            v++;
        }
        return 0;
    }
    # grevlex: compare from last variable reversed
    local v = gb_nvars;
    until v < 1 {
        local e1 = gb_exp[b1 + v];
        local e2 = gb_exp[b2 + v];
        if e1 != e2 {
            if e1 < e2 { return 1; }
            return -1;
        }
        v--;
    }
    return 0;
}

func gb_m_div(a, b) {
    if gb_mdeg[$b] == 0 { return 1; }
    if gb_mdeg[$a] < gb_mdeg[$b] { return 0; }
    local ba = ($a - 1) * gb_nvars;
    local bb = ($b - 1) * gb_nvars;
    local v = 1;
    until v > gb_nvars {
        if gb_exp[ba + v] < gb_exp[bb + v] { return 0; }
        v++;
    }
    return 1;
}

func gb_m_coprime(a, b) {
    if gb_mdeg[$a] == 0 or gb_mdeg[$b] == 0 { return 1; }
    local ba = ($a - 1) * gb_nvars;
    local bb = ($b - 1) * gb_nvars;
    local v = 1;
    until v > gb_nvars {
        if gb_exp[ba + v] > 0 and gb_exp[bb + v] > 0 { return 0; }
        v++;
    }
    return 1;
}

func gb_m_lcm(a, b) {
    delete gb_mtmp;
    local ba = ($a - 1) * gb_nvars;
    local bb = ($b - 1) * gb_nvars;
    local v = 1;
    until v > gb_nvars {
        local ea = gb_exp[ba + v];
        local eb = gb_exp[bb + v];
        if eb > ea { ea = eb; }
        add ea to gb_mtmp;
        v++;
    }
    return gb_m_intern();
}

func gb_m_add_safe(a, b) {
    if gb_mdeg[$b] == 0 { return $a; }
    if gb_mdeg[$a] == 0 { return $b; }
    delete gb_mtmp;
    local ba = ($a - 1) * gb_nvars;
    local bb = ($b - 1) * gb_nvars;
    local v = 1;
    until v > gb_nvars {
        local s = gb_exp[ba + v] + gb_exp[bb + v];
        if s > 100000 {
            gb_trip;
            return 1;
        }
        add s to gb_mtmp;
        v++;
    }
    return gb_m_intern();
}

func gb_m_sub(a, b) {
    if gb_mdeg[$b] == 0 { return $a; }
    delete gb_mtmp;
    local ba = ($a - 1) * gb_nvars;
    local bb = ($b - 1) * gb_nvars;
    local v = 1;
    until v > gb_nvars {
        add (gb_exp[ba + v] - gb_exp[bb + v]) to gb_mtmp;
        v++;
    }
    return gb_m_intern();
}

func gb_lm(pid) {
    return gb_tm[gb_p_start[$pid]];
}

# ---- Primitive normalization, merge & multivariate reduction ----------------

proc gb_w_prim {
    local n = length(gb_wm);
    if n > 64 {
        gb_trip;
        return 0;
    }
    if n == 0 { return 0; }
    local g = gb_abs_s(gb_wc[1]);
    local i = 2;
    until i > n or g == "1" {
        g = gb_igcd(g, gb_wc[i]);
        i++;
    }
    local flip = (gb_wc[1][1] == "-");
    i = 1;
    until i > n or gb_err_flag != 0 {
        local c = gb_idiv_pos(gb_wc[i], g);
        if flip { c = gb_ineg(c); }
        local _ = gb_chk_digits(c);
        gb_wc[i] = c;
        i++;
    }
}

proc gb_wr_shrink {
    local nw = length(gb_wm);
    local nr = length(gb_rm);
    local g = "0";
    local maxl = 0;
    local i = 1;
    until i > nw {
        local l = length(gb_wc[i]);
        if l > maxl { maxl = l; }
        i++;
    }
    i = 1;
    until i > nr {
        local l2 = length(gb_rc[i]);
        if l2 > maxl { maxl = l2; }
        i++;
    }
    if maxl <= 14 { return 0; }
    i = 1;
    until i > nw or g == "1" {
        g = gb_igcd(g, gb_wc[i]);
        i++;
    }
    i = 1;
    until i > nr or g == "1" {
        g = gb_igcd(g, gb_rc[i]);
        i++;
    }
    if g != "0" and g != "1" {
        i = 1;
        until i > nw {
            gb_wc[i] = gb_idiv_pos(gb_wc[i], g);
            i++;
        }
        i = 1;
        until i > nr {
            gb_rc[i] = gb_idiv_pos(gb_rc[i], g);
            i++;
        }
    }
}

# W <- m1 * W - m2 * x^(shift) * G[pid]  (both sorted strictly descending by gb_m_cmp)
proc gb_w_sub_scaled m1, m2, shift, pid {
    delete gb_um;
    delete gb_uc;
    local nw = length(gb_wm);
    local gs = gb_p_start[$pid];
    local ge = gs + gb_p_len[$pid] - 1;
    local iw = 1;
    local ig = gs;
    until (iw > nw and ig > ge) or gb_err_flag != 0 {
        if iw <= nw and ig <= ge {
            local mg = gb_m_add_safe(gb_tm[ig], $shift);
            if gb_err_flag != 0 { return 0; }
            local cmp = gb_m_cmp(gb_wm[iw], mg);
            if cmp > 0 {
                local cw = gb_imul(gb_wc[iw], $m1);
                if cw != "0" { add gb_wm[iw] to gb_um; add cw to gb_uc; }
                iw++;
            } elif cmp < 0 {
                local cg = gb_ineg(gb_imul(gb_tc[ig], $m2));
                if cg != "0" { add mg to gb_um; add cg to gb_uc; }
                ig++;
            } else {
                local c1 = gb_imul(gb_wc[iw], $m1);
                local c2 = gb_imul(gb_tc[ig], $m2);
                local cd = gb_isub(c1, c2);
                if cd != "0" { add gb_wm[iw] to gb_um; add cd to gb_uc; }
                iw++;
                ig++;
            }
        } elif iw <= nw {
            local cw2 = gb_imul(gb_wc[iw], $m1);
            if cw2 != "0" { add gb_wm[iw] to gb_um; add cw2 to gb_uc; }
            iw++;
        } else {
            local mg2 = gb_m_add_safe(gb_tm[ig], $shift);
            if gb_err_flag != 0 { return 0; }
            local cg2 = gb_ineg(gb_imul(gb_tc[ig], $m2));
            if cg2 != "0" { add mg2 to gb_um; add cg2 to gb_uc; }
            ig++;
        }
        if length(gb_um) > 64 {
            gb_trip;
            return 0;
        }
    }
    delete gb_wm;
    delete gb_wc;
    local k = 1;
    until k > length(gb_um) {
        add gb_um[k] to gb_wm;
        add gb_uc[k] to gb_wc;
        k++;
    }
}

# Store current W into basis as a new alive polynomial; returns new pid.
func gb_push_w() {
    local st = length(gb_tm) + 1;
    local ln_w = length(gb_wm);
    local k = 1;
    until k > ln_w {
        add gb_wm[k] to gb_tm;
        add gb_wc[k] to gb_tc;
        k++;
    }
    add st to gb_p_start;
    add ln_w to gb_p_len;
    add 1 to gb_p_alive;
    return length(gb_p_start);
}

# Overwrite basis[pid] with current W (appends new slice in arena).
proc gb_replace_p pid {
    local st = length(gb_tm) + 1;
    local ln_w = length(gb_wm);
    local k = 1;
    until k > ln_w {
        add gb_wm[k] to gb_tm;
        add gb_wc[k] to gb_tc;
        k++;
    }
    gb_p_start[$pid] = st;
    gb_p_len[$pid] = ln_w;
}

# Load basis[pid] into W.
proc gb_load_p pid {
    delete gb_wm;
    delete gb_wc;
    local st = gb_p_start[$pid];
    local en = st + gb_p_len[$pid] - 1;
    local k = st;
    until k > en {
        add gb_tm[k] to gb_wm;
        add gb_tc[k] to gb_wc;
        k++;
    }
}

# Reduce W completely modulo all alive basis elements != skip_id.
# Result is placed back into W (primitive, positive LC).
proc gb_reduce_w skip_id {
    delete gb_rm;
    delete gb_rc;
    local np = length(gb_p_start);
    local red_cnt = 0;
    until length(gb_wm) == 0 or gb_err_flag != 0 {
        local lm_w = gb_wm[1];
        local best = 0;
        local best_len = 9999;
        local j = 1;
        until j > np {
            if j != $skip_id and gb_p_alive[j] == 1 {
                if gb_m_div(lm_w, gb_tm[gb_p_start[j]]) == 1 {
                    if gb_p_len[j] < best_len {
                        best = j;
                        best_len = gb_p_len[j];
                    }
                }
            }
            j++;
        }
        if best > 0 {
            gb_steps++;
            if gb_steps > 240 {
                gb_trip;
                return 0;
            }
            local c1 = gb_wc[1];
            local c2 = gb_tc[gb_p_start[best]];
            local g = gb_igcd(c1, c2);
            local m1 = gb_idiv_pos(c2, g);
            local m2 = gb_idiv_pos(c1, g);
            local shift = gb_m_sub(lm_w, gb_tm[gb_p_start[best]]);
            gb_w_sub_scaled m1, m2, shift, best;
            if gb_err_flag != 0 { return 0; }
            # Scale accumulated remainder R by m1 to stay fraction-free
            if m1 != "1" and length(gb_rm) > 0 {
                local ri = 1;
                until ri > length(gb_rm) or gb_err_flag != 0 {
                    gb_rc[ri] = gb_imul(gb_rc[ri], m1);
                    ri++;
                }
            }
            red_cnt++;
            if red_cnt % 3 == 0 { gb_wr_shrink; }
        } else {
            add gb_wm[1] to gb_rm;
            add gb_wc[1] to gb_rc;
            if length(gb_rm) > 64 {
                gb_trip;
                return 0;
            }
            delete gb_wm[1];
            delete gb_wc[1];
        }
    }
    if gb_err_flag != 0 { return 0; }
    delete gb_wm;
    delete gb_wc;
    local k = 1;
    until k > length(gb_rm) {
        add gb_rm[k] to gb_wm;
        add gb_rc[k] to gb_wc;
        k++;
    }
    gb_w_prim;
}

# Form S(G[p1], G[p2]) in W and reduce modulo alive G.
# Returns: 0 = reduced to 0, 1 = pushed new poly, 2 = unit ideal (const 1), -1 = error.
func gb_spoly_reduce(p1, p2) {
    local l1 = gb_tm[gb_p_start[$p1]];
    local l2 = gb_tm[gb_p_start[$p2]];
    local lcm_m = gb_m_lcm(l1, l2);
    local sh1 = gb_m_sub(lcm_m, l1);
    local sh2 = gb_m_sub(lcm_m, l2);
    local c1 = gb_tc[gb_p_start[$p1]];
    local c2 = gb_tc[gb_p_start[$p2]];
    local g = gb_igcd(c1, c2);
    local m1 = gb_idiv_pos(c2, g);
    local m2 = gb_idiv_pos(c1, g);
    # Load x^sh1 * G[p1] into W
    delete gb_wm;
    delete gb_wc;
    local s1 = gb_p_start[$p1];
    local e1 = s1 + gb_p_len[$p1] - 1;
    local k = s1;
    until k > e1 or gb_err_flag != 0 {
        local nm = gb_m_add_safe(gb_tm[k], sh1);
        if gb_err_flag != 0 { return -1; }
        add nm to gb_wm;
        add gb_tc[k] to gb_wc;
        k++;
    }
    gb_w_sub_scaled m1, m2, sh2, $p2;
    if gb_err_flag != 0 { return -1; }
    if length(gb_wm) == 0 { return 0; }
    gb_reduce_w 0;
    if gb_err_flag != 0 { return -1; }
    if length(gb_wm) == 0 { return 0; }
    if length(gb_wm) == 1 and gb_mdeg[gb_wm[1]] == 0 {
        local _ = gb_push_w();
        return 2;
    }
    local alive_c = 0;
    local i = 1;
    until i > length(gb_p_alive) {
        if gb_p_alive[i] == 1 { alive_c++; }
        i++;
    }
    if alive_c >= 24 {
        gb_trip;
        return -1;
    }
    local _ = gb_push_w();
    return 1;
}

# ---- Convert AST polynomial into primitive basis entry ----------------------

func gb_find_var(nm) {
    local unm = norm_ident($nm);
    local vi = 1;
    until vi > gb_nvars {
        if ("#" & gb_vars[vi]) == ("#" & unm) { return vi; }
        vi++;
    }
    return 0;
}

func gb_finish_load_w() {
    if length(gb_wm) == 0 { return 0; }
    # Sort descending by gb_m_cmp (insertion sort, <= 64 terms)
    local i = 2;
    until i > length(gb_wm) {
        local km = gb_wm[i];
        local kc = gb_wc[i];
        local j = i - 1;
        until j < 1 or gb_m_cmp(gb_wm[j], km) >= 0 {
            gb_wm[j + 1] = gb_wm[j];
            gb_wc[j + 1] = gb_wc[j];
            j--;
        }
        gb_wm[j + 1] = km;
        gb_wc[j + 1] = kc;
        i++;
    }
    gb_w_prim;
    if gb_err_flag != 0 { return -2; }
    if length(gb_wm) == 1 and gb_mdeg[gb_wm[1]] == 0 {
        local _ = gb_push_w();
        return 2;
    }
    local _ = gb_push_w();
    return 1;
}

func gb_load_ast_big(node) {
    err = "";
    local enode = $node;
    expand_expr enode;
    if err != "" {
        if ("#" & err) == "#展开项过多" or ("#" & err) == "#表达式过大" or ("#" & err) == "#指数过大" {
            err = "";
            gb_trip;
            return -2;
        }
        err = "";
        return -1;
    }
    if expand_expr != 0 { enode = expand_expr; }
    delete gb_raw_m;
    delete gb_raw_n;
    delete gb_raw_d;
    gb_lcm_d = "1";
    local st = vm_alg_run(56, enode, 0, 0);
    if st <= 0 { return st; }
    if length(gb_raw_m) == 0 { return 0; }
    delete gb_wm;
    delete gb_wc;
    local ri = 1;
    until ri > length(gb_raw_m) {
        local mult = gb_idiv_pos(gb_lcm_d, gb_raw_d[ri]);
        local c = gb_imul(gb_raw_n[ri], mult);
        if gb_err_flag != 0 { return -2; }
        local rm = gb_raw_m[ri];
        local pos = 0;
        local wi = 1;
        until wi > length(gb_wm) or pos > 0 {
            if gb_wm[wi] == rm { pos = wi; } else { wi++; }
        }
        if pos > 0 {
            bi_add_str gb_wc[pos], c;
            local sc = bi_norm(bi_add_str);
            if gb_chk_digits(sc) == 0 { return -2; }
            gb_wc[pos] = sc;
        } else {
            add rm to gb_wm;
            add c to gb_wc;
        }
        ri++;
    }
    local wi2 = length(gb_wm);
    until wi2 < 1 {
        if gb_wc[wi2] == "0" {
            delete gb_wm[wi2];
            delete gb_wc[wi2];
        }
        wi2--;
    }
    if length(gb_wm) > 64 { gb_trip; return -2; }
    return gb_finish_load_w();
}

func gb_load_ast_poly(node) {
    if arena_has_big {
        return gb_load_ast_big($node);
    }
    poly_reset;
    err = "";
    local vi = 1;
    until vi > gb_nvars {
        pv_add gb_vars[vi];
        vi++;
    }
    poly_from_ast $node;
    if poly_ok == false or err != "" {
        local was_big = poly_big_overflow;
        err = "";
        if was_big { return gb_load_ast_big($node); }
        return -1;
    }
    if pv_count > gb_nvars {
        return -1;
    }
    local pid = poly_from_ast;
    # Compute LCM of all rational denominators
    local lcm_d = "1";
    local t = 1;
    local cnt = 0;
    until t > pt_count {
        if pt_poly[t] == pid and pt_n[t] != 0 {
            cnt++;
            if cnt > 64 { gb_trip; return -2; }
            local ds = pt_d[t] & "";
            if ds != "1" {
                bi_lcm_str lcm_d, ds;
                lcm_d = bi_norm(bi_lcm_str);
                if gb_chk_digits(lcm_d) == 0 { return -2; }
            }
        }
        t++;
    }
    if cnt == 0 { return 0; }
    delete gb_wm;
    delete gb_wc;
    t = 1;
    until t > pt_count {
        if pt_poly[t] == pid and pt_n[t] != 0 {
            delete gb_mtmp;
            local base = (t - 1) * pv_count;
            local v = 1;
            until v > gb_nvars {
                add pt_exp[base + v] to gb_mtmp;
                v++;
            }
            local m = gb_m_intern();
            if gb_err_flag != 0 { return -2; }
            local mult = gb_idiv_pos(lcm_d, pt_d[t] & "");
            local c = gb_imul(pt_n[t] & "", mult);
            if gb_err_flag != 0 { return -2; }
            if c != "0" {
                add m to gb_wm;
                add c to gb_wc;
            }
        }
        t++;
    }
    return gb_finish_load_w();
}

# ---- Build monic rational K.List AST from alive basis -----------------------

func gb_coeff_ast(num_s, den_s) {
    if length($num_s) <= 14 and length($den_s) <= 14 {
        mk_num ($num_s + 0), ($den_s + 0);
        return mk_num;
    }
    mk_big $num_s;
    local nn = mk_big;
    if $den_s == "1" { return nn; }
    mk_big $den_s;
    mk_pow mk_big, -1;
    mk_mul nn, mk_pow;
    return mk_mul;
}

# ---- Multiplexed VM native dispatcher gb_op(op, a, b) -----------------------

func gb_op(op, a, b) {
    if $op == 1 { return length(gb_p_start); }
    if $op == 2 {
        if gb_err_flag != 0 or err != "" { return 1; }
        return 0;
    }
    if $op == 3 { return gb_p_alive[$a]; }
    if $op == 4 { return gb_m_coprime(gb_lm($a), gb_lm($b)); }
    if $op == 5 { return gb_m_div(gb_lm($b), gb_lm($a)); }
    if $op == 6 { return gb_lm($a); }
    if $op == 7 { return gb_m_div($a, $b); }
    if $op == 8 { return gb_m_lcm($a, $b); }
    if $op == 9 { return gb_m_cmp($a, $b); }
    if $op == 10 { gb_p_alive[$a] = $b; return 1; }
    if $op == 11 {
        gb_load_p $a;
        gb_reduce_w $a;
        if gb_err_flag != 0 { return -1; }
        if length(gb_wm) == 0 { gb_p_alive[$a] = 0; return 0; }
        gb_replace_p $a;
        return 1;
    }
    if $op == 13 { return gb_m_coprime($a, $b); }
    if $op == 14 {
        if $a == 1 { return length(gb_qi); }
        if $a == 2 { return gb_qi[$b]; }
        if $a == 3 { return gb_qj[$b]; }
        if $a == 4 { return gb_ql[$b]; }
        if $a == 5 { return gb_qa[$b]; }
        if $a == 6 { gb_qa[$b] = 0; return 1; }
        if $a == 7 { gb_cur_i = $b; return 1; }
        if $a == 8 { gb_cur_j = $b; return 1; }
        add gb_cur_i to gb_qi;
        add gb_cur_j to gb_qj;
        add $b to gb_ql;
        add 1 to gb_qa;
        return 1;
    }
    if $op == 15 {
        if $a == 1 { delete gb_new_i; delete gb_new_l; delete gb_new_keep; return 1; }
        if $a == 2 { add $b to gb_new_i; add 1 to gb_new_keep; return 1; }
        if $a == 3 { add $b to gb_new_l; return 1; }
        if $a == 4 { return length(gb_new_i); }
        if $a == 5 { return gb_new_i[$b]; }
        if $a == 6 { return gb_new_l[$b]; }
        if $a == 7 { return gb_new_keep[$b]; }
        gb_new_keep[$b] = 0;
        return 1;
    }
    if $op == 16 { return gb_spoly_reduce(gb_cur_i, gb_cur_j); }
    if $op == 17 { gb_trip; return 0; }
    if $op == 18 {
        if $a == 1 { return gb_p_start[$b]; }
        if $a == 2 { return gb_p_len[$b]; }
        if $a == 3 { return gb_tm[$b]; }
        if $a == 4 { return gb_nvars; }
        if $a == 5 { mk_var gb_vars[$b]; return mk_var; }
        if $a == 6 { ctb_begin K.List; return 1; }
        if $a == 7 { ctb_add $b; return 1; }
        if $a == 8 { ctb_end; return ctb_out; }
        if $a == 9 { delete gb_out_ids; return 1; }
        if $a == 10 { add $b to gb_out_ids; return 1; }
        if $a == 11 { return length(gb_out_ids); }
        if $a == 12 { return gb_out_ids[$b]; }
        gb_out_ids[gb_cur_i] = $b;
        return 1;
    }
    if $op == 19 {
        local c_str = gb_tc[$a];
        local lc = gb_tc[$b];
        local g = gb_igcd(c_str, lc);
        return gb_coeff_ast(gb_idiv_pos(c_str, g), gb_idiv_pos(lc, g));
    }
    if $op == 20 { return gb_exp[(gb_tm[$a] - 1) * gb_nvars + $b]; }
    if $op == 21 { return gb_mdeg[$a]; }
    if $op == 22 {
        if $a == 1 {
            delete gb_mtmp;
            local v22 = 1;
            until v22 > gb_nvars { add 0 to gb_mtmp; v22++; }
            gb_cur_n = "1";
            gb_cur_d = "1";
            gb_cur_pe = 1;
            return 1;
        }
        if $a == 2 {
            local vi22 = gb_find_var(nd_txt[$b]);
            if vi22 == 0 { return -1; }
            gb_mtmp[vi22] = gb_mtmp[vi22] + gb_cur_pe;
            return 1;
        }
        if $a == 3 {
            if nd_kind[$b] == K.Num {
                gb_cur_n = gb_imul(gb_cur_n, nd_num[$b] & "");
                gb_cur_d = gb_imul(gb_cur_d, nd_den[$b] & "");
            } elif nd_kind[$b] == K.Big {
                if gb_cur_pe > 0 {
                    bi_pow_str nd_txt[$b], gb_cur_pe;
                    gb_cur_n = gb_imul(gb_cur_n, bi_norm(bi_pow_str));
                } else {
                    bi_pow_str nd_txt[$b], 0 - gb_cur_pe;
                    gb_cur_d = gb_imul(gb_cur_d, bi_norm(bi_pow_str));
                }
            }
            if gb_err_flag != 0 or err != "" { err = ""; gb_trip; return -2; }
            return 1;
        }
        if $a == 4 {
            if gb_cur_n != "0" {
                if length(gb_raw_m) >= 128 { gb_trip; return -2; }
                local mid22 = gb_m_intern();
                if gb_err_flag != 0 { return -2; }
                local gg22 = gb_igcd(gb_cur_n, gb_cur_d);
                if gg22 != "1" and gg22 != "0" {
                    gb_cur_n = gb_idiv_pos(gb_cur_n, gg22);
                    gb_cur_d = gb_idiv_pos(gb_cur_d, gg22);
                }
                add mid22 to gb_raw_m;
                add gb_cur_n to gb_raw_n;
                add gb_cur_d to gb_raw_d;
                if gb_cur_d != "1" {
                    bi_lcm_str gb_lcm_d, gb_cur_d;
                    gb_lcm_d = bi_norm(bi_lcm_str);
                    if gb_chk_digits(gb_lcm_d) == 0 { return -2; }
                }
            }
            return 1;
        }
        gb_cur_pe = $b;
        return 1;
    }
    return 0;
}

# ---- Shared entry points for API command & Layer-3 solver -------------------

func gb_compute_from_nodes(eq_list, var_names_mode, ord) {
    # Caller pre-populated gb_vars (when var_names_mode == 1) or we infer from eq_list.
    # For internal solver calls, use gb_run_solve_lex() below.
    gb_order = $ord;
    local unit = 0;
    local n = nd_den[$eq_list];
    local off = nd_num[$eq_list];
    local i = 1;
    until i > n or gb_err_flag != 0 or unit == 1 {
        local st = gb_load_ast_poly(ct_elems[off + i - 1]);
        if st == -1 {
            set_err "groebner 输入必须是多项式列表";
            return 0;
        } elif st == -2 {
            return 0;
        } elif st == 2 {
            unit = 1;
        }
        i++;
    }
    if gb_err_flag != 0 or err != "" { return 0; }
    if unit == 1 {
        ctb_begin K.List;
        mk_num 1, 1;
        ctb_add mk_num;
        ctb_end;
        return ctb_out;
    }
    if length(gb_p_start) == 0 {
        ctb_begin K.List;
        mk_num 0, 1;
        ctb_add mk_num;
        ctb_end;
        return ctb_out;
    }
    return vm_groebner();
}
