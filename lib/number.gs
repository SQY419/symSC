# Integer-arithmetic helpers for the number-theory DSL (lang/number.sl).
#
# Every arithmetic entry point takes and returns normalized decimal strings.
# This keeps the DSL free of Scratch's 2^53 limit: lib/big.gs does the exact
# decimal work and only the final node conversion touches the AST arena.

func nt_dec(e) {
    local k = nd_kind[$e];
    if k == K.Big {
        return bi_norm(nd_txt[$e]);
    }
    if k == K.Num and nd_den[$e] == 1 {
        return nd_num[$e] & "";
    }
    set_err "数论函数需要整数";
    return "";
}

func nt_node(s) {
    local t = bi_norm($s);
    local neg = false;
    local body = t;
    if length(body) > 0 and body[1] == "-" {
        neg = true;
        body = substr(body, 2, length(body));
    }
    if length(body) <= 15 {
        local v = t + 0;
        mk_num v, 1;
        return mk_num;
    }
    mk_big t;
    return mk_big;
}

var nt_small_ok = false;

func nt_small_value(s) {
    local t = bi_norm($s);
    nt_small_ok = length(t) <= 15;
    if nt_small_ok { return t + 0; }
    return 0;
}

func mod_nodes(a, b) {
    if is_zero($b) {
        err = "模数为零";
        return 0;
    }
    if nd_sig[$a] == nd_sig[$b] or is_zero($a) {
        mk_num 0, 1;
        return mk_num;
    }
    local av = nt_dec($a);
    if av == "" {
        err = "mod 需要整数参数";
        return 0;
    }
    local bv = nt_dec($b);
    if bv == "" {
        err = "mod 需要整数参数";
        return 0;
    }
    local r = nt_mod(av, bv);
    if err != "" { return 0; }
    return nt_node(r);
}

func nt_bool(v) {
    mk_bool $v;
    return mk_bool;
}

func nt_err(msg) {
    set_err $msg;
    return 0;
}

func nt_iszero(a) {
    if bi_norm($a) == "0" { return 1; }
    return 0;
}

func nt_isone(a) {
    if bi_norm($a) == "1" { return 1; }
    return 0;
}

func nt_abs(a) {
    local t = bi_norm($a);
    if length(t) > 0 and t[1] == "-" {
        return substr(t, 2, length(t));
    }
    return t;
}

func nt_cmp_abs(a, b) {
    bi_cmp_abs_str nt_abs($a), nt_abs($b);
    return bi_cmp_abs_str;
}

func nt_cmp(a, b) {
    local x = bi_norm($a);
    local y = bi_norm($b);
    if x == y { return 0; }
    local xn = length(x) > 0 and x[1] == "-";
    local yn = length(y) > 0 and y[1] == "-";
    if xn and yn == false { return -1; }
    if xn == false and yn { return 1; }
    local c = nt_cmp_abs(x, y);
    if xn { return 0 - c; }
    return c;
}

func nt_add(a, b) {
    bi_add_str bi_norm($a), bi_norm($b);
    return bi_add_str;
}

func nt_sub(a, b) {
    bi_sub_str bi_norm($a), bi_norm($b);
    return bi_sub_str;
}

func nt_mul(a, b) {
    local aa = bi_norm($a);
    local bb = bi_norm($b);
    if not unlimited_mode and aa != "0" and bb != "0" {
        local la = length(aa);
        if aa[1] == "-" { la--; }
        local lb = length(bb);
        if bb[1] == "-" { lb--; }
        if la + lb - 1 > MAX_OUTPUT {
            set_err "表达式过大";
            return "0";
        }
    }
    bi_mul_str aa, bb;
    if not unlimited_mode {
        local r = bi_mul_str;
        local lr = length(r);
        if lr > 0 and r[1] == "-" { lr--; }
        if lr > MAX_OUTPUT {
            set_err "表达式过大";
            return "0";
        }
    }
    return bi_mul_str;
}

func nt_div(a, b) {
    if bi_norm($b) == "0" {
        set_err "除数为零";
        return "";
    }
    bi_div_str bi_norm($a), bi_norm($b);
    return bi_div_str;
}

func nt_mod(a, b) {
    local bb = bi_norm($b);
    if bb == "0" {
        set_err "除数为零";
        return "";
    }
    if length(bb) <= 15 {
        local bv = bb + 0;
        local av = nt_small_value($a);
        if nt_small_ok {
            local mb = abs(bv);
            local r = av % mb;
            if r < 0 { r = r + mb; }
            return r & "";
        }
    }
    local aa = bi_norm($a);
    if aa == "0" {
        return "0";
    }
    local babs = bb;
    if length(babs) > 0 and babs[1] == "-" {
        babs = substr(babs, 2, length(babs));
    }
    if babs == "1" {
        return "0";
    }
    if aa[1] != "-" {
        local la = length(aa);
        local lb = length(babs);
        if la < lb {
            return aa;
        }
        if la == lb {
            bi_cmp_abs_str aa, babs;
            if bi_cmp_abs_str < 0 {
                return aa;
            }
        }
    }
    bi_mod_str aa, bb;
    local r = bi_mod_str;
    if length(r) > 0 and r[1] == "-" {
        bi_add_str r, babs;
        r = bi_add_str;
    }
    return r;
}

list nt_tchunks;
list nt_tbases;
list nt_wheel = [2, 4, 2, 4, 6, 2, 6, 4];

func nt_trial_factor(n, limit) {
    local ns = bi_norm($n);
    local nd = length(ns);
    delete nt_tchunks;
    delete nt_tbases;
    local pos = 1;
    until pos > nd {
        local len = nd - pos + 1;
        if len > 7 { len = 7; }
        local chunk = 0;
        local j = 1;
        until j > len {
            chunk = chunk * 10 + digit_value(ns[pos + j - 1]);
            j++;
        }
        local base = 1;
        j = 1;
        until j > len {
            base = base * 10;
            j++;
        }
        add chunk to nt_tchunks;
        add base to nt_tbases;
        pos += len;
    }
    local lim = $limit + 0;
    local d = 101;
    local wi = 1;
    local nc = length(nt_tchunks);
    until d > lim {
        local rem = 0;
        local ci = 1;
        until ci > nc {
            rem = (rem * nt_tbases[ci] + nt_tchunks[ci]) % d;
            ci++;
        }
        if rem == 0 {
            return d & "";
        }
        d += nt_wheel[wi];
        wi++;
        if wi > 8 { wi = 1; }
    }
    return "1";
}

func nt_gcd(a, b) {
    local x = nt_small_value($a);
    local okx = nt_small_ok;
    local y = nt_small_value($b);
    if okx and nt_small_ok {
        x = abs(x);
        y = abs(y);
        until y == 0 {
            local t = x % y;
            x = y;
            y = t;
        }
        return x & "";
    }
    bi_gcd_str nt_abs($a), nt_abs($b);
    return bi_gcd_str;
}

func nt_half(a) {
    local v = nt_small_value($a);
    if nt_small_ok {
        return floor(abs(v) / 2) & "";
    }
    bi_div_str nt_abs($a), "2";
    return bi_div_str;
}

func nt_odd(a) {
    local v = nt_small_value($a);
    if nt_small_ok {
        if abs(v) % 2 == 1 { return 1; }
        return 0;
    }
    bi_mod_str nt_abs($a), "2";
    if bi_mod_str == "1" { return 1; }
    return 0;
}

func nt_modmul(a, b, m) {
    local mm = bi_norm($m);
    if mm == "0" {
        set_err "模数为零";
        return "";
    }
    if length(mm) <= 15 {
        local mv = mm + 0;
        if mv > 0 and mv <= 4000000000000000 {
            local av = nt_small_value(nt_mod($a, mm));
            local okav = nt_small_ok;
            local bv = nt_small_value(nt_mod($b, mm));
            if okav and nt_small_ok {
                local res = 0;
                until bv == 0 {
                    if bv % 2 == 1 { res = (res + av) % mv; }
                    av = (av * 2) % mv;
                    bv = floor(bv / 2);
                }
                return res & "";
            }
        }
    }
    local x = nt_mod($a, mm);
    local y = nt_mod($b, mm);
    if x == "0" or y == "0" {
        return "0";
    }
    if x == "1" {
        return y;
    }
    if y == "1" {
        return x;
    }
    bi_mul_str x, y;
    local p = bi_mul_str;
    bi_mod_str p, mm;
    local r = bi_mod_str;
    return r;
}

func nt_modadd(a, b, m) {
    local mm = bi_norm($m);
    if length(mm) <= 15 {
        local mv = mm + 0;
        if mv > 0 and mv <= 4000000000000000 {
            local x = nt_small_value(nt_mod($a, mm));
            local okx = nt_small_ok;
            local y = nt_small_value(nt_mod($b, mm));
            if okx and nt_small_ok {
                local r = (x + y) % mv;
                return r & "";
            }
        }
    }
    bi_add_str nt_mod($a, mm), nt_mod($b, mm);
    local s = bi_add_str;
    return nt_mod(s, mm);
}

func nt_modsub(a, b, m) {
    local mm = bi_norm($m);
    if length(mm) <= 15 {
        local mv = mm + 0;
        if mv > 0 and mv <= 4000000000000000 {
            local x = nt_small_value(nt_mod($a, mm));
            local okx = nt_small_ok;
            local y = nt_small_value(nt_mod($b, mm));
            if okx and nt_small_ok {
                local r = (x - y) % mv;
                if r < 0 { r = r + mv; }
                return r & "";
            }
        }
    }
    bi_sub_str nt_mod($a, mm), nt_mod($b, mm);
    local s = bi_sub_str;
    return nt_mod(s, mm);
}

# --- factorization result formatting -------------------------------------

list nt_facs;
list nt_fopen;
var nt_fac_sign = 1;

func nt_factor_reset() {
    delete nt_facs;
    delete nt_fopen;
    nt_fac_sign = 1;
    return 0;
}

func nt_factor_push(p) {
    add bi_norm($p) to nt_facs;
    add 0 to nt_fopen;
    return 0;
}

# A factor that could not be split any further (composite of unknown
# factorization): it is kept, but printed in parentheses.
func nt_factor_push_open(p) {
    add bi_norm($p) to nt_facs;
    add 1 to nt_fopen;
    return 0;
}

func nt_factor_has_open() {
    local i = 1;
    until i > length(nt_fopen) {
        if nt_fopen[i] == 1 { return 1; }
        i++;
    }
    return 0;
}

func nt_raw_pow(base, e) {
    local id = new_node(K.Pow, $base, 0, $e, 1, "");
    if id != 0 {
        nd_sig[id] = "P(" & nd_sig[$base] & "," & ($e & "") & ")";
        nd_deg[id] = 0;
    }
    return id;
}

func nt_raw_mul(a, b) {
    local id = new_node(K.Mul, $a, $b, 0, 1, "");
    if id != 0 {
        nd_sig[id] = "M[" & nd_sig[$a] & ";" & nd_sig[$b] & "]";
        nd_deg[id] = 0;
    }
    return id;
}

# Product node of the collected factors; skip=1 leaves the unresolved
# (open) factors out.  Factors are sorted ascending, duplicates become powers.
func nt_factor_node(skip) {
    local n = length(nt_facs);
    local i = 2;
    until i > n {
        local x = nt_facs[i];
        local ox = nt_fopen[i];
        local j = i;
        until j <= 1 or nt_cmp_abs(nt_facs[j - 1], x) <= 0 {
            nt_facs[j] = nt_facs[j - 1];
            nt_fopen[j] = nt_fopen[j - 1];
            j--;
        }
        nt_facs[j] = x;
        nt_fopen[j] = ox;
        i++;
    }
    local out = 0;
    i = 1;
    until i > n {
        local p = nt_facs[i];
        local op = nt_fopen[i];
        local e = 1;
        local j = i + 1;
        until j > n or nt_facs[j] != p {
            e++;
            j++;
        }
        if op == 0 or $skip == 0 {
            local term = nt_node(p);
            if e > 1 {
                term = nt_raw_pow(term, e);
            }
            if out == 0 { out = term; } else { out = nt_raw_mul(out, term); }
        }
        i = j;
    }
    return out;
}

func nt_factor_expr(sign) {
    nt_fac_sign = $sign;
    local out = nt_factor_node(0);
    if out == 0 {
        mk_num 1, 1;
        out = mk_num;
    }
    if $sign < 0 {
        mk_num -1, 1;
        out = nt_raw_mul(mk_num, out);
    }
    return out;
}

# Display form: the resolved factors as usual, every unresolved factor in
# parentheses, e.g. ifactor(2^83-1) -> 167*(57912614113275649087721).
func nt_factor_text() {
    local have = 0;
    local i = 1;
    until i > length(nt_facs) {
        if nt_fopen[i] == 0 { have = 1; i = length(nt_facs) + 1; } else { i++; }
    }
    local t = "";
    if have == 1 {
        local node = nt_factor_node(1);
        if node == 0 { mk_num 1, 1; node = mk_num; }
        if nt_fac_sign < 0 {
            mk_num -1, 1;
            node = nt_raw_mul(mk_num, node);
        }
        pr_expr node;
        t = pr_out;
    }
    i = 1;
    until i > length(nt_facs) {
        if nt_fopen[i] == 1 {
            if t == "" {
                if nt_fac_sign < 0 {
                    t = "-(" & nt_facs[i] & ")";
                } else {
                    t = "(" & nt_facs[i] & ")";
                }
            } else {
                t = t & "*(" & nt_facs[i] & ")";
            }
        }
        i++;
    }
    return t;
}
