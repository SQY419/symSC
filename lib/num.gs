var rn = 0;
var rd = 1;
var rok = false;
var sa = 0;
var sok = false;

func gcd_i(a, b) {
    local x = abs($a);
    local y = abs($b);
    until y == 0 {
        local t = x % y;
        x = y;
        y = t;
    }
    return x;
}

proc rat_norm n, d {
    rn = $n;
    rd = $d;
    rok = false;
    if rd == 1 {
        if abs(rn) > MAX_SAFE {
            set_err "数值超出安全整数范围";
        } else {
            rok = true;
        }
    } elif rd == 0 {
        set_err "除数为零";
    } elif rn == 0 {
        rd = 1;
        rok = true;
    } else {
        if rd < 0 {
            rn = -rn;
            rd = -rd;
        }
        if rd > 1 and rn != 1 and rn != -1 {
            local g = gcd_i(rn, rd);
            if g > 1 {
                rn = rn / g;
                rd = rd / g;
            }
        }
        if abs(rn) > MAX_SAFE or rd > MAX_SAFE {
            set_err "数值超出安全整数范围";
        } else {
            rok = true;
        }
    }
}

proc safe_mul a, b {
    if not safe_mul_ok($a, $b) {
        sa = 0;
        sok = false;
        set_err "数值乘法溢出";
    } else {
        sa = $a * $b;
        sok = true;
    }
}

proc safe_add a, b {
    if not safe_add_ok($a, $b) {
        sa = 0;
        sok = false;
        set_err "数值加法溢出";
    } else {
        sa = $a + $b;
        sok = true;
    }
}

proc rat_add an, ad, bn, bd {
    local an = $an;
    local ad = $ad;
    local bn = $bn;
    local bd = $bd;
    if ad == 0 or bd == 0 {
        set_err "除数为零";
        rok = false;
    } else {
        if ad < 0 { an = -an; ad = -ad; }
        if bd < 0 { bn = -bn; bd = -bd; }
        local ga = gcd_i(an, ad);
        if ga > 1 { an = an / ga; ad = ad / ga; }
        local gb = gcd_i(bn, bd);
        if gb > 1 { bn = bn / gb; bd = bd / gb; }
        if an == 0 {
            rat_norm bn, bd;
        } elif bn == 0 {
            rat_norm an, ad;
        } else {
            local g = gcd_i(ad, bd);
            local adp = ad / g;
            local bdp = bd / g;
            safe_mul an, bdp;
            local x = sa;
            local okx = sok;
            safe_mul bn, adp;
            local y = sa;
            local oky = sok;
            if okx == false or oky == false {
                rok = false;
            } else {
                safe_add x, y;
                local n = sa;
                if sok == false {
                    rok = false;
                } elif n == 0 {
                    rn = 0;
                    rd = 1;
                    rok = true;
                } else {
                    local k = gcd_i(n, g);
                    if k > 1 { n = n / k; }
                    local bdr = bd / k;
                    safe_mul adp, bdr;
                    if sok == false {
                        rok = false;
                    } else {
                        rat_norm n, sa;
                    }
                }
            }
        }
    }
}

proc rat_mul an, ad, bn, bd {
    local an = $an;
    local ad = $ad;
    local bn = $bn;
    local bd = $bd;
    if ad == 0 or bd == 0 {
        set_err "除数为零";
        rok = false;
    } else {
        if ad < 0 { an = -an; ad = -ad; }
        if bd < 0 { bn = -bn; bd = -bd; }
        if an == 0 or bn == 0 {
            rn = 0;
            rd = 1;
            rok = true;
        } else {
            local ga = gcd_i(an, ad);
            if ga > 1 { an = an / ga; ad = ad / ga; }
            local gb = gcd_i(bn, bd);
            if gb > 1 { bn = bn / gb; bd = bd / gb; }
            local g1 = gcd_i(an, bd);
            if g1 > 1 { an = an / g1; bd = bd / g1; }
            local g2 = gcd_i(bn, ad);
            if g2 > 1 { bn = bn / g2; ad = ad / g2; }
            safe_mul an, bn;
            local n = sa;
            local okn = sok;
            safe_mul ad, bd;
            local d = sa;
            local okd = sok;
            if okn == false or okd == false {
                rok = false;
            } else {
                rat_norm n, d;
            }
        }
    }
}

proc rat_pow bn, bd, e {
    local n = $bn;
    local d = $bd;
    local neg = $e < 0;
    local k = abs($e);
    if neg and n == 0 {
        set_err "零的负次幂无定义";
        rok = false;
        k = -1;
    }
    if k >= 0 {
        if neg {
            local t = n;
            n = d;
            d = t;
        }
        rn = 1;
        rd = 1;
        rok = true;
        local i = 1;
        until i > k or rok == false {
            rat_mul rn, rd, n, d;
            i++;
        }
    }
}

func int_str(n) {
    if $n == 0 {
        return "0";
    }
    return round($n) & "";
}

func rat_str(n, d) {
    if $d == 1 {
        return int_str($n);
    }
    return int_str($n) & "/" & int_str($d);
}

func pow10_dec(n) {
    local r = 1;
    local i = 1;
    until i > $n {
        r *= 10;
        i++;
    }
    return r;
}

func big_exp_str(n) {
    local s = trim($n & "");
    if s == "" {
        set_err "指数不是有限数";
        return "0";
    }
    local neg = false;
    local body = s;
    if length(body) > 0 and (body[1] == "-" or body[1] == "+") {
        if body[1] == "-" { neg = true; }
        body = substr(body, 2, length(body));
    }
    # Preserve exact arbitrary-length decimal integer strings (including >10^308
    # exponents) without float64 conversion or 14-digit fmt_dec truncation.
    local is_int = length(body) > 0;
    local idx = 1;
    until idx > length(body) or not is_int {
        if not is_digit_char(body[idx]) { is_int = false; }
        idx++;
    }
    if is_int {
        local norm = bi_norm(body);
        if norm == "0" { return "0"; }
        if not unlimited_mode and length(norm) > MAX_OUTPUT {
            set_err "指数过大";
            return "0";
        }
        if neg { return "-" & norm; }
        return norm;
    }
    if not is_finite_num($n) {
        set_err "指数不是有限数";
        return "0";
    }
    if abs($n) < 1000000000000000 {
        return int_str(round($n));
    }
    local mant = body;
    local ex = 0;
    local ep = 0;
    local i = 1;
    until i > length(body) {
        if body[i] == "e" or body[i] == "E" { ep = i; i = length(body) + 1; } else { i++; }
    }
    if ep > 0 {
        mant = substr(body, 1, ep - 1);
        ex = (substr(body, ep + 1, length(body))) + 0;
    }
    local dot = 0;
    i = 1;
    until i > length(mant) {
        if mant[i] == "." { dot = i; i = length(mant) + 1; } else { i++; }
    }
    local digits = "";
    local decpos = 0;
    if dot > 0 {
        digits = substr(mant, 1, dot - 1) & substr(mant, dot + 1, length(mant));
        decpos = dot - 1 + ex;
    } else {
        digits = mant;
        decpos = length(mant) + ex;
    }
    local st = 1;
    until st >= length(digits) or digits[st] != "0" { st++; }
    if st > 1 {
        digits = substr(digits, st, length(digits));
        decpos = decpos - (st - 1);
    }
    if digits == "" or digits == "0" { return "0"; }
    if decpos <= 0 { return int_str(round($n)); }
    if not unlimited_mode and decpos > MAX_OUTPUT {
        set_err "指数过大";
        return "0";
    }
    local intp = "";
    if decpos >= length(digits) {
        intp = digits & fmt_zeros(decpos - length(digits));
    } else {
        intp = substr(digits, 1, decpos);
        if digits[decpos + 1] >= "5" {
            bi_add_str intp, "1";
            intp = bi_add_str;
        }
    }
    intp = bi_norm(intp);
    if intp == "0" { return "0"; }
    if neg { return "-" & intp; }
    return intp;
}

func fmt_zeros(n) {
    local s = "";
    local i = 1;
    until i > $n {
        s &= "0";
        i++;
    }
    return s;
}

# Fixed 13 decimal places, built by string surgery so it works for values
# whose scaled integer would overflow Scratch's safe range.
func fmt_fixed(x) {
    local s = abs($x) & "";
    local mant = s;
    local ex = 0;
    local ep = 0;
    local i = 1;
    until i > length(s) {
        local c = s[i];
        if c == "e" or c == "E" {
            ep = i;
            i = length(s) + 1;
        } else {
            i++;
        }
    }
    if ep > 0 {
        mant = substr(s, 1, ep - 1);
        ex = (substr(s, ep + 1, length(s))) + 0;
    }
    local dot = 0;
    i = 1;
    until i > length(mant) {
        if mant[i] == "." {
            dot = i;
            i = length(mant) + 1;
        } else {
            i++;
        }
    }
    local digits = "";
    local decpos = 0;
    if dot > 0 {
        digits = substr(mant, 1, dot - 1) & substr(mant, dot + 1, length(mant));
        decpos = dot - 1 + ex;
    } else {
        digits = mant;
        decpos = length(mant) + ex;
    }
    local st = 1;
    until st >= length(digits) or digits[st] != "0" {
        st++;
    }
    if st > 1 {
        digits = substr(digits, st, length(digits));
        decpos = decpos - (st - 1);
    }
    if digits == "" { digits = "0"; }
    local intp = "0";
    local frac = "";
    if decpos <= 0 {
        frac = fmt_zeros(0 - decpos) & digits;
    } elif decpos >= length(digits) {
        intp = digits & fmt_zeros(decpos - length(digits));
    } else {
        intp = substr(digits, 1, decpos);
        frac = substr(digits, decpos + 1, length(digits));
    }
    if intp == "" { intp = "0"; }
    # More than 13 decimals: round at the 13th place, then drop trailing
    # zeros.  Shorter values are left exactly as Scratch printed them.
    if length(frac) > 13 {
        local keep = substr(frac, 1, 13);
        if frac[14] >= "5" {
            local out = "";
            local carry = 1;
            local j = length(keep);
            until j < 1 {
                local c = keep[j];
                if carry == 0 {
                    out = c & out;
                } else {
                    local dv = digit_value(c);
                    if dv == 9 {
                        out = "0" & out;
                    } else {
                        out = ((dv + 1) & "") & out;
                        carry = 0;
                    }
                }
                j--;
            }
            if carry == 1 {
                intp = int_str((intp + 0) + 1);
            }
            keep = out;
        }
        frac = keep;
    }
    until length(frac) == 0 or frac[length(frac)] != "0" {
        frac = substr(frac, 1, length(frac) - 1);
    }
    if length(frac) == 0 { return intp; }
    return intp & "." & frac;
}

func fmt_dec(x) {
    local sx = $x & "";
    if sx == "NaN" or sx == "" {
        return "NaN";
    }
    if not is_finite_num($x) {
        if sx == "-Infinity" or $x < 0 { return "-Infinity"; }
        return "Infinity";
    }
    if $x == 0 {
        return "0";
    }
    local ax = abs($x);
    if ax >= 1000000000000000 or ax < 0.000001 {
        local ex = floor(log(ax));
        local m = ax;
        if ex >= 0 {
            if ex > 200 {
                local h1 = floor(ex / 2);
                local h2 = ex - h1;
                m = (ax / pow10_dec(h1)) / pow10_dec(h2);
            } else {
                m = ax / pow10_dec(ex);
            }
        } else {
            local sh = 0 - ex;
            if sh > 200 {
                local h1 = floor(sh / 2);
                local h2 = sh - h1;
                m = (ax * pow10_dec(h1)) * pow10_dec(h2);
            } else {
                m = ax * pow10_dec(sh);
            }
        }
        until m < 10 {
            m = m / 10;
            ex++;
        }
        until m >= 1 {
            m = m * 10;
            ex--;
        }
        local ms = fmt_fixed(m);
        if ms == "10" {
            ms = "1";
            ex++;
        }
        if ms == "0" {
            return "0";
        }
        if $x < 0 { return "-" & ms & "e" & int_str(ex); }
        return ms & "e" & int_str(ex);
    }
    local out = fmt_fixed($x);
    if out == "0" {
        return "0";
    }
    if $x < 0 { return "-" & out; }
    return out;
}

proc rat_div an, ad, bn, bd {
    if $bn == 0 {
        set_err "多项式系数除零";
        rok = false;
    } else {
        rat_mul $an, $ad, $bd, $bn;
    }
}

# Reconstruct a small rational from a floating limit value; otherwise decimal.
func fmt_exact(x, maxden) {
    if abs($x - round($x)) < 0.000000001 {
        return int_str(round($x));
    }
    local q = 1;
    until q > $maxden {
        local p = round($x * q);
        if abs($x - p / q) < 0.000000001 {
            return rat_str(p, q);
        }
        q++;
    }
    return fmt_dec($x);
}
