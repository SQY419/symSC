# Decimal-string arbitrary precision integers.

list big_l1;
list big_l2;
list big_l3;
var bs1 = 1;
var bs2 = 1;
var bi_q = "0";
var bi_r = "0";

func bi_norm(s) {
    local t = trim($s);
    local sg = 1;
    if length(t) > 0 and t[1] == "-" {
        sg = -1;
        t = substr(t, 2, length(t));
    }
    local i = 1;
    until i >= length(t) or t[i] != "0" { i++; }
    if i > length(t) { t = "0"; }
    else { t = substr(t, i, length(t)); }
    if t == "0" { return "0"; }
    if sg < 0 { return "-" & t; }
    return t;
}

proc bi_load1 s {
    local t = bi_norm($s);
    bs1 = 1;
    if length(t) > 0 and t[1] == "-" { bs1 = -1; t = substr(t, 2, length(t)); }
    delete big_l1;
    local i = length(t);
    until i < 1 {
        add t[i] to big_l1;
        i--;
    }
}

proc bi_load2 s {
    local t = bi_norm($s);
    bs2 = 1;
    if length(t) > 0 and t[1] == "-" { bs2 = -1; t = substr(t, 2, length(t)); }
    delete big_l2;
    local i = length(t);
    until i < 1 {
        add t[i] to big_l2;
        i--;
    }
}

proc bi_trim3 {
    until length(big_l3) <= 1 or big_l3[length(big_l3)] != 0 {
        local lidx = length(big_l3);
        delete big_l3[lidx];
    }
}

proc bi_save3 {
    bi_trim3;
    local s = "";
    local i = length(big_l3);
    until i < 1 {
        s = s & big_l3[i];
        i--;
    }
    bi_save3 = bi_norm(s);
}

proc bi_cmp_abs12 {
    if length(big_l1) > length(big_l2) { bi_cmp_abs12 = 1; }
    elif length(big_l1) < length(big_l2) { bi_cmp_abs12 = -1; }
    else {
        local i = length(big_l1);
        local r = 0;
        until i < 1 or r != 0 {
            if big_l1[i] > big_l2[i] { r = 1; }
            elif big_l1[i] < big_l2[i] { r = -1; }
            i--;
        }
        bi_cmp_abs12 = r;
    }
}

proc bi_add_abs12 {
    delete big_l3;
    local carry = 0;
    local i = 1;
    until i > length(big_l1) and i > length(big_l2) and carry == 0 {
        local x = 0;
        local y = 0;
        if i <= length(big_l1) { x = big_l1[i]; }
        if i <= length(big_l2) { y = big_l2[i]; }
        local z = x + y + carry;
        add z % 10 to big_l3;
        carry = floor(z / 10);
        i++;
    }
    if length(big_l3) == 0 { add 0 to big_l3; }
}

proc bi_sub_abs12 {
    delete big_l3;
    local borrow = 0;
    local i = 1;
    until i > length(big_l1) {
        local x = big_l1[i];
        local y = 0;
        if i <= length(big_l2) { y = big_l2[i]; }
        local z = x - y - borrow;
        if z < 0 { z += 10; borrow = 1; } else { borrow = 0; }
        add z to big_l3;
        i++;
    }
    if length(big_l3) == 0 { add 0 to big_l3; }
}

# |l2| - |l1| for the sign-mismatch case where the second operand is larger.
proc bi_sub_abs21 {
    delete big_l3;
    local borrow = 0;
    local i = 1;
    until i > length(big_l2) {
        local x = big_l2[i];
        local y = 0;
        if i <= length(big_l1) { y = big_l1[i]; }
        local z = x - y - borrow;
        if z < 0 { z += 10; borrow = 1; } else { borrow = 0; }
        add z to big_l3;
        i++;
    }
    if length(big_l3) == 0 { add 0 to big_l3; }
}

proc bi_mul_abs12 {
    delete big_l3;
    local i = 1;
    until i > length(big_l1) + length(big_l2) {
        add 0 to big_l3;
        i++;
    }
    i = 1;
    until i > length(big_l1) {
        local j = 1;
        until j > length(big_l2) {
            local p = i + j - 1;
            big_l3[p] = big_l3[p] + big_l1[i] * big_l2[j];
            j++;
        }
        i++;
    }
    local carry = 0;
    i = 1;
    until i > length(big_l3) {
        local z = big_l3[i] + carry;
        big_l3[i] = z % 10;
        carry = floor(z / 10);
        i++;
    }
    until carry == 0 {
        add carry % 10 to big_l3;
        carry = floor(carry / 10);
    }
    if length(big_l3) == 0 { add 0 to big_l3; }
}

proc bi_add_dec a, b {
    bi_load1 $a;
    bi_load2 $b;
    if bs1 == bs2 {
        bi_add_abs12;
        bi_save3;
        if bs1 < 0 and bi_save3 != "0" { bi_add_dec = "-" & bi_save3; }
        else { bi_add_dec = bi_save3; }
    } else {
        bi_cmp_abs12;
        if bi_cmp_abs12 == 0 { bi_add_dec = "0"; }
        elif bi_cmp_abs12 > 0 {
            bi_sub_abs12; bi_save3;
            if bs1 < 0 { bi_add_dec = "-" & bi_save3; } else { bi_add_dec = bi_save3; }
        } else {
            bi_sub_abs21; bi_save3;
            if bs2 < 0 { bi_add_dec = "-" & bi_save3; } else { bi_add_dec = bi_save3; }
        }
    }
}

proc bi_neg_str a {
    local t = bi_norm($a);
    if t == "0" { bi_neg_str = "0"; }
    elif t[1] == "-" { bi_neg_str = substr(t, 2, length(t)); }
    else { bi_neg_str = "-" & t; }
}

proc bi_sub_dec a, b {
    bi_neg_str $b;
    bi_add_dec $a, bi_neg_str;
    bi_sub_dec = bi_add_dec;
}

proc bi_mul_dec a, b {
    bi_load1 $a;
    bi_load2 $b;
    bi_mul_abs12;
    bi_save3;
    if (bs1 * bs2 < 0) and bi_save3 != "0" { bi_mul_dec = "-" & bi_save3; }
    else { bi_mul_dec = bi_save3; }
}

list bd_rem;
list bd_q;
var bi_div_q = "0";
var bi_div_r = "0";
var stop_loop = false;
var done_div = false;
var q_break = false;
var q_loop_done = false;
var break_until = false;
var until_break = false;

var bi_a = "0";
var bi_b = "0";

proc bi_cmp_abs_str a, b {
    bi_load1 $a;
    bi_load2 $b;
    bi_cmp_abs12;
    bi_cmp_abs_str = bi_cmp_abs12;
}

func bi_cmp_str(a, b) {
    local x = bi_norm($a);
    local y = bi_norm($b);
    if ("#" & x) == ("#" & y) { return 0; }
    local xn = length(x) > 0 and x[1] == "-";
    local yn = length(y) > 0 and y[1] == "-";
    if xn and yn == false { return -1; }
    if xn == false and yn { return 1; }
    bi_cmp_abs_str x, y;
    if xn { return 0 - bi_cmp_abs_str; }
    return bi_cmp_abs_str;
}

# -------------------------------------------------------------- fast division
# The digit-at-a-time long division below is O(digits^2 * 9) string work and
# dominates Miller-Rabin on 20+ digit numbers.  This version divides in base
# 1e7 chunks (the same base bi_mul_str uses), so the inner loop is numeric.

list bic_a;
list bic_b;
list bic_r;
list bic_t;
list bic_q;

proc bic_load_a s {
    delete bic_a;
    local t = bi_norm($s);
    if length(t) > 0 and t[1] == "-" { t = substr(t, 2, length(t)); }
    if t == "" { t = "0"; }
    local n = length(t);
    until n < 1 {
        local st = n - 6;
        if st < 1 { st = 1; }
        add substr(t, st, n) + 0 to bic_a;
        n = st - 1;
    }
    if length(bic_a) == 0 { add 0 to bic_a; }
}

proc bic_load_b s {
    delete bic_b;
    local t = bi_norm($s);
    if length(t) > 0 and t[1] == "-" { t = substr(t, 2, length(t)); }
    if t == "" { t = "0"; }
    local n = length(t);
    until n < 1 {
        local st = n - 6;
        if st < 1 { st = 1; }
        add substr(t, st, n) + 0 to bic_b;
        n = st - 1;
    }
    if length(bic_b) == 0 { add 0 to bic_b; }
}

proc bic_trim_a {
    until length(bic_a) <= 1 or bic_a[length(bic_a)] != 0 {
        local li = length(bic_a);
        delete bic_a[li];
    }
}

proc bic_trim_b {
    until length(bic_b) <= 1 or bic_b[length(bic_b)] != 0 {
        local li = length(bic_b);
        delete bic_b[li];
    }
}

proc bic_trim_r {
    until length(bic_r) <= 1 or bic_r[length(bic_r)] != 0 {
        local li = length(bic_r);
        delete bic_r[li];
    }
}

proc bic_trim_t {
    until length(bic_t) <= 1 or bic_t[length(bic_t)] != 0 {
        local li = length(bic_t);
        delete bic_t[li];
    }
}

proc bic_trim_q {
    until length(bic_q) <= 1 or bic_q[length(bic_q)] != 0 {
        local li = length(bic_q);
        delete bic_q[li];
    }
}

proc bic_mul_t q {
    delete bic_t;
    local carry = 0;
    local i = 1;
    local m = length(bic_b);
    until i > m {
        local z = bic_b[i] * $q + carry;
        add z % 10000000 to bic_t;
        carry = floor(z / 10000000);
        i++;
    }
    if carry > 0 { add carry to bic_t; }
    if length(bic_t) == 0 { add 0 to bic_t; }
}

func bic_cmp_rt() {
    bic_trim_r;
    bic_trim_t;
    if length(bic_r) > length(bic_t) { return 1; }
    if length(bic_r) < length(bic_t) { return -1; }
    local i = length(bic_r);
    until i < 1 {
        if bic_r[i] > bic_t[i] { return 1; }
        if bic_r[i] < bic_t[i] { return -1; }
        i--;
    }
    return 0;
}

proc bic_sub_rt {
    local borrow = 0;
    local i = 1;
    local lt = length(bic_t);
    until i > lt {
        local z = bic_r[i] - bic_t[i] - borrow;
        if z < 0 { z = z + 10000000; borrow = 1; } else { borrow = 0; }
        bic_r[i] = z;
        i++;
    }
    local lr = length(bic_r);
    until i > lr or borrow == 0 {
        local z2 = bic_r[i] - borrow;
        if z2 < 0 { z2 = z2 + 10000000; borrow = 1; } else { borrow = 0; }
        bic_r[i] = z2;
        i++;
    }
    bic_trim_r;
}

proc bic_shift_in d {
    local n = length(bic_r);
    if n == 1 and bic_r[1] == 0 {
        bic_r[1] = $d;
    } else {
        add 0 to bic_r;
        local i = n;
        until i < 1 {
            local k = i + 1;
            local v = bic_r[i];
            bic_r[k] = v;
            i--;
        }
        bic_r[1] = $d;
    }
}

proc bic_out_q {
    bic_trim_q;
    local s = "";
    local i = length(bic_q);
    local n = i;
    until i < 1 {
        local part = bic_q[i];
        if i == n { s = s & part; }
        else {
            local ps = part & "";
            until length(ps) >= 7 { ps = "0" & ps; }
            s = s & ps;
        }
        i--;
    }
    if s == "" { s = "0"; }
    bi_div_q = bi_norm(s);
}

proc bic_out_r {
    bic_trim_r;
    local s = "";
    local i = length(bic_r);
    local n = i;
    until i < 1 {
        local part = bic_r[i];
        if i == n { s = s & part; }
        else {
            local ps = part & "";
            until length(ps) >= 7 { ps = "0" & ps; }
            s = s & ps;
        }
        i--;
    }
    if s == "" { s = "0"; }
    bi_div_r = bi_norm(s);
}

var bic_qc = 0;

# floor(R / B) with R < B*base using Knuth-D normalized top-chunk estimation.
proc bic_div_step {
    bic_trim_r;
    local lr = length(bic_r);
    local m = length(bic_b);
    local q = 0;
    if lr >= m {
        local bt = bic_b[m];
        local est = 0;
        if bt > 0 {
            if lr == m {
                est = floor(bic_r[lr] / bt);
            } else {
                local r2 = bic_r[lr - 1];
                est = floor((bic_r[lr] * 10000000 + r2) / bt);
            }
            if est > 9999999 { est = 9999999; }
            if est < 0 { est = 0; }
        }
        q = est;
        local down = 0;
        bic_mul_t q;
        local cmp = bic_cmp_rt();
        until cmp >= 0 or q <= 0 or down >= 4 {
            q = q - 1;
            down = down + 1;
            bic_mul_t q;
            cmp = bic_cmp_rt();
        }
        if cmp < 0 and q > 0 {
            local lo = 0;
            local hi = q;
            q = 0;
            until lo > hi {
                local mid = floor((lo + hi) / 2);
                bic_mul_t mid;
                if bic_cmp_rt() >= 0 { q = mid; lo = mid + 1; } else { hi = mid - 1; }
            }
            if q > 0 {
                bic_mul_t q;
            }
        }
        if q > 0 {
            bic_sub_rt;
        }
    }
    bic_qc = q;
}

proc bi_div_fast {
    bic_load_a bi_a;
    bic_load_b bi_b;
    bic_trim_a;
    bic_trim_b;
    local n = length(bic_a);
    local m = length(bic_b);
    delete bic_q;
    local i = 0;
    until i > n { add 0 to bic_q; i++; }
    if m == 1 and bic_b[1] == 0 {
        set_err "除数为零";
        bi_div_q = "0";
        bi_div_r = "0";
        delete bic_r;
        add 0 to bic_r;
        return 0;
    }
    if n < m or (n == m and bic_a[n] < bic_b[m]) {
        delete bic_r;
        i = 1;
        until i > n { add bic_a[i] to bic_r; i++; }
        bic_out_q;
        bic_out_r;
        return 0;
    }
    if m == 1 {
        local b1 = bic_b[1];
        local rem = 0;
        i = n;
        until i < 1 {
            local cur = rem * 10000000 + bic_a[i];
            bic_q[i] = floor(cur / b1);
            rem = cur % b1;
            i--;
        }
        delete bic_r;
        add rem to bic_r;
        bic_out_q;
        bic_out_r;
        return 0;
    }
    # Knuth D normalization: scale A and B by d so bic_b[m] >= 5000000.
    local d = floor(10000000 / (bic_b[m] + 1));
    if d > 1 {
        local carry = 0;
        i = 1;
        until i > n {
            local z = bic_a[i] * d + carry;
            bic_a[i] = z % 10000000;
            carry = floor(z / 10000000);
            i++;
        }
        if carry > 0 {
            add carry to bic_a;
            add 0 to bic_q;
            n++;
        }
        carry = 0;
        i = 1;
        until i > m {
            local zb = bic_b[i] * d + carry;
            bic_b[i] = zb % 10000000;
            carry = floor(zb / 10000000);
            i++;
        }
    }
    delete bic_r;
    local k = n - m + 2;
    until k > n {
        add bic_a[k] to bic_r;
        k++;
    }
    if length(bic_r) == 0 { add 0 to bic_r; }
    i = n - m + 1;
    until i < 1 {
        bic_shift_in bic_a[i];
        bic_div_step;
        bic_q[i] = bic_qc;
        i--;
    }
    if d > 1 {
        bic_trim_r;
        local rr = 0;
        local ri = length(bic_r);
        until ri < 1 {
            local curr = rr * 10000000 + bic_r[ri];
            bic_r[ri] = floor(curr / d);
            rr = curr % d;
            ri--;
        }
    }
    bic_out_q;
    bic_out_r;
}

proc bi_div_long {
    bi_div_fast;
}

# Kept for reference/fallback: digit-at-a-time long division.
proc bi_div_long_slow {
    local aa = bi_norm(bi_a);
    local bb = bi_norm(bi_b);
    if length(bb) > 0 and bb[1] == "-" { bb = substr(bb, 2, length(bb)); }
    if length(aa) > 0 and aa[1] == "-" { aa = substr(aa, 2, length(aa)); }
    if bb == "0" {
        set_err "除数为零";
        bi_div_q = "0";
        bi_div_r = "0";
        return 0;
    }
    local rem = "0";
    local qs = "";
    local i = 1;
    until i > length(aa) {
        if rem == "0" { rem = aa[i]; } else { rem = rem & aa[i]; }
        local q = 0;
        local going = true;
        until going == false {
            bi_cmp_abs_str rem, bb;
            if bi_cmp_abs_str < 0 { going = false; }
            else {
                bi_sub_dec rem, bb;
                rem = bi_sub_dec;
                q++;
            }
        }
        if not (qs == "" and q == 0) { qs = qs & q; }
        i++;
    }
    if qs == "" { qs = "0"; }
    bi_div_q = bi_norm(qs);
    bi_div_r = bi_norm(rem);
}


proc bi_div_str a, b {
    bi_a = $a;
    bi_b = $b;
    bi_div_long;
    local q = bi_norm(bi_div_q);
    local an = bi_norm($a);
    local bn = bi_norm($b);
    local neg = false;
    if length(an) > 0 and an[1] == "-" { neg = not neg; }
    if length(bn) > 0 and bn[1] == "-" { neg = not neg; }
    if neg and q != "0" { q = "-" & q; }
    bi_div_q = q;
    bi_div_str = q;
}

proc bi_mod_str a, b {
    local an = bi_norm($a);
    bi_a = an;
    bi_b = $b;
    bi_div_long;
    local r = bi_norm(bi_div_r);
    if length(an) > 0 and an[1] == "-" and r != "0" {
        r = "-" & r;
    }
    bi_div_r = r;
    bi_mod_str = r;
}


# Exact positive integer q-th root, returned as a decimal string.
# Returns "" when the number is not a perfect q-th power.
proc bi_root_str n, q {
    local nn = bi_norm($n);
    if nn == "0" { bi_root_str = "0"; } elif nn[1] == "-" { bi_root_str = ""; }
    elif $q <= 1 { bi_root_str = nn; }
    else {
        local digits = length(nn);
        local e = floor((digits + $q - 1) / $q);
        local hi = "1";
        local i = 0;
        until i >= e { hi &= "0"; i++; }
        local lo = "0";
        local found = false;
        local steps = 0;
        until bi_cmp_str(lo, hi) > 0 or steps > e * 4 + 32 or found or err != "" {
            bi_add_str lo, hi;
            local sum = bi_add_str;
            bi_div_str sum, "2";
            local mid = bi_div_str;
            bi_pow_str mid, $q;
            local pw = bi_pow_str;
            bi_cmp_abs_str pw, nn;
            local cmp = bi_cmp_abs_str;
            if cmp == 0 {
                bi_root_str = mid;
                found = true;
            } elif cmp < 0 {
                bi_add_str mid, "1";
                lo = bi_add_str;
            } else {
                bi_sub_str mid, "1";
                hi = bi_sub_str;
            }
            steps++;
        }
        if found == false { bi_root_str = ""; }
    }
}
proc bi_pow_str a, e {
    local n = $e;
    if n < 0 { set_err "指数为负"; bi_pow_str = "0"; return 0; }
    if n > 100000 { set_err "指数过大"; }
    local res = "1";
    local base = $a;
    until n == 0 or err != "" {
        if n % 2 == 1 {
            bi_mul_str res, base;
            if err == "" { res = bi_mul_str; }
        }
        n = floor(n / 2);
        if n > 0 {
            bi_mul_str base, base;
            if err == "" { base = bi_mul_str; }
        }
    }
    bi_pow_str = res;
}


proc bi_gcd_str a, b {
    local x = bi_norm($a);
    local y = bi_norm($b);
    if x[1] == "-" { x = substr(x, 2, length(x)); }
    if y[1] == "-" { y = substr(y, 2, length(y)); }
    until y == "0" {
        bi_mod_str x, y;
        local r = bi_mod_str;
        x = y;
        y = r;
    }
    bi_gcd_str = x;
}

proc bi_lcm_str a, b {
    local aa = bi_norm($a);
    local bb = bi_norm($b);
    if length(aa) > 0 and aa[1] == "-" { aa = substr(aa, 2, length(aa)); }
    if length(bb) > 0 and bb[1] == "-" { bb = substr(bb, 2, length(bb)); }
    if aa == "0" or bb == "0" {
        bi_lcm_str = "0";
    } else {
        bi_gcd_str aa, bb;
        local g = bi_gcd_str;
        bi_div_str aa, g;
        local qa = bi_div_q;
        bi_mul_str qa, bb;
        bi_lcm_str = bi_mul_str;
    }
}

# Base-10^7 chunk arithmetic (fast path for add/sub/mul).
var zc_neg1 = 1;
var zc_neg2 = 1;
list zc_a;
list zc_b;
list zc_r;

proc zc_load1 s {
    local t = bi_norm($s);
    zc_neg1 = 1;
    if length(t) > 0 and t[1] == "-" { zc_neg1 = -1; t = substr(t, 2, length(t)); }
    delete zc_a;
    local n = length(t);
    until n < 1 {
        local st = n - 6;
        if st < 1 { st = 1; }
        local part = substr(t, st, n);
        add part + 0 to zc_a;
        n = st - 1;
    }
    if length(zc_a) == 0 { add 0 to zc_a; }
}

proc zc_load2 s {
    local t = bi_norm($s);
    zc_neg2 = 1;
    if length(t) > 0 and t[1] == "-" { zc_neg2 = -1; t = substr(t, 2, length(t)); }
    delete zc_b;
    local n = length(t);
    until n < 1 {
        local st = n - 6;
        if st < 1 { st = 1; }
        add substr(t, st, n) + 0 to zc_b;
        n = st - 1;
    }
    if length(zc_b) == 0 { add 0 to zc_b; }
}

proc zc_trim3 {
    until length(zc_r) <= 1 or zc_r[length(zc_r)] != 0 {
        local li = length(zc_r);
        delete zc_r[li];
    }
}

proc zc_save3 {
    zc_trim3;
    local s = "";
    local i = length(zc_r);
    until i < 1 {
        local part = zc_r[i];
        if i == length(zc_r) {
            s = s & part;
        } else {
            local ps = part;
            until length(ps) >= 7 { ps = "0" & ps; }
            s = s & ps;
        }
        i--;
    }
    if s == "" { s = "0"; }
    zc_save3 = bi_norm(s);
}

proc zc_cmp12 {
    if length(zc_a) > length(zc_b) { zc_cmp12 = 1; }
    elif length(zc_a) < length(zc_b) { zc_cmp12 = -1; }
    else {
        local i = length(zc_a);
        local r = 0;
        until i < 1 or r != 0 {
            local x = zc_a[i];
            local y = zc_b[i];
            if x > y { r = 1; }
            elif x < y { r = -1; }
            i--;
        }
        zc_cmp12 = r;
    }
}

proc zc_add_abs {
    delete zc_r;
    local carry = 0;
    local i = 1;
    until i > length(zc_a) and i > length(zc_b) and carry == 0 {
        local x = 0;
        local y = 0;
        if i <= length(zc_a) { x = zc_a[i]; }
        if i <= length(zc_b) { y = zc_b[i]; }
        local z = x + y + carry;
        add z % 10000000 to zc_r;
        carry = floor(z / 10000000);
        i++;
    }
    if length(zc_r) == 0 { add 0 to zc_r; }
}

proc zc_sub_abs {
    delete zc_r;
    local borrow = 0;
    local i = 1;
    until i > length(zc_a) {
        local x = zc_a[i];
        local y = 0;
        if i <= length(zc_b) { y = zc_b[i]; }
        local z = x - y - borrow;
        if z < 0 { z += 10000000; borrow = 1; } else { borrow = 0; }
        add z to zc_r;
        i++;
    }
    if length(zc_r) == 0 { add 0 to zc_r; }
}

# |b| - |a| in base-1e7 chunks (the cmp<0 branch of bi_add_str).
proc zc_sub_abs21 {
    delete zc_r;
    local borrow = 0;
    local i = 1;
    until i > length(zc_b) {
        local x = zc_b[i];
        local y = 0;
        if i <= length(zc_a) { y = zc_a[i]; }
        local z = x - y - borrow;
        if z < 0 { z += 10000000; borrow = 1; } else { borrow = 0; }
        add z to zc_r;
        i++;
    }
    if length(zc_r) == 0 { add 0 to zc_r; }
}

proc bi_add_str a, b {
    # The chunk path below has a small-operand corner case; keep numbers that
    # fit comfortably in a Scratch number on the exact numeric path.
    local aa = bi_norm($a);
    local bb = bi_norm($b);
    if length(aa) <= 15 and length(bb) <= 15 {
        bi_add_str = ((aa + 0) + (bb + 0)) & "";
    } else {
    zc_load1 $a;
    zc_load2 $b;
    if zc_neg1 == zc_neg2 {
        zc_add_abs;
        zc_save3;
        if zc_neg1 < 0 and zc_save3 != "0" { bi_add_str = "-" & zc_save3; }
        else { bi_add_str = zc_save3; }
    } else {
        zc_cmp12;
        if zc_cmp12 == 0 { bi_add_str = "0"; }
        elif zc_cmp12 > 0 {
            zc_sub_abs; zc_save3;
            if zc_neg1 < 0 { bi_add_str = "-" & zc_save3; } else { bi_add_str = zc_save3; }
        } else {
            zc_sub_abs21; zc_save3;
            if zc_neg2 < 0 { bi_add_str = "-" & zc_save3; } else { bi_add_str = zc_save3; }
        }
    }
    }
}
proc bi_sub_str a, b {
    bi_neg_str $b;
    bi_add_str $a, bi_neg_str;
    bi_sub_str = bi_add_str;
}

proc bi_mul_str a, b {
    zc_load1 $a;
    zc_load2 $b;
    delete zc_r;
    local i = 1;
    until i > length(zc_a) + length(zc_b) + 1 {
        add 0 to zc_r;
        i++;
    }
    i = 1;
    until i > length(zc_a) {
        local j = 1;
        until j > length(zc_b) {
            local p = i + j - 1;
            local z = zc_r[p] + zc_a[i] * zc_b[j];
            zc_r[p] = z % 10000000;
            zc_r[p + 1] = zc_r[p + 1] + floor(z / 10000000);
            j++;
        }
        i++;
    }
    # final carry
    i = 1;
    until i > length(zc_r) {
        local z = zc_r[i];
        zc_r[i] = z % 10000000;
        if i + 1 <= length(zc_r) { zc_r[i + 1] = zc_r[i + 1] + floor(z / 10000000); }
        i++;
    }
    zc_trim3;
    zc_save3;
    if zc_neg1 * zc_neg2 < 0 and zc_save3 != "0" { bi_mul_str = "-" & zc_save3; }
    else { bi_mul_str = zc_save3; }
}
