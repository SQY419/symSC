# Integer number theory: primality, factorial/binomial, modular power and
# Pollard-Rho factorization.  Arbitrary-precision arithmetic is delegated to
# lib/number.gs (decimal strings); the algorithms live here.

native nt_dec(e);
native nt_node(s);
native nt_bool(v);
native nt_err(msg);
native nt_iszero(a);
native nt_isone(a);
native nt_abs(a);
native nt_cmp(a, b);
native nt_cmp_abs(a, b);
native nt_add(a, b);
native nt_sub(a, b);
native nt_mul(a, b);
native nt_div(a, b);
native nt_mod(a, b);
native nt_gcd(a, b);
native nt_half(a);
native nt_odd(a);
native nt_modmul(a, b, m);
native nt_modadd(a, b, m);
native nt_modsub(a, b, m);
native nt_factor_reset();
native nt_factor_push(p);
native nt_factor_push_open(p);
native nt_factor_expr(sign);
native nt_trial_factor(n, limit);
native is_unlimited();
native nt_len(a);

fn powmod_str(a, b, m) {
    if (nt_isone(m) == 1) {
        return "0";
    }
    let r = "1";
    let base = nt_mod(nt_abs(a), m);
    if (nt_cmp(a, "0") < 0 && nt_iszero(base) == 0) {
        base = nt_sub(m, base);
    }
    let e = b;
    while (nt_iszero(e) == 0) {
        if (nt_odd(e) == 1) {
            r = nt_modmul(r, base, m);
        }
        base = nt_modmul(base, base, m);
        e = nt_half(e);
    }
    return r;
}

fn mr_witness(a, d, s, n) {
    if (nt_cmp(a, n) >= 0) {
        return 0;
    }
    let x = powmod_str(a, d, n);
    let nm1 = nt_sub(n, "1");
    if (nt_isone(x) == 1 || nt_cmp(x, nm1) == 0) {
        return 0;
    }
    let i = 1;
    while (i < s) {
        x = nt_modmul(x, x, n);
        if (nt_cmp(x, nm1) == 0) {
            return 0;
        }
        if (nt_isone(x) == 1) {
            return 1;
        }
        i = i + 1;
    }
    return 1;
}

fn mr_prime_str(n) {
    if (nt_cmp(n, "2") < 0) {
        return 0;
    }
    if (nt_cmp(n, "2") == 0 || nt_cmp(n, "3") == 0) {
        return 1;
    }
    if (nt_odd(n) == 0) {
        return 0;
    }
    # small trial division
    let d = "3";
    while (nt_cmp(d, "47") <= 0 && nt_cmp(nt_mul(d, d), n) <= 0) {
        if (nt_iszero(nt_mod(n, d)) == 1) {
            return 0;
        }
        d = nt_add(d, "2");
    }
    let nm1 = nt_sub(n, "1");
    let dd = nm1;
    let s = 0;
    while (nt_odd(dd) == 0) {
        dd = nt_half(dd);
        s = s + 1;
    }
    # Deterministic for n < 3.317e24 (bases 2..41, plus 43..47).
    if (mr_witness("2", dd, s, n) == 1) { return 0; }
    if (mr_witness("3", dd, s, n) == 1) { return 0; }
    if (mr_witness("5", dd, s, n) == 1) { return 0; }
    if (mr_witness("7", dd, s, n) == 1) { return 0; }
    if (mr_witness("11", dd, s, n) == 1) { return 0; }
    if (mr_witness("13", dd, s, n) == 1) { return 0; }
    if (mr_witness("17", dd, s, n) == 1) { return 0; }
    if (mr_witness("19", dd, s, n) == 1) { return 0; }
    if (mr_witness("23", dd, s, n) == 1) { return 0; }
    if (mr_witness("29", dd, s, n) == 1) { return 0; }
    if (mr_witness("31", dd, s, n) == 1) { return 0; }
    if (mr_witness("37", dd, s, n) == 1) { return 0; }
    if (mr_witness("41", dd, s, n) == 1) { return 0; }
    if (mr_witness("43", dd, s, n) == 1) { return 0; }
    if (mr_witness("47", dd, s, n) == 1) { return 0; }
    return 1;
}

fn rho_f(x, c, n) {
    return nt_modadd(nt_modmul(x, x, n), c, n);
}

fn rho_find(n, c, limit) {
    let x = "2";
    let y = "2";
    let d = "1";
    let i = 0;
    while (nt_isone(d) == 1 && i < limit) {
        x = rho_f(x, c, n);
        y = rho_f(rho_f(y, c, n), c, n);
        d = nt_gcd(nt_abs(nt_sub(x, y)), n);
        i = i + 1;
    }
    return d;
}

fn isprime_str(n) {
    if (mr_prime_str(n) == 0) {
        return 0;
    }
    # Extra Pollard-Rho compositeness witness for small inputs.  For large n
    # Miller-Rabin is both faster and stronger than a bounded rho search.
    if (nt_cmp(n, "1000000") < 0) {
        let d = rho_find(n, "1", 64);
        if (nt_isone(d) == 1 || nt_cmp(d, n) == 0) {
            return 1;
        }
        return 0;
    }
    return 1;
}

# A factor we cannot split is pushed through nt_factor_push_open: the result
# then keeps it in parentheses instead of failing.
fn factor_rec(n) {
    if (nt_isone(n) == 1) {
        return 0;
    }
    let d = "2";
    let found = "1";
    while (nt_cmp(d, "97") <= 0 && nt_cmp(nt_mul(d, d), n) <= 0 && nt_isone(found) == 1) {
        if (nt_iszero(nt_mod(n, d)) == 1) {
            found = d;
        } else {
            d = nt_add(d, "1");
        }
    }
    if (nt_isone(found) == 0) {
        factor_rec(found);
        factor_rec(nt_div(n, found));
        return 0;
    }
    if (nt_cmp(n, "1000000000000000") >= 0) {
        let td = nt_trial_factor(n, "300000");
        if (td != "1") {
            factor_rec(td);
            factor_rec(nt_div(n, td));
            return 0;
        }
        if (mr_prime_str(n) == 1) {
            nt_factor_push(n);
            return 0;
        }
        nt_factor_push_open(n);
        return 0;
    }
    if (mr_prime_str(n) == 1) {
        nt_factor_push(n);
        return 0;
    }
    let c = "1";
    let f = "1";
    let tries = 0;
    while (tries < 8 && (nt_isone(f) == 1 || nt_cmp(f, n) == 0)) {
        f = rho_find(n, c, 4000);
        c = nt_add(c, "1");
        tries = tries + 1;
    }
    if (nt_isone(f) == 1 || nt_cmp(f, n) == 0) {
        nt_factor_push_open(n);
        return 0;
    }
    factor_rec(f);
    factor_rec(nt_div(n, f));
    return 0;
}

fn isprime(a) {
    let s = nt_dec(a);
    if (s == "") {
        return 0;
    }
    if (isprime_str(s) == 1) {
        return nt_bool(1);
    }
    return nt_bool(0);
}

fn perm(a, b) {
    let n = nt_dec(a);
    let k = nt_dec(b);
    if (n == "" || k == "") {
        return 0;
    }
    if (nt_cmp(n, "0") < 0 || nt_cmp(k, "0") < 0 || nt_cmp(k, n) > 0) {
        return nt_err("perm 参数无效");
    }
    let unlim = is_unlimited();
    if (unlim == 0) {
        if (nt_cmp(k, "2000") > 0) {
            return nt_err("表达式过大");
        }
        if (nt_cmp(n, "1000000000000000000000000000000") > 0 && nt_cmp(k, "256") > 0) {
            return nt_err("表达式过大");
        }
    }
    let r = "1";
    let i = "0";
    while (nt_cmp(i, k) < 0) {
        r = nt_mul(r, nt_sub(n, i));
        if (unlim == 0 && nt_len(r) > 24576) {
            return nt_err("表达式过大");
        }
        i = nt_add(i, "1");
    }
    return nt_node(r);
}

fn comb(a, b) {
    let n = nt_dec(a);
    let k = nt_dec(b);
    if (n == "" || k == "") {
        return 0;
    }
    if (nt_cmp(n, "0") < 0 || nt_cmp(k, "0") < 0 || nt_cmp(k, n) > 0) {
        return nt_err("comb 参数无效");
    }
    if (nt_cmp(k, nt_sub(n, k)) > 0) {
        k = nt_sub(n, k);
    }
    let unlim = is_unlimited();
    if (unlim == 0) {
        if (nt_cmp(k, "2000") > 0) {
            return nt_err("表达式过大");
        }
        if (nt_cmp(n, "1000000000000000000000000000000") > 0 && nt_cmp(k, "256") > 0) {
            return nt_err("表达式过大");
        }
    }
    let base = nt_sub(n, k);
    let r = "1";
    let i = "1";
    while (nt_cmp(i, k) <= 0) {
        r = nt_mul(r, nt_add(base, i));
        if (unlim == 0 && nt_len(r) > 24576) {
            return nt_err("表达式过大");
        }
        r = nt_div(r, i);
        i = nt_add(i, "1");
    }
    return nt_node(r);
}

fn powmod(a, b, m) {
    let aa = nt_dec(a);
    let bb = nt_dec(b);
    let mm = nt_dec(m);
    if (aa == "" || bb == "" || mm == "") {
        return 0;
    }
    if (nt_cmp(bb, "0") < 0 || nt_cmp(mm, "0") <= 0) {
        return nt_err("powmod 需要非负指数和正模数");
    }
    return nt_node(powmod_str(aa, bb, mm));
}

fn ifactor(a) {
    let s = nt_dec(a);
    if (s == "") {
        return 0;
    }
    nt_factor_reset();
    if (nt_iszero(s) == 1) {
        return nt_node("0");
    }
    let sign = 1;
    if (nt_cmp(s, "0") < 0) {
        sign = -1;
        s = nt_abs(s);
    }
    if (nt_isone(s) == 1) {
        if (sign < 0) {
            return nt_node("-1");
        }
        return nt_node("1");
    }
    factor_rec(s);
    return nt_factor_expr(sign);
}

fn number(op, a, b, c) {
    if (op == 0) { return isprime(a); }
    if (op == 1) { return perm(a, b); }
    if (op == 2) { return comb(a, b); }
    if (op == 3) { return powmod(a, b, c); }
    return ifactor(a);
}
