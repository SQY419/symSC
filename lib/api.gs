list args;
var arg_count = 0;

func find_char(s, ch) {
    local i = 1;
    until i > length($s) {
        if $s[i] == $ch {
            return i;
        }
        i++;
    }
    return 0;
}

func find_sub(s, sub) {
    local n = length($sub);
    local i = 1;
    until i > length($s) - n + 1 {
        local j = 1;
        local ok = true;
        until j > n or ok == false {
            if $s[i + j - 1] != $sub[j] {
                ok = false;
            } else {
                j++;
            }
        }
        if ok {
            return i;
        }
        i++;
    }
    return 0;
}

func find_close(s, open) {
    local st = "";
    local i = $open;
    until i > length($s) {
        local c = $s[i];
        if c == "(" {
            st &= ")";
        } elif c == "[" {
            st &= "]";
        } elif c == "{" {
            st &= "}";
        } elif c == ")" or c == "]" or c == "}" {
            if length(st) == 0 or c != st[length(st)] {
                return 0;
            }
            st = substr(st, 1, length(st) - 1);
            if length(st) == 0 {
                return i;
            }
        }
        i++;
    }
    return 0;
}

proc split_args inner {
    delete args;
    arg_count = 0;
    if is_blank(trim($inner)) {
        split_args = 0;
    } else {
        local st = "";
        local start = 1;
        local i = 1;
        local bad = false;
        until i > length($inner) + 1 or bad {
            local at_end = false;
            if i > length($inner) {
                if length(st) > 0 {
                    set_err "括号不匹配";
                    bad = true;
                } else {
                    at_end = true;
                }
            } else {
                local c = $inner[i];
                if c == "(" {
                    st &= ")";
                } elif c == "[" {
                    st &= "]";
                } elif c == "{" {
                    st &= "}";
                } elif c == ")" or c == "]" or c == "}" {
                    if length(st) == 0 or c != st[length(st)] {
                        set_err "括号不匹配";
                        bad = true;
                    } else {
                        st = substr(st, 1, length(st) - 1);
                    }
                } elif c == "," and length(st) == 0 {
                    at_end = true;
                }
            }
            if at_end {
                arg_count++;
                add trim(substr($inner, start, i - 1)) to args;
                start = i + 1;
            }
            i++;
        }
        if bad {
            delete args;
            arg_count = 0;
        }
        split_args = 0;
    }
}

list help_names = ["simplify", "expand", "diff", "integrate", "lsolve", "subst", "eval", "approx", "gcd", "lcm", "series", "limit", "solve", "csolve", "complex", "factor", "isprime", "perm", "comb", "powmod", "ifactor", "texpand", "tlinear", "tcollect", "sin2cos", "cos2sin", "halftan", "trigsin", "trigcos", "trigtan", "collect", "makelist", "length", "unitv", "cross", "dot", "transpose", "det", "purge", "sum", "prod", "cat", "help", "hold", "csc", "sec", "cot", "mod", "unlimit", "pow2exp", "apart", "re", "im", "conj", "arg"];
list help_usage = ["simplify(expr)", "expand(expr)", "diff(expr[, var[, n]]) or diff(expr, var=a)", "integrate(expr[, var[, a, b]])", "lsolve([[a,b,c],...])", "subst(expr, var=value)", "eval(expr, var=value, ...)", "approx(expr)", "gcd(a, b)", "lcm(a, b)", "series(expr, x=a, n)", "limit(expr, x, a)", "solve(expr|{eqs}[, var|{vars}[, all]])", "csolve(expr[, var])", "complex(a, b)", "factor(expr[, var])", "isprime(n)", "perm(n, k)", "comb(n, k)", "powmod(a, b, m)", "ifactor(n)", "texpand(expr)", "tlinear(expr)", "tcollect(expr)", "sin2cos(expr)", "cos2sin(expr)", "halftan(expr)", "trigsin(expr)", "trigcos(expr)", "trigtan(expr)", "collect(expr, var)", "makelist(expr, var, begin, end)", "length(container)", "unitV(vector)", "cross(a, b)", "dot(a, b)", "transpose(matrix)", "det(matrix)", "purge(name)", "sum(expr|container)", "prod(expr|container)", "cat(a, b)", "help([function])", "hold(expr)", "csc(x)", "sec(x)", "cot(x)", "mod(a, b) / a%b", "unlimit()", "pow2exp(expr)", "apart(expr[, var])", "re(z)", "im(z)", "conj(z)", "arg(z)"];
list help_desc = ["Simplify: combine terms, cancel fractions, simplify trig/radicals.", "Expand brackets and polynomial products.", "Differentiate with respect to an optional variable; third argument is order, var=a evaluates at a.", "Indefinite integral with respect to an optional variable; 4 arguments give a definite integral. Rational functions use partial fractions.", "Solve an augmented linear system by Gaussian elimination.", "Substitute a variable with an expression.", "Exact evaluation with one argument; variables stay symbolic.", "Numerical approximation; big values use BigFloat. approx(integrate(...)) uses adaptive Gauss-Kronrod.", "Polynomial greatest common divisor.", "Polynomial least common multiple.", "Taylor/asymptotic expansion at a point.", "Limit at a finite point or infinity.", "Solve a factored polynomial equation (linear/quadratic/binomial radicals) or a linear system; real roots; no solution is {}.", "Solve a polynomial equation over the complex numbers (exact factors plus numeric degree 3-8 factors).", "Build a complex number a + b*i; re/im/conj/arg are one-argument functions.", "Factor a polynomial over Q; multivariate inputs use Kronecker/Zassenhaus.", "Primality test (Miller-Rabin + Pollard-Rho witness).", "Permutations P(n,k).", "Binomial coefficient C(n,k).", "Modular exponentiation a^b mod m.", "Integer factorization by Pollard-Rho; returns a product of prime powers.", "Expand trigonometric functions.", "Linearize trigonometric products.", "Collect trigonometric terms.", "Rewrite sin in terms of cos.", "Rewrite cos in terms of sin.", "Half-angle tangent substitution.", "Rewrite trigonometric functions via sin.", "Rewrite trigonometric functions via cos.", "Rewrite trigonometric functions via tan.", "Collect like terms by a variable.", "Build a list from begin to end.", "Number of elements in a container.", "Normalize a vector to unit length.", "Cross product of two 3D vectors.", "Dot product of two vectors.", "Transpose a matrix.", "Determinant of a square matrix (1x1/2x2/3x3).", "Remove a variable definition and return its value; missing names return empty.", "Sum a polynomial range (bounds may be symbolic) or a container.", "Product a range prod(expr,var,begin,end) or a container.", "Concatenate two containers.", "Show help; help(function) shows one entry.", "Return the inner expression text without simplification.", "Rewrite csc(x) as 1/sin(x).", "Rewrite sec(x) as 1/cos(x).", "Rewrite cot(x) as cos(x)/sin(x).", "Integer remainder; a%b is equivalent to mod(a,b).", "Lift node/term/order limits; returns True.", "Rewrite powers as exponentials: a^b -> e^(b*ln(a)).", "Partial fraction decomposition of a rational function over Q.", "Real part of a complex number.", "Imaginary part of a complex number.", "Complex conjugate.", "Argument (phase) of a complex number."];

func find_top_eq(s) {
    local st = "";
    local i = 1;
    until i > length($s) {
        local c = $s[i];
        if c == "(" {
            st &= ")";
        } elif c == "[" {
            st &= "]";
        } elif c == "{" {
            st &= "}";
        } elif c == ")" or c == "]" or c == "}" {
            if length(st) > 0 and c == st[length(st)] {
                st = substr(st, 1, length(st) - 1);
            } else {
                return 0;
            }
        } elif c == "=" and length(st) == 0 {
            local prev = "";
            local next = "";
            if i > 1 { prev = $s[i - 1]; }
            if i < length($s) { next = $s[i + 1]; }
            if prev != "=" and prev != "<" and prev != ">" and prev != "!" and next != "=" {
                return i;
            }
        }
        i++;
    }
    return 0;
}

proc solve_parse_eq part {
    local s = trim($part);
    if s == "" {
        set_err "solve 方程格式错误";
    } else {
        local eq = find_top_eq(s);
        local lh = s;
        local rh = "0";
        if eq > 0 {
            lh = trim(substr(s, 1, eq - 1));
            rh = trim(substr(s, eq + 1, length(s)));
        }
        if lh == "" or rh == "" {
            set_err "solve 方程格式错误";
        } else {
            parse_text lh;
            if parse_ok == false {
                if err == "" { set_err "solve 方程格式错误"; }
            } else {
                local lnode = parse_root;
                parse_text rh;
                if parse_ok == false {
                    if err == "" { set_err "solve 方程格式错误"; }
                } else {
                    local rnode = parse_root;
                    mk_neg rnode;
                    local neg = mk_neg;
                    if err == "" {
                        mk_add lnode, neg;
                        if err == "" {
                            solve_add_eq mk_add;
                        }
                    }
                }
            }
        }
    }
}

list solve_eq_buf;
list solve_var_buf;

proc solve_parse_equations text {
    delete solve_eqs;
    solve_neq = 0;
    local t = trim($text);
    local n = length(t);
    if n >= 2 and ((t[1] == "{" and t[n] == "}") or (t[1] == "[" and t[n] == "]")) {
        local inner = substr(t, 2, n - 1);
        if is_blank(inner) {
            set_err "solve 方程格式错误";
        } else {
            split_args inner;
            if err == "" {
                delete solve_eq_buf;
                local count = arg_count;
                local k = 1;
                until k > count {
                    add args[k] to solve_eq_buf;
                    k++;
                }
                k = 1;
                until k > count or err != "" {
                    solve_parse_eq solve_eq_buf[k];
                    k++;
                }
                solve_mode = 2;
            }
        }
    } else {
        solve_parse_eq t;
        solve_mode = 1;
    }
}

proc solve_parse_var_list text {
    delete solve_vars;
    solve_nvars = 0;
    local t = trim($text);
    local n = length(t);
    local inner = t;
    if n >= 2 and ((t[1] == "{" and t[n] == "}") or (t[1] == "[" and t[n] == "]")) {
        inner = substr(t, 2, n - 1);
    }
    if is_blank(inner) {
        set_err "solve 的变量无效";
    } else {
        split_args inner;
        if err == "" {
            delete solve_var_buf;
            local count = arg_count;
            local k = 1;
            until k > count {
                add args[k] to solve_var_buf;
                k++;
            }
            k = 1;
            until k > count or err != "" {
                parse_text trim(solve_var_buf[k]);
                if parse_ok == false or nd_kind[parse_root] != K.Var {
                    set_err "solve 的变量无效";
                } else {
                    local nm = nd_txt[parse_root];
                    local j = 1;
                    until j > solve_nvars {
                        if solve_vars[j] == nm {
                            set_err "solve 的变量无效";
                        }
                        j++;
                    }
                    if err == "" {
                        solve_add_var nm;
                    }
                }
                k++;
            }
            if err == "" and solve_nvars == 0 {
                set_err "solve 的变量无效";
            }
        }
    }
}

proc solve_build_node etext, vtext, allflag {
    poly_reset;
    solve_reset;
    solve_all = $allflag;
    solve_parse_equations $etext;
    if err == "" {
        if trim($vtext) != "" {
            solve_parse_var_list $vtext;
        } elif solve_mode == 2 {
            solve_infer_vars;
            if solve_nvars == 0 {
                set_err "solve 方程组缺少变量";
            }
        } else {
            solve_infer_one_var;
        }
    }
    if err == "" {
        local res = vm_solve();
        if err == "" and res == 0 {
            set_err "solve 无法求解";
        }
        solve_build_node = res;
    } else {
        solve_build_node = 0;
    }
}

proc factor_build_node etext, vtext {
    poly_reset;
    parse_text $etext;
    if parse_ok == false {
        factor_build_node = 0;
    } else {
        local root = parse_root;
        local vname = "x";
        if trim($vtext) != "" {
            parse_text trim($vtext);
            if parse_ok == false or nd_kind[parse_root] != K.Var {
                set_err "因式分解的变量无效";
            } else {
                vname = nd_txt[parse_root];
            }
        }
        if err == "" {
            local hadvar = 0;
            if trim($vtext) != "" { hadvar = 1; }
            local res = factor_run(root, vname, hadvar);
            if err == "" and res == 0 {
                set_err "因式分解失败";
            }
            factor_build_node = res;
        } else {
            factor_build_node = 0;
        }
    }
}

proc do_factor_args {
    if arg_count < 1 or arg_count > 2 {
        set_err "因式分解需要 1 或 2 个参数";
    } else {
        local etext = args[1];
        local vtext = "";
        if arg_count == 2 {
            vtext = args[2];
        }
        factor_build_node etext, vtext;
        if err != "" {
            cas_result = "错误：" & err;
        } elif factor_build_node == 0 {
            cas_result = "错误：因式分解失败";
        } else {
            pr_expr factor_build_node;
            cas_result = pr_out;
        }
    }
}

proc do_solve_args {
    if arg_count < 1 or arg_count > 3 {
        set_err "solve 需要 1 到 3 个参数";
    } else {
        local etext = args[1];
        local vtext = "";
        local allflag = 0;
        if arg_count >= 2 {
            vtext = args[2];
        }
        if arg_count == 3 {
            if norm_ident(trim(args[3])) == "all" {
                allflag = 1;
            } else {
                set_err "solve 第三个参数应为 all";
            }
        }
        if err == "" {
            solve_build_node etext, vtext, allflag;
        }
        if err != "" {
            cas_result = "错误：" & err;
        } elif solve_build_node == 0 {
            cas_result = "错误：solve 无法求解";
        } else {
            pr_expr solve_build_node;
            cas_result = pr_out;
        }
    }
}

proc do_csolve_args {
    if arg_count < 1 or arg_count > 2 {
        set_err "csolve 需要 1 或 2 个参数";
    } else {
        local etext = args[1];
        local vtext = "";
        if arg_count == 2 { vtext = args[2]; }
        csolve_build_node etext, vtext;
        if err != "" {
            cas_result = "错误：" & err;
        } elif csolve_build_node == 0 {
            cas_result = "错误：csolve 无法求解";
        } else {
            pr_expr csolve_build_node;
            cas_result = pr_out;
        }
    }
}

func cmd_complex_node() {
    if arg_count != 2 {
        set_err "complex 需要 2 个参数";
        return 0;
    }
    parse_text args[1];
    if parse_ok == false or err != "" { return 0; }
    local re = parse_root;
    parse_text args[2];
    if parse_ok == false or err != "" { return 0; }
    local im = parse_root;
    mk_var "i";
    local iv = mk_var;
    mk_mul im, iv;
    local term = mk_mul;
    mk_add re, term;
    local z = mk_add;
    if err != "" or z == 0 { return 0; }
    local cz = cx_normalize(z);
    if err == "" and cz != 0 { z = cz; }
    if err != "" { return 0; }
    return z;
}

proc do_complex_args {
    local z = cmd_complex_node();
    if err != "" or z == 0 {
        cas_result = "错误：" & err;
    } else {
        pr_expr z;
        cas_result = pr_out;
    }
}

proc show_help_target target {
    local found = false;
    local t = norm_ident($target);
    if t == "化简" { t = "simplify"; } elif t == "展开" { t = "expand"; } elif t == "求导" { t = "diff"; } elif t == "代入" { t = "subst"; } elif t == "求值" { t = "eval"; } elif t == "最大公因式" { t = "gcd"; } elif t == "最小公倍式" { t = "lcm"; } elif t == "求解" { t = "solve"; } elif t == "因式分解" { t = "factor"; } elif t == "unitV" { t = "unitv"; }
    local i = 1;
    until i > length(help_names) {
        if help_names[i] == t {
            cas_result = help_usage[i] & "\n" & help_desc[i];
            cas_help = true;
            found = true;
            i = length(help_names) + 1;
        } else { i++; }
    }
    if found == false {
        # show_help() sets cas_help before calling us, so it cannot be the
        # "found an entry" flag here.
        cas_result = "no help about " & trim($target) & ".";
        cas_help = true;
    }
}

proc do_purge_args {
    cas_empty = false;
    if arg_count != 1 {
        set_err "purge 需要 1 个参数";
    } else {
        local nm = norm_ident(trim(args[1]));
        if is_simple_ident(nm) == false {
            set_err "purge 的变量无效";
        } else {
            def_purge nm;
            if purged_found == false {
                mk_nil;
                cas_result = "nil";
                cas_empty = false;
            } else {
                cas_result = purged_value;
            }
        }
    }
}

proc show_help {
    cas_help = true;
    if arg_count >= 1 and trim(args[1]) != "" {
        show_help_target trim(args[1]);
    } else {
        # The plain `help` screen, laid out exactly as in help.md.
        local out = "symSc help\n";
        out &= "usage: help\n";
        out &= "       help(<func>)  e.g. help(simplify)\n";
        out &= "\n";
        out &= "algebra:\n";
        out &= "    simplify, expand,\n";
        out &= "    subst, eval, factor\n";
        out &= "\n";
        out &= "reals:\n";
        out &= "    approx\n";
        out &= "\n";
        out &= "integers:\n";
        out &= "    gcd, lcm, isprime,\n";
        out &= "    perm, comb\n";
        out &= "    powmod, ifactor\n";
        out &= "\n";
        out &= "calculus:\n";
        out &= "    diff, integrate,\n";
        out &= "    limit, series,\n";
        out &= "    sum, prod\n";
        out &= "\n";
        out &= "containers:\n";
        out &= "    length,\n";
        out &= "    dot, cross, det, unitV, abs\n";
        out &= "    makelist, transpose\n";
        out &= "\n";
        out &= "solve:\n";
        out &= "    solve, lsolve, csolve\n";
        out &= "\n";
        out &= "complex:\n";
        out &= "    complex, re, im, conj, arg\n";
        out &= "\n";
        out &= "others:\n";
        out &= "    purge\n";
        out &= "    hold";
        cas_result = out;
    }
}

list hu_stk;

func has_unknown_container(root) {
    if $root == 0 { return false; }
    delete hu_stk;
    local sp = 0;
    sp++; add $root to hu_stk;
    until sp == 0 {
        local n = hu_stk[sp];
        sp--;
        local k = nd_kind[n];
        if k == K.Unknown and is_container(nd_a[n]) {
            return true;
        }
        if is_container(n) {
            local j = 1;
            until j > nd_den[n] {
                sp++;
                if sp > length(hu_stk) { add ct_elems[nd_num[n] + j - 1] to hu_stk; }
                else { hu_stk[sp] = ct_elems[nd_num[n] + j - 1]; }
                j++;
            }
        } elif k == K.Add or k == K.Mul or k == K.PowE {
            sp++;
            if sp > length(hu_stk) { add nd_b[n] to hu_stk; } else { hu_stk[sp] = nd_b[n]; }
            sp++;
            if sp > length(hu_stk) { add nd_a[n] to hu_stk; } else { hu_stk[sp] = nd_a[n]; }
        } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
            sp++;
            if sp > length(hu_stk) { add nd_a[n] to hu_stk; } else { hu_stk[sp] = nd_a[n]; }
        }
    }
    return false;
}

func cmd_simplify_node(text) {
    simp_exact = false;
    frac_combined = false;
    surd_big = false;
    local cx_approx_done = false;
    parse_text $text;
    if parse_ok == false or err != "" {
        return 0;
    }
    if nd_kind[parse_root] == K.Bool or nd_kind[parse_root] == K.Nil {
        return parse_root;
    }
    if has_unknown_container(parse_root) {
        return parse_root;
    }
    if nd_kind[parse_root] == K.Approx and cx_needs(nd_a[parse_root]) {
        local inner = nd_a[parse_root];
        local cn = cx_normalize(inner);
        if err == "" and cn != 0 { inner = cn; }
        if err == "" and cx_has_i(inner) {
            local capp = cx_approx_node(inner);
            if err == "" and capp != 0 {
                parse_root = capp;
                cx_approx_done = true;
            }
        } elif err == "" {
            nd_a[parse_root] = inner;
        }
    }
    if cx_approx_done == false {
        approx_pass parse_root;
        if err == "" and approx_pass != 0 { parse_root = approx_pass; }
    }
    rules_simplify parse_root;
    if err == "" {
        combine_powers rules_simplify;
        if err == "" and combine_powers != 0 { rules_simplify = combine_powers; }
        combine_powers rules_simplify;
        if err == "" and combine_powers != 0 { rules_simplify = combine_powers; }
        combine_fractions rules_simplify;
        if err == "" and combine_fractions != 0 { rules_simplify = combine_fractions; }
        local fr = frac_ratio_norm(rules_simplify);
        if err == "" and fr != 0 { rules_simplify = fr; }
        normalize_big_fraction rules_simplify;
        if err == "" and normalize_big_fraction != 0 { rules_simplify = normalize_big_fraction; }
    }
    if err != "" { return 0; }
    if frac_combined == false {
        ng_try_cancel_fraction rules_simplify;
        if ng_try_cancel_fraction != 0 and err == "" {
            rules_simplify ng_try_cancel_fraction;
        }
    }
    if err != "" { return 0; }
    local cur = rules_simplify;
    if simp_exact == false and surd_big == false {
        local rit = 0;
        local rch = true;
        until rit >= 6 or rch == false or err != "" {
            local osig = nd_sig[cur];
            rationalize_expr cur;
            if err == "" and rationalize_expr != 0 and nd_sig[rationalize_expr] != osig {
                rules_simplify rationalize_expr;
                if err == "" { cur = rules_simplify; }
                rch = true;
            } else { rch = false; }
            rit++;
        }
        poly_expandable cur;
        if poly_expandable {
            expand_expr cur;
            if err == "" { cur = expand_expr; }
            rules_simplify cur;
            if err == "" { cur = rules_simplify; }
        }
    }
    if err != "" { return 0; }
    local cxr = cx_normalize(cur);
    if err == "" and cxr != 0 { cur = cxr; }
    if err != "" { return 0; }
    return cur;
}

proc do_simplify text {
    local r = cmd_simplify_node($text);
    if err != "" {
        cas_result = "错误：" & err;
    } elif r == 0 {
        cas_result = "错误：无法解析表达式";
    } else {
        pr_expr r;
        cas_result = pr_out;
    }
}

func cmd_expand_node(text) {
    parse_text $text;
    if parse_ok == false or err != "" { return 0; }
    if nd_kind[parse_root] == K.Bool or nd_kind[parse_root] == K.Nil {
        return parse_root;
    }
    expand_expr parse_root;
    if err != "" { return 0; }
    rules_simplify expand_expr;
    if err != "" { return 0; }
    local exr = cx_normalize(rules_simplify);
    if err == "" and exr != 0 { rules_simplify = exr; }
    if err != "" { return 0; }
    return rules_simplify;
}

proc do_expand text {
    local r = cmd_expand_node($text);
    if err != "" {
        cas_result = "错误：" & err;
    } elif r == 0 {
        cas_result = "错误：无法解析表达式";
    } else {
        pr_expr r;
        cas_result = pr_out;
    }
}

func cmd_pow2exp_node() {
    if arg_count != 1 {
        set_err "pow2exp 需要 1 个参数";
        return 0;
    }
    parse_text args[1];
    if parse_ok == false or err != "" { return 0; }
    local r = pow2exp_rewrite(parse_root);
    if err != "" { return 0; }
    if r == 0 {
        set_err "pow2exp 无法重写该表达式";
        return 0;
    }
    return r;
}

proc do_pow2exp_args {
    local r = cmd_pow2exp_node();
    if err != "" {
        cas_result = "错误：" & err;
    } elif r == 0 {
        cas_result = "错误：pow2exp 无法重写该表达式";
    } else {
        pr_expr r;
        cas_result = pr_out;
    }
}

proc do_diff_expr text, vname {
    parse_text $text;
    if parse_ok == false {
        cas_result = "错误：" & err;
    } else {
        diff_expr parse_root, $vname;
        if err != "" {
            cas_result = "错误：" & err;
        } else {
            rules_simplify diff_expr;
            if err != "" {
                cas_result = "错误：" & err;
            } else {
                local dfr = cx_normalize(rules_simplify);
                if err == "" and dfr != 0 { rules_simplify = dfr; }
                cas_result = "K" & nd_kind[rules_simplify] & " id" & rules_simplify & " n" & node_count;
                pr_expr rules_simplify;
                cas_result = cas_result & " txt" & pr_out;
            }
        }
    }
}

proc do_diff text {
    local pos = find_sub($text, " wrt ");
    local expr = $text;
    local vname = "x";
    if pos > 0 {
        expr = trim(substr($text, 1, pos - 1));
        vname = trim(substr($text, pos + 5, length($text)));
    } else {
        local c = find_char($text, ",");
        if c > 0 {
            expr = trim(substr($text, 1, c - 1));
            vname = trim(substr($text, c + 1, length($text)));
        }
    }
    if vname == "" {
        vname = "x";
    }
    do_diff_expr expr, vname;
}

list dp_der;
list dp_fac;

func diff_monomial_nth(root, v, n) {
    if nd_kind[$root] != K.Pow or nd_kind[nd_a[$root]] != K.Var or nd_txt[nd_a[$root]] != $v {
        return 0;
    }
    local m = nd_num[$root];
    if m < 0 { return 0; }
    if $n == 0 { return $root; }
    if $n > m {
        mk_num 0, 1;
        return mk_num;
    }
    local coeff = "1";
    local k = 0;
    until k >= $n {
        bi_mul_str coeff, (m - k) & "";
        coeff = bi_mul_str;
        k++;
    }
    local cn = 0;
    if length(coeff) <= 15 {
        mk_num coeff + 0, 1;
        cn = mk_num;
    } else {
        mk_big coeff;
        cn = mk_big;
    }
    local e = m - $n;
    if e == 0 {
        return cn;
    }
    mk_var $v;
    local xv = mk_var;
    mk_pow xv, e;
    local pw = mk_pow;
    mk_mul cn, pw;
    return mk_mul;
}

func diff_exp_poly(root, v, n) {
    if nd_kind[$root] != K.Mul {
        return 0;
    }
    delete dp_fac;
    local sp = 0;
    sp++; add $root to dp_fac;
    local e_node = 0;
    local p_node = 0;
    until sp == 0 {
        local x = dp_fac[sp];
        sp--;
        if nd_kind[x] == K.Mul {
            sp++;
            if sp > length(dp_fac) { add nd_b[x] to dp_fac; } else { dp_fac[sp] = nd_b[x]; }
            sp++;
            if sp > length(dp_fac) { add nd_a[x] to dp_fac; } else { dp_fac[sp] = nd_a[x]; }
        } elif nd_kind[x] == K.PowE and nd_kind[nd_a[x]] == K.E and nd_kind[nd_b[x]] == K.Var and nd_txt[nd_b[x]] == $v {
            if e_node != 0 { return 0; }
            e_node = x;
        } else {
            if p_node == 0 { p_node = x; }
            else {
                mk_mul p_node, x;
                p_node = mk_mul;
            }
        }
    }
    if e_node == 0 { return 0; }
    if p_node == 0 {
        mk_num 1, 1;
        p_node = mk_num;
    }
    delete dp_der;
    add p_node to dp_der;
    local k = 1;
    until k > 8 {
        diff_expr dp_der[k], $v;
        if err != "" { return 0; }
        local d = diff_expr;
        rules_simplify d;
        if err != "" { return 0; }
        d = rules_simplify;
        add d to dp_der;
        if is_zero(d) { k = 8; }
        k++;
    }
    local deg = length(dp_der);
    until deg > 1 and is_zero(dp_der[deg]) { deg--; }
    if deg > 8 { return 0; }
    local total = 0;
    local c = 1;
    local j = 0;
    until j > deg - 1 {
        if is_zero(dp_der[j + 1]) == false {
            if c > MAX_SAFE { return 0; }
            mk_num c, 1;
            local cn = mk_num;
            mk_mul cn, dp_der[j + 1];
            local term = mk_mul;
            if total == 0 { total = term; } else { mk_add total, term; total = mk_add; }
        }
        j++;
        if j < deg {
            local num = c * ($n - j + 1);
            if abs(num) > MAX_SAFE or num % j != 0 { return 0; }
            c = num / j;
        }
    }
    if total == 0 {
        mk_num 0, 1;
        return mk_num;
    }
    mk_var "e";
    local ev = mk_var;
    mk_var $v;
    local xv = mk_var;
    mk_pow_expr ev, xv;
    local en = mk_pow_expr;
    mk_mul en, total;
    return mk_mul;
}

func cmd_diff_node() {
    if arg_count < 1 or arg_count > 3 {
        set_err "diff 需要 1 到 3 个参数";
        return 0;
    }
    local vname = "x";
    local point = 0;
    local has_point = false;
    local nth = 1;
    local ok = true;
    if arg_count >= 2 {
        local sp = find_top_eq(args[2]);
        if sp > 0 {
            parse_text trim(substr(args[2], 1, sp - 1));
            if parse_ok == false or nd_kind[parse_root] != K.Var {
                set_err "求导变量必须是变量名";
                ok = false;
            } else {
                vname = nd_txt[parse_root];
                parse_text trim(substr(args[2], sp + 1, length(args[2])));
                if parse_ok == false {
                    set_err "求导点表达式错误";
                    ok = false;
                } else {
                    point = parse_root;
                    has_point = true;
                }
            }
        } else {
            parse_text args[2];
            if parse_ok == false or nd_kind[parse_root] != K.Var {
                set_err "求导变量必须是变量名";
                ok = false;
            } else {
                vname = nd_txt[parse_root];
            }
        }
    }
    if ok and arg_count == 3 {
        parse_text args[3];
        if parse_ok == false or nd_kind[parse_root] != K.Num or nd_den[parse_root] != 1 or nd_num[parse_root] < 0 or nd_num[parse_root] > MAX_DIFF_ORDER {
            set_err "求导阶数无效";
            ok = false;
        } else {
            nth = nd_num[parse_root];
        }
    }
    if ok == false { return 0; }
    parse_text args[1];
    if parse_ok == false {
        set_err "无法解析表达式";
        return 0;
    }
    local r = parse_root;
    local i = 1;
    if nth > 0 {
        local dm = diff_monomial_nth(r, vname, nth);
        if dm != 0 {
            r = dm;
            nth = 0;
        }
    }
    if nth > 16 {
        local ep = diff_exp_poly(r, vname, nth);
        if ep != 0 {
            r = ep;
            nth = 0;
        }
    }
    until i > nth or err != "" {
        diff_expr r, vname;
        if err == "" {
            r = diff_expr;
            rules_simplify r;
            if err == "" { r = rules_simplify; }
        }
        i++;
    }
    if err == "" and has_point {
        subst_clear;
        subst_add vname, point;
        subst_expr r;
        if err == "" { r = subst_expr; }
    }
    if err == "" {
        rules_simplify r;
        if err == "" { r = rules_simplify; }
    }
    if err != "" { return 0; }
    if r == 0 {
        set_err "diff 无法求导";
        return 0;
    }
    local cxr = cx_normalize(r);
    if err == "" and cxr != 0 { r = cxr; }
    if err != "" { return 0; }
    return r;
}

proc do_diff_args {
    local r = cmd_diff_node();
    if err != "" {
        cas_result = "错误：" & err;
    } elif r == 0 {
        cas_result = "错误：diff 无法求导";
    } else {
        pr_expr r;
        cas_result = pr_out;
    }
}

var defint_ok = false;
var defint_at = 0;
var defint_at_ok = false;

func defint_is_inf(t) {
    local s = norm_ident(trim($t));
    return s == "oo" or s == "+oo" or s == "inf" or s == "+inf" or s == "infinity" or s == "+infinity" or s == "∞";
}

func defint_is_neginf(t) {
    local s = norm_ident(trim($t));
    return s == "-oo" or s == "-inf" or s == "-infinity" or s == "-∞";
}

func defint_finite(x) {
    return is_finite_num($x);
}

func defint_only_var(f, vname) {
    if $f == 0 { return true; }
    delete defint_scan;
    delete defint_visited;
    local sp = 1;
    add $f to defint_scan;
    local only = true;
    until sp == 0 or only == false {
        local n = defint_scan[sp];
        sp--;
        if n > length(defint_visited) {
            until length(defint_visited) >= n { add 0 to defint_visited; }
        }
        if defint_visited[n] == 0 {
            defint_visited[n] = 1;
            local k = nd_kind[n];
            if k == K.Var and nd_txt[n] != $vname {
                only = false;
            } elif k == K.Add or k == K.Mul or k == K.PowE {
                sp++;
                if sp > length(defint_scan) { add nd_b[n] to defint_scan; } else { defint_scan[sp] = nd_b[n]; }
                sp++;
                if sp > length(defint_scan) { add nd_a[n] to defint_scan; } else { defint_scan[sp] = nd_a[n]; }
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
                sp++;
                if sp > length(defint_scan) { add nd_a[n] to defint_scan; } else { defint_scan[sp] = nd_a[n]; }
            }
        }
    }
    return only;
}

var defint_sample = 0;
var defint_sample_ok = false;

func defint_eval_value_at(f, vname, val) {
    defint_sample = 0;
    defint_sample_ok = false;
    env_clear;
    env_set $vname, $val;
    err = "";
    eval_expr $f;
    if err == "" and defint_finite(eval_expr) and abs(eval_expr) <= 1000000000000 {
        defint_sample = eval_expr;
        defint_sample_ok = true;
    }
    err = "";
    env_clear;
    return defint_sample_ok;
}

func defint_eval_ok_at(f, vname, val) {
    return defint_eval_value_at($f, $vname, $val);
}

func defint_endpoint_singular(f, vname, val, dir) {
    if defint_eval_value_at($f, $vname, $val) {
        return false;
    }
    local eps = 0.00000001;
    local v1 = $val + $dir * eps;
    local v2 = $val + $dir * 2 * eps;
    if defint_eval_value_at($f, $vname, v1) == false { return true; }
    local f1 = defint_sample;
    if defint_eval_value_at($f, $vname, v2) == false { return true; }
    local f2 = defint_sample;
    # A removable endpoint (e.g. ln(x)/(1-x) at x=1) has nearly the same
    # finite one-sided value at eps and 2*eps.  A genuine log/power
    # singularity keeps changing.
    if abs(f1 - f2) < 0.01 and abs(f1) < 1000000 { return false; }
    return true;
}

list df_dens;
list df_logs;
list df_tans;
list df_cos_dens;
list df_sin_dens;
list df_samples;
var df_has_dep_sing = false;
var df_soft_unsolved = false;

func defint_strip_pos_pow(node) {
    local x = $node;
    local go = true;
    until go == false or x == 0 {
        if nd_kind[x] == K.Pow and nd_num[x] > 0 and nd_den[x] == 1 {
            x = nd_a[x];
        } else {
            go = false;
        }
    }
    return x;
}

func defint_has_var(node, vname) {
    return not defint_only_var($node, $vname) or not is_const_node_in($node, $vname);
}

func is_const_node_in(node, vname) {
    if $node == 0 { return true; }
    delete defint_scan;
    delete defint_visited;
    local sp = 1;
    add $node to defint_scan;
    local only_const = true;
    until sp == 0 or only_const == false {
        local n = defint_scan[sp];
        sp--;
        if n > length(defint_visited) {
            until length(defint_visited) >= n { add 0 to defint_visited; }
        }
        if defint_visited[n] == 0 {
            defint_visited[n] = 1;
            local k = nd_kind[n];
            if k == K.Var and nd_txt[n] == $vname {
                only_const = false;
            } elif k == K.Add or k == K.Mul or k == K.PowE {
                sp++;
                if sp > length(defint_scan) { add nd_b[n] to defint_scan; } else { defint_scan[sp] = nd_b[n]; }
                sp++;
                if sp > length(defint_scan) { add nd_a[n] to defint_scan; } else { defint_scan[sp] = nd_a[n]; }
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown or k == K.Sgn {
                sp++;
                if sp > length(defint_scan) { add nd_a[n] to defint_scan; } else { defint_scan[sp] = nd_a[n]; }
            }
        }
    }
    return only_const;
}

list dc_scan;
list dc_visited;

proc defint_collect_singular f, vname {
    delete df_dens;
    delete df_logs;
    delete df_tans;
    delete df_cos_dens;
    delete df_sin_dens;
    df_has_dep_sing = false;
    if $f == 0 { return 0; }
    delete dc_scan;
    delete dc_visited;
    local sp = 1;
    add $f to dc_scan;
    until sp == 0 {
        local n = dc_scan[sp];
        sp--;
        if n > length(dc_visited) {
            until length(dc_visited) >= n { add 0 to dc_visited; }
        }
        if dc_visited[n] == 0 {
            dc_visited[n] = 1;
            local k = nd_kind[n];
            if k == K.Pow and nd_num[n] < 0 {
                local base = defint_strip_pos_pow(nd_a[n]);
                if not is_const_node_in(base, $vname) {
                    df_has_dep_sing = true;
                    add base to df_dens;
                    if nd_kind[base] == K.Cos { add nd_a[base] to df_cos_dens; }
                    elif nd_kind[base] == K.Sin { add nd_a[base] to df_sin_dens; }
                }
            } elif k == K.PowE {
                local base = nd_a[n];
                local expo = nd_b[n];
                if not is_const_node_in(base, $vname) {
                    if is_const_node_in(expo, $vname) {
                        sign_of expo;
                        if sign_of == -1 {
                            df_has_dep_sing = true;
                            add base to df_dens;
                        }
                    }
                }
            } elif k == K.Ln or k == K.Log {
                if not is_const_node_in(nd_a[n], $vname) {
                    df_has_dep_sing = true;
                    add nd_a[n] to df_logs;
                }
            } elif k == K.Tan {
                if not is_const_node_in(nd_a[n], $vname) {
                    df_has_dep_sing = true;
                    add nd_a[n] to df_tans;
                    add nd_a[n] to df_cos_dens;
                }
            }
            if k == K.Add or k == K.Mul or k == K.PowE {
                sp++;
                if sp > length(dc_scan) { add nd_b[n] to dc_scan; } else { dc_scan[sp] = nd_b[n]; }
                sp++;
                if sp > length(dc_scan) { add nd_a[n] to dc_scan; } else { dc_scan[sp] = nd_a[n]; }
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown or k == K.Sgn {
                sp++;
                if sp > length(dc_scan) { add nd_a[n] to dc_scan; } else { dc_scan[sp] = nd_a[n]; }
            }
        }
    }
}

func defint_check_trig_poles(u, vname, lo, hi, is_sin) {
    if not defint_eval_value_at($u, $vname, $lo) { return true; }
    local u0 = defint_sample;
    if not defint_eval_value_at($u, $vname, $hi) { return true; }
    local u1 = defint_sample;
    local mid = ($lo + $hi) / 2;
    if not defint_eval_value_at($u, $vname, mid) { return true; }
    local um = defint_sample;
    # Check if u is linear/monotonic across [lo, hi] via midpoint linearity
    local umin = u0;
    local umax = u1;
    if u1 < u0 { umin = u1; umax = u0; }
    local pi_v = 3.141592653589793;
    if abs((u0 + u1) / 2 - um) < 0.0000001 * (1 + abs(um)) {
        if $is_sin {
            local k1 = floor(umin / pi_v) + 1;
            if k1 * pi_v < umax - 0.0000000001 { return true; }
        } else {
            local k1 = floor(umin / pi_v - 0.5) + 1;
            if (k1 + 0.5) * pi_v < umax - 0.0000000001 { return true; }
        }
    }
    return false;
}

func defint_pole_diverges(f, F, vname, rv, lo_fin, hi_fin, lo, hi) {
    local eps = 0.000001;
    if $lo_fin and $rv - eps <= $lo { eps = ($rv - $lo) / 4; }
    if $hi_fin and $rv + eps >= $hi { eps = ($hi - $rv) / 4; }
    if eps <= 0 { return true; }
    local l_ok = defint_eval_value_at($F, $vname, $rv - eps);
    local fl = defint_sample;
    local r_ok = defint_eval_value_at($F, $vname, $rv + eps);
    local fr = defint_sample;
    if not l_ok or not r_ok { return true; }
    local l2_ok = defint_eval_value_at($F, $vname, $rv - eps / 100);
    local fl2 = defint_sample;
    local r2_ok = defint_eval_value_at($F, $vname, $rv + eps / 100);
    local fr2 = defint_sample;
    if not l2_ok or not r2_ok { return true; }
    # If antiderivative jumps or diverges steeply as we approach the pole,
    # or integrand is singular on both sides, reject FTC shortcut.
    if abs(fl2 - fl) > 0.01 or abs(fr2 - fr) > 0.01 or abs(fl2 - fr2) > 0.01 {
        return true;
    }
    if not defint_eval_value_at($f, $vname, $rv - eps / 100) or not defint_eval_value_at($f, $vname, $rv + eps / 100) {
        return true;
    }
    return false;
}

func defint_check_interior_poles(f, F, vname, lo_fin, hi_fin, alo, ahi) {
    local lo_v = $alo;
    local hi_v = $ahi;
    local lfin = $lo_fin;
    local hfin = $hi_fin;
    if lfin and hfin and lo_v > hi_v {
        local tmp = lo_v;
        lo_v = hi_v;
        hi_v = tmp;
    }
    # 1. Algebraic root check for every denominator factor and ln/log argument
    local total_c = length(df_dens) + length(df_logs);
    local ci = 1;
    until ci > total_c {
        local target_n = 0;
        if ci <= length(df_dens) { target_n = df_dens[ci]; }
        else { target_n = df_logs[ci - length(df_dens)]; }
        poly_reset;
        solve_reset;
        solve_add_eq target_n;
        solve_add_var $vname;
        local roots = vm_solve();
        err = "";
        if roots != 0 and nd_kind[roots] == K.List {
            local ri = 1;
            local rcnt = nd_den[roots];
            until ri > rcnt {
                local rnode = ct_elems[nd_num[roots] + ri - 1];
                env_clear;
                eval_expr rnode;
                local rv = eval_expr;
                local re = err;
                err = "";
                env_clear;
                if re == "" and is_finite_num(rv) {
                    if (not lfin or rv > lo_v + 0.00000000001) and (not hfin or rv < hi_v - 0.00000000001) {
                        if not lfin or not hfin {
                            return false;
                        }
                        if defint_pole_diverges($f, $F, $vname, rv, lfin, hfin, lo_v, hi_v) {
                            return false;
                        }
                    }
                }
                ri++;
            }
        }
        ci++;
    }
    # 2. Periodic pole checks for tan(U), 1/cos(U), 1/sin(U)
    if (length(df_cos_dens) > 0 or length(df_sin_dens) > 0) and (not lfin or not hfin) {
        return false;
    }
    if lfin and hfin {
        local ti = 1;
        until ti > length(df_cos_dens) {
            if defint_check_trig_poles(df_cos_dens[ti], $vname, lo_v, hi_v, false) {
                return false;
            }
            ti++;
        }
        ti = 1;
        until ti > length(df_sin_dens) {
            if defint_check_trig_poles(df_sin_dens[ti], $vname, lo_v, hi_v, true) {
                return false;
            }
            ti++;
        }
    }
    return true;
}

# Reject the FTC shortcut when any interior point is undefined, enormous,
# or a denominator/log factor crosses zero between interior samples.
func defint_guard(f, vname, lo, hi) {
    delete df_samples;
    add 0.0013 to df_samples;
    add 0.0719 to df_samples;
    add 0.1317 to df_samples;
    add 0.271828 to df_samples;
    add 0.381966 to df_samples;
    add 0.5 to df_samples;
    add 0.618034 to df_samples;
    add 0.73205 to df_samples;
    add 0.8683 to df_samples;
    add 0.9281 to df_samples;
    add 0.9987 to df_samples;
    local npts = length(df_samples);
    local span = $hi - $lo;
    local si = 1;
    until si > npts {
        local pt = $lo + span * df_samples[si];
        if not defint_eval_value_at($f, $vname, pt) {
            return false;
        }
        si++;
    }
    # Sign-change and near-zero detection on each denominator factor
    local di = 1;
    until di > length(df_dens) {
        local dn = df_dens[di];
        local prev_ok = false;
        local prev_v = 0;
        si = 1;
        until si > npts {
            local pt = $lo + span * df_samples[si];
            if not defint_eval_value_at(dn, $vname, pt) {
                return false;
            }
            local dv = defint_sample;
            if abs(dv) <= 0.000000001 { return false; }
            if prev_ok and prev_v * dv <= 0 { return false; }
            prev_v = dv;
            prev_ok = true;
            si++;
        }
        di++;
    }
    # Positivity check on ln/log arguments
    local li = 1;
    until li > length(df_logs) {
        local ln_arg = df_logs[li];
        si = 1;
        until si > npts {
            local pt = $lo + span * df_samples[si];
            if not defint_eval_value_at(ln_arg, $vname, pt) {
                return false;
            }
            if defint_sample <= 0.000000000001 { return false; }
            si++;
        }
        li++;
    }
    return true;
}

list defint_scan;
list defint_visited;

func defint_bad_node(r) {
    if $r == 0 { return true; }
    delete defint_scan;
    delete defint_visited;
    local sp = 1;
    add $r to defint_scan;
    local bad = false;
    until sp == 0 or bad {
        local n = defint_scan[sp];
        sp--;
        if n > length(defint_visited) {
            until length(defint_visited) >= n { add 0 to defint_visited; }
        }
        if defint_visited[n] == 0 {
            defint_visited[n] = 1;
            local k = nd_kind[n];
            if k == K.UN or k == K.Inf {
                bad = true;
            } elif k == K.Add or k == K.Mul or k == K.PowE {
                sp++;
                if sp > length(defint_scan) { add nd_b[n] to defint_scan; } else { defint_scan[sp] = nd_b[n]; }
                sp++;
                if sp > length(defint_scan) { add nd_a[n] to defint_scan; } else { defint_scan[sp] = nd_a[n]; }
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
                sp++;
                if sp > length(defint_scan) { add nd_a[n] to defint_scan; } else { defint_scan[sp] = nd_a[n]; }
            }
        }
    }
    return bad;
}

# Evaluate an antiderivative at one bound.  Finite bounds use exact
# substitution; infinite bounds go through the limit engine.
proc defint_eval_at F, vname, bnode, btext {
    defint_at_ok = false;
    defint_at = 0;
    if defint_is_inf($btext) or defint_is_neginf($btext) {
        pr_expr $F;
        local ft = pr_out;
        local lr = limit_build_node(ft, $vname, $btext);
        if err == "" and lr != 0 and defint_bad_node(lr) == false {
            defint_at = lr;
            defint_at_ok = true;
        } else {
            err = "";
        }
    } else {
        subst_clear;
        subst_add $vname, $bnode;
        subst_expr $F;
        if err != "" {
            err = "";
        } else {
            local r = subst_expr;
            if err == "" and r == 0 {
                # A literal zero endpoint is represented by the zero node id.
                defint_at = 0;
                defint_at_ok = true;
            }
            if defint_at_ok == false {
            rules_simplify r;
            if err == "" and rules_simplify != 0 { r = rules_simplify; } else { err = ""; }
            env_clear;
            eval_expr $bnode;
            local numeric = err == "" and defint_finite(eval_expr);
            err = "";
            if numeric and r != 0 and defint_only_var(r, $vname) {
                env_clear;
                eval_expr r;
                if err != "" {
                    err = "";
                    r = 0;
                }
                env_clear;
            }
            if r != 0 and defint_bad_node(r) == false {
                defint_at = r;
                defint_at_ok = true;
            }
            }
        }
    }
}

# Exact definite integral: F(b)-F(a).  Returns 0 when no exact antiderivative
# or endpoint evaluation is available; callers must inspect defint_ok.
func defint_node(f, vname, atext, btext) {
    defint_ok = false;
    if $f == 0 { return 0; }
    if is_zero($f) {
        mk_num 0, 1;
        defint_ok = true;
        return mk_num;
    }
    local F = vm_integrate($f, $vname);
    if F == 0 or err != "" {
        err = "";
        return 0;
    }
    parse_text $atext;
    if parse_ok == false {
        err = "";
        return 0;
    }
    local an = parse_root;
    parse_text $btext;
    if parse_ok == false {
        err = "";
        return 0;
    }
    local bn = parse_root;
    local alo = 0;
    local ahi = 0;
    local ale = "";
    local ahe = "";
    local lo_inf = defint_is_inf($atext);
    local lo_ninf = defint_is_neginf($atext);
    local hi_inf = defint_is_inf($btext);
    local hi_ninf = defint_is_neginf($btext);
    local lo_is_inf = lo_inf or lo_ninf;
    local hi_is_inf = hi_inf or hi_ninf;
    if not lo_is_inf {
        env_clear;
        eval_expr an;
        alo = eval_expr;
        ale = err;
        err = "";
    }
    if not hi_is_inf {
        env_clear;
        eval_expr bn;
        ahi = eval_expr;
        ahe = err;
        err = "";
    }
    local lo_fin = (not lo_is_inf) and ale == "" and defint_finite(alo);
    local hi_fin = (not hi_is_inf) and ahe == "" and defint_finite(ahi);
    defint_collect_singular $f, $vname;
    if df_has_dep_sing {
        if not defint_only_var($f, $vname) {
            env_clear;
            return 0;
        }
        if (not lo_fin and not lo_is_inf) or (not hi_fin and not hi_is_inf) {
            env_clear;
            return 0;
        }
        local p_lo_fin = lo_fin;
        local p_hi_fin = hi_fin;
        local p_alo = alo;
        local p_ahi = ahi;
        if lo_ninf { p_lo_fin = false; }
        if hi_ninf { p_hi_fin = false; }
        if defint_check_interior_poles($f, F, $vname, p_lo_fin, p_hi_fin, p_alo, p_ahi) == false {
            env_clear;
            return 0;
        }
    }
    if lo_fin and hi_fin and defint_only_var($f, $vname) {
        if alo != ahi {
            local glo = alo;
            local ghi = ahi;
            if glo > ghi { glo = ahi; ghi = alo; }
            if defint_guard($f, $vname, glo, ghi) == false {
                env_clear;
                return 0;
            }
            local si = 1;
            local span = ghi - glo;
            until si > length(df_samples) {
                if not defint_eval_value_at(F, $vname, glo + span * df_samples[si]) {
                    env_clear;
                    return 0;
                }
                si++;
            }
        }
    }
    env_clear;
    defint_eval_at F, $vname, an, $atext;
    if defint_at_ok == false { return 0; }
    local fa = defint_at;
    defint_eval_at F, $vname, bn, $btext;
    if defint_at_ok == false { return 0; }
    local fb = defint_at;
    mk_neg fa;
    local nfa = mk_neg;
    mk_add fb, nfa;
    local r = mk_add;
    rules_simplify r;
    if err == "" and rules_simplify != 0 { r = rules_simplify; } else { err = ""; }
    if err != "" or r == 0 or defint_bad_node(r) { err = ""; return 0; }
    defint_ok = true;
    return r;
}

proc do_integrate_def_args {
    local expr_txt = args[1];
    local var_txt = args[2];
    local a_txt = args[3];
    local b_txt = args[4];
    local vname = "x";
    parse_text var_txt;
    if parse_ok == false or nd_kind[parse_root] != K.Var {
        set_err "积分变量必须是变量名";
    } else {
        vname = nd_txt[parse_root];
    }
    if err == "" {
        parse_text expr_txt;
        if parse_ok == false {
            set_err "无法解析表达式";
        } else {
            local f = parse_root;
            local r = defint_node(f, vname, a_txt, b_txt);
            if defint_ok and r != 0 {
                pr_expr r;
                local raw = pr_out;
                do_simplify raw;
            } else {
                err = "";
                cas_result = "integrate(" & expr_txt & ", " & vname & ", " & a_txt & ", " & b_txt & ")";
            }
        }
    }
}

proc do_integrate_args {
    df_soft_unsolved = false;
    if arg_count == 4 {
        do_integrate_def_args;
    } elif arg_count < 1 or arg_count > 2 {
        set_err "integrate 需要 1、2 或 4 个参数";
    } else {
        local expr_txt = args[1];
        local vname = "x";
        if arg_count == 2 {
            parse_text args[2];
            if parse_ok == false or nd_kind[parse_root] != K.Var {
                set_err "积分变量必须是变量名";
            } else {
                vname = nd_txt[parse_root];
            }
        }
        if err == "" {
            parse_text expr_txt;
            if parse_ok == false {
                set_err "无法解析表达式";
            } else {
                local r = vm_integrate(parse_root, vname);
                if err != "" {
                    cas_result = "错误：" & err;
                } elif r == 0 {
                    df_soft_unsolved = true;
                    set_err "integrate 暂不支持该表达式";
                    cas_result = "错误：integrate 暂不支持该表达式";
                } else {
                    pr_expr r;
                    cas_result = pr_out;
                }
            }
        }
    }
}

proc do_approx_integral_args {
    local expr_txt = args[1];
    local var_txt = args[2];
    local orig_a = args[3];
    local orig_b = args[4];
    local vname = "x";
    parse_text var_txt;
    if parse_ok == false or nd_kind[parse_root] != K.Var {
        set_err "积分变量必须是变量名";
    } else {
        vname = nd_txt[parse_root];
    }
    if err == "" {
        parse_text expr_txt;
        if parse_ok == false {
            set_err "无法解析表达式";
        } else {
            local f = parse_root;
            local val = 0;
            local ok = false;
            local flip_sign = 1;
            local a_arg = orig_a;
            local b_arg = orig_b;
            local a_pinf = defint_is_inf(a_arg);
            local a_ninf = defint_is_neginf(a_arg);
            local b_pinf = defint_is_inf(b_arg);
            local b_ninf = defint_is_neginf(b_arg);
            local ainf = a_pinf or a_ninf;
            local binf = b_pinf or b_ninf;
            if (a_pinf and b_ninf) or (a_pinf and not binf) or (not ainf and b_ninf) {
                local tmp_arg = a_arg;
                a_arg = b_arg;
                b_arg = tmp_arg;
                flip_sign = -1;
                a_pinf = defint_is_inf(a_arg);
                a_ninf = defint_is_neginf(a_arg);
                b_pinf = defint_is_inf(b_arg);
                b_ninf = defint_is_neginf(b_arg);
                ainf = a_pinf or a_ninf;
                binf = b_pinf or b_ninf;
            }
            if a_ninf and b_pinf {
                val = ig_gk_inf(f, vname, 3, 0, 0);
                if ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
            } elif ainf == false and b_pinf {
                parse_text a_arg;
                local an = parse_root;
                local le = err;
                err = "";
                if le == "" {
                    env_clear;
                    eval_expr an;
                    local lo = eval_expr;
                    local le2 = err;
                    err = "";
                    if le2 == "" and defint_finite(lo) {
                        val = ig_gk_inf(f, vname, 1, lo, 0);
                        if ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                    }
                }
            } elif binf == false and a_ninf {
                parse_text b_arg;
                local bn = parse_root;
                local ue = err;
                err = "";
                if ue == "" {
                    env_clear;
                    eval_expr bn;
                    local hi = eval_expr;
                    local ue2 = err;
                    err = "";
                    if ue2 == "" and defint_finite(hi) {
                        val = ig_gk_inf(f, vname, 2, 0, hi);
                        if ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                    }
                }
            } elif ainf == false and binf == false {
                parse_text a_arg;
                local an = parse_root;
                local le = err;
                err = "";
                parse_text b_arg;
                local bn = parse_root;
                local ue = err;
                err = "";
                if le == "" and ue == "" {
                    env_clear;
                    eval_expr an;
                    local lo = eval_expr;
                    local le2 = err;
                    err = "";
                    eval_expr bn;
                    local hi = eval_expr;
                    local ue2 = err;
                    err = "";
                    if le2 == "" and ue2 == "" and defint_finite(lo) and defint_finite(hi) {
                        if lo == hi {
                            if defint_eval_ok_at(f, vname, lo) {
                                val = 0;
                                ok = true;
                            }
                        } else {
                            if lo > hi {
                                local tmp_v = lo;
                                lo = hi;
                                hi = tmp_v;
                                flip_sign = -flip_sign;
                            }
                            local asing = defint_endpoint_singular(f, vname, lo, 1);
                            local bsing = defint_endpoint_singular(f, vname, hi, -1);
                            if asing and bsing {
                                val = ig_gk_both(f, vname, lo, hi);
                                if ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 {
                                    ok = true;
                                } else {
                                    val = ig_gk(f, vname, lo, hi);
                                    if ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                                }
                            } elif asing and bsing == false {
                                val = ig_gk_endpoint(f, vname, lo, hi, 1);
                                if ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                            } elif bsing and asing == false {
                                val = ig_gk_endpoint(f, vname, lo, hi, 2);
                                if ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                            } else {
                                val = ig_gk(f, vname, lo, hi);
                                if ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                            }
                        }
                    }
                }
            }
            if ok {
                val = val * flip_sign;
            } else {
                err = "";
                local r = defint_node(f, vname, orig_a, orig_b);
                if defint_ok and r != 0 {
                    env_clear;
                    eval_expr r;
                    if err == "" and defint_finite(eval_expr) {
                        val = eval_expr;
                        ok = true;
                    } else {
                        err = "";
                    }
                }
            }
            if ok {
                if abs(val) < 100000000000000 and abs(val - round(val)) < 0.000000000005 {
                    val = round(val);
                }
                local fl = new_float(val);
                if err == "" and fl != 0 {
                    pr_expr fl;
                    cas_result = pr_out;
                } else {
                    err = "";
                    cas_result = "approx(integrate(" & expr_txt & ", " & vname & ", " & orig_a & ", " & orig_b & "))";
                }
            } else {
                err = "";
                cas_result = "approx(integrate(" & expr_txt & ", " & vname & ", " & orig_a & ", " & orig_b & "))";
            }
        }
    }
}

func cmd_lsolve_node() {
    if arg_count != 1 {
        set_err "lsolve 需要 1 个参数";
        return 0;
    }
    parse_text args[1];
    if parse_ok == false or err != "" { return 0; }
    local r = vm_lsolve(parse_root);
    if err != "" { return 0; }
    if r == 0 {
        set_err "lsolve 无法求解";
        return 0;
    }
    return r;
}

proc do_lsolve_args {
    local r = cmd_lsolve_node();
    if err != "" {
        cas_result = "错误：" & err;
    } elif r == 0 {
        cas_result = "错误：lsolve 无法求解";
    } else {
        pr_expr r;
        cas_result = pr_out;
    }
}

proc subst_parse_assignment part {
    local eq = find_char($part, "=");
    if eq <= 1 {
        set_err "代入格式应为 变量=表达式";
    } else {
        local lhs = trim(substr($part, 1, eq - 1));
        local rhs = trim(substr($part, eq + 1, length($part)));
        if rhs == "" {
            set_err "代入缺少右侧表达式";
        } else {
            parse_text lhs;
            if parse_ok == false {
                set_err "代入左侧必须是变量";
            } elif nd_kind[parse_root] != K.Var {
                set_err "代入左侧必须是变量";
            } else {
                local nm = nd_txt[parse_root];
                parse_text rhs;
                if parse_ok == false {
                    set_err "代入右侧表达式错误";
                } else {
                    subst_add nm, parse_root;
                }
            }
        }
    }
}

func cmd_subst_node() {
    if arg_count < 2 {
        set_err "subst 需要至少 2 个参数";
        return 0;
    }
    local expr_txt = args[1];
    parse_text expr_txt;
    if parse_ok == false or err != "" { return 0; }
    local main_root = parse_root;
    subst_clear;
    local i = 2;
    until i > arg_count or err != "" {
        subst_parse_assignment args[i];
        i++;
    }
    if err != "" { return 0; }
    local bad = subst_den_zero(expr_txt);
    if bad == 1 {
        mk_undef;
        return mk_undef;
    }
    subst_expr main_root;
    if err != "" { return 0; }
    local sub_root = subst_expr;
    rules_simplify sub_root;
    if err != "" { return 0; }
    local sbr = cx_normalize(rules_simplify);
    if err == "" and sbr != 0 { rules_simplify = sbr; }
    if err != "" { return 0; }
    return rules_simplify;
}

proc do_subst_args {
    local r = cmd_subst_node();
    if err != "" or r == 0 {
        cas_result = "错误：" & err;
    } else {
        pr_expr r;
        cas_result = pr_out;
    }
}

func eval_unwrap_hold(root) {
    local r = $root;
    local go = true;
    until go == false or r == 0 {
        if nd_kind[r] == K.Unknown and nd_txt[r] == "hold" {
            r = nd_a[r];
        } else {
            go = false;
        }
    }
    return r;
}

func eval_exact_node(root) {
    eval_exact_node = 0;
    local r = eval_unwrap_hold($root);
    if r == 0 { return 0; }
    exact_fold r;
    if err != "" { return 0; }
    local out = exact_fold;
    rules_simplify out;
    if err == "" and rules_simplify != 0 { out = rules_simplify; }
    if err != "" { return 0; }
    return out;
}

func cmd_eval_node() {
    if arg_count < 1 {
        set_err "eval 需要 1 个参数";
        return 0;
    }
    parse_text args[1];
    if parse_ok == false or err != "" { return 0; }
    local root = parse_root;
    if arg_count > 1 {
        subst_clear;
        local i = 2;
        until i > arg_count or err != "" {
            if find_char(args[i], "=") == 0 {
                set_err "eval 需要 1 个参数";
            } else {
                subst_parse_assignment args[i];
            }
            i++;
        }
        if err != "" { return 0; }
        subst_expr root;
        if err != "" { return 0; }
        root = subst_expr;
    }
    local out = eval_exact_node(root);
    if err != "" or out == 0 { return 0; }
    if nd_kind[out] != K.UN {
        local evr = cx_normalize(out);
        if err == "" and evr != 0 { out = evr; }
        if err != "" { return 0; }
    }
    return out;
}

proc do_eval_args {
    local out = cmd_eval_node();
    if err != "" or out == 0 {
        cas_result = "错误：" & err;
    } elif nd_kind[out] == K.UN {
        cas_result = "undef";
    } else {
        pr_expr out;
        cas_result = pr_out;
    }
}

proc do_assignment part {
    local eq = find_char($part, "=");
    if eq <= 1 {
        set_err "赋值格式错误";
    } else {
        local name = trim(substr($part, 1, eq - 1));
        local valtext = trim(substr($part, eq + 1, length($part)));
        if valtext == "" {
            set_err "赋值缺少值";
        } else {
            parse_text valtext;
            if parse_ok == false {
                set_err "赋值表达式错误";
            } else {
                local vroot = parse_root;
                eval_expr vroot;
                if err == "" {
                    env_set name, eval_expr;
                }
            }
        }
    }
}

func gcd_zero_result_node(a, b) {
    if is_zero($a) and is_zero($b) {
        mk_num 0, 1;
        return mk_num;
    }
    local nz = $a;
    if is_zero($a) { nz = $b; }
    if is_int_node(nz) {
        local t = int_text(nz);
        if length(t) > 0 and t[1] == "-" { t = substr(t, 2, length(t)); }
        if length(t) <= 15 {
            mk_num (t + 0), 1;
            return mk_num;
        }
        mk_big t;
        return mk_big;
    }
    if nd_kind[nz] == K.Num or nd_kind[nz] == K.Float or nd_kind[nz] == K.BigFloat {
        mk_func K.Abs, nz;
        return mk_func;
    }
    bp_begin nz, nz;
    if bp_ok {
        bp_dgy = bp_ay;
        bp_gcd_q;
        if bp_ok {
            bp_matrix_to_ast 2;
            rules_simplify bp_matrix_to_ast;
            if err == "" and rules_simplify != 0 { return rules_simplify; }
        }
    }
    err = "";
    sign_of nz;
    if sign_of == -1 {
        mk_neg nz;
        return mk_neg;
    }
    return nz;
}

func int_str_node(s) {
    local t = bi_norm($s);
    if length(t) > 0 and t[1] == "-" {
        local pos = substr(t, 2, length(t));
        if length(pos) <= 15 {
            local v = 0 - (pos + 0);
            if abs(v) <= MAX_SAFE {
                mk_num v, 1;
                return mk_num;
            }
        }
    } elif length(t) <= 15 {
        local v = t + 0;
        if v <= MAX_SAFE {
            mk_num v, 1;
            return mk_num;
        }
    }
    mk_big t;
    return mk_big;
}

func cmd_gcd_node() {
    if arg_count != 2 {
        set_err "gcd 需要 2 个参数";
        return 0;
    }
    parse_text args[1];
    if parse_ok == false or err != "" { return 0; }
    local r1 = parse_root;
    parse_text args[2];
    if parse_ok == false or err != "" { return 0; }
    local r2 = parse_root;
    if is_zero(r1) or is_zero(r2) {
        return gcd_zero_result_node(r1, r2);
    }
    if is_int_node(r1) and is_int_node(r2) {
        bi_gcd_str int_text(r1), int_text(r2);
        return int_str_node(bi_gcd_str);
    }
    ng_setup r1, r2;
    if ng_nv > 2 {
        local gx = ng_gcd_exact_ast(r1, r2);
        if err != "" or gx == 0 {
            if err == "" { set_err "n 元 gcd 规模超限"; }
            return 0;
        }
        return gx;
    }
    bp_begin r1, r2;
    if bp_ok == false {
        set_err "gcd 只支持多项式";
        return 0;
    }
    bp_dgy = bp_ay;
    if bp_by < bp_dgy { bp_dgy = bp_by; }
    bp_gcd_q;
    if bp_ok == false {
        set_err "modular gcd 失败";
        return 0;
    }
    bp_matrix_to_ast 2;
    rules_simplify bp_matrix_to_ast;
    if err != "" { return 0; }
    return rules_simplify;
}

func cmd_lcm_node() {
    if arg_count != 2 {
        set_err "lcm 需要 2 个参数";
        return 0;
    }
    parse_text args[1];
    if parse_ok == false or err != "" { return 0; }
    local r1 = parse_root;
    parse_text args[2];
    if parse_ok == false or err != "" { return 0; }
    local r2 = parse_root;
    if is_zero(r1) or is_zero(r2) {
        mk_num 0, 1;
        return mk_num;
    }
    if is_int_node(r1) and is_int_node(r2) {
        bi_lcm_str int_text(r1), int_text(r2);
        return int_str_node(bi_lcm_str);
    }
    ng_setup r1, r2;
    if ng_nv > 2 {
        ng_monomial_lcm r1, r2;
        if ng_monomial_lcm != 0 {
            rules_simplify ng_monomial_lcm;
            if err != "" { return 0; }
            return rules_simplify;
        }
        if ng_ok == false {
            set_err "n 元 lcm 规模超限";
            return 0;
        }
        local gx = ng_gcd_exact_ast(r1, r2);
        if err == "" and gx != 0 {
            mk_mul r1, r2;
            expand_expr mk_mul;
            if err == "" {
                rules_simplify expand_expr;
                if err == "" {
                    local prod = rules_simplify;
                    if is_one(gx) {
                        return prod;
                    }
                    ng_div_roots prod, gx;
                    if err == "" and ng_div_roots != 0 {
                        rules_simplify ng_div_roots;
                        if err == "" { return rules_simplify; }
                    }
                }
            }
        }
        err = "";
        ng_setup r1, r2;
        ng_run 2;
        if ng_ok == false {
            set_err "n 元 lcm 失败";
            return 0;
        }
        ng_build_ast;
        rules_simplify ng_build_ast;
        if err != "" { return 0; }
        return rules_simplify;
    }
    bp_begin r1, r2;
    if bp_ok == false {
        set_err "lcm 只支持多项式";
        return 0;
    }
    bp_dgy = bp_ay;
    if bp_by < bp_dgy { bp_dgy = bp_by; }
    bp_gcd_q;
    if bp_ok == false {
        set_err "modular gcd 失败";
        return 0;
    }
    bp_q_mul;
    bp_h_to_a;
    bp_q_div 1;
    if bp_ok == false {
        set_err "lcm 除法失败";
        return 0;
    }
    bp_q_monic;
    bp_q_to_ast;
    rules_simplify bp_q_to_ast;
    if err != "" { return 0; }
    return rules_simplify;
}

proc do_gcd_args {
    local r = cmd_gcd_node();
    if err != "" or r == 0 {
        cas_result = "错误：" & err;
    } else {
        pr_expr r;
        cas_result = pr_out;
    }
}

proc do_lcm_args {
    local r = cmd_lcm_node();
    if err != "" or r == 0 {
        cas_result = "错误：" & err;
    } else {
        pr_expr r;
        cas_result = pr_out;
    }
}

func series_build_node(etext, vtext, otext) {
    series_build_node = 0;
    parse_text $etext;
    if parse_ok == false {
        if err == "" { set_err "无法解析表达式"; }
        return 0;
    }
    local e = parse_root;
    local ep = series_find_eq($vtext);
    if ep > length($vtext) {
        set_err "series 第二个参数应为 x=点";
        return 0;
    }
    parse_text trim(substr($vtext, 1, ep - 1));
    if parse_ok == false or nd_kind[parse_root] != K.Var {
        set_err "series 的变量无效";
        return 0;
    }
    local vname = nd_txt[parse_root];
    parse_text trim(substr($vtext, ep + 1, length($vtext)));
    if parse_ok == false {
        if err == "" { set_err "无法解析表达式"; }
        return 0;
    }
    local pnt = parse_root;
    parse_text $otext;
    if parse_ok == false or nd_kind[parse_root] != K.Num or nd_den[parse_root] != 1 or nd_num[parse_root] < 0 or nd_num[parse_root] > MAX_SERIES_ORDER {
        set_err "series 阶数无效";
        return 0;
    }
    local sb = vm_series(e, vname, pnt, nd_num[parse_root]);
    if err != "" { return 0; }
    if sb == 0 {
        set_err "series 无法在该点展开";
        return 0;
    }
    rules_simplify sb;
    if err == "" and rules_simplify != 0 { sb = rules_simplify; }
    return sb;
}

proc do_apart_args {
    if arg_count < 1 or arg_count > 2 {
        set_err "apart 需要 1 或 2 个参数";
    } else {
        local vtext = "";
        if arg_count == 2 {
            vtext = args[2];
        }
        apart_prepare args[1], vtext;
        if err != "" {
            cas_result = "错误：" & err;
        } elif apart_state == 0 {
            pr_expr apart_node;
            cas_result = pr_out;
        } elif apart_state == 1 {
            # Not a rational function this module can split: echo the input.
            pr_expr apart_root;
            cas_result = pr_out;
        } else {
            set_err "apart 无法分解该表达式";
        }
    }
}

proc do_series_args {
    if arg_count != 3 {
        set_err "series 需要 3 个参数";
    } else {
        local sb = series_build_node(args[1], args[2], args[3]);
        if err != "" or sb == 0 {
            cas_result = "错误：" & err;
        } else {
            pr_expr sb;
            cas_result = pr_out;
        }
    }
}

func limit_build_node(etext, vtext, ptext) {
    parse_text $etext;
    if parse_ok == false {
        return 0;
    }
    local e = parse_root;
    local eq = series_find_eq($vtext);
    local vtxt = "";
    local ptxt = "";
    if eq <= length($vtext) {
        vtxt = trim(substr($vtext, 1, eq - 1));
        ptxt = trim(substr($vtext, eq + 1, length($vtext)));
    } else {
        vtxt = trim($vtext);
        ptxt = trim($ptext);
    }
    parse_text vtxt;
    if parse_ok == false or nd_kind[parse_root] != K.Var {
        set_err "limit 的变量无效";
        return 0;
    }
    local vname = nd_txt[parse_root];
    if ptxt == "-oo" or ptxt == "-∞" or ptxt == "-inf" or ptxt == "-infinity" {
        mk_var vname;
        local vx = mk_var;
        mk_neg vx;
        local nx = mk_neg;
        subst_clear;
        subst_add vname, nx;
        subst_expr e;
        if err != "" {
            return 0;
        }
        e = subst_expr;
        ptxt = "oo";
    }
    if ptxt == "oo" or ptxt == "∞" or ptxt == "inf" or ptxt == "infinity" or ptxt == "+oo" or ptxt == "+infinity" {
        limit_inf_expr e, vname;
        local r = limit_inf_expr;
        if err != "" { err = ""; r = 0; }
        if r == 0 {
            vm_gruntz e, vname;
            r = vm_gruntz;
        }
        # A difference of two divergent terms (x*(x*(e^(1/x)-1)-1)) is
        # invisible to the leading-term walk, which answers oo.  When the
        # expression is analytic in t=1/x the Laurent expansion gives the
        # exact answer, so prefer it for an infinite or missing result.
        local inf_try = false;
        if r == 0 { inf_try = true; } elif nd_kind[r] == K.Inf { inf_try = true; }
        if inf_try {
            local sr = series_inf_limit(e, vname);
            if sinf_ok { r = sr; }
        }
        if r == 0 {
            set_err "无穷极限暂不支持该形式";
            return 0;
        }
        return r;
    } else {
        parse_text ptxt;
        if parse_ok == false {
            return 0;
        }
        local pnt = parse_root;
        limit_expr e, vname, pnt;
        if err != "" or limit_ok == false {
            if err == "" { set_err "极限无法求值"; }
            return 0;
        }
        return limit_expr;
    }
}

proc do_limit_args {
    if arg_count != 3 {
        set_err "limit 需要 3 个参数";
    } else {
        local r = limit_build_node(args[1], args[2], args[3]);
        if err != "" {
            cas_result = "错误：" & err;
        } elif r == 0 {
            cas_result = "错误：极限无法求值";
        } else {
            pr_expr r;
            cas_result = pr_out;
        }
    }
}
func cmd_trigtrans_node(mode) {
    if arg_count != 1 {
        set_err "三角变换需要 1 个参数";
        return 0;
    }
    parse_text args[1];
    if parse_ok == false or err != "" { return 0; }
    tt_apply parse_root, $mode;
    if err != "" or tt_apply == 0 { return 0; }
    local tr = tt_apply;
    if $mode == 7 and tt_fast_even {
        if err != "" { return 0; }
        return tr;
    }
    trig_simplify tr;
    if err == "" and trig_simplify != 0 { tr = trig_simplify; }
    if $mode == 1 or $mode == 7 {
        expand_expr tr;
        if err == "" and expand_expr != 0 { tr = expand_expr; }
        if $mode == 1 or tt_has_sym_den(tr) {
            combine_fractions tr;
            if err == "" and combine_fractions != 0 { tr = combine_fractions; }
        }
    }
    rules_simplify tr;
    if err == "" and rules_simplify != 0 { tr = rules_simplify; }
    if err != "" { return 0; }
    return tr;
}

proc do_trigtrans_args mode {
    local tr = cmd_trigtrans_node($mode);
    if err != "" or tr == 0 {
        cas_result = "错误：" & err;
    } else {
        pr_expr tr;
        cas_result = pr_out;
    }
}

func cmd_collect_node() {
    if arg_count != 2 {
        set_err "collect 需要 2 个参数";
        return 0;
    }
    parse_text args[1];
    if parse_ok == false or err != "" { return 0; }
    local e = parse_root;
    parse_text args[2];
    if parse_ok == false or nd_kind[parse_root] != K.Var {
        set_err "collect 的变量无效";
        return 0;
    }
    local vn = nd_txt[parse_root];
    collect_expr e, vn;
    if err != "" or collect_expr == 0 { return 0; }
    rules_simplify collect_expr;
    if err != "" { return 0; }
    return rules_simplify;
}

proc do_collect_args {
    local r = cmd_collect_node();
    if err != "" or r == 0 {
        cas_result = "错误：" & err;
    } else {
        pr_expr r;
        cas_result = pr_out;
    }
}

func cmd_number_node(op, nargs) {
    if arg_count != $nargs {
        set_err "数论函数参数个数错误";
        return 0;
    }
    parse_text args[1];
    if parse_ok == false {
        if err == "" { set_err "无法解析表达式"; }
        return 0;
    }
    local a = parse_root;
    local b = 0;
    local c = 0;
    if $nargs >= 2 {
        parse_text args[2];
        if parse_ok == false { return 0; }
        b = parse_root;
    }
    if $nargs >= 3 {
        parse_text args[3];
        if parse_ok == false { return 0; }
        c = parse_root;
    }
    local r = vm_number($op, a, b, c);
    if err != "" { return 0; }
    if r == 0 {
        set_err "数论函数参数无效";
        return 0;
    }
    return r;
}

proc do_number_args op, nargs {
    local r = cmd_number_node($op, $nargs);
    if err != "" {
        cas_result = "错误：" & err;
    } elif r == 0 {
        cas_result = "错误：数论函数参数无效";
    } elif $op == 4 and nt_factor_has_open() == 1 {
        cas_result = nt_factor_text();
    } else {
        pr_expr r;
        cas_result = pr_out;
    }
}

proc number_nested op, nargs {
    number_nested = cmd_number_node($op, $nargs);
}

proc dispatch_function cmd {
    if $cmd == "simplify" or $cmd == "化简" {
        if arg_count != 1 {
            set_err "simplify 需要 1 个参数";
        } else {
            do_simplify args[1];
        }
    } elif $cmd == "pow2exp" {
        do_pow2exp_args;
    } elif $cmd == "expand" or $cmd == "展开" {
        if arg_count != 1 {
            set_err "expand 需要 1 个参数";
        } else {
            do_expand args[1];
        }
    } elif $cmd == "diff" or $cmd == "求导" {
        do_diff_args;
    } elif $cmd == "lsolve" {
        do_lsolve_args;
    } elif $cmd == "integrate" or $cmd == "积分" {
        do_integrate_args;
    } elif $cmd == "subst" or $cmd == "代入" {
        do_subst_args;
    } elif $cmd == "eval" or $cmd == "求值" {
        do_eval_args;
    } elif $cmd == "gcd" or $cmd == "最大公因式" {
        do_gcd_args;
    } elif $cmd == "lcm" or $cmd == "最小公倍式" {
        do_lcm_args;
    } elif $cmd == "apart" or $cmd == "部分分式" {
        do_apart_args;
    } elif $cmd == "series" {
        do_series_args;
    } elif $cmd == "limit" {
        do_limit_args;
    } elif $cmd == "solve" or $cmd == "求解" {
        do_solve_args;
    } elif $cmd == "csolve" {
        do_csolve_args;
    } elif $cmd == "complex" {
        do_complex_args;
    } elif $cmd == "factor" or $cmd == "因式分解" {
        do_factor_args;
    } elif $cmd == "isprime" {
        do_number_args 0, 1;
    } elif $cmd == "perm" {
        do_number_args 1, 2;
    } elif $cmd == "comb" {
        do_number_args 2, 2;
    } elif $cmd == "powmod" {
        do_number_args 3, 3;
    } elif $cmd == "ifactor" {
        do_number_args 4, 1;
    } elif $cmd == "texpand" {
        do_trigtrans_args 1;
    } elif $cmd == "tlinear" {
        do_trigtrans_args 2;
    } elif $cmd == "sin2cos" {
        do_trigtrans_args 3;
    } elif $cmd == "cos2sin" {
        do_trigtrans_args 4;
    } elif $cmd == "halftan" {
        do_trigtrans_args 5;
    } elif $cmd == "tcollect" {
        do_trigtrans_args 6;
    } elif $cmd == "trigsin" {
        do_trigtrans_args 8;
    } elif $cmd == "trigcos" {
        do_trigtrans_args 7;
    } elif $cmd == "trigtan" {
        do_trigtrans_args 9;
    } elif $cmd == "collect" {
        do_collect_args;
    } elif $cmd == "purge" {
        do_purge_args;
    } elif fn_lookup($cmd) > 0 {
        do_user_fn_args $cmd;
    } elif $cmd == "unlimit" {
        if arg_count != 0 {
            set_err "unlimit 需要 0 个参数";
        } else {
            unlimited_mode = true;
            MAX_NODES = 1000000;
            MAX_EXP = 100000;
            MAX_TERMS = 20000;
            MAX_SQRT = 1000000000;
            MAX_SURD_POW = 100000;
            MAX_TRIG_MULT = 1000;
            MAX_INPUT = 100000;
            MAX_OUTPUT = 200000;
            MAX_DIFF_ORDER = 100000;
            MAX_SERIES_ORDER = 1000;
            MAX_SUM_RANGE = 1000000;
            MAX_VM_STEPS = 10000000;
            mk_bool true;
            pr_expr mk_bool;
            cas_result = pr_out;
        }
    } elif $cmd == "help" or $cmd == "帮助" {
        show_help;
    } else {
        set_err "未知命令 " & $cmd;
        show_help;
    }
}

list top_args;
var fc_start = 0;
var fc_open = 0;
var fc_close = 0;
var fc_name = 0;

func is_builtin_cmd_name(name) {
    return $name == "simplify" or $name == "expand" or $name == "diff" or $name == "integrate" or $name == "lsolve" or $name == "积分" or $name == "subst" or $name == "eval" or $name == "gcd" or $name == "lcm" or $name == "series" or $name == "limit" or $name == "solve" or $name == "csolve" or $name == "complex" or $name == "factor" or $name == "isprime" or $name == "perm" or $name == "comb" or $name == "powmod" or $name == "ifactor" or $name == "texpand" or $name == "tlinear" or $name == "tcollect" or $name == "sin2cos" or $name == "cos2sin" or $name == "halftan" or $name == "trigsin" or $name == "trigcos" or $name == "trigtan" or $name == "collect" or $name == "purge" or $name == "最大公因式" or $name == "最小公倍式" or $name == "apart" or $name == "部分分式" or $name == "unlimit" or $name == "help" or $name == "化简" or $name == "展开" or $name == "求导" or $name == "代入" or $name == "求值" or $name == "求解" or $name == "因式分解" or $name == "帮助" or $name == "pow2exp";
}

func is_cmd_name(name) {
    return is_builtin_cmd_name($name) or fn_lookup($name) > 0;
}

func skip_spaces(s, i) {
    local j = $i;
    until j > length($s) or is_space($s[j]) == false {
        j++;
    }
    return j;
}

func find_command_at(s, from) {
    local i = $from;
    until i > length($s) {
        local c = $s[i];
        if is_alpha_char(c) or c == "_" {
            local start = i;
            local scanning = true;
            until scanning == false or i > length($s) {
                local ch = $s[i];
                if is_ident_char(ch) {
                    i++;
                } else {
                    scanning = false;
                }
            }
            local name = norm_ident(substr($s, start, i - 1));
            if is_cmd_name(name) {
                local j = skip_spaces($s, i);
                if j <= length($s) and $s[j] == "(" {
                    fc_start = start;
                    fc_open = j;
                    fc_name = name;
                    return start;
                }
            }
        } else {
            i++;
        }
    }
    return 0;
}

func contains_command_call(s) {
    return find_command_at($s, 1) != 0;
}

func find_innermost_call(s) {
    local pos = 1;
    until pos > length($s) {
        local st = find_command_at($s, pos);
        if st == 0 {
            return 0;
        }
        local name = fc_name;
        local open = fc_open;
        local close = find_close($s, open);
        if close == 0 {
            set_err "括号不匹配";
            return 0;
        }
        local inner = substr($s, open + 1, close - 1);
        if contains_command_call(inner) == false {
            fc_start = st;
            fc_open = open;
            fc_close = close;
            fc_name = name;
            return st;
        }
        pos = st + 1;
    }
    return 0;
}

proc nested_command_node name, argstr {
    split_args $argstr;
    if err != "" {
        nested_command_node = 0;
    } elif fn_lookup($name) > 0 {
        fn_apply_text $name, $argstr;
        if err == "" {
            nested_command_node = cmd_simplify_node(fn_call_text);
        } else { nested_command_node = 0; }
    } elif $name == "simplify" or $name == "化简" {
        if arg_count != 1 {
            set_err "simplify 需要 1 个参数";
            nested_command_node = 0;
        } else {
            nested_command_node = cmd_simplify_node(args[1]);
        }
    } elif $name == "expand" or $name == "展开" {
        if arg_count != 1 {
            set_err "expand 需要 1 个参数";
            nested_command_node = 0;
        } else {
            nested_command_node = cmd_expand_node(args[1]);
        }
    } elif $name == "pow2exp" {
        nested_command_node = cmd_pow2exp_node();
    } elif $name == "diff" or $name == "求导" {
        nested_command_node = cmd_diff_node();
    } elif $name == "lsolve" {
        nested_command_node = cmd_lsolve_node();
    } elif $name == "subst" or $name == "代入" {
        nested_command_node = cmd_subst_node();
    } elif $name == "gcd" or $name == "最大公因式" {
        nested_command_node = cmd_gcd_node();
    } elif $name == "lcm" or $name == "最小公倍式" {
        nested_command_node = cmd_lcm_node();
    } elif $name == "complex" {
        nested_command_node = cmd_complex_node();
    } elif $name == "csolve" {
        if arg_count < 1 or arg_count > 2 {
            set_err "csolve 需要 1 或 2 个参数";
            nested_command_node = 0;
        } else {
            local etext = args[1];
            local vtext = "";
            if arg_count == 2 { vtext = args[2]; }
            csolve_build_node etext, vtext;
            if err == "" { nested_command_node = csolve_build_node; }
            else { nested_command_node = 0; }
        }
    } elif $name == "solve" or $name == "求解" {
        if arg_count < 1 or arg_count > 3 {
            set_err "solve 需要 1 到 3 个参数";
            nested_command_node = 0;
        } else {
            local etext = args[1];
            local vtext = "";
            local allflag = 0;
            if arg_count >= 2 { vtext = args[2]; }
            if arg_count == 3 {
                if norm_ident(trim(args[3])) == "all" {
                    allflag = 1;
                } else {
                    set_err "solve 第三个参数应为 all";
                }
            }
            if err == "" {
                solve_build_node etext, vtext, allflag;
                nested_command_node = solve_build_node;
            } else {
                nested_command_node = 0;
            }
        }
    } elif $name == "factor" or $name == "因式分解" {
        if arg_count < 1 or arg_count > 2 {
            set_err "因式分解需要 1 或 2 个参数";
            nested_command_node = 0;
        } else {
            local etext = args[1];
            local vtext = "";
            if arg_count == 2 { vtext = args[2]; }
            factor_build_node etext, vtext;
            nested_command_node = factor_build_node;
        }
    } elif $name == "isprime" {
        nested_command_node = cmd_number_node(0, 1);
    } elif $name == "perm" {
        nested_command_node = cmd_number_node(1, 2);
    } elif $name == "comb" {
        nested_command_node = cmd_number_node(2, 2);
    } elif $name == "powmod" {
        nested_command_node = cmd_number_node(3, 3);
    } elif $name == "ifactor" {
        nested_command_node = cmd_number_node(4, 1);
    } elif $name == "texpand" {
        nested_command_node = cmd_trigtrans_node(1);
    } elif $name == "tlinear" {
        nested_command_node = cmd_trigtrans_node(2);
    } elif $name == "sin2cos" {
        nested_command_node = cmd_trigtrans_node(3);
    } elif $name == "cos2sin" {
        nested_command_node = cmd_trigtrans_node(4);
    } elif $name == "halftan" {
        nested_command_node = cmd_trigtrans_node(5);
    } elif $name == "tcollect" {
        nested_command_node = cmd_trigtrans_node(6);
    } elif $name == "trigcos" {
        nested_command_node = cmd_trigtrans_node(7);
    } elif $name == "trigsin" {
        nested_command_node = cmd_trigtrans_node(8);
    } elif $name == "trigtan" {
        nested_command_node = cmd_trigtrans_node(9);
    } elif $name == "collect" {
        nested_command_node = cmd_collect_node();
    } elif $name == "eval" or $name == "求值" {
        nested_command_node = cmd_eval_node();
    } elif $name == "series" {
        if arg_count != 3 {
            set_err "series 需要 3 个参数";
            nested_command_node = 0;
        } else {
            nested_command_node = series_build_node(args[1], args[2], args[3]);
            if err != "" { nested_command_node = 0; }
        }
    } elif $name == "limit" {
        if arg_count != 3 {
            set_err "limit 需要 3 个参数";
            nested_command_node = 0;
        } else {
            nested_command_node = limit_build_node(args[1], args[2], args[3]);
            if err != "" { nested_command_node = 0; }
        }
    } elif $name == "purge" {
        if arg_count != 1 {
            set_err "purge 需要 1 个参数";
            nested_command_node = 0;
        } else {
            local nm = norm_ident(trim(args[1]));
            if is_simple_ident(nm) == false {
                set_err "purge 的变量无效";
                nested_command_node = 0;
            } else {
                def_purge nm;
                if purged_found == false {
                    nested_command_node = mk_nil;
                } else {
                    parse_text purged_value;
                    if parse_ok == false {
                        nested_command_node = 0;
                    } else {
                        nested_command_node = parse_root;
                    }
                }
            }
        }
    } elif $name == "apart" or $name == "部分分式" {
        if arg_count < 1 or arg_count > 2 {
            set_err "apart 需要 1 或 2 个参数";
            nested_command_node = 0;
        } else {
            local vtext = "";
            if arg_count == 2 {
                vtext = args[2];
            }
            apart_prepare args[1], vtext;
            if err != "" {
                nested_command_node = 0;
            } elif apart_state == 0 {
                nested_command_node = apart_node;
            } elif apart_state == 1 {
                nested_command_node = apart_root;
            } else {
                nested_command_node = 0;
            }
        }
    } elif $name == "help" or $name == "帮助" {
        set_err "help 不能嵌套";
        nested_command_node = 0;
    } else {
        dispatch_function $name;
        if err != "" {
            nested_command_node = 0;
        } else {
            local bad = false;
            if length(cas_result) >= 3 and substr(cas_result, 1, 3) == "错误：" { bad = true; }
            if bad or cas_result == "" {
                nested_command_node = 0;
            } else {
                parse_text cas_result;
                if parse_ok == false { nested_command_node = 0; }
                else { nested_command_node = parse_root; }
            }
        }
    }
}

list exp_end_stk;
var rc_raw_input = "";

proc expand_nested_text s {
    local saved_fn_depth = fn_depth;
    delete exp_end_stk;
    local work = $s;
    local all_done = false;
    local guard = 0;
    until all_done or guard >= 256 or err != "" {
        local st = find_innermost_call(work);
        if st == 0 {
            all_done = true;
        } else {
            until length(exp_end_stk) == 0 or st <= exp_end_stk[length(exp_end_stk)] {
                delete exp_end_stk[length(exp_end_stk)];
                if fn_depth > saved_fn_depth { fn_depth--; }
            }
            local name = fc_name;
            local open = fc_open;
            local close = fc_close;
            local inner = substr(work, open + 1, close - 1);
            local rep = "";
            local rep_ok = false;
            local is_user_fn = fn_lookup(name) > 0;
            if is_user_fn {
                if fn_depth >= 64 {
                    set_err "函数递归过深";
                    all_done = true;
                } else {
                    fn_apply_text name, inner;
                    if err == "" {
                        rep = fn_call_text;
                        rep_ok = true;
                    } else {
                        all_done = true;
                    }
                }
            } else {
                nested_command_node name, inner;
                local node = nested_command_node;
                if err != "" or node == 0 {
                    all_done = true;
                } else {
                    local seq = length(bind_name) + 1;
                    local ph = "__c" & seq;
                    until bind_lookup(ph) == 0 and find_sub(norm_ident(rc_raw_input), ph) == 0 and find_sub(norm_ident(work), ph) == 0 {
                        seq++;
                        ph = "__c" & seq;
                    }
                    bind_add ph, node;
                    rep = ph;
                    rep_ok = true;
                }
            }
            if rep_ok {
                local old_span = close - st + 1;
                local new_len = length(work) - old_span + length(rep);
                if new_len > 4096 {
                    set_err "表达式过大";
                    all_done = true;
                } else {
                    local delta = length(rep) - old_span;
                    local si = 1;
                    until si > length(exp_end_stk) {
                        exp_end_stk[si] = exp_end_stk[si] + delta;
                        si++;
                    }
                    work = substr(work, 1, st - 1) & rep & substr(work, close + 1, length(work));
                    if is_user_fn {
                        add (st + length(rep) - 1) to exp_end_stk;
                        fn_depth++;
                    }
                    guard++;
                }
            }
        }
    }
    fn_depth = saved_fn_depth;
    delete exp_end_stk;
    if err == "" and all_done == false {
        set_err "嵌套过深";
    }
    if err == "" {
        expand_nested_text = work;
    } else {
        expand_nested_text = "";
    }
}

func is_reserved_ident(n) {
    return is_builtin_cmd_name($n) or $n == "sin" or $n == "cos" or $n == "tan" or $n == "csc" or $n == "sec" or $n == "cot" or $n == "exp" or $n == "ln" or $n == "log" or $n == "sqrt" or $n == "abs" or $n == "asin" or $n == "acos" or $n == "atan" or $n == "arctan" or $n == "sgn" or $n == "re" or $n == "im" or $n == "conj" or $n == "arg" or $n == "makelist" or $n == "cross" or $n == "dot" or $n == "transpose" or $n == "det" or $n == "mod" or $n == "length" or $n == "unitv" or $n == "approx" or $n == "purge" or $n == "sum" or $n == "prod" or $n == "cat" or $n == "hold" or $n == "nil" or $n == "pi" or $n == "e" or $n == "i" or $n == "oo" or $n == "inf" or $n == "infinity" or $n == "undef" or $n == "true" or $n == "false" or $n == "help";
}

func fn_lookup(n) {
    local i = 1;
    until i > length(fn_name) {
        if fn_name[i] == $n { return i; }
        i++;
    }
    return 0;
}

proc fn_set n, params, body {
    local i = 1;
    until i > length(fn_name) or fn_name[i] == $n {
        i++;
    }
    if i <= length(fn_name) {
        fn_params[i] = $params;
        fn_body[i] = $body;
    } else {
        add $n to fn_name;
        add $params to fn_params;
        add $body to fn_body;
    }
}

proc fn_purge n {
    local i = 1;
    until i > length(fn_name) {
        if fn_name[i] == $n {
            delete fn_name[i];
            delete fn_params[i];
            delete fn_body[i];
            i = length(fn_name) + 1;
        } else { i++; }
    }
}

var fn_def_name = "0";
var fn_def_params = "0";
var fn_def_ok = false;
var fn_def_err = false;

proc fn_parse_lhs lhs {
    fn_def_ok = false;
    fn_def_err = false;
    local s = trim($lhs);
    local po = find_char(s, "(");
    if po > 0 {
        local pc = find_close(s, po);
        if pc == length(s) {
            local nm = norm_ident(trim(substr(s, 1, po - 1)));
            local ps = trim(substr(s, po + 1, pc - 1));
            if is_simple_ident(nm) {
                if is_reserved_ident(nm) {
                    set_err "定义格式错误";
                    fn_def_err = true;
                } else {
                    local good = true;
                    local saw_bad = false;
                    local ptxt = "";
                    if ps != "" {
                        split_args ps;
                        if err != "" {
                            saw_bad = true;
                            good = false;
                        } else {
                            local i = 1;
                            until i > arg_count or good == false {
                                local raw_p = trim(args[i]);
                                if is_simple_ident(raw_p) == false {
                                    good = false;
                                } else {
                                    local np = norm_ident(raw_p);
                                    if is_reserved_ident(np) and np != "i" {
                                        saw_bad = true;
                                        good = false;
                                    } elif ptxt != "" and find_sub("," & ptxt & ",", "," & np & ",") > 0 {
                                        saw_bad = true;
                                        good = false;
                                    } else {
                                        if ptxt != "" { ptxt &= ","; }
                                        ptxt &= np;
                                    }
                                }
                                i++;
                            }
                        }
                    }
                    if good {
                        fn_def_name = nm;
                        fn_def_params = ptxt;
                        fn_def_ok = true;
                    } elif saw_bad {
                        set_err "定义格式错误";
                        fn_def_err = true;
                    }
                }
            }
        }
    }
}

var fn_call_text = "0";
var fn_depth = 0;
list fn_pnames;
list fn_avals;
list fn_joined;

proc fn_apply_text name, argstr {
    fn_call_text = "";
    local id = fn_lookup($name);
    if id == 0 {
        set_err "未知函数 " & $name;
    } elif fn_depth >= 64 {
        set_err "函数递归过深";
    } else {
        delete fn_pnames;
        delete fn_avals;
        delete fn_joined;
        local params = fn_params[id];
        if params != "" {
            split_args params;
            local i = 1;
            until i > arg_count {
                add args[i] to fn_pnames;
                i++;
            }
        }
        if $argstr == "" { arg_count = 0; }
        else { split_args $argstr; }
        if err != "" { return 0; }
        local nargs = arg_count;
        local i = 1;
        until i > nargs {
            add args[i] to fn_avals;
            i++;
        }
        if nargs != length(fn_pnames) {
            set_err "函数参数个数不匹配";
        } else {
            # Single-pass lexical token parallel substitution (zero placeholder capture).
            local body = fn_body[id];
            local out = "";
            local pos = 1;
            local blen = length(body);
            until pos > blen or err != "" {
                local c = body[pos];
                if is_alpha_char(c) or c == "_" {
                    local st = pos;
                    until pos > blen or not is_ident_char(body[pos]) {
                        pos++;
                    }
                    local tok = substr(body, st, pos - 1);
                    local ntok = norm_ident(tok);
                    local matched = 0;
                    local k = 1;
                    until k > nargs or matched > 0 {
                        if ntok == fn_pnames[k] {
                            matched = k;
                        } else {
                            k++;
                        }
                    }
                    if matched > 0 {
                        local val = fn_avals[matched];
                        if val == "" { val = "0"; }
                        out &= "(" & val & ")";
                    } else {
                        out &= tok;
                    }
                } elif is_digit_char(c) {
                    local st = pos;
                    local dot = false;
                    until pos > blen or (not is_digit_char(body[pos]) and (body[pos] != "." or dot)) {
                        if body[pos] == "." { dot = true; }
                        pos++;
                    }
                    if pos <= blen and (body[pos] == "e" or body[pos] == "E") {
                        local ej = pos + 1;
                        if ej <= blen and (body[ej] == "+" or body[ej] == "-") { ej++; }
                        local ed = 0;
                        until ej > blen or not is_digit_char(body[ej]) {
                            ed++;
                            ej++;
                        }
                        if ed > 0 { pos = ej; }
                    }
                    out &= substr(body, st, pos - 1);
                } else {
                    out &= c;
                    pos++;
                }
                if length(out) > 4096 {
                    set_err "表达式过大";
                }
            }
            if err == "" {
                out = apply_defs_scoped(out, "");
                if err == "" and length(out) > 4096 {
                    set_err "表达式过大";
                }
                if err == "" {
                    fn_call_text = out;
                }
            }
        }
    }
}

proc fn_apply_args name {
    local atxt = "";
    local i = 1;
    until i > arg_count {
        if atxt != "" { atxt &= ","; }
        atxt &= args[i];
        i++;
    }
    fn_apply_text $name, atxt;
}

proc do_user_fn_args cmd {
    if fn_depth >= 64 {
        set_err "函数递归过深";
    } else {
        fn_depth++;
        fn_apply_args $cmd;
        if err == "" {
            expand_nested_text fn_call_text;
            if err == "" { do_simplify expand_nested_text; }
        }
        if fn_depth > 0 { fn_depth--; }
    }
}

func def_lookup(n) {
    local i = 1;
    until i > length(def_name) {
        if def_name[i] == $n { return def_text[i]; }
        i++;
    }
    return 0;
}

proc def_set n, t {
    local i = 1;
    until i > length(def_name) or def_name[i] == $n {
        i++;
    }
    if i <= length(def_name) {
        def_text[i] = $t;
    } else {
        add $n to def_name;
        add $t to def_text;
    }
}

var purged_value = "0";
var purged_found = false;

proc def_purge n {
    fn_purge $n;
    purged_value = "0";
    purged_found = false;
    local i = 1;
    until i > length(def_name) {
        if def_name[i] == $n {
            purged_value = def_text[i];
            purged_found = true;
            delete def_name[i];
            delete def_text[i];
            i = length(def_name) + 1;
        } else {
            i++;
        }
    }
}

func replace_ident(s, name, repl) {
    local out = "";
    local i = 1;
    local nl = length($name);
    until i > length($s) {
        local hit = false;
        if i + nl - 1 <= length($s) and substr($s, i, i + nl - 1) == $name {
            local before_ok = true;
            local after_ok = true;
            if i > 1 and is_ident_char($s[i - 1]) { before_ok = false; }
            if i + nl <= length($s) and is_ident_char($s[i + nl]) { after_ok = false; }
            if before_ok and after_ok { hit = true; }
        }
        if hit {
            out &= $repl;
            i += nl;
        } else {
            out &= $s[i];
            i++;
        }
    }
    return out;
}

list ad_args;
list ad_stk_txt;
list ad_stk_skip;
list ad_stk_mode;

proc split_args_to_ad inner {
    delete ad_args;
    if is_blank(trim($inner)) {
        return 0;
    }
    local st = "";
    local start = 1;
    local i = 1;
    until i > length($inner) + 1 {
        local at_end = false;
        if i > length($inner) {
            at_end = true;
        } else {
            local c = $inner[i];
            if c == "(" { st &= ")"; }
            elif c == "[" { st &= "]"; }
            elif c == "{" { st &= "}"; }
            elif c == ")" or c == "]" or c == "}" {
                if length(st) > 0 and c == st[length(st)] {
                    st = substr(st, 1, length(st) - 1);
                }
            } elif c == "," and length(st) == 0 {
                at_end = true;
            }
        }
        if at_end {
            add trim(substr($inner, start, i - 1)) to ad_args;
            start = i + 1;
        }
        i++;
    }
}

func is_binding_cmd(nm) {
    return $nm == "diff" or $nm == "求导" or $nm == "integrate" or $nm == "积分" or $nm == "limit" or $nm == "series" or $nm == "solve" or $nm == "求解" or $nm == "csolve" or $nm == "factor" or $nm == "因式分解" or $nm == "apart" or $nm == "部分分式" or $nm == "collect" or $nm == "makelist" or $nm == "sum" or $nm == "prod" or $nm == "subst" or $nm == "代入" or $nm == "eval" or $nm == "求值";
}

func skip_csv_has(csv, nm) {
    if $csv == "" { return false; }
    return find_sub("," & $csv & ",", "," & $nm & ",") > 0;
}

func merge_skip_csv(a, b) {
    if $a == "" { return $b; }
    if $b == "" { return $a; }
    return $a & "," & $b;
}

func extract_bvars_from_ad(nm) {
    local bv = "";
    local nac = length(ad_args);
    if nac < 2 { return ""; }
    if $nm == "subst" or $nm == "代入" or $nm == "eval" or $nm == "求值" {
        local ai = 2;
        until ai > nac {
            local eq = find_top_eq(ad_args[ai]);
            if eq > 1 {
                local vn = trim(substr(ad_args[ai], 1, eq - 1));
                if is_simple_ident(vn) {
                    bv = merge_skip_csv(bv, norm_ident(vn));
                }
            }
            ai++;
        }
        return bv;
    }
    local a2 = trim(ad_args[2]);
    if $nm == "solve" or $nm == "求解" or $nm == "csolve" {
        local alen = length(a2);
        if alen >= 2 and ((a2[1] == "{" and a2[alen] == "}") or (a2[1] == "[" and a2[alen] == "]")) {
            local vs = substr(a2, 2, alen - 1);
            local vst = 1;
            local vi = 1;
            until vi > length(vs) + 1 {
                if vi > length(vs) or vs[vi] == "," {
                    local part = trim(substr(vs, vst, vi - 1));
                    if is_simple_ident(part) {
                        bv = merge_skip_csv(bv, norm_ident(part));
                    }
                    vst = vi + 1;
                }
                vi++;
            }
            return bv;
        }
        if is_simple_ident(a2) { return norm_ident(a2); }
        return "";
    }
    local eq = find_top_eq(a2);
    if eq > 1 {
        local vn = trim(substr(a2, 1, eq - 1));
        if is_simple_ident(vn) { return norm_ident(vn); }
        return "";
    }
    if is_simple_ident(a2) { return norm_ident(a2); }
    return "";
}

func apply_defs_scoped(s, base_skip) {
    if length(def_name) == 0 { return $s; }
    delete ad_stk_txt;
    delete ad_stk_skip;
    delete ad_stk_mode;
    add $s to ad_stk_txt;
    add $base_skip to ad_stk_skip;
    add 0 to ad_stk_mode;
    local out = "";
    until length(ad_stk_txt) == 0 or err != "" {
        local top = length(ad_stk_txt);
        local cur_t = ad_stk_txt[top];
        local cur_skip = ad_stk_skip[top];
        local cur_mode = ad_stk_mode[top];
        delete ad_stk_txt[top];
        delete ad_stk_skip[top];
        delete ad_stk_mode[top];
        if cur_mode == 1 {
            out &= cur_t;
            if length(out) > 4096 { set_err "表达式过大"; }
        } else {
            local i = 1;
            local tlen = length(cur_t);
            local broke = false;
            until i > tlen or broke or err != "" {
                local c = cur_t[i];
                if is_alpha_char(c) or c == "_" {
                    local st = i;
                    until i > tlen or not is_ident_char(cur_t[i]) {
                        i++;
                    }
                    local tok = substr(cur_t, st, i - 1);
                    local nm = norm_ident(tok);
                    local j = skip_spaces(cur_t, i);
                    if j <= tlen and cur_t[j] == "(" and (nm == "hold" or nm == "purge") {
                        local cl = find_close(cur_t, j);
                        if cl > 0 {
                            out &= substr(cur_t, st, cl);
                            i = cl + 1;
                        } else {
                            out &= tok;
                        }
                    } elif j <= tlen and cur_t[j] == "(" and is_binding_cmd(nm) {
                        local cl = find_close(cur_t, j);
                        if cl > 0 {
                            out &= substr(cur_t, st, j);
                            local inner = substr(cur_t, j + 1, cl - 1);
                            local rest = substr(cur_t, cl + 1, tlen);
                            split_args_to_ad inner;
                            local bvars = extract_bvars_from_ad(nm);
                            local new_skip = merge_skip_csv(cur_skip, bvars);
                            local nac = length(ad_args);
                            if rest != "" {
                                add rest to ad_stk_txt;
                                add cur_skip to ad_stk_skip;
                                add 0 to ad_stk_mode;
                            }
                            add ")" to ad_stk_txt;
                            add "" to ad_stk_skip;
                            add 1 to ad_stk_mode;
                            local ai = nac;
                            until ai < 1 {
                                local arg_s = ad_args[ai];
                                if ai == 1 {
                                    add arg_s to ad_stk_txt;
                                    add new_skip to ad_stk_skip;
                                    add 0 to ad_stk_mode;
                                } elif ai == 2 and nm != "subst" and nm != "代入" and nm != "eval" and nm != "求值" {
                                    local eq2 = find_top_eq(arg_s);
                                    if eq2 > 0 {
                                        add substr(arg_s, eq2 + 1, length(arg_s)) to ad_stk_txt;
                                        add cur_skip to ad_stk_skip;
                                        add 0 to ad_stk_mode;
                                        add substr(arg_s, 1, eq2) to ad_stk_txt;
                                        add "" to ad_stk_skip;
                                        add 1 to ad_stk_mode;
                                    } else {
                                        add arg_s to ad_stk_txt;
                                        add "" to ad_stk_skip;
                                        add 1 to ad_stk_mode;
                                    }
                                } elif (nm == "subst" or nm == "代入" or nm == "eval" or nm == "求值") and find_top_eq(arg_s) > 0 {
                                    local eq2 = find_top_eq(arg_s);
                                    add substr(arg_s, eq2 + 1, length(arg_s)) to ad_stk_txt;
                                    add cur_skip to ad_stk_skip;
                                    add 0 to ad_stk_mode;
                                    add substr(arg_s, 1, eq2) to ad_stk_txt;
                                    add "" to ad_stk_skip;
                                    add 1 to ad_stk_mode;
                                } else {
                                    add arg_s to ad_stk_txt;
                                    add cur_skip to ad_stk_skip;
                                    add 0 to ad_stk_mode;
                                }
                                if ai > 1 {
                                    add ", " to ad_stk_txt;
                                    add "" to ad_stk_skip;
                                    add 1 to ad_stk_mode;
                                }
                                ai--;
                            }
                            broke = true;
                        } else {
                            out &= tok;
                        }
                    } else {
                        local dv = 0;
                        if not skip_csv_has(cur_skip, nm) and fn_lookup(nm) == 0 {
                            dv = def_lookup(nm);
                        }
                        if dv != 0 {
                            out &= "(" & dv & ")";
                        } else {
                            out &= tok;
                        }
                    }
                } elif is_digit_char(c) {
                    local st = i;
                    local dot = false;
                    until i > tlen or (not is_digit_char(cur_t[i]) and (cur_t[i] != "." or dot)) {
                        if cur_t[i] == "." { dot = true; }
                        i++;
                    }
                    if i <= tlen and (cur_t[i] == "e" or cur_t[i] == "E") {
                        local ej = i + 1;
                        if ej <= tlen and (cur_t[ej] == "+" or cur_t[ej] == "-") { ej++; }
                        local ed = 0;
                        until ej > tlen or not is_digit_char(cur_t[ej]) {
                            ed++;
                            ej++;
                        }
                        if ed > 0 { i = ej; }
                    }
                    out &= substr(cur_t, st, i - 1);
                } else {
                    out &= c;
                    i++;
                }
                if length(out) > 4096 {
                    set_err "表达式过大";
                }
            }
        }
    }
    delete ad_stk_txt;
    delete ad_stk_skip;
    delete ad_stk_mode;
    if err != "" { return ""; }
    return out;
}

func apply_defs(s) {
    return apply_defs_scoped($s, "");
}

func find_top_assign(s) {
    local st = "";
    local i = 1;
    until i > length($s) {
        local c = $s[i];
        if c == "(" { st &= ")"; }
        elif c == "[" { st &= "]"; }
        elif c == "{" { st &= "}"; }
        elif c == ")" or c == "]" or c == "}" {
            if length(st) > 0 and c == st[length(st)] {
                st = substr(st, 1, length(st) - 1);
            } else {
                return 0;
            }
        } elif c == "=" and length(st) == 0 {
            local prev = "";
            local next = "";
            if i > 1 { prev = $s[i - 1]; }
            if i < length($s) { next = $s[i + 1]; }
            if prev != "=" and prev != "<" and prev != ">" and prev != "!" and next != "=" {
                return i;
            }
        }
        i++;
    }
    return 0;
}

func is_simple_ident(s) {
    if length($s) == 0 { return false; }
    if not (is_alpha_char($s[1]) or $s[1] == "_") { return false; }
    local i = 2;
    until i > length($s) {
        if not is_ident_char($s[i]) { return false; }
        i++;
    }
    return true;
}

func hold_inner(s) {
    local t = trim($s);
    if length(t) >= 6 and substr(t, 1, 5) == "hold(" {
        local close = find_close(t, 5);
        if close != 0 and close == length(t) {
            return trim(substr(t, 6, close - 1));
        }
    }
    return 0;
}

func check_balanced_text(s) {
    local st = "";
    local i = 1;
    until i > length($s) {
        local c = $s[i];
        if c == "(" { st &= ")"; }
        elif c == "[" { st &= "]"; }
        elif c == "{" { st &= "}"; }
        elif c == ")" or c == "]" or c == "}" {
            if length(st) == 0 or c != st[length(st)] {
                set_err "括号不匹配";
                return false;
            }
            st = substr(st, 1, length(st) - 1);
        }
        i++;
    }
    if length(st) > 0 {
        set_err "括号或函数未闭合";
        return false;
    }
    return true;
}

func is_parse_multi_fn(nm) {
    return $nm == "makelist" or $nm == "sum" or $nm == "prod" or $nm == "dot" or $nm == "cross" or $nm == "cat" or $nm == "mod";
}

func text_uses_ident_except(txt, params_csv, skip_csv) {
    if $params_csv == "" { return false; }
    local i = 1;
    local n = length($txt);
    until i > n {
        local c = $txt[i];
        if is_alpha_char(c) or c == "_" {
            local st = i;
            until i > n or not is_ident_char($txt[i]) {
                i++;
            }
            local nm = norm_ident(substr($txt, st, i - 1));
            if skip_csv_has($params_csv, nm) and not skip_csv_has($skip_csv, nm) {
                return true;
            }
        } else {
            i++;
        }
    }
    return false;
}

func fn_rhs_needs_defer(rhs, fname, params_csv) {
    local i = 1;
    local n = length($rhs);
    until i > n {
        local c = $rhs[i];
        if is_alpha_char(c) or c == "_" {
            local st = i;
            until i > n or not is_ident_char($rhs[i]) {
                i++;
            }
            local nm = norm_ident(substr($rhs, st, i - 1));
            local j = skip_spaces($rhs, i);
            if j <= n and $rhs[j] == "(" {
                local cl = find_close($rhs, j);
                if cl == 0 { return false; }
                local inner = substr($rhs, j + 1, cl - 1);
                if is_builtin_cmd_name(nm) or is_parse_multi_fn(nm) {
                    if nm == "hold" or nm == "purge" {
                        return true;
                    }
                    split_args_to_ad inner;
                    local bvars = extract_bvars_from_ad(nm);
                    local nac = length(ad_args);
                    local ai = 1;
                    until ai > nac {
                        if ai == 1 {
                            if text_uses_ident_except(ad_args[1], $params_csv, bvars) {
                                return true;
                            }
                        } elif ai == 2 and is_binding_cmd(nm) and nm != "subst" and nm != "代入" and nm != "eval" and nm != "求值" {
                            local eq2 = find_top_eq(ad_args[2]);
                            if eq2 > 0 {
                                if text_uses_ident_except(substr(ad_args[2], eq2 + 1, length(ad_args[2])), $params_csv, "") {
                                    return true;
                                }
                            }
                        } else {
                            if text_uses_ident_except(ad_args[ai], $params_csv, "") {
                                return true;
                            }
                        }
                        ai++;
                    }
                    i = cl + 1;
                } elif func_kind(nm) < 0 and nm != "complex" and nm != "re" and nm != "im" and nm != "conj" and nm != "arg" and nm != "approx" and nm != "length" and nm != "unitv" and nm != "transpose" and nm != "det" {
                    if fn_lookup(nm) == 0 or nm == $fname {
                        return true;
                    }
                }
            }
        } else {
            i++;
        }
    }
    return false;
}

# If s is exactly approx(integrate(...)), return the argument text of the
# inner integrate call; otherwise return 0.  This keeps the public spelling
# `approx(integrate(f, x, a, b))` while bypassing the symbolic expander.
func approx_integral_inner(s) {
    local t = trim($s);
    local open = find_char(t, "(");
    if open == 0 { return 0; }
    if norm_ident(trim(substr(t, 1, open - 1))) != "approx" { return 0; }
    local close = find_close(t, open);
    if close == 0 or close != length(t) { return 0; }
    local inner = trim(substr(t, open + 1, close - 1));
    local iopen = find_char(inner, "(");
    if iopen == 0 { return 0; }
    if norm_ident(trim(substr(inner, 1, iopen - 1))) != "integrate" { return 0; }
    local iclose = find_close(inner, iopen);
    if iclose == 0 or iclose != length(inner) { return 0; }
    return substr(inner, iopen + 1, iclose - 1);
}

nowarp proc run_command s {
    local my_epoch = cas_epoch;
    err = "";
    cas_result = "";
    cas_help = false;
    cas_empty = false;
    integ_depth = 0;
    fn_depth = 0;
    df_soft_unsolved = false;
    soft_unsolved_sum = false;
    reset_nodes;
    poly_reset;
    solve_reset;
    bp_reset;
    ng_reset;
    ctb_depth = 0;
    env_clear;
    bind_clear;
    local raw_input = trim($s);
    rc_raw_input = raw_input;
    local input = raw_input;
    local assign_at = find_top_assign(input);
    local assign_ok = false;
    local lhs = "";
    local rhs = "";
    local fn_ok = false;
    if assign_at > 0 {
        lhs = trim(substr(input, 1, assign_at - 1));
        rhs = trim(substr(input, assign_at + 1, length(input)));
        if is_simple_ident(lhs) and rhs != "" and substr(rhs, 1, 1) != "=" {
            if is_reserved_ident(norm_ident(lhs)) {
                set_err "定义格式错误";
                fn_ok = true;
            } else {
                assign_ok = true;
            }
        }
        if fn_ok == false and rhs != "" and substr(rhs, 1, 1) != "=" {
            fn_parse_lhs lhs;
            if fn_def_err {
                fn_ok = true;
            } elif fn_def_ok {
                local bcnt = 0;
                if fn_def_params != "" {
                    split_args fn_def_params;
                    local bi = 1;
                    until bi > arg_count {
                        bound_push args[bi];
                        bcnt++;
                        bi++;
                    }
                }
                local defer = fn_rhs_needs_defer(rhs, fn_def_name, fn_def_params);
                if defer {
                    if check_balanced_text(rhs) {
                        lex rhs;
                        if lex_ok == false {
                            cas_result = "错误：" & err;
                        } else {
                            local fb = trim(rhs);
                            fn_set fn_def_name, fn_def_params, fb;
                            cas_result = fn_def_name & "(" & fn_def_params & ") = " & fb;
                        }
                    } else {
                        cas_result = "错误：" & err;
                    }
                    fn_ok = true;
                } else {
                    parse_text rhs;
                    if parse_ok == false {
                        err = "";
                        expand_nested_text rhs;
                        if err != "" {
                            cas_result = "错误：" & err;
                            fn_ok = true;
                        } else {
                            parse_text expand_nested_text;
                            if parse_ok == false {
                                cas_result = "错误：" & err;
                                fn_ok = true;
                            } else {
                                pr_expr parse_root;
                                local fb = pr_out;
                                fn_set fn_def_name, fn_def_params, fb;
                                cas_result = fn_def_name & "(" & fn_def_params & ") = " & fb;
                                fn_ok = true;
                            }
                        }
                    } else {
                        pr_expr parse_root;
                        local fb = pr_out;
                        fn_set fn_def_name, fn_def_params, fb;
                        cas_result = fn_def_name & "(" & fn_def_params & ") = " & fb;
                        fn_ok = true;
                    }
                }
                until bcnt < 1 {
                    bound_pop;
                    bcnt--;
                }
            }
        }
    }
    if fn_ok {
        # function definition or definition error handled
    } elif assign_ok {
        local rexp = apply_defs_scoped(rhs, "");
        if err != "" {
            cas_result = "错误：" & err;
        } else {
            parse_text rexp;
            if parse_ok == false {
                cas_result = "错误：" & err;
            } else {
                pr_expr parse_root;
                def_set norm_ident(lhs), pr_out;
                cas_result = lhs & " = " & pr_out;
            }
        }
    } elif length(input) > MAX_INPUT {
        set_err "输入过长";
    } elif is_blank(input) {
        show_help;
    } else {
        local hi = hold_inner(raw_input);
        if hi != 0 {
            cas_result = hi;
        } else {
        local is_top_sum_prod = false;
        local ro = find_char(raw_input, "(");
        if ro > 1 {
            local rc = find_close(raw_input, ro);
            if rc == length(raw_input) {
                local rcmd = norm_ident(trim(substr(raw_input, 1, ro - 1)));
                if rcmd == "sum" or rcmd == "prod" {
                    is_top_sum_prod = true;
                }
            }
        }
        input = apply_defs_scoped(input, "");
        local open = find_char(input, "(");
        local handled = false;
        local apint = approx_integral_inner(input);
        if apint != 0 and err == "" {
            split_args apint;
            if arg_count == 4 {
                do_approx_integral_args;
                handled = true;
            }
        }
        if err == "" and handled == false and open > 0 {
            local close = find_close(input, open);
            if close == 0 {
                set_err "括号不匹配";
                handled = true;
            } else {
                local tail = trim(substr(input, close + 1, length(input)));
                if tail == "" {
                    local cmd = norm_ident(trim(substr(input, 1, open - 1)));
                    if is_cmd_name(cmd) {
                        split_args substr(input, open + 1, close - 1);
                        if err == "" {
                            local top_count = arg_count;
                            delete top_args;
                            local ti = 1;
                            until ti > top_count {
                                add args[ti] to top_args;
                                ti++;
                            }
                            ti = 1;
                            until ti > top_count or err != "" {
                                expand_nested_text top_args[ti];
                                if err == "" {
                                    top_args[ti] = expand_nested_text;
                                }
                                ti++;
                            }
                            if err == "" {
                                delete args;
                                arg_count = 0;
                                ti = 1;
                                until ti > top_count {
                                    add top_args[ti] to args;
                                    arg_count++;
                                    ti++;
                                }
                                dispatch_function cmd;
                                if (cmd == "integrate" or cmd == "积分") and df_soft_unsolved and err == "integrate 暂不支持该表达式" {
                                    err = "";
                                    cas_result = raw_input;
                                }
                            }
                        }
                        handled = true;
                    }
                }
            }
        }
        if err == "" and handled == false {
            if norm_ident(input) == "help" {
                show_help;
            } else {
                expand_nested_text input;
                if err == "" {
                    do_simplify expand_nested_text;
                }
                if is_top_sum_prod and soft_unsolved_sum and (err == "sum 范围必须是整数" or err == "符号求和只支持多项式") {
                    err = "";
                    cas_result = raw_input;
                }
            }
        }
        }
    }
    if my_epoch != cas_epoch {
        err = "";
        cas_result = "";
        cas_help = false;
        cas_empty = false;
        run_command = 0;
        return 0;
    }
    if err != "" {
        cas_result = "错误：" & err;
    }
    run_command = 0;
}
