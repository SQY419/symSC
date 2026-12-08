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
    local depth = 0;
    local i = $open;
    until i > length($s) {
        local c = $s[i];
        if c == "(" or c == "[" or c == "{" {
            depth++;
        } elif c == ")" or c == "]" or c == "}" {
            depth--;
            if depth == 0 {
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
        local depth = 0;
        local start = 1;
        local i = 1;
        until i > length($inner) + 1 {
            local at_end = false;
            if i > length($inner) {
                at_end = true;
            } else {
                local c = $inner[i];
                if c == "(" or c == "[" or c == "{" {
                    depth++;
                } elif c == ")" or c == "]" or c == "}" {
                    depth--;
                } elif c == "," and depth == 0 {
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
        split_args = 0;
    }
}

list help_names = ["simplify", "expand", "diff", "integrate", "lsolve", "subst", "eval", "approx", "gcd", "lcm", "series", "limit", "solve", "csolve", "complex", "factor", "isprime", "perm", "comb", "powmod", "ifactor", "texpand", "tlinear", "tcollect", "sin2cos", "cos2sin", "halftan", "trigsin", "trigcos", "trigtan", "collect", "makelist", "length", "unitv", "cross", "dot", "transpose", "det", "purge", "sum", "prod", "cat", "help", "hold", "csc", "sec", "cot", "mod", "unlimit", "pow2exp", "apart", "re", "im", "conj", "arg"];
list help_usage = ["simplify(expr)", "expand(expr)", "diff(expr[, var[, n]]) or diff(expr, var=a)", "integrate(expr[, var[, a, b]])", "lsolve([[a,b,c],...])", "subst(expr, var=value)", "eval(expr, var=value, ...)", "approx(expr)", "gcd(a, b)", "lcm(a, b)", "series(expr, x=a, n)", "limit(expr, x, a)", "solve(expr|{eqs}[, var|{vars}[, all]])", "csolve(expr[, var])", "complex(a, b)", "factor(expr[, var])", "isprime(n)", "perm(n, k)", "comb(n, k)", "powmod(a, b, m)", "ifactor(n)", "texpand(expr)", "tlinear(expr)", "tcollect(expr)", "sin2cos(expr)", "cos2sin(expr)", "halftan(expr)", "trigsin(expr)", "trigcos(expr)", "trigtan(expr)", "collect(expr, var)", "makelist(expr, var, begin, end)", "length(container)", "unitV(vector)", "cross(a, b)", "dot(a, b)", "transpose(matrix)", "det(matrix)", "purge(name)", "sum(expr|container)", "prod(expr|container)", "cat(a, b)", "help([function])", "hold(expr)", "csc(x)", "sec(x)", "cot(x)", "mod(a, b) / a%b", "unlimit()", "pow2exp(expr)", "apart(expr[, var])", "re(z)", "im(z)", "conj(z)", "arg(z)"];
list help_desc = ["Simplify: combine terms, cancel fractions, simplify trig/radicals.", "Expand brackets and polynomial products.", "Differentiate with respect to an optional variable; third argument is order, var=a evaluates at a.", "Indefinite integral with respect to an optional variable; 4 arguments give a definite integral. Rational functions use partial fractions.", "Solve an augmented linear system by Gaussian elimination.", "Substitute a variable with an expression.", "Exact evaluation with one argument; variables stay symbolic.", "Numerical approximation; big values use BigFloat. approx(integrate(...)) uses adaptive Gauss-Kronrod.", "Polynomial greatest common divisor.", "Polynomial least common multiple.", "Taylor/asymptotic expansion at a point.", "Limit at a finite point or infinity.", "Solve a factored polynomial equation (linear/quadratic/binomial radicals) or a linear system; real roots; no solution is {}.", "Solve a polynomial equation over the complex numbers (exact factors plus numeric degree 3-8 factors).", "Build a complex number a + b*i; re/im/conj/arg are one-argument functions.", "Factor a polynomial over Q; multivariate inputs use Kronecker/Zassenhaus.", "Primality test (Miller-Rabin + Pollard-Rho witness).", "Permutations P(n,k).", "Binomial coefficient C(n,k).", "Modular exponentiation a^b mod m.", "Integer factorization by Pollard-Rho; returns a product of prime powers.", "Expand trigonometric functions.", "Linearize trigonometric products.", "Collect trigonometric terms.", "Rewrite sin in terms of cos.", "Rewrite cos in terms of sin.", "Half-angle tangent substitution.", "Rewrite trigonometric functions via sin.", "Rewrite trigonometric functions via cos.", "Rewrite trigonometric functions via tan.", "Collect like terms by a variable.", "Build a list from begin to end.", "Number of elements in a container.", "Normalize a vector to unit length.", "Cross product of two 3D vectors.", "Dot product of two vectors.", "Transpose a matrix.", "Determinant of a square matrix (1x1/2x2/3x3).", "Remove a variable definition and return its value; missing names return empty.", "Sum a polynomial range (bounds may be symbolic) or a container.", "Product a range prod(expr,var,begin,end) or a container.", "Concatenate two containers.", "Show help; help(function) shows one entry.", "Return the inner expression text without simplification.", "Rewrite csc(x) as 1/sin(x).", "Rewrite sec(x) as 1/cos(x).", "Rewrite cot(x) as cos(x)/sin(x).", "Integer remainder; a%b is equivalent to mod(a,b).", "Lift node/term/order limits; returns True.", "Rewrite powers as exponentials: a^b -> e^(b*ln(a)).", "Partial fraction decomposition of a rational function over Q.", "Real part of a complex number.", "Imaginary part of a complex number.", "Complex conjugate.", "Argument (phase) of a complex number."];

func find_top_eq(s) {
    local depth = 0;
    local i = 1;
    until i > length($s) {
        local c = $s[i];
        if c == "(" or c == "[" or c == "{" {
            depth++;
        } elif c == ")" or c == "]" or c == "}" {
            depth--;
        } elif c == "=" and depth == 0 {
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
            local count = arg_count;
            local k = 1;
            until k > count or err != "" {
                solve_parse_eq args[k];
                k++;
            }
            solve_mode = 2;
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
        local count = arg_count;
        local k = 1;
        until k > count or err != "" {
            parse_text trim(args[k]);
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

proc solve_build_node etext, vtext, allflag {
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

proc do_complex_args {
    if arg_count != 2 {
        set_err "complex 需要 2 个参数";
    } else {
        parse_text args[1];
        if parse_ok == false {
            cas_result = "错误：" & err;
        } else {
            local re = parse_root;
            parse_text args[2];
            if parse_ok == false {
                cas_result = "错误：" & err;
            } else {
                local im = parse_root;
                mk_var "i";
                local iv = mk_var;
                mk_mul im, iv;
                local term = mk_mul;
                mk_add re, term;
                local z = mk_add;
                if err != "" {
                    cas_result = "错误：" & err;
                } else {
                    local cz = cx_normalize(z);
                    if err == "" and cz != 0 { z = cz; }
                    pr_expr z;
                    cas_result = pr_out;
                }
            }
        }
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

proc do_simplify text {
    simp_exact = false;
    frac_combined = false;
    surd_big = false;
    local cx_approx_done = false;
    parse_text $text;
    if parse_ok == false {
        cas_result = "错误：" & err;
    } else {
        if nd_kind[parse_root] == K.Bool or nd_kind[parse_root] == K.Nil {
            # A bare True/False/nil is already fully simplified.
            pr_expr parse_root;
            cas_result = pr_out;
        } elif has_unknown_container(parse_root) {
            pr_expr parse_root;
            cas_result = pr_out;
        } else {
        # approx() of a complex value cannot go through the scalar
        # evaluator.  Normalise the argument first, then approximate the
        # real and imaginary parts independently.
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
            # A square-base rewrite (4^e -> 2^(2e)) can expose another
            # equal-base pair; run the combiner once more.
            combine_powers rules_simplify;
            if err == "" and combine_powers != 0 { rules_simplify = combine_powers; }
            combine_fractions rules_simplify;
            if err == "" and combine_fractions != 0 { rules_simplify = combine_fractions; }
            local fr = frac_ratio_norm(rules_simplify);
            if err == "" and fr != 0 { rules_simplify = fr; }
            normalize_big_fraction rules_simplify;
            if err == "" and normalize_big_fraction != 0 { rules_simplify = normalize_big_fraction; }
        }
        if err != "" {
            cas_result = "错误：" & err;
        } else {
            if frac_combined == false {
                ng_try_cancel_fraction rules_simplify;
                if ng_try_cancel_fraction != 0 and err == "" {
                    rules_simplify ng_try_cancel_fraction;
                }
            }
            if err != "" {
                cas_result = "错误：" & err;
            } else {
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
                if err != "" {
                    cas_result = "错误：" & err;
                } else {
                    local cxr = cx_normalize(cur);
                    if err == "" and cxr != 0 { cur = cxr; }
                }
                if err != "" {
                    cas_result = "错误：" & err;
                } else {
                    pr_expr cur;
                    cas_result = pr_out;
                }
            }
        }
    }
    }
}

proc do_expand text {
    parse_text $text;
    if parse_ok == false {
        cas_result = "错误：" & err;
    } elif nd_kind[parse_root] == K.Bool or nd_kind[parse_root] == K.Nil {
        pr_expr parse_root;
        cas_result = pr_out;
    } else {
        expand_expr parse_root;
        if err != "" {
            cas_result = "错误：" & err;
        } else {
            rules_simplify expand_expr;
            if err != "" {
                cas_result = "错误：" & err;
            } else {
                local exr = cx_normalize(rules_simplify);
                if err == "" and exr != 0 { rules_simplify = exr; }
                pr_expr rules_simplify;
                cas_result = pr_out;
            }
        }
    }
}

proc do_pow2exp_args {
    if arg_count != 1 {
        set_err "pow2exp 需要 1 个参数";
    } else {
        parse_text args[1];
        if parse_ok == false {
            cas_result = "错误：" & err;
        } else {
            local r = pow2exp_rewrite(parse_root);
            if err != "" {
                cas_result = "错误：" & err;
            } elif r == 0 {
                cas_result = "错误：pow2exp 无法重写该表达式";
            } else {
                pr_expr r;
                cas_result = pr_out;
            }
        }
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

proc do_diff_args {
    if arg_count < 1 or arg_count > 3 {
        set_err "diff 需要 1 到 3 个参数";
    } else {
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
        if ok {
            parse_text args[1];
            if parse_ok == false {
                set_err "无法解析表达式";
            } else {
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
                if err != "" {
                    cas_result = "错误：" & err;
                } elif r == 0 {
                    cas_result = "错误：diff 无法求导";
                } else {
                    local cxr = cx_normalize(r);
                    if err == "" and cxr != 0 { r = cxr; }
                    pr_expr r;
                    cas_result = pr_out;
                }
            }
        }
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
    if $x != $x { return false; }
    if $x == 0 { return true; }
    return abs($x) / 10 != abs($x);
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
                sp++; add nd_b[n] to defint_scan;
                sp++; add nd_a[n] to defint_scan;
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
                sp++; add nd_a[n] to defint_scan;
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

# Reject the FTC shortcut when a sampled interior point is undefined or
# enormous.  This catches the common divergent cases such as 1/x on [-1,1]
# or tan on [0,pi] instead of silently returning an endpoint difference.
func defint_guard(f, vname, lo, hi) {
    local mid = ($lo + $hi) / 2;
    env_clear;
    env_set $vname, mid;
    err = "";
    eval_expr $f;
    local good = err == "" and defint_finite(eval_expr) and abs(eval_expr) <= 1000000000000;
    err = "";
    env_clear;
    return good;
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
                sp++; add nd_b[n] to defint_scan;
                sp++; add nd_a[n] to defint_scan;
            } elif k == K.Pow or (k >= K.Sin and k <= K.Atan) or k == K.Unknown {
                sp++; add nd_a[n] to defint_scan;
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
    env_clear;
    eval_expr an;
    local alo = eval_expr;
    local ale = err;
    err = "";
    eval_expr bn;
    local ahi = eval_expr;
    local ahe = err;
    err = "";
    if ale == "" and ahe == "" and defint_finite(alo) and defint_finite(ahi) and defint_is_inf($atext) == false and defint_is_neginf($atext) == false and defint_is_inf($btext) == false and defint_is_neginf($btext) == false and defint_only_var($f, $vname) {
        if defint_guard($f, $vname, alo, ahi) == false {
            env_clear;
            return 0;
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
    local vname = "x";
    parse_text args[2];
    if parse_ok == false or nd_kind[parse_root] != K.Var {
        set_err "积分变量必须是变量名";
    } else {
        vname = nd_txt[parse_root];
    }
    if err == "" {
        parse_text args[1];
        if parse_ok == false {
            set_err "无法解析表达式";
        } else {
            local f = parse_root;
            local r = defint_node(f, vname, args[3], args[4]);
            if defint_ok and r != 0 {
                pr_expr r;
                local raw = pr_out;
                # Run the result through the normal simplifier so endpoint
                # differences come out as one combined (and rationalized)
                # expression instead of a sum of unsimplified fractions.
                do_simplify raw;
            } else {
                err = "";
                cas_result = "integrate(" & args[1] & ", " & vname & ", " & args[3] & ", " & args[4] & ")";
            }
        }
    }
}

proc do_integrate_args {
    if arg_count == 4 {
        do_integrate_def_args;
    } elif arg_count < 1 or arg_count > 2 {
        set_err "integrate 需要 1、2 或 4 个参数";
    } else {
        local vname = "x";
        if arg_count == 2 {
            parse_text args[2];
            if parse_ok == false {
                set_err "积分变量必须是变量名";
            } elif nd_kind[parse_root] != K.Var {
                set_err "积分变量必须是变量名";
            } else {
                vname = nd_txt[parse_root];
            }
        }
        if err == "" {
            parse_text args[1];
            if parse_ok == false {
                set_err "无法解析表达式";
            } else {
                local r = vm_integrate(parse_root, vname);
                if err != "" {
                    cas_result = "错误：" & err;
                } elif r == 0 {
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
    local vname = "x";
    parse_text args[2];
    if parse_ok == false or nd_kind[parse_root] != K.Var {
        set_err "积分变量必须是变量名";
    } else {
        vname = nd_txt[parse_root];
    }
    if err == "" {
        parse_text args[1];
        if parse_ok == false {
            set_err "无法解析表达式";
        } else {
            local f = parse_root;
            local val = 0;
            local ok = false;
            local ainf = defint_is_inf(args[3]) or defint_is_neginf(args[3]);
            local binf = defint_is_inf(args[4]) or defint_is_neginf(args[4]);
            if defint_is_neginf(args[3]) and defint_is_inf(args[4]) {
                val = ig_gk_inf(f, vname, 3, 0, 0);
                if ig_ok and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
            } elif ainf == false and defint_is_inf(args[4]) {
                parse_text args[3];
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
                        if ig_ok and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                    }
                }
            } elif binf == false and defint_is_neginf(args[3]) {
                parse_text args[4];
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
                        if ig_ok and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                    }
                }
            } elif ainf == false and binf == false {
                parse_text args[3];
                local an = parse_root;
                local le = err;
                err = "";
                parse_text args[4];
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
                        local asing = defint_endpoint_singular(f, vname, lo, 1);
                        local bsing = defint_endpoint_singular(f, vname, hi, -1);
                        if asing and bsing {
                            val = ig_gk_both(f, vname, lo, hi);
                            if ig_ok and defint_finite(val) and abs(val) <= 1000000000000 {
                                ok = true;
                            } else {
                                val = ig_gk(f, vname, lo, hi);
                                if ig_ok and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                            }
                        } elif asing and bsing == false {
                            val = ig_gk_endpoint(f, vname, lo, hi, 1);
                            if ig_ok and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                        } elif bsing and asing == false {
                            val = ig_gk_endpoint(f, vname, lo, hi, 2);
                            if ig_ok and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                        } else {
                            val = ig_gk(f, vname, lo, hi);
                            if ig_ok and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                        }
                    }
                }
            }
            if ok == false {
                err = "";
                local r = defint_node(f, vname, args[3], args[4]);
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
                    cas_result = "approx(integrate(" & args[1] & ", " & vname & ", " & args[3] & ", " & args[4] & "))";
                }
            } else {
                err = "";
                cas_result = "approx(integrate(" & args[1] & ", " & vname & ", " & args[3] & ", " & args[4] & "))";
            }
        }
    }
}

proc do_lsolve_args {
    if arg_count != 1 {
        set_err "lsolve 需要 1 个参数";
    } else {
        parse_text args[1];
        if parse_ok == false {
            cas_result = "错误：" & err;
        } else {
            local r = vm_lsolve(parse_root);
            if err != "" {
                cas_result = "错误：" & err;
            } elif r == 0 {
                cas_result = "错误：lsolve 无法求解";
            } else {
                pr_expr r;
                cas_result = pr_out;
            }
        }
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

proc do_subst_args {
    if arg_count < 2 {
        set_err "subst 需要至少 2 个参数";
    } else {
        parse_text args[1];
        if parse_ok == false {
            cas_result = "错误：" & err;
        } else {
            local main_root = parse_root;
            subst_clear;
            local i = 2;
            until i > arg_count or err != "" {
                subst_parse_assignment args[i];
                i++;
            }
            if err == "" {
                subst_expr main_root;
                if err != "" {
                    cas_result = "错误：" & err;
                } else {
                    local sub_root = subst_expr;
                    # The working domain is the complex field: ln(-1) and
                    # sqrt(-1) are valid and the complex normalizer turns them
                    # into i*pi / i.  A zero denominator is still undefined,
                    # so keep the source-text check for it.
                    local bad = subst_den_zero(args[1]);
                    if bad == 1 {
                        cas_result = "undef";
                    } else {
                        rules_simplify sub_root;
                        if err != "" {
                            cas_result = "错误：" & err;
                        } else {
                            local sbr = cx_normalize(rules_simplify);
                            if err == "" and sbr != 0 { rules_simplify = sbr; }
                            pr_expr rules_simplify;
                            cas_result = pr_out;
                        }
                    }
                }
            } else {
                cas_result = "错误：" & err;
            }
        }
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

proc do_eval_args {
    if arg_count < 1 {
        set_err "eval 需要 1 个参数";
    } else {
        parse_text args[1];
        if parse_ok == false {
            cas_result = "错误：" & err;
        } else {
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
                if err == "" {
                    subst_expr root;
                    if err == "" { root = subst_expr; }
                }
            }
            local out = eval_exact_node(root);
            if err != "" or out == 0 {
                cas_result = "错误：" & err;
            } elif nd_kind[out] == K.UN {
                cas_result = "undef";
            } else {
                local evr = cx_normalize(out);
                if err == "" and evr != 0 { out = evr; }
                pr_expr out;
                cas_result = pr_out;
            }
        }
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

proc gcd_zero_result a, b {
    if is_zero($a) and is_zero($b) {
        cas_result = "0";
    } elif is_zero($a) {
        pr_expr $b;
        cas_result = pr_out;
    } else {
        pr_expr $a;
        cas_result = pr_out;
    }
}

proc lcm_zero_result a, b {
    cas_result = "0";
}

proc do_gcd_args {
    if arg_count != 2 {
        set_err "gcd 需要 2 个参数";
    } else {
        parse_text args[1];
        if parse_ok == false { cas_result = "错误：" & err; } else {
        local r1 = parse_root;
        parse_text args[2];
        if parse_ok == false { cas_result = "错误：" & err; } else {
        local r2 = parse_root;
        if is_zero(r1) or is_zero(r2) {
            gcd_zero_result r1, r2;
        } elif is_int_node(r1) and is_int_node(r2) {
            bi_gcd_str int_text(r1), int_text(r2);
            mk_big bi_gcd_str;
            pr_expr mk_big; cas_result = pr_out;
        } else {
        ng_setup r1, r2;
        if ng_nv > 2 {
            local gx = ng_gcd_exact_ast(r1, r2);
            if err != "" or gx == 0 {
                cas_result = "错误：n 元 gcd 规模超限";
            } else {
                pr_expr gx;
                cas_result = pr_out;
            }
        } else {
            bp_begin r1, r2;
            if bp_ok == false { cas_result = "错误：gcd 只支持多项式"; } else {
                bp_dgy = bp_ay;
                if bp_by < bp_dgy { bp_dgy = bp_by; }
                bp_gcd_q;
                if bp_ok == false { cas_result = "错误：modular gcd 失败"; } else {
                    bp_matrix_to_ast 2; rules_simplify bp_matrix_to_ast;
                    pr_expr rules_simplify; cas_result = pr_out;
                }
            }
        }
        }
        }
        }
    }
}

proc do_lcm_args {
    if arg_count != 2 {
        set_err "lcm 需要 2 个参数";
    } else {
        parse_text args[1];
        if parse_ok == false { cas_result = "错误：" & err; } else {
        local r1 = parse_root;
        parse_text args[2];
        if parse_ok == false { cas_result = "错误：" & err; } else {
        local r2 = parse_root;
        if is_zero(r1) or is_zero(r2) {
            lcm_zero_result r1, r2;
        } elif is_int_node(r1) and is_int_node(r2) {
            bi_lcm_str int_text(r1), int_text(r2);
            mk_big bi_lcm_str;
            pr_expr mk_big; cas_result = pr_out;
        } else {
        ng_setup r1, r2;
        if ng_nv > 2 {
            ng_monomial_lcm r1, r2;
            if ng_monomial_lcm != 0 {
                rules_simplify ng_monomial_lcm;
                pr_expr rules_simplify; cas_result = pr_out;
            } elif ng_ok == false { cas_result = "错误：n 元 lcm 规模超限"; } else {
                ng_run 2;
                if ng_ok == false { cas_result = "错误：n 元 lcm 失败"; } else {
                    ng_build_ast; rules_simplify ng_build_ast;
                    pr_expr rules_simplify; cas_result = pr_out;
                }
            }
        } else {
            bp_begin r1, r2;
            if bp_ok == false { cas_result = "错误：lcm 只支持多项式"; } else {
                bp_dgy = bp_ay;
                if bp_by < bp_dgy { bp_dgy = bp_by; }
                bp_gcd_q;
                if bp_ok == false { cas_result = "错误：modular gcd 失败"; } else {
                    bp_q_mul;
                    bp_h_to_a;
                    bp_q_div 1;
                    if bp_ok == false { cas_result = "错误：lcm 除法失败"; } else {
                        bp_q_monic;
                        bp_q_to_ast; rules_simplify bp_q_to_ast;
                        pr_expr rules_simplify; cas_result = pr_out;
                    }
                }
            }
        }
        }
        }
    }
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
        if err == "" {
            e = subst_expr;
            ptxt = "oo";
        }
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
proc do_trigtrans_args mode {
    if arg_count != 1 {
        set_err "三角变换需要 1 个参数";
    } else {
        parse_text args[1];
        if parse_ok == false {
            cas_result = "错误：" & err;
        } else {
            tt_apply parse_root, $mode;
            if err != "" or tt_apply == 0 {
                cas_result = "错误：" & err;
            } else {
                local tr = tt_apply;
                trig_simplify tr;
                if err == "" and trig_simplify != 0 { tr = trig_simplify; }
                if $mode == 1 or $mode == 7 {
                    expand_expr tr;
                    if err == "" and expand_expr != 0 { tr = expand_expr; }
                    combine_fractions tr;
                    if err == "" and combine_fractions != 0 { tr = combine_fractions; }
                }
                rules_simplify tr;
                if err == "" and rules_simplify != 0 { tr = rules_simplify; }
                pr_expr tr;
                cas_result = pr_out;
            }
        }
    }
}

proc do_collect_args {
    if arg_count != 2 {
        set_err "collect 需要 2 个参数";
    } else {
        parse_text args[1];
        if parse_ok == false {
            cas_result = "错误：" & err;
        } else {
            local e = parse_root;
            parse_text args[2];
            if parse_ok == false or nd_kind[parse_root] != K.Var {
                cas_result = "错误：collect 的变量无效";
            } else {
                local vn = nd_txt[parse_root];
                collect_expr e, vn;
                if err != "" or collect_expr == 0 {
                    cas_result = "错误：" & err;
                } else {
                    rules_simplify collect_expr;
                    pr_expr rules_simplify;
                    cas_result = pr_out;
                }
            }
        }
    }
}

proc do_number_args op, nargs {
    if arg_count != $nargs {
        set_err "数论函数参数个数错误";
    } else {
        parse_text args[1];
        if parse_ok == false {
            set_err "无法解析表达式";
        } else {
            local a = parse_root;
            local b = 0;
            local c = 0;
            local ok = true;
            if $nargs >= 2 {
                parse_text args[2];
                if parse_ok == false { ok = false; } else { b = parse_root; }
            }
            if ok and $nargs >= 3 {
                parse_text args[3];
                if parse_ok == false { ok = false; } else { c = parse_root; }
            }
            if ok {
                local r = vm_number($op, a, b, c);
                if err != "" {
                    cas_result = "错误：" & err;
                } elif r == 0 {
                    cas_result = "错误：数论函数参数无效";
                } elif $op == 4 and nt_factor_has_open() == 1 {
                    # Unresolved factors are shown in parentheses so a partial
                    # factorization is distinguishable from a complete one.
                    cas_result = nt_factor_text();
                } else {
                    pr_expr r;
                    cas_result = pr_out;
                }
            }
        }
    }
}

proc number_nested op, nargs {
    number_nested = 0;
    if arg_count != $nargs {
        set_err "数论函数参数个数错误";
    } else {
        parse_text args[1];
        if parse_ok == false {
            number_nested = 0;
        } else {
            local a = parse_root;
            local b = 0;
            local c = 0;
            local ok = true;
            if $nargs >= 2 {
                parse_text args[2];
                if parse_ok == false { ok = false; } else { b = parse_root; }
            }
            if ok and $nargs >= 3 {
                parse_text args[3];
                if parse_ok == false { ok = false; } else { c = parse_root; }
            }
            if ok {
                number_nested = vm_number($op, a, b, c);
            }
        }
    }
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

func is_cmd_name(name) {
    return $name == "simplify" or $name == "expand" or $name == "diff" or $name == "integrate" or $name == "lsolve" or $name == "积分" or $name == "subst" or $name == "eval" or $name == "gcd" or $name == "lcm" or $name == "series" or $name == "limit" or $name == "solve" or $name == "csolve" or $name == "complex" or $name == "factor" or $name == "isprime" or $name == "perm" or $name == "comb" or $name == "powmod" or $name == "ifactor" or $name == "texpand" or $name == "tlinear" or $name == "tcollect" or $name == "sin2cos" or $name == "cos2sin" or $name == "halftan" or $name == "trigsin" or $name == "trigcos" or $name == "trigtan" or $name == "collect" or $name == "purge" or $name == "最大公因式" or $name == "最小公倍式" or $name == "apart" or $name == "部分分式" or $name == "unlimit" or $name == "help" or $name == "化简" or $name == "展开" or $name == "求导" or $name == "代入" or $name == "求值" or $name == "求解" or $name == "因式分解" or $name == "帮助" or $name == "pow2exp" or fn_lookup($name) > 0;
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
    if fn_lookup($name) > 0 {
        fn_apply_text $name, $argstr;
        if err == "" {
            parse_text fn_call_text;
            if parse_ok == false {
                nested_command_node = 0;
            } else {
                rules_simplify parse_root;
                if err == "" { nested_command_node = rules_simplify; }
                else { nested_command_node = 0; }
            }
        } else { nested_command_node = 0; }
    } elif $name == "simplify" or $name == "化简" {
        if arg_count != 1 {
            set_err "simplify 需要 1 个参数";
            nested_command_node = 0;
        } else {
            parse_text args[1];
            if parse_ok == false {
                nested_command_node = 0;
            } else {
                rules_simplify parse_root;
                if err == "" {
                    local fr2 = frac_ratio_norm(rules_simplify);
                    if err == "" and fr2 != 0 { rules_simplify = fr2; }
                    ng_try_cancel_fraction rules_simplify;
                    if ng_try_cancel_fraction != 0 and err == "" {
                        rules_simplify ng_try_cancel_fraction;
                    }
                }
                if err == "" {
                    local cur = rules_simplify;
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
                    if err == "" {
                        local ncx = cx_normalize(cur);
                        if err == "" and ncx != 0 { cur = ncx; }
                    }
                    if err == "" {
                        nested_command_node = cur;
                    } else {
                        nested_command_node = 0;
                    }
                } else {
                    nested_command_node = 0;
                }
            }
        }
    } elif $name == "expand" or $name == "展开" {
        if arg_count != 1 {
            set_err "expand 需要 1 个参数";
            nested_command_node = 0;
        } else {
            parse_text args[1];
            if parse_ok == false {
                nested_command_node = 0;
            } else {
                expand_expr parse_root;
                if err == "" {
                    rules_simplify expand_expr;
                    if err == "" {
                        local ncx = cx_normalize(rules_simplify);
                        if err == "" and ncx != 0 { nested_command_node = ncx; }
                        else { nested_command_node = rules_simplify; }
                    } else {
                        nested_command_node = 0;
                    }
                } else {
                    nested_command_node = 0;
                }
            }
        }
    } elif $name == "diff" or $name == "求导" {
        if arg_count < 1 or arg_count > 2 {
            set_err "diff 需要 1 或 2 个参数";
            nested_command_node = 0;
        } else {
            local vname = "x";
            if arg_count == 2 {
                parse_text args[2];
                if parse_ok == false or nd_kind[parse_root] != K.Var {
                    set_err "求导变量必须是变量名";
                } else {
                    vname = nd_txt[parse_root];
                }
            }
            if err == "" {
                parse_text args[1];
                if parse_ok == false {
                    nested_command_node = 0;
                } else {
                    diff_expr parse_root, vname;
                    if err == "" {
                        rules_simplify diff_expr;
                        if err == "" {
                            nested_command_node = rules_simplify;
                        } else {
                            nested_command_node = 0;
                        }
                    } else {
                        nested_command_node = 0;
                    }
                }
            } else {
                nested_command_node = 0;
            }
        }
    } elif $name == "subst" or $name == "代入" {
        if arg_count < 2 {
            set_err "subst 需要至少 2 个参数";
            nested_command_node = 0;
        } else {
            parse_text args[1];
            if parse_ok == false {
                nested_command_node = 0;
            } else {
                local main_root = parse_root;
                subst_clear;
                local i = 2;
                until i > arg_count or err != "" {
                    subst_parse_assignment args[i];
                    i++;
                }
                if err == "" and subst_den_zero(args[1]) == 1 {
                    mk_undef;
                    nested_command_node = mk_undef;
                } elif err == "" {
                    subst_expr main_root;
                    if err == "" {
                        rules_simplify subst_expr;
                        if err == "" {
                            nested_command_node = rules_simplify;
                        } else {
                            nested_command_node = 0;
                        }
                    } else {
                        nested_command_node = 0;
                    }
                } else {
                    nested_command_node = 0;
                }
            }
        }
    } elif $name == "gcd" or $name == "lcm" or $name == "最大公因式" or $name == "最小公倍式" {
        if arg_count != 2 {
            set_err "gcd/lcm 需要 2 个参数";
            nested_command_node = 0;
        } else {
            parse_text args[1];
            if parse_ok == false { nested_command_node = 0; } else {
            local r1 = parse_root;
            parse_text args[2];
            if parse_ok == false { nested_command_node = 0; } else {
            local r2 = parse_root;
            if is_zero(r1) or is_zero(r2) {
                if is_zero(r1) and is_zero(r2) {
                    mk_num 0, 1;
                    nested_command_node = mk_num;
                } elif is_zero(r1) {
                    nested_command_node = r2;
                } else {
                    nested_command_node = r1;
                }
            } else {
            bp_begin r1, r2;
            if bp_ok == false { nested_command_node = 0; } else {
                bp_dgy = bp_ay;
                if bp_by < bp_dgy { bp_dgy = bp_by; }
                bp_gcd_q;
                if bp_ok == false { nested_command_node = 0; } else {
                    if $name == "gcd" or $name == "最大公因式" {
                        bp_matrix_to_ast 2;
                        nested_command_node = bp_matrix_to_ast;
                    } else {
                        bp_q_mul;
                        bp_h_to_a;
                        bp_q_div 1;
                        if bp_ok == false { nested_command_node = 0; } else {
                            bp_q_monic;
                            bp_q_to_ast;
                            nested_command_node = bp_q_to_ast;
                        }
                    }
                }
            }
            }
            }
            }
        }
    } elif $name == "complex" {
        if arg_count != 2 {
            set_err "complex 需要 2 个参数";
            nested_command_node = 0;
        } else {
            parse_text args[1];
            if parse_ok == false {
                nested_command_node = 0;
            } else {
                local re = parse_root;
                parse_text args[2];
                if parse_ok == false {
                    nested_command_node = 0;
                } else {
                    local im = parse_root;
                    mk_var "i";
                    local iv = mk_var;
                    mk_mul im, iv;
                    local term = mk_mul;
                    mk_add re, term;
                    local z = mk_add;
                    if err != "" {
                        nested_command_node = 0;
                    } else {
                        local cz = cx_normalize(z);
                        if err == "" and cz != 0 { nested_command_node = cz; }
                        else { nested_command_node = z; }
                    }
                }
            }
        }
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
        number_nested 0, 1;
        nested_command_node = number_nested;
    } elif $name == "perm" {
        number_nested 1, 2;
        nested_command_node = number_nested;
    } elif $name == "comb" {
        number_nested 2, 2;
        nested_command_node = number_nested;
    } elif $name == "powmod" {
        number_nested 3, 3;
        nested_command_node = number_nested;
    } elif $name == "ifactor" {
        number_nested 4, 1;
        nested_command_node = number_nested;
    } elif $name == "texpand" or $name == "tlinear" or $name == "tcollect" or $name == "sin2cos" or $name == "cos2sin" or $name == "halftan" or $name == "trigsin" or $name == "trigcos" or $name == "trigtan" {
        if arg_count != 1 {
            set_err "三角变换需要 1 个参数";
            nested_command_node = 0;
        } else {
            parse_text args[1];
            if parse_ok == false { nested_command_node = 0; } else {
                local md = 1;
                if $name == "tlinear" { md = 2; }
                elif $name == "sin2cos" { md = 3; }
                elif $name == "cos2sin" { md = 4; }
                elif $name == "halftan" { md = 5; }
                elif $name == "tcollect" { md = 6; }
                elif $name == "trigcos" { md = 7; }
                elif $name == "trigsin" { md = 8; }
                elif $name == "trigtan" { md = 9; }
                tt_apply parse_root, md;
                if err != "" or tt_apply == 0 { nested_command_node = 0; } else {
                    local tr = tt_apply;
                    trig_simplify tr;
                    if err == "" and trig_simplify != 0 { tr = trig_simplify; }
                    if md == 1 or md == 7 {
                        expand_expr tr;
                        if err == "" and expand_expr != 0 { tr = expand_expr; }
                        combine_fractions tr;
                        if err == "" and combine_fractions != 0 { tr = combine_fractions; }
                    }
                    rules_simplify tr;
                    if err == "" and rules_simplify != 0 { tr = rules_simplify; }
                    nested_command_node = tr;
                }
            }
        }
    } elif $name == "collect" {
        if arg_count != 2 {
            set_err "collect 需要 2 个参数";
            nested_command_node = 0;
        } else {
            parse_text args[1];
            if parse_ok == false { nested_command_node = 0; } else {
                local e = parse_root;
                parse_text args[2];
                if parse_ok == false or nd_kind[parse_root] != K.Var { nested_command_node = 0; } else {
                    collect_expr e, nd_txt[parse_root];
                    if err != "" or collect_expr == 0 { nested_command_node = 0; } else {
                        rules_simplify collect_expr;
                        nested_command_node = rules_simplify;
                    }
                }
            }
        }
    } elif $name == "eval" or $name == "求值" {
        if arg_count != 1 {
            set_err "eval 需要 1 个参数";
            nested_command_node = 0;
        } else {
            parse_text args[1];
            if parse_ok == false {
                nested_command_node = 0;
            } else {
                nested_command_node = eval_exact_node(parse_root);
                if err != "" { nested_command_node = 0; }
                elif nested_command_node != 0 {
                    local ncx = cx_normalize(nested_command_node);
                    if err == "" and ncx != 0 { nested_command_node = ncx; }
                }
            }
        }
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
        # purge(name) also works inside an expression: it drops the binding and
        # yields the old value (nil when the name was not bound).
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
        # Generic fallback: run the command, then parse its printed result
        # back into an AST so the outer expression can keep composing.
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

proc expand_nested_text s {
    local work = $s;
    local all_done = false;
    local guard = 0;
    until all_done or guard >= 64 or err != "" {
        local st = find_innermost_call(work);
        if st == 0 {
            all_done = true;
        } else {
            local name = fc_name;
            local open = fc_open;
            local close = fc_close;
            local inner = substr(work, open + 1, close - 1);
            if fn_lookup(name) > 0 {
                fn_apply_text name, inner;
                if err == "" {
                    work = substr(work, 1, st - 1) & fn_call_text & substr(work, close + 1, length(work));
                    guard++;
                } else {
                    all_done = true;
                }
            } else {
                nested_command_node name, inner;
                local node = nested_command_node;
                if err != "" or node == 0 {
                    all_done = true;
                } else {
                    bind_count++;
                    local ph = "__c" & bind_count;
                    bind_add ph, node;
                    work = substr(work, 1, st - 1) & ph & substr(work, close + 1, length(work));
                    guard++;
                }
            }
        }
    }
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
    return $n == "sin" or $n == "cos" or $n == "tan" or $n == "csc" or $n == "sec" or $n == "cot" or $n == "exp" or $n == "ln" or $n == "log" or $n == "sqrt" or $n == "abs" or $n == "asin" or $n == "acos" or $n == "atan" or $n == "sgn" or $n == "makelist" or $n == "cross" or $n == "dot" or $n == "transpose" or $n == "det" or $n == "mod" or $n == "length" or $n == "unitv" or $n == "approx" or $n == "purge" or $n == "sum" or $n == "prod" or $n == "cat" or $n == "nil" or $n == "pi" or $n == "e" or $n == "oo" or $n == "inf" or $n == "undef" or $n == "help";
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

proc fn_parse_lhs lhs {
    fn_def_ok = false;
    local s = trim($lhs);
    local po = find_char(s, "(");
    if po > 0 {
        local pc = find_close(s, po);
        if pc == length(s) {
            local nm = norm_ident(trim(substr(s, 1, po - 1)));
            local ps = trim(substr(s, po + 1, pc - 1));
            if is_simple_ident(nm) {
                local good = true;
                local ptxt = "";
                if ps != "" {
                    split_args ps;
                    local i = 1;
                    until i > arg_count or good == false {
                        if is_simple_ident(trim(args[i])) == false {
                            good = false;
                        } else {
                            if ptxt != "" { ptxt &= ","; }
                            ptxt &= norm_ident(trim(args[i]));
                        }
                        i++;
                    }
                }
                if good {
                    fn_def_name = nm;
                    fn_def_params = ptxt;
                    fn_def_ok = true;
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
        local nargs = arg_count;
        local i = 1;
        until i > nargs {
            add args[i] to fn_avals;
            i++;
        }
        if nargs != length(fn_pnames) {
            set_err "函数参数个数不匹配";
        } else {
            local body = fn_body[id];
            # Parallel substitution: first replace every formal with a unique
            # placeholder, then replace placeholders with actual arguments.
            # Serial replacement would let an earlier argument be captured by
            # a later parameter name (g(x,y)=x+y; g(y,1) -> 2 instead of y+1).
            i = 1;
            until i > nargs or err != "" {
                body = replace_ident(body, fn_pnames[i], "__fp" & i);
                i++;
            }
            if err == "" {
                i = 1;
                until i > nargs {
                    local val = fn_avals[i];
                    if val == "" { val = "0"; }
                    body = replace_ident(body, "__fp" & i, "(" & val & ")");
                    i++;
                }
                body = apply_defs(body);
                fn_call_text = body;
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
    fn_apply_args $cmd;
    if err == "" {
        expand_nested_text fn_call_text;
        if err == "" { do_simplify expand_nested_text; }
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

func apply_defs(s) {
    local out = $s;
    local po = find_char(out, "(");
    if po > 0 and norm_ident(trim(substr(out, 1, po - 1))) == "purge" {
        return out;
    }
    local i = 1;
    until i > length(def_name) {
        if fn_lookup(def_name[i]) == 0 {
            out = replace_ident(out, def_name[i], "(" & def_text[i] & ")");
        }
        i++;
    }
    return out;
}

func find_top_assign(s) {
    local dep = 0;
    local i = 1;
    until i > length($s) {
        local c = $s[i];
        if c == "(" or c == "[" or c == "{" { dep++; }
        elif c == ")" or c == "]" or c == "}" { dep--; }
        elif c == "=" and dep == 0 { return i; }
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

func soft_eval_input(s) {
    local t = trim($s);
    if substr(t, 1, 4) == "sum(" or substr(t, 1, 5) == "prod(" or substr(t, 1, 10) == "integrate(" {
        return true;
    }
    if substr(t, 1, 6) == "积分(" {
        return true;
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
    err = "";
    cas_result = "";
    cas_help = false;
    cas_empty = false;
    reset_nodes;
    poly_reset;
    solve_reset;
    bp_reset;
    ng_reset;
    ctb_depth = 0;
    env_clear;
    bind_clear;
    local raw_input = trim($s);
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
            assign_ok = true;
        }
        if rhs != "" {
            fn_parse_lhs lhs;
            if fn_def_ok {
                parse_text rhs;
                if parse_ok == false {
                    # The body may be a command such as diff(f(x),x) or
                    # integrate(...), which is not an expression.  Evaluate
                    # nested commands with the current definitions, then
                    # store the resulting expression.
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
        }
    }
    if fn_ok {
        # function definition handled
    } elif assign_ok {
        local rexp = apply_defs(rhs);
        parse_text rexp;
        if parse_ok == false {
            cas_result = "错误：" & err;
        } else {
            pr_expr parse_root;
            def_set lhs, pr_out;
            cas_result = lhs & " = " & pr_out;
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
        input = apply_defs(input);
        local open = find_char(input, "(");
        local handled = false;
        local apint = approx_integral_inner(input);
        if apint != 0 {
            split_args apint;
            if arg_count == 4 {
                do_approx_integral_args;
                handled = true;
            }
        }
        if handled == false and open > 0 {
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
                        }
                        handled = true;
                    }
                }
            }
        }
        if handled == false {
            if norm_ident(input) == "help" {
                show_help;
            } else {
                expand_nested_text input;
                if err == "" {
                    do_simplify expand_nested_text;
                }
            }
        }
        }
    }
    if err != "" {
        cas_result = "错误：" & err;
    }
    local soft = soft_eval_input(raw_input);
    local iserr = false;
    if length(cas_result) >= 3 and substr(cas_result, 1, 3) == "错误：" {
        iserr = true;
    }
    if soft and iserr {
        cas_result = raw_input;
        err = "";
    }
    run_command = 0;
}
