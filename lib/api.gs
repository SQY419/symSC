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

list help_names = ["simplify", "expand", "diff", "integrate", "lsolve", "subst", "eval", "approx", "gcd", "lcm", "series", "limit", "solve", "csolve", "groebner", "complex", "factor", "isprime", "perm", "comb", "powmod", "ifactor", "texpand", "tlinear", "tcollect", "sin2cos", "cos2sin", "halftan", "trigsin", "trigcos", "trigtan", "collect", "makelist", "length", "unitv", "cross", "dot", "transpose", "det", "purge", "sum", "prod", "cat", "help", "hold", "csc", "sec", "cot", "mod", "unlimit", "pow2exp", "apart", "re", "im", "conj", "arg", "trace", "rref", "rank", "inv", "nullspace", "charpoly", "eigenvals", "eigenvects", "assume", "assumptions", "forget", "laplace", "ilaplace", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "factorial", "gamma", "floor", "ceil", "psi", "zeta", "euler_gamma"];
list help_usage = ["simplify(expr)", "expand(expr)", "diff(expr[, var[, n]]) or diff(expr, var=a)", "integrate(expr[, var[, a, b]])", "lsolve([[a,b,c],...])", "subst(expr, var=value)", "eval(expr, var=value, ...)", "approx(expr)", "gcd(a, b)", "lcm(a, b)", "series(expr, x=a, n)", "limit(expr, x, a)", "solve(expr|{eqs}[, var|{vars}[, all]])", "csolve(expr[, var])", "groebner({f1,...}[, {vars}[, order]])", "complex(a, b)", "factor(expr[, var])", "isprime(n)", "perm(n, k)", "comb(n, k)", "powmod(a, b, m)", "ifactor(n)", "texpand(expr)", "tlinear(expr)", "tcollect(expr)", "sin2cos(expr)", "cos2sin(expr)", "halftan(expr)", "trigsin(expr)", "trigcos(expr)", "trigtan(expr)", "collect(expr, var)", "makelist(expr, var, begin, end)", "length(container)", "unitV(vector)", "cross(a, b)", "dot(a, b)", "transpose(matrix)", "det(matrix)", "purge(name)", "sum(expr|container)", "prod(expr|container)", "cat(a, b)", "help([function])", "hold(expr)", "csc(x)", "sec(x)", "cot(x)", "mod(a, b) / a%b", "unlimit()", "pow2exp(expr)", "apart(expr[, var])", "re(z)", "im(z)", "conj(z)", "arg(z)", "trace(matrix)", "rref(matrix)", "rank(matrix)", "inv(matrix)", "nullspace(matrix)", "charpoly(matrix[, var])", "eigenvals(matrix)", "eigenvects(matrix)", "assume(cond1[, ...])", "assumptions()", "forget([var1, ...])", "laplace(expr, t, s)", "ilaplace(expr, s, t)", "sinh(x)", "cosh(x)", "tanh(x)", "asinh(x)", "acosh(x)", "atanh(x)", "factorial(n) / n!", "gamma(x)", "floor(x)", "ceil(x)", "Psi(x[, n])", "zeta(s)", "euler_gamma"];
list help_desc = ["Simplify: combine terms, cancel fractions, simplify trig/radicals.", "Expand brackets and polynomial products.", "Differentiate with respect to an optional variable; third argument is order, var=a evaluates at a.", "Indefinite integral with respect to an optional variable; 4 arguments give a definite integral. Rational functions use partial fractions.", "Solve an augmented linear system by Gaussian elimination.", "Substitute a variable with an expression.", "Exact evaluation with one argument; variables stay symbolic.", "Numerical approximation; big values use BigFloat. approx(integrate(...)) uses adaptive Gauss-Kronrod.", "Polynomial greatest common divisor.", "Polynomial least common multiple.", "Taylor/asymptotic expansion at a point.", "Limit at a finite point or infinity.", "Solve a factored polynomial equation (linear/quadratic/binomial radicals), a system, or a real univariate inequality; no solution is {}.", "Solve a polynomial equation over the complex numbers (exact factors plus numeric degree 3-8 factors).", "Compute reduced monic Gröbner basis over Q[x1..x4] with lex (default), grevlex, or grlex order.", "Build a complex number a + b*i; re/im/conj/arg are one-argument functions.", "Factor a polynomial over Q; multivariate inputs use Kronecker/Zassenhaus.", "Primality test (Miller-Rabin + Pollard-Rho witness).", "Permutations P(n,k).", "Binomial coefficient C(n,k).", "Modular exponentiation a^b mod m.", "Integer factorization by Pollard-Rho; returns a product of prime powers.", "Expand trigonometric functions.", "Linearize trigonometric products.", "Collect trigonometric terms.", "Rewrite sin in terms of cos.", "Rewrite cos in terms of sin.", "Half-angle tangent substitution.", "Rewrite trigonometric functions via sin.", "Rewrite trigonometric functions via cos.", "Rewrite trigonometric functions via tan.", "Collect like terms by a variable.", "Build a list from begin to end.", "Number of elements in a container.", "Normalize a vector to unit length.", "Cross product of two 3D vectors.", "Dot product of two vectors.", "Transpose a matrix.", "Determinant of an n x n square matrix.", "Remove a variable definition and return its value; missing names return empty.", "Sum a polynomial range (bounds may be symbolic) or a container.", "Product a range prod(expr,var,begin,end) or a container.", "Concatenate two containers.", "Show help; help(function) shows one entry.", "Return the inner expression text without simplification.", "Rewrite csc(x) as 1/sin(x).", "Rewrite sec(x) as 1/cos(x).", "Rewrite cot(x) as cos(x)/sin(x).", "Integer remainder; a%b is equivalent to mod(a,b).", "Lift node/term/order limits; returns True.", "Rewrite powers as exponentials: a^b -> e^(b*ln(a)).", "Partial fraction decomposition of a rational function over Q.", "Real part of a complex number.", "Imaginary part of a complex number.", "Complex conjugate.", "Argument (phase) of a complex number.", "Trace (sum of diagonal elements) of a square matrix.", "Reduced row echelon form of a matrix over exact expressions.", "Exact generic rank of a matrix.", "Exact inverse of an invertible square matrix.", "Basis vectors of the right nullspace {v : A*v = 0}.", "Monic characteristic polynomial det(var*I - A) (default var is x).", "Distinct eigenvalues of a square matrix.", "Eigenvalues, algebraic multiplicities, and eigenspace bases {{lambda, mult, {v1,...}}, ...}.", "Add domain/sign/parity assumptions on variables (e.g. x > 0, 0 < a < 1, n, integer).", "List all currently active variable assumptions.", "Clear assumptions on specified variables, or all assumptions if called with no arguments.", "Forward unilateral Laplace transform from time t to frequency s.", "Inverse Laplace transform of a strictly proper expression from s to t.", "Hyperbolic sine.", "Hyperbolic cosine.", "Hyperbolic tangent.", "Inverse hyperbolic sine.", "Inverse hyperbolic cosine.", "Inverse hyperbolic tangent.", "Exact non-negative integer factorial.", "Euler Gamma function (exact at positive integers and half-integers; Lanczos/Stirling in approx, including complex arguments). Non-positive integers return undef.", "Greatest integer less than or equal to x.", "Least integer greater than or equal to x.", "Polygamma: n-th derivative of digamma; Psi(x) is digamma (n=0). Exact symbolic, numerical via approx; diff gamma uses Psi(x, 0).", "Riemann zeta (reserved): exact at positive even integers, real numerical approximation for s > 1; general closed-form evaluation is pending.", "Euler-Mascheroni constant gamma ~= 0.5772156649015329."];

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
                if rh == "0" {
                    solve_add_eq lnode;
                } else {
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
                local vt = trim(solve_var_buf[k]);
                local nm = "";
                local fast_ok = false;
                if is_simple_ident(vt) {
                    local nm0 = norm_ident(vt);
                    if nm0 != "i" and nm0 != "e" and nm0 != "pi" and nm0 != "euler_gamma" and nm0 != "eulergamma" and nm0 != "oo" and nm0 != "inf" and nm0 != "infinity" and nm0 != "undef" and nm0 != "true" and nm0 != "false" and nm0 != "nil" and bind_lookup(nm0) == 0 {
                        nm = nm0;
                        fast_ok = true;
                    }
                }
                if not fast_ok {
                    parse_text vt;
                    if parse_ok == false or nd_kind[parse_root] != K.Var {
                        set_err "solve 的变量无效";
                    } else {
                        nm = nd_txt[parse_root];
                    }
                }
                if err == "" {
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

list iq_part_buf;

func solve_has_top_ineq(s) {
    local pdep = 0;
    local i = 1;
    local n = length($s);
    until i > n {
        local c = $s[i];
        if c == "(" or c == "[" {
            pdep++;
        } elif c == ")" or c == "]" {
            if pdep > 0 { pdep--; }
        } elif pdep == 0 {
            if c == "<" or c == ">" {
                return true;
            }
            if c == "!" and i < n and $s[i + 1] == "=" {
                return true;
            }
        }
        i++;
    }
    return false;
}

list iq_raw_dens;

proc solve_ineq_collect_raw pt {
    if find_char($pt, "/") == 0 and find_char($pt, "^") == 0 and find_sub($pt, "csc") == 0 and find_sub($pt, "sec") == 0 and find_sub($pt, "cot") == 0 {
        return 0;
    }
    local se = err; local spok = parse_ok; local slok = lex_ok; local spr = parse_root;
    err = "";
    parse_raw_mode = true;
    parse_text $pt;
    parse_raw_mode = false;
    local rok = (parse_ok and err == "" and parse_root != 0);
    local rroot = parse_root;
    parse_ok = spok; lex_ok = slok; parse_root = spr; err = "";
    if not rok { err = se; return 0; }
    delete sd_raw_dens;
    local i = 1;
    until i > length(raw_dens) {
        add raw_dens[i] to sd_raw_dens;
        i++;
    }
    if find_char($pt, "^") > 0 {
        local dmy = vm_laplace(29, rroot, 0, 0);
    }
    i = 1;
    until i > length(sd_raw_dens) {
        subst_clear;
        subst_expr sd_raw_dens[i];
        if err != "" or subst_expr == 0 {
            err = "";
            mk_num 0, 1;
            add mk_num to iq_raw_dens;
        } else {
            add subst_expr to iq_raw_dens;
        }
        i++;
    }
    err = se;
}

proc solve_build_ineq_node etext, vtext, allflag {
    solve_build_ineq_node = 0;
    if $allflag != 0 {
        set_err "solve 方程格式错误";
        return 0;
    }
    delete iq_in_nodes;
    delete iq_part_buf;
    delete iq_raw_dens;
    local t = trim($etext);
    local tl = length(t);
    if tl == 0 {
        set_err "solve 方程格式错误";
        return 0;
    }
    if tl >= 2 and t[1] == "{" and t[tl] == "}" and find_close(t, 1) == tl {
        local inner = trim(substr(t, 2, tl - 1));
        if length(inner) == 0 {
            set_err "solve 方程格式错误";
            return 0;
        }
        split_args_to_ad inner;
        local i = 1;
        until i > length(ad_args) {
            add ad_args[i] to iq_part_buf;
            i++;
        }
    } else {
        add t to iq_part_buf;
    }
    local k = 1;
    until k > length(iq_part_buf) or err != "" {
        local pt = iq_part_buf[k];
        if length(pt) == 0 {
            set_err "solve 方程格式错误";
        } else {
            local eq = find_top_eq(pt);
            if eq > 0 {
                pt = substr(pt, 1, eq - 1) & " == " & substr(pt, eq + 1, length(pt));
            }
            parse_text pt;
            if parse_ok == false or err != "" {
                if length(err) == 0 { set_err "solve 方程格式错误"; }
            } elif nd_kind[parse_root] != K.Cmp and nd_kind[parse_root] != K.Bool {
                set_err "solve 方程格式错误";
            } else {
                add parse_root to iq_in_nodes;
                solve_ineq_collect_raw pt;
            }
        }
        k++;
    }
    if err != "" { return 0; }
    local vname = "x";
    if trim($vtext) != "" {
        solve_parse_var_list $vtext;
        if err != "" { return 0; }
        if solve_nvars != 1 {
            set_err "solve 的变量无效";
            return 0;
        }
        vname = solve_vars[1];
    } else {
        poly_reset;
        k = 1;
        until k > length(iq_in_nodes) {
            collect_vars_ast iq_in_nodes[k];
            k++;
        }
        k = 1;
        until k > length(iq_raw_dens) {
            collect_vars_ast iq_raw_dens[k];
            k++;
        }
        if pv_count > 1 {
            set_err "solve 需要指定变量";
            return 0;
        } elif pv_count == 1 {
            vname = pv_name[1];
        }
    }
    if length(iq_raw_dens) > 0 {
        mk_num 0, 1;
        local z0 = mk_num;
        k = 1;
        until k > length(iq_raw_dens) {
            local dn = iq_raw_dens[k];
            if is_zero_strong(dn) {
                mk_bool 0;
                add mk_bool to iq_in_nodes;
            } elif not is_const_node_in(dn, vname) {
                mk_cmp_node dn, z0, 5;
                if mk_cmp_node != 0 { add mk_cmp_node to iq_in_nodes; }
            }
            k++;
        }
    }
    local res = vm_ineq(1, 0, vname);
    if err == "" and res == 0 {
        set_err "solve 暂不支持该不等式";
    }
    solve_build_ineq_node = res;
}

proc solve_build_node etext, vtext, allflag {
    if solve_has_top_ineq($etext) {
        solve_build_ineq_node $etext, $vtext, $allflag;
        solve_build_node = solve_build_ineq_node;
        return 0;
    }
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

proc show_help_target target {
    local found = false;
    local t = norm_ident($target);
    if t == "化简" { t = "simplify"; } elif t == "展开" { t = "expand"; } elif t == "求导" { t = "diff"; } elif t == "代入" { t = "subst"; } elif t == "求值" { t = "eval"; } elif t == "最大公因式" { t = "gcd"; } elif t == "最小公倍式" { t = "lcm"; } elif t == "求解" { t = "solve"; } elif t == "因式分解" { t = "factor"; } elif t == "格罗布纳基" { t = "groebner"; } elif t == "unitV" { t = "unitv"; } elif t == "eulergamma" { t = "euler_gamma"; }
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

var HELP_SUMMARY_TXT = "symSc help\nusage: help\n       help(<func>)  e.g. help(simplify)\n\nalgebra / calculus:\n    simplify, expand, diff, integrate,\n    limit, series, solve, csolve, lsolve,\n    groebner, factor, apart, collect,\n    pow2exp, subst, eval, approx,\n    hold\n\ntrigonometric / hyperbolic:\n    sin, cos, tan, asin, acos, atan,\n    csc, sec, cot,\n    texpand, tlinear, tcollect,\n    sin2cos, cos2sin, halftan,\n    trigsin, trigcos, trigtan,\n    sinh, cosh, tanh,\n    asinh, acosh, atanh\n\nnumbers:\n    gcd, lcm, mod, isprime, ifactor,\n    perm, comb, powmod,\n    factorial, gamma, Psi, zeta, floor, ceil\n\ncontainers / linear algebra:\n    makelist, length, sum, prod, cat,\n    abs, dot, cross, transpose, det, unitV,\n    trace, rref, rank, inv, nullspace,\n    charpoly, eigenvals, eigenvects\n\ncomplex:\n    complex, re, im, conj, arg\n\nassumptions / transforms:\n    assume, assumptions, forget,\n    laplace, ilaplace\n\nothers:\n    help, purge, unlimit\n\nconstants:\n    pi, e, i, oo";

proc show_help {
    cas_help = true;
    if arg_count >= 1 and trim(args[1]) != "" {
        show_help_target trim(args[1]);
    } else {
        cas_result = HELP_SUMMARY_TXT;
    }
}

func has_unknown_container(root) {
    if $root == 0 or length(ct_elems) == 0 { return false; }
    return vm_laplace(15, $root, 1, 0) == 1;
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
    if nd_kind[parse_root] == K.Bool or nd_kind[parse_root] == K.Nil or nd_kind[parse_root] == K.Cmp {
        return parse_root;
    }
    if has_unknown_container(parse_root) {
        return parse_root;
    }
    if nd_kind[parse_root] == K.Vec {
        return vm_linalg(9, parse_root, 0);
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
    ng_try_cancel_fraction rules_simplify;
    if ng_try_cancel_fraction != 0 and err == "" {
        rules_simplify ng_try_cancel_fraction;
    }
    if err != "" { return 0; }
    local cur = rules_simplify;
    if simp_exact == false {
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
    fn_tidy_nested cur;
    if err == "" and fn_tidy_nested != 0 { cur = fn_tidy_nested; }
    if err != "" { return 0; }
    local cxr = cx_normalize(cur);
    if err == "" and cxr != 0 { cur = cxr; }
    if err != "" { return 0; }
    local hs = specfunc_try_hyp_exp_any(cur);
    if err == "" and hs != 0 and is_zero(hs) { cur = hs; }
    if err != "" { return 0; }
    local th = trig_half_tidy(cur);
    if err == "" and th != 0 { cur = th; }
    if err != "" { return 0; }
    return cur;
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

func diff_monomial_nth(root, v, n) {
    if nd_kind[$root] != K.Pow { return 0; }
    return vm_laplace(27, $root, $v, $n);
}

func diff_exp_poly(root, v, n) {
    if nd_kind[$root] != K.Mul { return 0; }
    return vm_laplace(28, $root, $v, $n);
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
    if has_point { bound_push vname; }
    parse_text args[1];
    if parse_ok == false {
        if has_point { bound_pop; }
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
    local diff_n0 = node_count;
    until i > nth or err != "" {
        diff_expr r, vname;
        if err == "" {
            r = diff_expr;
            rules_simplify r;
            if err == "" { r = rules_simplify; }
        }
        if err == "" and not unlimited_mode and (node_count - diff_n0 > 6000 or node_count > 24000) {
            set_err "表达式过大";
        }
        i++;
    }
    if err == "" and has_point {
        subst_clear;
        subst_add vname, point;
        subst_expr r;
        if err == "" { r = subst_expr; }
    }
    if has_point { bound_pop; }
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
    return vm_laplace(15, $f, 2, $vname) == 1;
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

func is_const_node_in(node, vname) {
    if $node == 0 { return true; }
    local sv = lim_vname;
    lim_vname = $vname;
    vm_hasx $node;
    lim_vname = sv;
    return vm_hasx == 0;
}

list dc_visited;
list df_trig_dens;
var df_anti_root = 0;

func defint_has_trig_node(e) {
    if $e == 0 { return false; }
    return vm_laplace(15, $e, 3, 0) == 1;
}

proc defint_collect_singular f, vname {
    local anti = df_anti_root;
    df_anti_root = 0;
    delete df_dens;
    delete df_logs;
    delete df_tans;
    delete df_cos_dens;
    delete df_sin_dens;
    delete df_trig_dens;
    df_has_dep_sing = false;
    if $f == 0 { return 0; }
    delete dc_visited;
    local dmy = vm_laplace(25, $f, $vname, anti);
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

func defint_scan_zero_in_window(dn, vname, wlo, whi, npts) {
    local prev_ok = false;
    local prev_v = 0;
    local prev_x = $wlo;
    local prev2_ok = false;
    local prev2_v = 0;
    local prev2_x = $wlo;
    local i = 1;
    local span = $whi - $wlo;
    until i > $npts {
        local x = $wlo + span * (i / ($npts + 1));
        if not defint_eval_value_at($dn, $vname, x) { return true; }
        local v = defint_sample;
        if abs(v) <= 0.000001 { return true; }
        if prev_ok and prev_v * v <= 0 { return true; }
        if prev2_ok and abs(prev_v) < abs(prev2_v) and abs(prev_v) < abs(v) {
            # Refine local minimum of |dn| on [prev2_x, x] via golden-section search
            local al = prev2_x;
            local br = x;
            local gr = 0.6180339887498949;
            local m1 = br - gr * (br - al);
            local m2 = al + gr * (br - al);
            local step = 0;
            until step >= 18 or abs(br - al) <= 1e-11 {
                if not defint_eval_value_at($dn, $vname, m1) { return true; }
                local f1 = abs(defint_sample);
                if not defint_eval_value_at($dn, $vname, m2) { return true; }
                local f2 = abs(defint_sample);
                if f1 <= 0.000001 or f2 <= 0.000001 { return true; }
                if f1 < f2 {
                    br = m2;
                    m2 = m1;
                    m1 = br - gr * (br - al);
                } else {
                    al = m1;
                    m1 = m2;
                    m2 = al + gr * (br - al);
                }
                step++;
            }
        }
        prev2_v = prev_v;
        prev2_x = prev_x;
        prev2_ok = prev_ok;
        prev_v = v;
        prev_x = x;
        prev_ok = true;
        i++;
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
                if ild_has_var(rnode, "_k") == 1 and lfin and hfin {
                    local kchk = -8;
                    until kchk > 8 {
                        subst_clear;
                        mk_num kchk, 1;
                        subst_add "_k", mk_num;
                        subst_expr rnode;
                        local ks = subst_expr;
                        err = "";
                        env_clear;
                        eval_expr ks;
                        local rv = eval_expr;
                        local re = err;
                        err = "";
                        env_clear;
                        if re == "" and is_finite_num(rv) and rv > lo_v + 0.00000000001 and rv < hi_v - 0.00000000001 {
                            if defint_pole_diverges($f, $F, $vname, rv, lfin, hfin, lo_v, hi_v) {
                                return false;
                            }
                        }
                        kchk++;
                    }
                } else {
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
                }
                ri++;
            }
        }
        ci++;
    }
    # 2. Periodic pole checks for tan(U), 1/cos(U), 1/sin(U), and compound trig dens
    if (length(df_cos_dens) > 0 or length(df_sin_dens) > 0 or length(df_trig_dens) > 0) and (not lfin or not hfin) {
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
        ti = 1;
        until ti > length(df_trig_dens) {
            if defint_scan_zero_in_window(df_trig_dens[ti], $vname, lo_v, hi_v, 65) {
                return false;
            }
            if hi_v - lo_v > 12 {
                if defint_scan_zero_in_window(df_trig_dens[ti], $vname, lo_v, lo_v + 7, 65) {
                    return false;
                }
            }
            ti++;
        }
    }
    return true;
}

# Reject the FTC shortcut when any interior point is undefined, enormous,
# or a denominator/log factor crosses zero (including even-order zeros).
func defint_guard(f, vname, lo, hi) {
    delete df_samples;
    local gi = 1;
    until gi > 32 {
        add ((gi - 0.37) / 32) to df_samples;
        gi++;
    }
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
    # Sign-change and local-minimum zero detection on each denominator factor
    local di = 1;
    until di > length(df_dens) {
        local dn = df_dens[di];
        if defint_scan_zero_in_window(dn, $vname, $lo, $hi, 33) {
            return false;
        }
        di++;
    }
    # Positivity & local-minimum zero check on ln/log arguments
    local li = 1;
    until li > length(df_logs) {
        local ln_arg = df_logs[li];
        if defint_scan_zero_in_window(ln_arg, $vname, $lo, $hi, 33) {
            return false;
        }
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

func defint_bad_node(r) {
    if $r == 0 { return true; }
    return vm_laplace(15, $r, 4, 0) == 1;
}

func defint_bad_node_ext(r) {
    if $r == 0 { return true; }
    return vm_laplace(15, $r, 4, 1) == 1;
}

# Evaluate an antiderivative at one bound.  Continuous finite bounds use
# exact substitution; singular finite bounds use one-sided limits (dir=+1/-1);
# infinite bounds go through the limit engine.
proc defint_eval_at F, vname, bnode, btext, dir {
    defint_at_ok = false;
    defint_at = 0;
    if defint_is_inf($btext) or defint_is_neginf($btext) {
        pr_expr $F;
        local ft = pr_out;
        local lr = limit_build_node(ft, $vname, $btext);
        if err == "" and lr != 0 and defint_bad_node_ext(lr) == false {
            defint_at = lr;
            defint_at_ok = true;
        } else {
            err = "";
        }
    } else {
        env_clear;
        err = "";
        eval_expr $bnode;
        local bv = eval_expr;
        local b_num = (err == "" and defint_finite(bv));
        err = "";
        env_clear;
        local f_only = defint_only_var($F, $vname);
        local can_subst = (vm_laplace(15, $F, 6, 0) == 0);
        if can_subst and b_num and f_only {
            if not defint_eval_value_at($F, $vname, bv) {
                can_subst = false;
            }
        }
        if can_subst {
            subst_clear;
            subst_add $vname, $bnode;
            subst_expr $F;
            if err != "" {
                err = "";
            } else {
                local r = subst_expr;
                if r != 0 {
                    rules_simplify r;
                    if err == "" and rules_simplify != 0 { r = rules_simplify; } else { err = ""; }
                    if b_num and r != 0 and defint_only_var(r, $vname) {
                        if not defint_eval_value_at(r, $vname, 0) {
                            r = 0;
                        }
                    }
                    if r != 0 and defint_bad_node(r) == false {
                        defint_at = r;
                        defint_at_ok = true;
                    }
                }
            }
        }
        if defint_at_ok == false and $dir != 0 {
            local lop = 18;
            if $dir < 0 { lop = 19; }
            local lr2 = vm_laplace(lop, $F, $vname, $bnode);
            err = "";
            if lr2 != 0 and defint_bad_node_ext(lr2) == false {
                local ok2 = true;
                if b_num and nd_kind[lr2] != K.Inf and nd_kind[lr2] != K.UN and defint_only_var(lr2, $vname) {
                    if not defint_eval_value_at(lr2, $vname, 0) { ok2 = false; }
                }
                if ok2 {
                    defint_at = lr2;
                    defint_at_ok = true;
                }
            }
        }
    }
}

list df_sp_nodes;
list df_sp_vals;

proc defint_add_split rnode, rv, glo, ghi {
    if is_finite_num($rv) and $rv > $glo + 0.0000000001 and $rv < $ghi - 0.0000000001 {
        local n = length(df_sp_vals);
        local i = 1;
        local dup = false;
        local pos = n + 1;
        until i > n or dup {
            if abs($rv - df_sp_vals[i]) <= 0.000000001 {
                dup = true;
            } elif pos > n and $rv < df_sp_vals[i] {
                pos = i;
            }
            i++;
        }
        if not dup {
            if pos > n {
                add $rnode to df_sp_nodes;
                add $rv to df_sp_vals;
            } else {
                insert $rnode at df_sp_nodes[pos];
                insert $rv at df_sp_vals[pos];
            }
        }
    }
}

func defint_collect_interior_splits(vname, glo, ghi) {
    delete df_sp_nodes;
    delete df_sp_vals;
    local total_c = length(df_dens) + length(df_logs);
    local ci = 1;
    until ci > total_c {
        local target_n = 0;
        if ci <= length(df_dens) { target_n = df_dens[ci]; }
        else { target_n = df_logs[ci - length(df_dens)]; }
        poly_reset;
        solve_reset;
        solve_all = 1;
        solve_add_eq target_n;
        solve_add_var $vname;
        local roots = vm_solve();
        solve_all = 0;
        err = "";
        if roots != 0 and nd_kind[roots] == K.List {
            local ri = 1;
            local rcnt = nd_den[roots];
            until ri > rcnt {
                local rnode = ct_elems[nd_num[roots] + ri - 1];
                if ild_has_var(rnode, "_k") == 1 {
                    subst_clear; mk_num 0, 1; subst_add "_k", mk_num; subst_expr rnode;
                    local ks0 = subst_expr; err = "";
                    env_clear; eval_expr ks0; local rv0 = eval_expr; local re0 = err; err = "";
                    subst_clear; mk_num 1, 1; subst_add "_k", mk_num; subst_expr rnode;
                    local ks1 = subst_expr; err = "";
                    env_clear; eval_expr ks1; local rv1 = eval_expr; local re1 = err; err = "";
                    env_clear;
                    local kmin = -8;
                    local kmax = 8;
                    if re0 == "" and re1 == "" and is_finite_num(rv0) and is_finite_num(rv1) and abs(rv1 - rv0) > 0.000000001 {
                        local stp = rv1 - rv0;
                        local ka = floor(($glo - rv0) / stp);
                        local kb = floor(($ghi - rv0) / stp);
                        if ka <= kb { kmin = ka - 1; kmax = kb + 1; }
                        else { kmin = kb - 1; kmax = ka + 1; }
                        if kmax - kmin > 16 { return false; }
                    }
                    local kchk = kmin;
                    until kchk > kmax {
                        subst_clear; mk_num kchk, 1; subst_add "_k", mk_num; subst_expr rnode;
                        local ks = subst_expr; err = "";
                        if ks != 0 {
                            rules_simplify ks;
                            if err == "" and rules_simplify != 0 { ks = rules_simplify; } else { err = ""; }
                            env_clear; eval_expr ks; local rv = eval_expr; local re = err; err = ""; env_clear;
                            if re == "" and is_finite_num(rv) {
                                defint_add_split ks, rv, $glo, $ghi;
                                if length(df_sp_nodes) > 8 { return false; }
                            }
                        }
                        kchk++;
                    }
                } else {
                    env_clear; eval_expr rnode; local rv = eval_expr; local re = err; err = ""; env_clear;
                    if re == "" and is_finite_num(rv) {
                        defint_add_split rnode, rv, $glo, $ghi;
                        if length(df_sp_nodes) > 8 { return false; }
                    }
                }
                ri++;
            }
        }
        ci++;
    }
    return length(df_sp_nodes) > 0;
}

func defint_eval_subinterval(f, F, vname, lo_n, hi_n, lo_v, hi_v) {
    if defint_check_interior_poles($f, $F, $vname, true, true, $lo_v, $hi_v) == false {
        return 0;
    }
    if defint_guard($f, $vname, $lo_v, $hi_v) == false {
        return 0;
    }
    local si = 1;
    local span = $hi_v - $lo_v;
    until si > length(df_samples) {
        if not defint_eval_value_at($F, $vname, $lo_v + span * df_samples[si]) {
            return 0;
        }
        si++;
    }
    env_clear;
    defint_eval_at $F, $vname, $lo_n, "", 1;
    if defint_at_ok == false { return 0; }
    local fa = defint_at;
    defint_eval_at $F, $vname, $hi_n, "", -1;
    if defint_at_ok == false { return 0; }
    local fb = defint_at;
    mk_neg fa;
    mk_add fb, mk_neg;
    local sub = mk_add;
    rules_simplify sub;
    if err == "" and rules_simplify != 0 { sub = rules_simplify; } else { err = ""; }
    if sub == 0 or defint_bad_node_ext(sub) { err = ""; return 0; }
    return sub;
}

# Exact definite integral (proper, improper, and parity-symmetric).
func defint_node(f, vname, atext, btext) {
    defint_ok = false;
    if $f == 0 { return 0; }
    if is_zero($f) {
        mk_num 0, 1;
        defint_ok = true;
        return mk_num;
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
    env_clear;
    local lo_fin = (not lo_is_inf) and ale == "" and defint_finite(alo);
    local hi_fin = (not hi_is_inf) and ahe == "" and defint_finite(ahi);
    local f_only = defint_only_var($f, $vname);
    if not lo_is_inf and not hi_is_inf {
        if lo_fin and hi_fin and alo == ahi and f_only {
            if defint_eval_value_at($f, $vname, alo) {
                mk_num 0, 1;
                defint_ok = true;
                return mk_num;
            }
            return 0;
        }
        if vm_laplace(16, $f, 0, 0) == 1 {
            if nd_sig[an] == nd_sig[bn] {
                mk_num 0, 1;
                defint_ok = true;
                return mk_num;
            }
            mk_add an, bn;
            local sum_ab = la_simp(mk_add);
            err = "";
            if sum_ab != 0 and vm_laplace(17, $f, $vname, sum_ab) == 1 {
                mk_num 0, 1;
                defint_ok = true;
                return mk_num;
            }
        }
    }
    local F = vm_integrate($f, $vname);
    if F == 0 or err != "" {
        err = "";
        if lo_fin and hi_fin and alo != ahi and f_only {
            mk_add an, bn;
            local sum_ab2 = la_simp(mk_add);
            err = "";
            if sum_ab2 != 0 and vm_laplace(17, $f, $vname, sum_ab2) == 1 {
                local glo0 = alo;
                local ghi0 = ahi;
                local gan0 = an;
                local gbn0 = bn;
                if glo0 > ghi0 { glo0 = ahi; ghi0 = alo; gan0 = bn; gbn0 = an; }
                df_anti_root = 0;
                defint_collect_singular $f, $vname;
                if defint_check_interior_poles($f, $f, $vname, true, true, glo0, ghi0) and defint_guard($f, $vname, glo0, ghi0) and defint_eval_value_at($f, $vname, (glo0 + ghi0) / 2) {
                    local ok_lo = defint_eval_value_at($f, $vname, glo0);
                    if not ok_lo { ok_lo = (vm_laplace(20, $f, $vname, gan0) == 1); }
                    local ok_hi = false;
                    if ok_lo {
                        ok_hi = defint_eval_value_at($f, $vname, ghi0);
                        if not ok_hi { ok_hi = (vm_laplace(21, $f, $vname, gbn0) == 1); }
                    }
                    err = "";
                    env_clear;
                    if ok_lo and ok_hi {
                        mk_num 0, 1;
                        defint_ok = true;
                        return mk_num;
                    }
                }
            }
        }
        env_clear;
        return 0;
    }
    # Use the same half-angle cleanup as the indefinite command before the
    # definite-integral singularity checks and endpoint evaluation.
    local Fth = trig_half_tidy(F);
    if Fth != 0 { F = Fth; }
    err = "";
    df_anti_root = F;
    defint_collect_singular $f, $vname;
    if lo_fin and hi_fin and f_only {
        local glo = alo;
        local ghi = ahi;
        local g_an = an;
        local g_bn = bn;
        local flip = false;
        if glo > ghi { glo = ahi; ghi = alo; g_an = bn; g_bn = an; flip = true; }
        local r_one = defint_eval_subinterval($f, F, $vname, g_an, g_bn, glo, ghi);
        if r_one != 0 {
            if flip { mk_neg r_one; r_one = mk_neg; }
            env_clear;
            defint_ok = true;
            return r_one;
        }
        if df_has_dep_sing and defint_collect_interior_splits($vname, glo, ghi) {
            local m = length(df_sp_nodes);
            local j = 0;
            local total = 0;
            local all_ok = true;
            until j > m or not all_ok {
                local cur_n = g_an;
                local cur_v = glo;
                if j > 0 { cur_n = df_sp_nodes[j]; cur_v = df_sp_vals[j]; }
                local nxt_n = g_bn;
                local nxt_v = ghi;
                if j < m { nxt_n = df_sp_nodes[j + 1]; nxt_v = df_sp_vals[j + 1]; }
                local sub = defint_eval_subinterval($f, F, $vname, cur_n, nxt_n, cur_v, nxt_v);
                if sub == 0 {
                    all_ok = false;
                } elif j == 0 {
                    total = sub;
                } else {
                    mk_add total, sub;
                    total = mk_add;
                }
                j++;
            }
            if all_ok and total != 0 {
                rules_simplify total;
                if err == "" and rules_simplify != 0 { total = rules_simplify; } else { err = ""; }
                if total != 0 and not defint_bad_node_ext(total) {
                    if flip { mk_neg total; total = mk_neg; }
                    env_clear;
                    defint_ok = true;
                    return total;
                }
            }
        }
        env_clear;
        return 0;
    }
    if df_has_dep_sing {
        if not f_only {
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
    if f_only and (lo_is_inf or hi_is_inf) {
        if lo_inf and hi_inf { return 0; }
        if lo_ninf and hi_ninf { return 0; }
        local tp = 0.37;
        if lo_fin and hi_inf { tp = alo + 1.37; }
        elif lo_fin and hi_ninf { tp = alo - 1.37; }
        elif hi_fin and lo_ninf { tp = ahi - 1.37; }
        elif hi_fin and lo_inf { tp = ahi + 1.37; }
        if not defint_eval_value_at($f, $vname, tp) or not defint_eval_value_at(F, $vname, tp) {
            env_clear;
            return 0;
        }
    }
    local dir_a = 0;
    local dir_b = 0;
    if not lo_is_inf and hi_inf { dir_a = 1; }
    elif not lo_is_inf and hi_ninf { dir_a = -1; }
    elif lo_ninf and not hi_is_inf { dir_b = -1; }
    elif lo_inf and not hi_is_inf { dir_b = 1; }
    elif not lo_is_inf and not hi_is_inf {
        local cmp_ab = as_cmp_nodes(an, bn);
        if cmp_ab == -1 { dir_a = 1; dir_b = -1; }
        elif cmp_ab == 1 { dir_a = -1; dir_b = 1; }
    }
    env_clear;
    defint_eval_at F, $vname, an, $atext, dir_a;
    if defint_at_ok == false { return 0; }
    local fa = defint_at;
    defint_eval_at F, $vname, bn, $btext, dir_b;
    if defint_at_ok == false { return 0; }
    local fb = defint_at;
    mk_neg fa;
    local nfa = mk_neg;
    mk_add fb, nfa;
    local r = mk_add;
    rules_simplify r;
    if err == "" and rules_simplify != 0 { r = rules_simplify; } else { err = ""; }
    if err != "" or r == 0 or defint_bad_node_ext(r) { err = ""; return 0; }
    defint_ok = true;
    return r;
}

func api_render_arg(txt) {
    if find_sub($txt, "__c") == 0 {
        return $txt;
    }
    local saved_err = err;
    err = "";
    parse_text $txt;
    if parse_ok and err == "" and parse_root != 0 {
        pr_expr parse_root;
        err = saved_err;
        return pr_out;
    }
    err = saved_err;
    return $txt;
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
        bound_push vname;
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
                local v_left = ig_gk_inf(f, vname, 2, 0, 0.37);
                local ok_l = (err == "" and ig_ok and ig_converged and defint_finite(v_left) and abs(v_left) <= 1000000000000);
                if ok_l {
                    local v_right = ig_gk_inf(f, vname, 1, 0.37, 0);
                    local ok_r = (err == "" and ig_ok and ig_converged and defint_finite(v_right) and abs(v_right) <= 1000000000000);
                    if ok_r {
                        val = v_left + v_right;
                        if defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                    }
                }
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
                        if err == "" and ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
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
                        if err == "" and ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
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
                                if err == "" and ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 {
                                    ok = true;
                                } else {
                                    val = ig_gk(f, vname, lo, hi);
                                    if err == "" and ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                                }
                            } elif asing and bsing == false {
                                val = ig_gk_endpoint(f, vname, lo, hi, 1);
                                if err == "" and ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                            } elif bsing and asing == false {
                                val = ig_gk_endpoint(f, vname, lo, hi, 2);
                                if err == "" and ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                            } else {
                                defint_collect_singular f, vname;
                                if defint_guard(f, vname, lo, hi) {
                                    val = ig_gk(f, vname, lo, hi);
                                    if err == "" and ig_ok and ig_converged and defint_finite(val) and abs(val) <= 1000000000000 { ok = true; }
                                }
                            }
                        }
                    }
                }
            }
            local printed = false;
            if ok {
                val = val * flip_sign;
            } else {
                err = "";
                local r = defint_node(f, vname, orig_a, orig_b);
                if defint_ok and r != 0 {
                    if nd_kind[r] == K.Inf or nd_kind[r] == K.UN {
                        pr_expr r;
                        cas_result = pr_out;
                        printed = true;
                    } else {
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
            }
            if ok {
                if abs(val) < 100000000000000 and abs(val - round(val)) <= 0.0000000001 * abs(val) + 0.000000000005 {
                    val = round(val);
                }
                local fl = new_float(val);
                if err == "" and fl != 0 {
                    pr_expr fl;
                    cas_result = pr_out;
                    printed = true;
                }
            }
            if not printed {
                err = "";
                cas_result = "approx(integrate(" & api_render_arg(expr_txt) & ", " & vname & ", " & api_render_arg(orig_a) & ", " & api_render_arg(orig_b) & "))";
            }
        }
        bound_pop;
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
    approx_pass sub_root;
    if err != "" { return 0; }
    if approx_pass != 0 { sub_root = approx_pass; }
    rules_simplify sub_root;
    if err != "" { return 0; }
    local sbr = cx_normalize(rules_simplify);
    if err == "" and sbr != 0 { rules_simplify = sbr; }
    if err != "" { return 0; }
    return rules_simplify;
}

func eval_unwrap_hold(root) {
    local r = $root;
    local go = true;
    until go == false or r == 0 {
        if nd_kind[r] == K.Unknown and nd_txt[r] == "hold" {
            local ha = nd_a[r];
            if ha != 0 and nd_kind[ha] == K.Var and length(nd_txt[ha]) >= 3 and substr(nd_txt[ha], 1, 3) == "__h" and nd_num[ha] > 0 and nd_num[ha] <= length(hold_raw_txt) {
                parse_text hold_raw_txt[nd_num[ha]];
                if parse_ok { r = parse_root; } else { r = 0; }
            } else {
                r = ha;
            }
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
    approx_pass out;
    if err != "" { return 0; }
    if approx_pass != 0 { out = approx_pass; }
    if nd_kind[out] != K.UN {
        local evr = cx_normalize(out);
        if err == "" and evr != 0 { out = evr; }
        if err != "" { return 0; }
    }
    return out;
}

func ng_monic_ast(p) {
    local saved_rs = rules_simplify;
    poly_reset;
    collect_vars_ast $p;
    poly_from_ast $p;
    local pp = poly_from_ast;
    if err == "" and pp != 0 and poly_ok {
        poly_monic pp;
        if err == "" and poly_ok and poly_monic != 0 {
            poly_to_ast poly_monic;
            if err == "" and poly_to_ast != 0 {
                rules_simplify poly_to_ast;
                local out = rules_simplify;
                rules_simplify = saved_rs;
                if err == "" and out != 0 { return out; }
            }
        }
    }
    err = "";
    rules_simplify = saved_rs;
    return 0;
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
    local mn = ng_monic_ast(nz);
    if mn != 0 { return mn; }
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
                        local mn1 = ng_monic_ast(prod);
                        if mn1 != 0 { return mn1; }
                        return prod;
                    }
                    ng_div_roots prod, gx;
                    if err == "" and ng_div_roots != 0 {
                        rules_simplify ng_div_roots;
                        if err == "" {
                            local mn2 = ng_monic_ast(rules_simplify);
                            if mn2 != 0 { return mn2; }
                            return rules_simplify;
                        }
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

func series_build_node(etext, vtext, otext) {
    series_build_node = 0;
    local ep = series_find_eq($vtext);
    if ep > length($vtext) {
        parse_text $etext;
        if parse_ok == false {
            if err == "" { set_err "无法解析表达式"; }
            return 0;
        }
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
    local ord = nd_num[parse_root];
    bound_push vname;
    parse_text $etext;
    if parse_ok == false {
        bound_pop;
        if err == "" { set_err "无法解析表达式"; }
        return 0;
    }
    local e = parse_root;
    local sb = vm_series(e, vname, pnt, ord);
    if err != "" {
        bound_pop;
        return 0;
    }
    if sb == 0 {
        bound_pop;
        set_err "series 无法在该点展开";
        return 0;
    }
    rules_simplify sb;
    if err == "" and rules_simplify != 0 { sb = rules_simplify; }
    bound_pop;
    return sb;
}

func limit_build_node(etext, vtext, ptext) {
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
        parse_text $etext;
        if parse_ok == false { return 0; }
        set_err "limit 的变量无效";
        return 0;
    }
    local vname = nd_txt[parse_root];
    local is_ninf = (ptxt == "-oo" or ptxt == "-∞" or ptxt == "-inf" or ptxt == "-infinity");
    local is_pinf = (ptxt == "oo" or ptxt == "∞" or ptxt == "inf" or ptxt == "infinity" or ptxt == "+oo" or ptxt == "+infinity");
    local pnt = 0;
    if not is_ninf and not is_pinf {
        parse_text ptxt;
        if parse_ok == false {
            return 0;
        }
        pnt = parse_root;
    }
    bound_push vname;
    parse_text $etext;
    if parse_ok == false {
        bound_pop;
        return 0;
    }
    local e = parse_root;
    if is_ninf {
        mk_var vname;
        local vx = mk_var;
        mk_neg vx;
        local nx = mk_neg;
        subst_clear;
        subst_add vname, nx;
        subst_expr e;
        if err != "" {
            bound_pop;
            return 0;
        }
        e = subst_expr;
        is_pinf = true;
    }
    if is_pinf {
        limit_inf_expr e, vname;
        local r = limit_inf_expr;
        if err != "" { err = ""; r = 0; }
        if r == 0 {
            vm_gruntz e, vname;
            r = vm_gruntz;
        }
        local inf_try = false;
        if r == 0 { inf_try = true; } elif nd_kind[r] == K.Inf { inf_try = true; }
        if inf_try {
            local sr = series_inf_limit(e, vname);
            if sinf_ok { r = sr; }
        }
        bound_pop;
        if r == 0 {
            set_err "无穷极限暂不支持该形式";
            return 0;
        }
        return r;
    } else {
        limit_expr e, vname, pnt;
        bound_pop;
        if err != "" or limit_ok == false {
            if err == "" { set_err "极限无法求值"; }
            return 0;
        }
        return limit_expr;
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
    if $mode != 5 {
        local th = trig_half_tidy(tr);
        if err == "" and th != 0 { tr = th; }
    }
    if err != "" { return 0; }
    return tr;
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

list cmd_meta_names = [
    "simplify", "化简",
    "expand", "展开",
    "pow2exp",
    "diff", "求导",
    "integrate", "积分",
    "lsolve",
    "subst", "代入",
    "eval", "求值",
    "gcd", "最大公因式",
    "lcm", "最小公倍式",
    "apart", "部分分式",
    "series",
    "limit",
    "solve", "求解",
    "csolve",
    "complex",
    "factor", "因式分解",
    "isprime", "perm", "comb", "powmod", "ifactor",
    "texpand", "tlinear", "sin2cos", "cos2sin", "halftan", "tcollect", "trigcos", "trigsin", "trigtan",
    "collect",
    "purge",
    "unlimit",
    "help", "帮助",
    "groebner", "格罗布纳基",
    "trace", "rref", "rank", "inv", "nullspace", "charpoly", "eigenvals", "eigenvects",
    "assume", "assumptions", "forget",
    "laplace", "ilaplace"
];
list cmd_meta_id = [
    1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8,
    9, 9, 10, 10, 11, 11, 12, 13, 14, 14, 15, 16, 17, 17,
    18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 35, 36, 36,
    37, 38, 39, 40, 41, 42, 43, 44,
    45, 46, 47,
    48, 49
];
var cmd_used_text = false;
var cmd_used_help = false;
var cmd_out_text = "";
var cmd_last_struct = 0;

func cmd_lookup_id(name) {
    local i = 1;
    until i > length(cmd_meta_names) {
        if cmd_meta_names[i] == $name {
            return cmd_meta_id[i];
        }
        i++;
    }
    return 0;
}

func apart_canon_node(root) {
    if $root == 0 or nd_kind[$root] != K.Add { return $root; }
    return vm_laplace(15, $root, 8, 0);
}

func cmd_exec_node(cmd, is_nested) {
    cmd_used_text = false;
    cmd_used_help = false;
    cmd_out_text = "";
    cmd_last_struct = 0;
    local cid = cmd_lookup_id($cmd);
    if cid == 0 {
        if fn_lookup($cmd) > 0 {
            do_user_fn_args $cmd;
            cmd_used_text = true;
            cmd_out_text = cas_result;
            return 0;
        }
        set_err "未知命令 " & $cmd;
        if $is_nested == 0 {
            show_help;
            cmd_used_help = true;
        }
        return 0;
    } elif cid == 1 {
        if arg_count != 1 { set_err "simplify 需要 1 个参数"; return 0; }
        return cmd_simplify_node(args[1]);
    } elif cid == 2 {
        if arg_count != 1 { set_err "expand 需要 1 个参数"; return 0; }
        return cmd_expand_node(args[1]);
    } elif cid == 3 {
        cmd_last_struct = 1;
        return cmd_pow2exp_node();
    } elif cid == 4 {
        return cmd_diff_node();
    } elif cid == 5 {
        if arg_count == 4 {
            local vname = "x";
            parse_text args[2];
            if parse_ok == false or nd_kind[parse_root] != K.Var {
                set_err "积分变量必须是变量名";
                return 0;
            }
            vname = nd_txt[parse_root];
            bound_push vname;
            parse_text args[1];
            if parse_ok == false {
                bound_pop;
                set_err "无法解析表达式";
                return 0;
            }
            local f = parse_root;
            local r = defint_node(f, vname, args[3], args[4]);
            bound_pop;
            if defint_ok and r != 0 {
                if nd_kind[r] == K.UN or nd_kind[r] == K.Inf {
                    return r;
                }
                pr_expr r;
                return cmd_simplify_node(pr_out);
            }
            err = "";
            local f_clean = api_render_arg(args[1]);
            local utxt = "integrate(" & f_clean & ", " & vname & ", " & api_render_arg(args[3]) & ", " & api_render_arg(args[4]) & ")";
            if $is_nested == 0 {
                cmd_out_text = utxt;
                cmd_used_text = true;
                return 0;
            }
            local un = new_node(K.Var, 0, 0, 0, 1, utxt);
            if un != 0 {
                nd_sig[un] = "V" & utxt;
                nd_deg[un] = 0;
            }
            return un;
        } elif arg_count < 1 or arg_count > 2 {
            set_err "integrate 需要 1、2 或 4 个参数";
            return 0;
        } else {
            local vname = "x";
            if arg_count == 2 {
                parse_text args[2];
                if parse_ok == false or nd_kind[parse_root] != K.Var {
                    set_err "积分变量必须是变量名";
                    return 0;
                }
                vname = nd_txt[parse_root];
            }
            parse_text args[1];
            if parse_ok == false {
                set_err "无法解析表达式";
                return 0;
            }
            local r = vm_integrate(parse_root, vname);
            if err != "" { return 0; }
            if r == 0 {
                df_soft_unsolved = true;
                set_err "integrate 暂不支持该表达式";
                return 0;
            }
            local th = trig_half_tidy(r);
            if err == "" and th != 0 { r = th; }
            if err != "" { return 0; }
            return r;
        }
    } elif cid == 6 {
        return cmd_lsolve_node();
    } elif cid == 7 {
        return cmd_subst_node();
    } elif cid == 8 {
        return cmd_eval_node();
    } elif cid == 9 {
        return cmd_gcd_node();
    } elif cid == 10 {
        return cmd_lcm_node();
    } elif cid == 11 {
        cmd_last_struct = 1;
        if arg_count < 1 or arg_count > 2 {
            set_err "apart 需要 1 或 2 个参数";
            return 0;
        }
        local vtext = "";
        if arg_count == 2 { vtext = args[2]; }
        apart_prepare args[1], vtext;
        if err != "" { return 0; }
        if apart_state == 0 {
            if $is_nested == 1 { return apart_canon_node(apart_node); }
            return apart_node;
        } elif apart_state == 1 {
            return apart_root;
        }
        set_err "apart 无法分解该表达式";
        return 0;
    } elif cid == 12 {
        if arg_count != 3 { set_err "series 需要 3 个参数"; return 0; }
        local sb = series_build_node(args[1], args[2], args[3]);
        if err != "" { return 0; }
        return sb;
    } elif cid == 13 {
        if arg_count != 3 { set_err "limit 需要 3 个参数"; return 0; }
        local lr = limit_build_node(args[1], args[2], args[3]);
        if err != "" { return 0; }
        return lr;
    } elif cid == 14 {
        if arg_count < 1 or arg_count > 3 { set_err "solve 需要 1 到 3 个参数"; return 0; }
        local vtext = "";
        local allflag = 0;
        if arg_count >= 2 { vtext = args[2]; }
        if arg_count == 3 {
            if norm_ident(trim(args[3])) == "all" { allflag = 1; }
            else { set_err "solve 第三个参数应为 all"; return 0; }
        }
        solve_build_node args[1], vtext, allflag;
        if err == "" and solve_build_node == 0 { set_err "solve 无法求解"; }
        return solve_build_node;
    } elif cid == 15 {
        if arg_count < 1 or arg_count > 2 { set_err "csolve 需要 1 或 2 个参数"; return 0; }
        local vtext = "";
        if arg_count == 2 { vtext = args[2]; }
        csolve_build_node args[1], vtext;
        if err == "" and csolve_build_node == 0 { set_err "csolve 无法求解"; }
        return csolve_build_node;
    } elif cid == 16 {
        return cmd_complex_node();
    } elif cid == 17 {
        cmd_last_struct = 1;
        if arg_count < 1 or arg_count > 2 { set_err "因式分解需要 1 或 2 个参数"; return 0; }
        local vtext = "";
        if arg_count == 2 { vtext = args[2]; }
        factor_build_node args[1], vtext;
        if err == "" and factor_build_node == 0 { set_err "因式分解失败"; }
        return factor_build_node;
    } elif cid >= 18 and cid <= 22 {
        local op = cid - 18;
        local nargs = 1;
        if cid == 19 or cid == 20 { nargs = 2; }
        elif cid == 21 { nargs = 3; }
        local nr = cmd_number_node(op, nargs);
        if err == "" and nr == 0 { set_err "数论函数参数无效"; }
        if err == "" and $is_nested == 0 and op == 4 and nt_factor_has_open() == 1 {
            cmd_out_text = nt_factor_text();
            cmd_used_text = true;
            return 0;
        }
        return nr;
    } elif cid >= 23 and cid <= 31 {
        if cid == 28 { cmd_last_struct = 1; }
        return cmd_trigtrans_node(cid - 22);
    } elif cid == 32 {
        cmd_last_struct = 1;
        return cmd_collect_node();
    } elif cid == 33 {
        if arg_count != 1 { set_err "purge 需要 1 个参数"; return 0; }
        local nm = norm_ident(trim(args[1]));
        if is_simple_ident(nm) == false { set_err "purge 的变量无效"; return 0; }
        def_purge nm;
        if purged_found == false {
            mk_nil;
            return mk_nil;
        }
        if $is_nested == 0 {
            cmd_out_text = purged_value;
            cmd_used_text = true;
            return 0;
        }
        parse_text purged_value;
        if parse_ok == false { return 0; }
        return parse_root;
    } elif cid == 34 {
        if arg_count != 0 { set_err "unlimit 需要 0 个参数"; return 0; }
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
        return mk_bool;
    } elif cid == 35 {
        if $is_nested == 1 { set_err "help 不能嵌套"; return 0; }
        show_help;
        cmd_used_help = true;
        return 0;
    } elif cid == 36 {
        return cmd_groebner_node();
    } elif cid >= 37 and cid <= 41 {
        if arg_count != 1 {
            if cid == 37 { set_err "trace 需要 1 个参数"; }
            elif cid == 38 { set_err "rref 需要 1 个参数"; }
            elif cid == 39 { set_err "rank 需要 1 个参数"; }
            elif cid == 40 { set_err "inv 需要 1 个参数"; }
            else { set_err "nullspace 需要 1 个参数"; }
            return 0;
        }
        parse_text args[1];
        if parse_ok == false or err != "" {
            if length(err) == 0 { set_err "无法解析表达式"; }
            return 0;
        }
        return vm_linalg(cid - 36, parse_root, 0);
    } elif cid == 42 {
        if arg_count < 1 or arg_count > 2 {
            set_err "charpoly 需要 1 或 2 个参数";
            return 0;
        }
        local vname = "x";
        if arg_count == 2 {
            local vt = trim(args[2]);
            local vnm = norm_ident(vt);
            if not is_simple_ident(vt) or is_reserved_ident(vnm) or bind_lookup(vnm) != 0 {
                set_err "charpoly 的变量无效";
                return 0;
            }
            vname = vnm;
        }
        bound_push vname;
        parse_text args[1];
        if parse_ok == false or err != "" {
            bound_pop;
            if length(err) == 0 { set_err "无法解析表达式"; }
            return 0;
        }
        local cpr = vm_linalg(6, parse_root, vname);
        bound_pop;
        return cpr;
    } elif cid == 43 or cid == 44 {
        if arg_count != 1 {
            if cid == 43 { set_err "eigenvals 需要 1 个参数"; }
            else { set_err "eigenvects 需要 1 个参数"; }
            return 0;
        }
        parse_text args[1];
        if parse_ok == false or err != "" {
            if length(err) == 0 { set_err "无法解析表达式"; }
            return 0;
        }
        return vm_linalg(cid - 36, parse_root, 0);
    } elif cid == 45 {
        return cmd_assume_node();
    } elif cid == 46 {
        return cmd_assumptions_node();
    } elif cid == 47 {
        return cmd_forget_node();
    } elif cid == 48 or cid == 49 {
        if arg_count != 3 {
            if cid == 48 { set_err "laplace 需要 3 个参数"; }
            else { set_err "ilaplace 需要 3 个参数"; }
            return 0;
        }
        local v2t = trim(args[2]);
        local v3t = trim(args[3]);
        local v2 = norm_ident(v2t);
        local v3 = norm_ident(v3t);
        if not is_simple_ident(v2t) or not is_simple_ident(v3t) or is_reserved_ident(v2) or is_reserved_ident(v3) or bind_lookup(v2) != 0 or bind_lookup(v3) != 0 or v2 == v3 {
            if cid == 48 { set_err "laplace 的变量无效"; }
            else { set_err "ilaplace 的变量无效"; }
            return 0;
        }
        bound_push v2;
        bound_push v3;
        parse_text args[1];
        if parse_ok == false or err != "" {
            bound_pop;
            bound_pop;
            if length(err) == 0 { set_err "无法解析表达式"; }
            return 0;
        }
        local lpr = 0;
        if cid == 48 {
            lpr = vm_laplace(1, parse_root, v2, v3);
        } else {
            lpr = vm_laplace(2, parse_root, v3, v2);
        }
        bound_pop;
        bound_pop;
        return lpr;
    }
    return 0;
}

func cmd_groebner_node() {
    if arg_count < 1 or arg_count > 3 {
        set_err "groebner 需要 1 到 3 个参数";
        return 0;
    }
    local g_ac = arg_count;
    local g_a1 = args[1];
    local g_a2 = "";
    local g_a3 = "";
    if g_ac >= 2 { g_a2 = args[2]; }
    if g_ac >= 3 { g_a3 = args[3]; }
    solve_reset;
    gb_reset;
    solve_parse_equations g_a1;
    if err != "" or solve_neq < 1 {
        if err != "" { err = ""; }
        set_err "groebner 输入必须是多项式列表";
        return 0;
    }
    local ord_txt = "";
    local var_txt = "";
    if g_ac == 2 {
        local t2 = norm_ident(trim(g_a2));
        if t2 == "lex" or t2 == "grevlex" or t2 == "grlex" {
            ord_txt = t2;
        } else {
            var_txt = g_a2;
        }
    } elif g_ac == 3 {
        var_txt = g_a2;
        ord_txt = norm_ident(trim(g_a3));
    }
    local ord = 1;
    if ord_txt != "" {
        if ord_txt == "lex" { ord = 1; }
        elif ord_txt == "grevlex" { ord = 2; }
        elif ord_txt == "grlex" { ord = 3; }
        else {
            set_err "groebner 项序无效";
            return 0;
        }
    }
    if trim(var_txt) != "" {
        solve_parse_var_list var_txt;
        if err != "" or solve_nvars < 1 {
            err = "";
            set_err "groebner 变量列表无效";
            return 0;
        }
        if solve_nvars > 4 {
            set_err "groebner 只支持最多 4 个变量的多项式";
            return 0;
        }
        local vi = 1;
        until vi > solve_nvars {
            add solve_vars[vi] to gb_vars;
            vi++;
        }
        gb_nvars = solve_nvars;
    } else {
        poly_reset;
        local ei = 1;
        until ei > solve_neq {
            collect_vars_ast solve_eqs[ei];
            ei++;
        }
        if pv_count > 4 {
            set_err "groebner 只支持最多 4 个变量的多项式";
            return 0;
        }
        if pv_count == 0 {
            add "x" to gb_vars;
            gb_nvars = 1;
        } else {
            local vi = 1;
            until vi > pv_count {
                add pv_name[vi] to gb_vars;
                vi++;
            }
            gb_nvars = pv_count;
        }
    }
    ctb_begin K.List;
    local k = 1;
    until k > solve_neq {
        ctb_add solve_eqs[k];
        k++;
    }
    ctb_end;
    return gb_compute_from_nodes(ctb_out, 1, ord);
}

proc dispatch_function cmd {
    local r = cmd_exec_node($cmd, 0);
    if cmd_used_help {
        return 0;
    }
    if err != "" {
        cas_result = "错误：" & err;
    } elif cmd_used_text {
        cas_result = cmd_out_text;
    } elif r == 0 {
        cas_result = "错误：命令执行失败";
    } else {
        pr_expr r;
        cas_result = pr_out;
    }
}

list top_args;
var fc_start = 0;
var fc_open = 0;
var fc_close = 0;
var fc_name = 0;

func is_builtin_cmd_name(name) {
    return cmd_lookup_id($name) > 0;
}

func is_cmd_name(name) {
    return cmd_lookup_id($name) > 0 or fn_lookup($name) > 0;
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
            if name == "hold" or is_cmd_name(name) {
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
        if name == "hold" or contains_command_call(inner) == false {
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
    cmd_last_struct = 0;
    split_args $argstr;
    if err != "" {
        nested_command_node = 0;
    } elif $name == "hold" {
        nested_command_node = hold_make_node($argstr);
    } elif fn_lookup($name) > 0 {
        fn_apply_text $name, $argstr;
        if err == "" {
            nested_command_node = cmd_simplify_node(fn_call_text);
        } else { nested_command_node = 0; }
    } else {
        nested_command_node = cmd_exec_node($name, 1);
    }
}

list exp_end_stk;
var rc_raw_input = "";

func strip_outer_parens(t) {
    local s = trim($t);
    local go = true;
    until go == false or length(s) < 2 {
        if s[1] == "(" and find_close(s, 1) == length(s) {
            s = trim(substr(s, 2, length(s) - 1));
        } else {
            go = false;
        }
    }
    return s;
}

func eval_expanded_to_node(txt) {
    local stripped = strip_outer_parens($txt);
    local bn = bind_lookup(stripped);
    if bn != 0 and bind_is_struct_name(stripped) {
        cmd_last_struct = 1;
        return bn;
    }
    return cmd_simplify_node($txt);
}

proc expand_nested_text s {
    if not ("(" in $s) {
        expand_nested_text = $s;
        return 0;
    }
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
                        rep = "(" & fn_call_text & ")";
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
                    bind_add_struct ph, node, cmd_last_struct;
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
    return is_builtin_cmd_name($n) or is_known_specfunc($n) or $n == "sin" or $n == "cos" or $n == "tan" or $n == "csc" or $n == "sec" or $n == "cot" or $n == "exp" or $n == "ln" or $n == "log" or $n == "sqrt" or $n == "abs" or $n == "asin" or $n == "acos" or $n == "atan" or $n == "arctan" or $n == "sgn" or $n == "re" or $n == "im" or $n == "conj" or $n == "arg" or $n == "makelist" or $n == "cross" or $n == "dot" or $n == "transpose" or $n == "det" or $n == "mod" or $n == "length" or $n == "unitv" or $n == "approx" or $n == "purge" or $n == "sum" or $n == "prod" or $n == "cat" or $n == "hold" or $n == "nil" or $n == "pi" or $n == "e" or $n == "euler_gamma" or $n == "eulergamma" or $n == "i" or $n == "oo" or $n == "inf" or $n == "infinity" or $n == "undef" or $n == "true" or $n == "false" or $n == "help";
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
list fnh_txt;
list fnh_map;
list fnh_mode;

func fnh_map_lookup(mstr, nm) {
    if $mstr == "" { return ""; }
    local key = "|" & $nm & ":";
    local pos = find_sub($mstr, key);
    if pos == 0 { return ""; }
    local vs = pos + length(key);
    local ve = vs;
    until ve > length($mstr) or $mstr[ve] == "|" {
        ve++;
    }
    if ve == vs { return "__SHD__"; }
    return substr($mstr, vs, ve - 1);
}

func fnh_is_param(nm) {
    local k = 1;
    until k > length(fn_pnames) {
        if fn_pnames[k] == $nm { return k; }
        k++;
    }
    return 0;
}

func fnh_ident_in_text(txt, ident) {
    local i = 1;
    local n = length($txt);
    until i > n {
        local c = $txt[i];
        if is_alpha_char(c) or c == "_" {
            local st = i;
            until i > n or not is_ident_char($txt[i]) { i++; }
            if norm_ident(substr($txt, st, i - 1)) == $ident {
                return true;
            }
        } else {
            i++;
        }
    }
    return false;
}

func fnh_any_aval_uses(ident) {
    local k = 1;
    until k > length(fn_avals) {
        if fnh_ident_in_text(fn_avals[k], $ident) { return true; }
        k++;
    }
    return false;
}

func fnh_fresh_bv(seq, body) {
    local s = $seq + 1;
    local cand = "__bv" & s;
    until not fnh_ident_in_text($body, cand) and not fnh_any_aval_uses(cand) {
        s++;
        cand = "__bv" & s;
    }
    return cand;
}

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
            local body = fn_body[id];
            delete fnh_txt;
            delete fnh_map;
            delete fnh_mode;
            add body to fnh_txt;
            add "|" to fnh_map;
            add 0 to fnh_mode;
            local out = "";
            local bv_seq = 0;
            until length(fnh_txt) == 0 or err != "" {
                local top = length(fnh_txt);
                local cur_t = fnh_txt[top];
                local cur_m = fnh_map[top];
                local cur_md = fnh_mode[top];
                delete fnh_txt[top];
                delete fnh_map[top];
                delete fnh_mode[top];
                if cur_md == 1 {
                    out &= cur_t;
                    if length(out) > 4096 { set_err "表达式过大"; }
                } else {
                    local pos = 1;
                    local blen = length(cur_t);
                    local broke = false;
                    until pos > blen or broke or err != "" {
                        local c = cur_t[pos];
                        if is_alpha_char(c) or c == "_" {
                            local st = pos;
                            until pos > blen or not is_ident_char(cur_t[pos]) {
                                pos++;
                            }
                            local tok = substr(cur_t, st, pos - 1);
                            local ntok = norm_ident(tok);
                            local j = skip_spaces(cur_t, pos);
                            if j <= blen and cur_t[j] == "(" and (ntok == "hold" or ntok == "purge" or ntok == "forget" or ntok == "assumptions" or is_binding_cmd(ntok)) {
                                local cl = find_close(cur_t, j);
                                if cl > 0 {
                                    if ntok == "hold" or ntok == "purge" or ntok == "forget" or ntok == "assumptions" {
                                        out &= substr(cur_t, st, cl);
                                        pos = cl + 1;
                                    } else {
                                        local rest = substr(cur_t, cl + 1, blen);
                                        local inner = substr(cur_t, j + 1, cl - 1);
                                        split_args_to_ad inner;
                                        local nac = length(ad_args);
                                        local new_m = cur_m;
                                        local wrap_bv = "";
                                        local wrap_val = "";
                                        local impl_bv = "";
                                        local is_se = (ntok == "subst" or ntok == "代入" or ntok == "eval" or ntok == "求值");
                                        local is_calc = (ntok == "diff" or ntok == "求导" or ntok == "integrate" or ntok == "积分");
                                        if is_se and nac >= 2 {
                                            local ai = 2;
                                            until ai > nac {
                                                local eq = find_top_eq(ad_args[ai]);
                                                if eq > 1 {
                                                    local bvn = norm_ident(trim(substr(ad_args[ai], 1, eq - 1)));
                                                    if is_simple_ident(bvn) {
                                                        if fnh_any_aval_uses(bvn) {
                                                            local nbv = fnh_fresh_bv(bv_seq, body);
                                                            bv_seq++;
                                                            new_m = "|" & bvn & ":" & nbv & new_m;
                                                        } elif fnh_is_param(bvn) > 0 {
                                                            new_m = "|" & bvn & ":" & new_m;
                                                        }
                                                    }
                                                }
                                                ai++;
                                            }
                                        } elif nac == 1 and is_calc {
                                            local pm = fnh_is_param("x");
                                            if pm > 0 or fnh_any_aval_uses("x") {
                                                local nbv = fnh_fresh_bv(bv_seq, body);
                                                bv_seq++;
                                                new_m = "|x:" & nbv & new_m;
                                                impl_bv = nbv;
                                                if pm > 0 {
                                                    wrap_bv = nbv;
                                                    wrap_val = fn_avals[pm];
                                                }
                                            }
                                        } elif nac >= 2 {
                                            local a2 = trim(ad_args[2]);
                                            local eq2 = find_top_eq(a2);
                                            local bcsv = "";
                                            if eq2 > 1 {
                                                local bvn = trim(substr(a2, 1, eq2 - 1));
                                                if is_simple_ident(bvn) { bcsv = norm_ident(bvn); }
                                            } elif is_simple_ident(a2) {
                                                bcsv = norm_ident(a2);
                                            } elif (ntok == "solve" or ntok == "求解" or ntok == "csolve") and length(a2) >= 2 and ((a2[1] == "{" and a2[length(a2)] == "}") or (a2[1] == "[" and a2[length(a2)] == "]")) {
                                                local vs = substr(a2, 2, length(a2) - 1);
                                                local vst = 1;
                                                local vi = 1;
                                                until vi > length(vs) + 1 {
                                                    if vi > length(vs) or vs[vi] == "," {
                                                        local part = trim(substr(vs, vst, vi - 1));
                                                        if is_simple_ident(part) { bcsv = merge_skip_csv(bcsv, norm_ident(part)); }
                                                        vst = vi + 1;
                                                    }
                                                    vi++;
                                                }
                                            }
                                            if bcsv != "" {
                                                local si = 1;
                                                local sst = 1;
                                                until si > length(bcsv) + 1 {
                                                    if si > length(bcsv) or bcsv[si] == "," {
                                                        local bvn = substr(bcsv, sst, si - 1);
                                                        local pm = fnh_is_param(bvn);
                                                        local wrap_ok = (ntok == "diff" or ntok == "求导") and eq2 == 0;
                                                        if not wrap_ok and (ntok == "integrate" or ntok == "积分") and nac == 2 { wrap_ok = true; }
                                                        if not wrap_ok and ntok == "charpoly" and nac == 2 { wrap_ok = true; }
                                                        if pm > 0 and wrap_ok {
                                                            local nbv = fnh_fresh_bv(bv_seq, body);
                                                            bv_seq++;
                                                            new_m = "|" & bvn & ":" & nbv & new_m;
                                                            wrap_bv = nbv;
                                                            wrap_val = fn_avals[pm];
                                                        } elif fnh_any_aval_uses(bvn) {
                                                            local nbv = fnh_fresh_bv(bv_seq, body);
                                                            bv_seq++;
                                                            new_m = "|" & bvn & ":" & nbv & new_m;
                                                            if wrap_ok {
                                                                wrap_bv = nbv;
                                                                wrap_val = bvn;
                                                            }
                                                        } elif pm > 0 {
                                                            new_m = "|" & bvn & ":" & new_m;
                                                        }
                                                        sst = si + 1;
                                                    }
                                                    si++;
                                                }
                                            }
                                            if (ntok == "laplace" or ntok == "ilaplace") and nac >= 3 {
                                                local a3 = trim(ad_args[3]);
                                                if is_simple_ident(a3) {
                                                    local bv3 = norm_ident(a3);
                                                    local pm3 = fnh_is_param(bv3);
                                                    if pm3 > 0 {
                                                        local nbv3 = fnh_fresh_bv(bv_seq, body);
                                                        bv_seq++;
                                                        new_m = "|" & bv3 & ":" & nbv3 & new_m;
                                                        wrap_bv = nbv3;
                                                        wrap_val = fn_avals[pm3];
                                                    } elif fnh_any_aval_uses(bv3) {
                                                        local nbv3 = fnh_fresh_bv(bv_seq, body);
                                                        bv_seq++;
                                                        new_m = "|" & bv3 & ":" & nbv3 & new_m;
                                                        wrap_bv = nbv3;
                                                        wrap_val = bv3;
                                                    }
                                                }
                                            }
                                        }
                                        if rest != "" {
                                            add rest to fnh_txt; add cur_m to fnh_map; add 0 to fnh_mode;
                                        }
                                        if wrap_bv != "" {
                                            local wv = wrap_val;
                                            if wv == "" { wv = "0"; }
                                            add ", " & wrap_bv & " = (" & wv & "))" to fnh_txt; add "" to fnh_map; add 1 to fnh_mode;
                                        }
                                        add ")" to fnh_txt; add "" to fnh_map; add 1 to fnh_mode;
                                        if impl_bv != "" {
                                            add ", " & impl_bv to fnh_txt; add "" to fnh_map; add 1 to fnh_mode;
                                        }
                                        local ai = nac;
                                        until ai < 1 {
                                            local arg_s = ad_args[ai];
                                            if ai == 1 {
                                                add arg_s to fnh_txt; add new_m to fnh_map; add 0 to fnh_mode;
                                            } elif ai == 2 and not is_se {
                                                local eq2 = find_top_eq(arg_s);
                                                if eq2 > 0 {
                                                    add substr(arg_s, eq2 + 1, length(arg_s)) to fnh_txt; add cur_m to fnh_map; add 0 to fnh_mode;
                                                    add substr(arg_s, 1, eq2) to fnh_txt; add new_m to fnh_map; add 0 to fnh_mode;
                                                } else {
                                                    add arg_s to fnh_txt; add new_m to fnh_map; add 0 to fnh_mode;
                                                }
                                            } elif ai == 3 and (ntok == "laplace" or ntok == "ilaplace") {
                                                add arg_s to fnh_txt; add new_m to fnh_map; add 0 to fnh_mode;
                                            } elif is_se and find_top_eq(arg_s) > 0 {
                                                local eq2 = find_top_eq(arg_s);
                                                add substr(arg_s, eq2 + 1, length(arg_s)) to fnh_txt; add cur_m to fnh_map; add 0 to fnh_mode;
                                                add substr(arg_s, 1, eq2) to fnh_txt; add new_m to fnh_map; add 0 to fnh_mode;
                                            } else {
                                                add arg_s to fnh_txt; add cur_m to fnh_map; add 0 to fnh_mode;
                                            }
                                            if ai > 1 {
                                                add ", " to fnh_txt; add "" to fnh_map; add 1 to fnh_mode;
                                            }
                                            ai--;
                                        }
                                        if wrap_bv != "" { out &= "subst("; }
                                        out &= substr(cur_t, st, j);
                                        broke = true;
                                    }
                                }
                            }
                            if not broke {
                                local mr = fnh_map_lookup(cur_m, ntok);
                                if mr == "__SHD__" {
                                    out &= tok;
                                } elif mr != "" {
                                    out &= mr;
                                } else {
                                    local matched = fnh_is_param(ntok);
                                    if matched > 0 {
                                        local val = fn_avals[matched];
                                        if val == "" { val = "0"; }
                                        out &= "(" & val & ")";
                                    } else {
                                        out &= tok;
                                    }
                                }
                            }
                        } elif is_digit_char(c) {
                            local st = pos;
                            local dot = false;
                            until pos > blen or (not is_digit_char(cur_t[pos]) and (cur_t[pos] != "." or dot)) {
                                if cur_t[pos] == "." { dot = true; }
                                pos++;
                            }
                            if pos <= blen and (cur_t[pos] == "e" or cur_t[pos] == "E") {
                                local ej = pos + 1;
                                if ej <= blen and (cur_t[ej] == "+" or cur_t[ej] == "-") { ej++; }
                                local ed = 0;
                                until ej > blen or not is_digit_char(cur_t[ej]) {
                                    ed++;
                                    ej++;
                                }
                                if ed > 0 { pos = ej; }
                            }
                            out &= substr(cur_t, st, pos - 1);
                        } else {
                            out &= c;
                            pos++;
                        }
                        if length(out) > 4096 { set_err "表达式过大"; }
                    }
                }
            }
            delete fnh_txt;
            delete fnh_map;
            delete fnh_mode;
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
            if err == "" {
                local r = eval_expanded_to_node(expand_nested_text);
                if err != "" or r == 0 {
                    cas_result = "错误：" & err;
                } else {
                    pr_expr r;
                    cas_result = pr_out;
                }
            }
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
    as_forget_var $n;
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
    return $nm == "diff" or $nm == "求导" or $nm == "integrate" or $nm == "积分" or $nm == "limit" or $nm == "series" or $nm == "solve" or $nm == "求解" or $nm == "csolve" or $nm == "factor" or $nm == "因式分解" or $nm == "apart" or $nm == "部分分式" or $nm == "collect" or $nm == "makelist" or $nm == "sum" or $nm == "prod" or $nm == "subst" or $nm == "代入" or $nm == "eval" or $nm == "求值" or $nm == "charpoly" or $nm == "laplace" or $nm == "ilaplace";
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
    if nac == 1 {
        if $nm == "diff" or $nm == "求导" or $nm == "integrate" or $nm == "积分" {
            return "x";
        }
        if $nm == "solve" or $nm == "求解" or $nm == "csolve" or $nm == "factor" or $nm == "因式分解" or $nm == "apart" or $nm == "部分分式" {
            local s1 = ad_args[1];
            local i1 = 1;
            local n1 = length(s1);
            local c_cnt = 0;
            until i1 > n1 {
                local c = s1[i1];
                if is_alpha_char(c) or c == "_" {
                    local st = i1;
                    until i1 > n1 or not is_ident_char(s1[i1]) { i1++; }
                    local j1 = skip_spaces(s1, i1);
                    if not (j1 <= n1 and s1[j1] == "(") {
                        local idn = norm_ident(substr(s1, st, i1 - 1));
                        if not is_reserved_ident(idn) {
                            if not skip_csv_has(bv, idn) {
                                bv = merge_skip_csv(bv, idn);
                                c_cnt++;
                            }
                        }
                    }
                } else {
                    i1++;
                }
            }
            if skip_csv_has(bv, "x") { return "x"; }
            if c_cnt == 1 { return bv; }
            return "";
        }
        return "";
    }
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
    if $nm == "laplace" or $nm == "ilaplace" {
        if is_simple_ident(a2) { bv = merge_skip_csv(bv, norm_ident(a2)); }
        if nac >= 3 {
            local a3 = trim(ad_args[3]);
            if is_simple_ident(a3) { bv = merge_skip_csv(bv, norm_ident(a3)); }
        }
        return bv;
    }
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

func apply_defs_once(s, base_skip) {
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
                    if j <= tlen and cur_t[j] == "(" and (nm == "hold" or nm == "purge" or nm == "forget" or nm == "assumptions") {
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
                                } elif ai == 3 and (nm == "laplace" or nm == "ilaplace") {
                                    add arg_s to ad_stk_txt;
                                    add "" to ad_stk_skip;
                                    add 1 to ad_stk_mode;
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

func apply_defs_scoped(s, base_skip) {
    if length(def_name) == 0 { return $s; }
    local cur = $s;
    local pass = 0;
    until pass >= 16 or err != "" {
        local nxt = apply_defs_once(cur, $base_skip);
        if err != "" { return ""; }
        if nxt == cur { return nxt; }
        cur = nxt;
        pass++;
    }
    return cur;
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

var hold_ok = false;

func hold_inner(s) {
    hold_ok = false;
    local t = trim($s);
    local open = find_char(t, "(");
    if open > 1 and norm_ident(trim(substr(t, 1, open - 1))) == "hold" {
        local close = find_close(t, open);
        if close != 0 and close == length(t) {
            hold_ok = true;
            return trim(substr(t, open + 1, close - 1));
        }
    }
    return "";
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
                    if nm == "hold" or nm == "purge" or nm == "forget" or nm == "assumptions" or nm == "assume" {
                        return true;
                    }
                    split_args_to_ad inner;
                    local bvars = extract_bvars_from_ad(nm);
                    local nac = length(ad_args);
                    if nac == 1 and (nm == "solve" or nm == "求解" or nm == "csolve" or nm == "factor" or nm == "因式分解" or nm == "apart" or nm == "部分分式") {
                        bvars = "";
                    }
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
                        } elif ai == 3 and (nm == "laplace" or nm == "ilaplace") {
                            # bound variable argument
                        } else {
                            if text_uses_ident_except(ad_args[ai], $params_csv, "") {
                                return true;
                            }
                        }
                        ai++;
                    }
                    i = cl + 1;
                } elif func_kind(nm) < 0 and not is_known_specfunc(nm) and nm != "complex" and nm != "re" and nm != "im" and nm != "conj" and nm != "arg" and nm != "approx" and nm != "length" and nm != "unitv" and nm != "transpose" and nm != "det" {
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

proc api_expand_args {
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
    }
}

proc run_eval_body raw_in {
    local tin = trim($raw_in);
    local hi = hold_inner(tin);
    if hold_ok {
        cas_result = hi;
        return 0;
    }
    local is_top_sum_prod = false;
    local ro = find_char(tin, "(");
    if ro > 1 {
        local rc = find_close(tin, ro);
        if rc == length(tin) {
            local rcmd = norm_ident(trim(substr(tin, 1, ro - 1)));
            if rcmd == "sum" or rcmd == "prod" {
                is_top_sum_prod = true;
            }
        }
    }
    local einput = apply_defs_scoped(tin, "");
    local open = find_char(einput, "(");
    local handled = false;
    local apint = approx_integral_inner(einput);
    if apint != 0 and err == "" {
        split_args apint;
        if arg_count == 4 {
            api_expand_args;
            if err == "" {
                do_approx_integral_args;
            }
            handled = true;
        }
    }
    if err == "" and handled == false and open > 0 {
        local close = find_close(einput, open);
        if close == 0 {
            set_err "括号不匹配";
            handled = true;
        } else {
            local tail = trim(substr(einput, close + 1, length(einput)));
            if tail == "" {
                local cmd = norm_ident(trim(substr(einput, 1, open - 1)));
                if is_cmd_name(cmd) {
                    split_args substr(einput, open + 1, close - 1);
                    if err == "" {
                        api_expand_args;
                        if err == "" {
                            dispatch_function cmd;
                            if (cmd == "integrate" or cmd == "积分") and df_soft_unsolved and err == "integrate 暂不支持该表达式" {
                                err = "";
                                cas_result = $raw_in;
                            }
                        }
                    }
                    handled = true;
                }
            }
        }
    }
    if err == "" and handled == false {
        if norm_ident(einput) == "help" {
            show_help;
        } else {
            expand_nested_text einput;
            if err == "" {
                local r = eval_expanded_to_node(expand_nested_text);
                if err != "" {
                    cas_result = "错误：" & err;
                } elif r == 0 {
                    if err == "" { set_err "无法解析表达式"; }
                    cas_result = "错误：" & err;
                } else {
                    pr_expr r;
                    cas_result = pr_out;
                }
            }
            if is_top_sum_prod and soft_unsolved_sum and (err == "sum 范围必须是整数" or err == "符号求和只支持多项式") {
                err = "";
                cas_result = $raw_in;
            }
        }
    }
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
    local assign_at = find_top_eq(input);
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
        run_eval_body rhs;
        if err == "" and cas_help {
            cas_help = false;
            set_err "定义格式错误";
        }
        if err != "" {
            cas_result = "错误：" & err;
        } else {
            def_set norm_ident(lhs), cas_result;
            cas_result = lhs & " = " & cas_result;
        }
    } elif length(input) > MAX_INPUT {
        set_err "输入过长";
    } elif is_blank(input) {
        show_help;
    } else {
        run_eval_body raw_input;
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
