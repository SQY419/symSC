costumes "assets/cas-character.svg", "assets/case_O.svg" as "case_O";
%include lib/consts
%include lib/util
%include lib/num
%include lib/big
%include lib/number
%include lib/arena
%include lib/algebra
%include lib/combine
%include lib/trig
%include lib/trigtrans
%include lib/pow2exp
%include lib/collect
%include lib/polycheck
%include lib/rationalize
%include lib/sign
%include lib/exact
%include lib/sum
%include lib/bigfrac
%include lib/sqrtpoly
%include lib/rules
%include lib/poly
%include lib/bipoly
%include lib/ngcd
%include lib/bind
%include lib/lex
%include lib/subst
%include lib/makelist
%include lib/parse
%include lib/print
%include lib/diff
%include lib/expand
%include lib/fracadd
%include lib/eval
%include lib/approx
%include lib/complex
%include lib/series
%include lib/limitinf
%include lib/vmids
%include lib/vmprog
%include lib/vm
%include lib/solve
%include lib/csolve
%include lib/solvex
%include lib/symsum
%include lib/integrate
%include lib/risch
%include lib/groebner
%include lib/apart
%include lib/lsolve
%include lib/mfactor
%include lib/factor
%include lib/assume
%include lib/specfunc
%include lib/api

list results;
list history;

proc push_history line {
    insert $line at history[1];
    if length(history) > 200 {
        delete history[length(history)];
    }
}

list err_zh = ["acos 的定义域错误", "asin 的定义域错误", "collect 需要 2 个参数", "eval 需要 1 个参数", "expand 需要 1 个参数", "gcd 需要 2 个参数", "help 不能嵌套", "lcm 需要 2 个参数", "limit 需要 3 个参数", "ln 的定义域错误", "log 的定义域错误", "series 需要 3 个参数", "simplify 需要 1 个参数", "sqrt 的定义域错误", "subst 需要至少 2 个参数", "一元运算缺少操作数", "三角变换需要 1 个参数", "代入右侧表达式错误", "代入左侧必须是变量", "代入格式应为 变量=表达式", "代入缺少右侧表达式", "函数只接受一个参数", "函数缺少参数", "多项式 gcd 计算失败", "多项式 lcm 除法失败", "多项式系数除零", "展开项过多", "嵌套过深", "括号不匹配", "括号或函数未闭合", "指数不是有限数", "指数过大", "数值不是有限数", "数值乘法溢出", "数值加法溢出", "数值结果不是有限数", "数值超出安全整数范围", "数字格式错误", "数字缺少数字位", "无法解析的记号", "未赋值变量", "极限不存在（趋于无穷）", "极限无法求值", "极限无法直接求值", "极限无法确定", "求导变量必须是变量名", "表达式不完整", "表达式过大", "负数的非整数次幂需要复数", "输入过长", "运算符缺少操作数", "除数为零", "零的负次幂无定义", "collect 的变量无效", "gcd 只支持多项式", "lcm 只支持多项式", "lcm 除法失败", "limit 的变量无效", "modular gcd 失败", "n 元 gcd 规模超限", "n 元 lcm 失败", "n 元 lcm 规模超限", "series 的变量无效", "series 第二个参数应为 x=点", "series 阶数无效", "无穷极限暂不支持该形式", "索引越界", "索引必须是整数", "对象不可索引", "索引只能有一个表达式", "索引括号不匹配", "makelist 需要 4 个参数", "makelist 变量无效", "makelist 范围必须是整数", "makelist 参数错误", "makelist 参数为空", "makelist 括号不匹配", "容器形状不匹配", "向量长度不匹配", "矩阵尺寸不匹配", "矩阵与向量尺寸不匹配", "容器与标量不能相加", "容器乘法不支持", "不支持向量乘矩阵", "定义格式错误", "cross 需要两个三维向量", "transpose 需要矩阵", "矩阵行长度不一致", "det 需要方阵", "零向量没有单位向量", "purge 需要 1 个参数", "purge 的变量无效", "未知函数", "函数参数个数不匹配", "函数递归过深", "sum 范围必须是整数", "sum 范围过大", "sum/prod 需要 1 或 4 个参数", "cat 需要 2 个参数", "cat 需要两个容器", "solve 的变量无效", "solve 方程格式错误", "solve 只支持多项式方程", "solve 方程有无穷多解", "solve 方程组暂只支持一次方程组", "solve 方程组有无穷多解", "solve 方程组缺少变量", "solve 无法求解", "solve 方程过多", "因式分解需要 1 或 2 个参数", "因式分解的变量无效", "因式分解暂只支持一元多项式", "因式分解只支持多项式", "因式分解规模超限", "因式分解失败", "符号求和只支持多项式", "符号求和规模超限", "积分变量必须是变量名", "integrate 暂不支持该表达式", "极限不存在（两侧不同）", "lsolve 需要 1 个参数", "lsolve 输入必须是矩阵", "lsolve 矩阵为空", "lsolve 矩阵至少需要系数列和右端列", "lsolve 矩阵行长度不一致", "lsolve 方程组有无穷多解", "lsolve 无法求解", "cross 需要 2 个参数", "diff 无法求导", "diff 需要 1 到 3 个参数", "dot 需要 2 个参数", "mod 需要 2 个参数", "mod 需要整数参数", "列表元素不在列表内", "列表元素为空", "列表括号不匹配", "列表括号未闭合", "数论函数参数个数错误", "数论函数参数无效", "数论函数需要整数", "无法解析表达式", "未知多参数函数", "模数为零", "求导点表达式错误", "求导阶数无效", "solve 暂不支持该方程", "solve 需要指定变量", "series 无法在该点展开", "solve 需要 1 到 3 个参数", "solve 第三个参数应为 all", "unlimit 需要 0 个参数", "integrate 需要 1、2 或 4 个参数", "pow2exp 需要 1 个参数", "apart 需要 1 或 2 个参数", "apart 的变量无效", "apart 无法分解该表达式", "complex 需要 2 个参数", "无法对复数直接求值", "csolve 需要 1 或 2 个参数", "csolve 只支持单个方程", "csolve 只支持多项式方程", "csolve 暂不支持该高次方程", "csolve 方程有无穷多解", "csolve 无法求解", "perm 参数无效", "comb 参数无效", "powmod 需要非负指数和正模数", "solve 暂不支持该方程组", "数值溢出", "pow2exp 无法重写该表达式", "makelist 范围过大", "length 需要列表或向量", "容器元素无效", "数值格式错误", "数值指数格式错误", "数值指数溢出", "数值超出表示范围", "部分分式化简失败", "部分分式构造失败", "部分分式系数溢出", "部分分式累加溢出", "groebner 需要 1 到 3 个参数", "groebner 输入必须是多项式列表", "groebner 变量列表无效", "groebner 只支持最多 4 个变量的多项式", "groebner 项序无效", "groebner 规模超限", "不支持连续比较", "阶乘参数必须是非负整数", "阶乘参数过大", "gamma 的定义域错误", "acosh 的定义域错误", "atanh 的定义域错误", "trace 需要方阵", "inv 需要方阵", "charpoly 需要方阵", "eigenvals 需要方阵", "eigenvects 需要方阵", "矩阵参数无效", "矩阵不可逆", "laplace 暂不支持该表达式", "ilaplace 需要真分式", "ilaplace 暂不支持该表达式", "假设条件矛盾", "assume 参数无效", "assume 需要至少 1 个参数", "assumptions 需要 0 个参数", "forget 的变量无效", "solve 暂不支持该不等式", "solve 不等式不支持复数", "trace 需要 1 个参数", "rref 需要 1 个参数", "rank 需要 1 个参数", "inv 需要 1 个参数", "nullspace 需要 1 个参数", "charpoly 需要 1 或 2 个参数", "charpoly 的变量无效", "eigenvals 需要 1 个参数", "eigenvects 需要 1 个参数", "laplace 需要 3 个参数", "laplace 的变量无效", "ilaplace 需要 3 个参数", "ilaplace 的变量无效", "Psi 的阶数必须是非负整数", "Psi 的阶数过大", "Psi 的定义域错误", "Psi 需要 1 或 2 个参数", "zeta 目前只支持实数 s > 1", "unitv 需要向量", "命令执行失败", "指数为负", "无法求数值近似", "rootOf 需要系数向量和根序号", "rootOf 参数无效", "charpoly 的变量与矩阵元素冲突", "ans 历史记录为空", "ans 索引超出范围"];
list err_en = ["acos domain error", "asin domain error", "collect expects 2 arguments", "eval expects 1 argument", "expand expects 1 argument", "gcd expects 2 arguments", "help cannot be nested", "lcm expects 2 arguments", "limit expects 3 arguments", "ln domain error", "log domain error", "series expects 3 arguments", "simplify expects 1 argument", "sqrt domain error", "subst expects at least 2 arguments", "Missing unary operand", "trig transform expects 1 argument", "Invalid substitution right-hand expression", "Substitution left side must be a variable", "Substitution format must be variable=expression", "Substitution is missing right-hand expression", "Function takes exactly one argument", "Function is missing an argument", "Polynomial gcd failed", "Polynomial lcm division failed", "Polynomial coefficient division by zero", "Too many expanded terms", "Nesting too deep", "Mismatched parentheses", "Unclosed parenthesis or function", "Exponent is not finite", "Exponent too large", "Value is not finite", "Numeric multiplication overflow", "Numeric addition overflow", "Numeric result is not finite", "Numeric value exceeds safe integer range", "Invalid number format", "Number is missing digits", "Unrecognized token", "Undefined variable", "Limit does not exist (goes to infinity)", "Limit cannot be evaluated", "Limit cannot be evaluated directly", "Limit cannot be determined", "Differentiation variable must be a variable name", "Incomplete expression", "Expression too large", "Negative base with non-integer exponent needs complex numbers", "Input too long", "Missing operator number", "Division by zero", "Zero to a negative power is undefined", "Invalid collect variable", "gcd only supports polynomials", "lcm only supports polynomials", "lcm division failed", "Invalid limit variable", "Modular gcd failed", "n-ary gcd size limit exceeded", "n-ary lcm failed", "n-ary lcm size limit exceeded", "Invalid series variable", "series second argument must be x=point", "Series order is invalid", "Infinite limit form not supported", "Index out of range", "Index must be an integer", "Object is not indexable", "Index must be a single expression", "Mismatched index brackets", "makelist requires 4 arguments", "Invalid makelist variable", "makelist range must be integers", "makelist argument error", "Empty makelist argument", "Mismatched makelist parentheses", "Container shape mismatch", "Vector length mismatch", "Matrix dimensions mismatch", "Matrix/vector dimensions mismatch", "Cannot add container and scalar", "Container multiplication is not supported", "Vector times matrix is not supported", "Invalid definition", "cross requires two 3D vectors", "transpose requires a matrix", "Matrix rows have different lengths", "det requires a square matrix", "Zero vector has no unit vector", "purge expects 1 argument", "Invalid purge variable", "Unknown function", "Function argument count mismatch", "Function recursion too deep", "sum range must be integers", "sum range is too large", "sum/prod requires 1 or 4 arguments", "cat requires 2 arguments", "cat requires two containers", "Invalid solve variable", "Invalid solve equation", "solve only supports polynomial equations", "solve equation has infinitely many solutions", "solve systems support only linear equations", "solve system has infinitely many solutions", "solve system is missing variables", "solve could not solve the equation", "Too many solve equations", "factor expects 1 or 2 arguments", "Invalid factor variable", "factor currently supports univariate polynomials only", "factor only supports polynomials", "factor size limit exceeded", "Factorization failed", "Symbolic sum only supports polynomials", "Symbolic sum size limit exceeded", "Integration variable must be a variable name", "integrate does not support this expression yet", "Limit does not exist (different one-sided limits)", "lsolve expects 1 argument", "lsolve input must be a matrix", "lsolve matrix is empty", "lsolve matrix needs coefficient and rhs columns", "lsolve matrix rows have different lengths", "lsolve system has infinitely many solutions", "lsolve could not solve the system", "cross expects 2 arguments", "diff could not differentiate", "diff expects 1 to 3 arguments", "dot expects 2 arguments", "mod expects 2 arguments", "mod requires integer arguments", "List element outside a list", "Empty list element", "Mismatched list brackets", "Unclosed list bracket", "Number theory function argument count error", "Invalid number theory argument", "Number theory function requires integers", "Cannot parse expression", "Unknown multi-argument function", "Modulus is zero", "Invalid differentiation point", "Derivative order is invalid", "solve does not support this equation yet", "solve requires a variable", "series cannot expand at this point", "solve expects 1 to 3 arguments", "solve third argument must be all", "unlimit expects 0 arguments", "integrate expects 1, 2, or 4 arguments", "pow2exp expects 1 argument", "apart expects 1 or 2 arguments", "Invalid apart variable", "apart cannot decompose this expression", "complex expects 2 arguments", "Cannot evaluate a complex number directly", "csolve expects 1 or 2 arguments", "csolve supports a single equation only", "csolve only supports polynomial equations", "csolve does not support this higher-degree equation yet", "csolve equation has infinitely many solutions", "csolve could not solve the equation", "Invalid perm argument", "Invalid comb argument", "powmod requires non-negative exponent and positive modulus", "solve does not support this system yet", "Numeric overflow", "pow2exp cannot rewrite this expression", "makelist range is too large", "length requires a list or vector", "Invalid container element", "Invalid numeric format", "Invalid numeric exponent format", "Numeric exponent overflow", "Numeric value out of range", "Partial fraction simplification failed", "Partial fraction construction failed", "Partial fraction coefficient overflow", "Partial fraction accumulation overflow", "groebner expects 1 to 3 arguments", "groebner input must be a polynomial list", "Invalid groebner variable list", "groebner supports polynomials in at most 4 variables", "Invalid groebner monomial order", "groebner size limit exceeded", "Chained comparison is not supported", "Factorial requires a non-negative integer", "Factorial argument is too large", "gamma domain error", "acosh domain error", "atanh domain error", "trace requires a square matrix", "inv requires a square matrix", "charpoly requires a square matrix", "eigenvals requires a square matrix", "eigenvects requires a square matrix", "Invalid matrix argument", "Matrix is singular", "laplace does not support this expression yet", "ilaplace requires a strictly proper rational expression", "ilaplace does not support this expression yet", "Contradictory assumption", "Invalid assume argument", "assume expects at least 1 argument", "assumptions expects 0 arguments", "Invalid forget variable", "solve does not support this inequality yet", "solve inequalities do not support complex numbers", "trace expects 1 argument", "rref expects 1 argument", "rank expects 1 argument", "inv expects 1 argument", "nullspace expects 1 argument", "charpoly expects 1 or 2 arguments", "Invalid charpoly variable", "eigenvals expects 1 argument", "eigenvects expects 1 argument", "laplace expects 3 arguments", "Invalid laplace variable", "ilaplace expects 3 arguments", "Invalid ilaplace variable", "Psi order must be a non-negative integer", "Psi order is too large", "Psi domain error", "Psi expects 1 or 2 arguments", "zeta currently supports real s > 1 only", "unitV requires a vector", "Command execution failed", "Negative exponent", "Cannot compute numerical approximation", "rootOf requires a coefficient vector and root index", "Invalid rootOf arguments", "charpoly variable conflicts with matrix entries", "ans history is empty", "ans index out of range"];
list err_fn = ["eval", "eval", "api", "api", "api", "api", "api", "api", "api", "eval", "eval", "api", "api", "eval", "api", "tokenizer", "api", "subst", "subst", "subst", "subst", "tokenizer", "tokenizer", "gcd", "lcm", "gcd", "expand", "api", "tokenizer", "tokenizer", "eval", "eval", "eval", "eval", "eval", "eval", "eval", "tokenizer", "tokenizer", "tokenizer", "eval", "limit", "limit", "limit", "limit", "diff", "tokenizer", "tokenizer", "eval", "tokenizer", "tokenizer", "eval", "eval", "collect", "gcd", "lcm", "lcm", "limit", "gcd", "gcd", "lcm", "lcm", "series", "series", "series", "limit", "index", "index", "index", "index", "index", "makelist", "makelist", "makelist", "makelist", "makelist", "makelist", "container", "vector", "matrix", "matrix", "container", "container", "vector", "definition", "cross", "transpose", "transpose", "det", "unitV", "purge", "purge", "function", "function", "function", "sum", "sum", "sum", "cat", "cat", "solve", "solve", "solve", "solve", "solve", "solve", "solve", "solve", "solve", "factor", "factor", "factor", "factor", "factor", "factor", "sum", "sum", "integrate", "integrate", "limit", "lsolve", "lsolve", "lsolve", "lsolve", "lsolve", "lsolve", "lsolve", "cross", "diff", "api", "dot", "mod", "mod", "parser", "parser", "parser", "parser", "number", "number", "number", "api", "parser", "number", "diff", "diff", "solve", "solve", "series", "solve", "solve", "unlimit", "integrate", "api", "api", "api", "api", "api", "eval", "api", "api", "csolve", "csolve", "csolve", "api", "number", "number", "number", "solve", "algebra", "api", "makelist", "arena", "container", "arena", "arena", "arena", "arena", "apart", "apart", "apart", "apart", "groebner", "groebner", "groebner", "groebner", "groebner", "groebner", "parser", "factorial", "factorial", "gamma", "eval", "eval", "trace", "inv", "charpoly", "eigenvals", "eigenvects", "linalg", "inv", "laplace", "ilaplace", "ilaplace", "assume", "assume", "assume", "assumptions", "forget", "solve", "solve", "trace", "rref", "rank", "inv", "nullspace", "charpoly", "charpoly", "eigenvals", "eigenvects", "laplace", "laplace", "ilaplace", "ilaplace", "Psi", "Psi", "Psi", "parser", "zeta", "unitV", "api", "eval", "approx", "rootOf", "rootOf", "charpoly", "ans", "ans"];

func starts_with(s, p) {
    if length($s) < length($p) {
        return false;
    }
    local i = 1;
    until i > length($p) {
        if $s[i] != $p[i] {
            return false;
        }
        i++;
    }
    return true;
}

func err_lookup(msg) {
    local i = 1;
    until i > length(err_zh) {
        if err_zh[i] == $msg {
            return i;
        }
        i++;
    }
    return 0;
}

func ascii_char(c) {
    if $c >= " " and $c <= "~" {
        return $c;
    }
    return "?";
}

proc term_total_height {
    local i = 1;
    local total = 0;
    until i > length(term_heights) {
        total += term_heights[i];
        i += 1;
    }
    term_total_h = total;
}

proc term_scroll_bottom {
    term_total_height;
    term_scroll = term_total_h - term_view + term_overscan;
    if term_scroll < 0 {
        term_scroll = 0;
    }
}

proc term_add_raw text, style {
    add $text to term_lines;
    add $style to term_styles;
    add term_pending_label to term_labels;
    term_pending_label = "";
    add 0 to term_kind;
    add "" to term_math;
    add term_step to term_heights;
    add 0 to term_width;
    add 0 to term_scrollx;
    until length(term_lines) <= 5000 {
        delete term_lines[1];
        delete term_styles[1];
        delete term_labels[1];
        delete term_kind[1];
        delete term_math[1];
        delete term_heights[1];
        delete term_width[1];
        delete term_scrollx[1];
        if drag_line > 0 {
            drag_line -= 1;
            if drag_line < 1 {
                drag_line = 0;
                drag_active = 0;
                drag_mode = 0;
            }
        }
    }
    term_scroll_bottom;
}

proc term_append_styled text, style {
    local line = "";
    local i = 1;
    until i > length($text) {
        line &= ascii_char($text[i]);
        if length(line) == term_cols or i == length($text) {
            term_add_raw line, $style;
            line = "";
        }
        i++;
    }
    if length($text) == 0 {
        term_add_raw "", $style;
    }
}

# Keeps empty lines of source text (used by help screen).
proc term_append_block text {
    local start = 1;
    local i = 1;
    until i > length($text) + 1 {
        if i > length($text) or $text[i] == "\n" {
            local part = substr($text, start, i - 1);
            if length(part) > 0 { term_append_styled part, 0; }
            else { term_add_raw "", 0; }
            start = i + 1;
        }
        i++;
    }
}

nowarp proc term_clear {
    as_clear_all;
    delete out_hist;
    io_seq = 0;
    as_overwrite_var = "";
    as_overwrite_old = "";
    ui_notice_zh = "";
    ui_notice_en = "";
    rc_clear_pending = 1;
    drag_active = 0;
    drag_mode = 0;
    drag_line = 0;
    delete term_lines;
    delete term_styles;
    delete term_labels;
    delete term_kind;
    delete term_math;
    delete term_heights;
    delete term_width;
    delete term_scrollx;
    term_pending_label = "";
    term_scroll = 0;
    term_append_styled "symSC build BUILD_STAMP", 0;
    term_append_styled "Type help for commands.", 0;
}

proc app_prealloc_stacks {
    local pi = length(mstk) + 1;
    until pi > 256 {
        add 0 to mstk;
        add 0 to sstk;
        add 0 to astk;
        add 0 to pstk;
        add 0 to ahf_stk;
        add 0 to surd_stk;
        add 0 to th_stk;
        add 0 to fp_stk;
        pi++;
    }
}

proc term_help {
    term_append_block HELP_SUMMARY_TXT;
}

func err_to_en(msg) {
    local m = $msg;
    if starts_with(m, "错误：") {
        m = substr(m, 4, length(m));
    }
    local k = err_lookup(m);
    if k > 0 { return err_en[k]; }
    if starts_with(m, "未知字符 ") { return "Unknown character"; }
    if starts_with(m, "未知运算符 ") { return "Unknown operator"; }
    if starts_with(m, "未知函数 ") { return "Unknown function"; }
    if starts_with(m, "未赋值变量 ") { return "Undefined variable"; }
    if starts_with(m, "未知命令 ") { return "Unknown command"; }
    if starts_with(m, "函数 ") { return "Function requires parentheses"; }
    return "";
}

func err_to_fn(msg) {
    local m = $msg;
    if starts_with(m, "错误：") {
        m = substr(m, 4, length(m));
    }
    local k = err_lookup(m);
    if k > 0 { return err_fn[k]; }
    if starts_with(m, "未知字符 ") or starts_with(m, "未知运算符 ") or starts_with(m, "未知函数 ") or starts_with(m, "函数 ") {
        return "tokenizer";
    }
    if starts_with(m, "未赋值变量 ") { return "eval"; }
    if starts_with(m, "未知命令 ") { return "api"; }
    return "cas";
}

proc term_error_raw msg {
    local en = err_to_en($msg);
    if en != "" {
        term_append_styled ("Error: " & en & " @ func '" & err_to_fn($msg) & "'"), 3;
    } else {
        term_append_styled ("Error: " & $msg & " @ func 'cas'"), 3;
    }
}

proc term_error msg {
    if starts_with($msg, "错误：") {
        term_error_raw (substr($msg, 4, length($msg)));
    } else {
        term_error_raw $msg;
    }
}

proc ui_error_text_err {
    local en = err_to_en(err);
    if length(en) > 0 {
        ui_error_en = en;
    } else {
        ui_error_en = "Invalid expression";
    }
}

proc ui_error_text_result {
    local en = err_to_en(cas_result);
    if length(en) > 0 {
        ui_error_en = en;
    } else {
        ui_error_en = "Invalid expression";
    }
}

onflag {
    hide;
    hide results;
    hide history;
}

proc app_reset_state {
    if length(results) > 0 { delete results; }
    if length(history) > 0 { delete history; }
    delete def_name;
    delete def_text;
    delete fn_name;
    delete fn_params;
    delete fn_body;
    bind_clear;
    delete out_hist;
    io_seq = 0;
    if length(vm_bc) == 0 {
        vm_unpack_bc;
    }
    err = "";
    cas_result = "";
    cas_help = false;
    cas_empty = false;
    cas_busy = false;
    cas_epoch++;
    term_clear;
    app_prealloc_stacks;
}

on "app_init" {
    until stage_ready == 1 {
        wait 0;
    }
    hide;
    hide results;
    hide history;
    app_reset_state;
    main_ready = 1;
    if printer_ready == 1 {
        app_ready = 1;
    }
    broadcast_and_wait "term_render";
}

var rc_epoch = 0;
var rc_ok_out = false;

on "compute" {
    until app_ready == 1 and not cas_busy {
        wait 0;
    }
    cas_busy = true;
    rc_epoch = cas_epoch;
    ui_done = 0;
    ui_start = timer();
    ui_input_tex = "";

    if is_blank(ui_input) or ui_input == "help" or ui_input == "帮助" {
        if rc_epoch == cas_epoch {
            term_append_styled "> help", 1;
            term_help;
            ui_result = "";
            ui_result_tex = "";
            ui_error_en = "";
            ui_ms = 0;
            broadcast_and_wait "term_render";
        }
        cas_busy = false;
        ui_done = 1;
        stop_this_script;
    }

    broadcast_and_wait "latex_from_input";
    if rc_epoch != cas_epoch {
        ui_result = "";
        ui_result_tex = "";
        ui_error_en = "";
        ui_ms = 0;
        cas_busy = false;
        ui_done = 1;
        stop_this_script;
    }

    cas_have_root = false;
    cas_last_root = 0;
    cas_tex = "";
    run_command ui_input;
    if rc_epoch != cas_epoch {
        ui_result = "";
        ui_result_tex = "";
        ui_error_en = "";
        ui_ms = 0;
        cas_busy = false;
        ui_done = 1;
        stop_this_script;
    }
    if length(err) == 0 and not cas_help and not cas_empty {
        broadcast_and_wait "latex_from_result";
    }
    if rc_epoch != cas_epoch {
        ui_result = "";
        ui_result_tex = "";
        ui_error_en = "";
        ui_ms = 0;
        cas_busy = false;
        ui_done = 1;
        stop_this_script;
    }
    rc_ok_out = (length(err) == 0) and (not starts_with(cas_result, "错误：")) and (not cas_empty) and (not cas_help);
    if rc_ok_out {
        io_seq += 1;
        add cas_result to out_hist;
        push_history ("I" & io_seq & ": " & ui_input);
        push_history ("O" & io_seq & ": " & cas_result);
        delete results;
        add cas_result to results;
        term_pending_label = "";
        term_append_styled ("I" & io_seq & ": " & ui_input), 1;
        term_pending_label = "O" & io_seq & ":";
        if length(cas_tex) > 0 and length(cas_result) <= 1200 {
            term_pending_latex = cas_tex;
            term_pending_text = cas_result;
            term_pending_style = 2;
            broadcast_and_wait "term_add_math";
            term_pending_text = "";
            term_pending_label = "";
        } else {
            term_append_styled cas_result, 2;
        }
        if length(ui_notice_en) > 0 {
            term_pending_label = "";
            term_append_styled ui_notice_en, 4;
        }
    } else {
        push_history "> " & ui_input;
        push_history "= " & cas_result;
        delete results;
        add cas_result to results;
        term_pending_label = "";
        term_append_styled ("> " & ui_input), 1;
        if length(err) > 0 {
            term_error err;
        } elif starts_with(cas_result, "错误：") {
            term_error cas_result;
        } elif cas_empty {
            term_append_styled "", 0;
        } elif cas_help {
            term_append_block cas_result;
        }
    }
    term_pending_label = "";
    term_append_styled "", 0;

    # Interface results: available after every compute, regardless of who
    # drives the UI.
    ui_result = cas_result;
    ui_error_en = "";
    if length(err) > 0 {
        ui_error_text_err;
    } elif starts_with(cas_result, "错误：") {
        ui_error_text_result;
    }
    if length(ui_error_en) == 0 and not cas_help and not cas_empty {
        ui_result_tex = cas_tex;
        if length(ui_result_tex) == 0 { ui_result_tex = ""; }
    } else {
        ui_result_tex = "";
    }
    ui_ms = round((timer() - ui_start) * 1000);
    if ui_ms < 0 { ui_ms = 0; }

    broadcast_and_wait "term_render";
    cas_busy = false;
    ui_done = 1;
}

onkey "c" {
    if app_ready != 1 { stop_this_script; }
    cas_epoch++;
    delete results;
    delete history;
    term_clear;
    broadcast_and_wait "term_render";
}

onkey "h" {
    if app_ready != 1 or cas_busy { stop_this_script; }
    term_append_styled "> help", 1;
    term_help;
    broadcast_and_wait "term_render";
}
