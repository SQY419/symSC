# LaTeX printer for the CAS AST.  Iterative (explicit task stack) so that
# GoboScript's recursive-call code generation is not involved.
# Output is restricted to the subset understood by lib/stex.gs.

var lx_out = 0;
var lx_sp = 0;
var lx_steps = 0;
var lx_cur = 0;
var lx_root = 0;
var cas_last_root = 0;
var cas_have_root = false;
list lx_parts;
list lx_type;
list lx_node;
list lx_text;

proc lx_push_text t {
    lx_sp += 1;
    add 1 to lx_type;
    add 0 to lx_node;
    add $t to lx_text;
}

proc lx_push_num n {
    lx_sp += 1;
    add 1 to lx_type;
    add 0 to lx_node;
    add $n to lx_text;
}

proc lx_push_row n {
    lx_sp += 1;
    add 3 to lx_type;
    add $n to lx_node;
    add 0 to lx_text;
}

proc lx_push_row_cells row {
    local n = nd_den[$row];
    local i = n;
    until i < 1 {
        lx_push_node ct_elems[nd_num[$row] + i - 1];
        if i > 1 { lx_push_text " & "; }
        i -= 1;
    }
}

proc lx_push_node n {
    lx_sp += 1;
    add 2 to lx_type;
    add $n to lx_node;
    add 0 to lx_text;
}

func lx_num_text(id) {
    local n = nd_num[lx_cur];
    local d = nd_den[lx_cur];
    if d == 1 {
        if n < 0 { return "0-" & (abs(n)); }
        return (n);
    }
    local s = "\\frac{" & (abs(n)) & "}{" & (d) & "}";
    if n < 0 { return "0-" & s; }
    return s;
}

proc lx_emit d {
    add ($d & "") to lx_parts;
}

proc lx_print {
    delete lx_parts;
    delete lx_type;
    delete lx_node;
    delete lx_text;
    lx_sp = 1;
    add 2 to lx_type;
    add lx_root to lx_node;
    add 0 to lx_text;
    lx_steps = 0;
    until lx_sp == 0 or lx_steps > 20000 {
        lx_steps += 1;
        local typ = lx_type[lx_sp];
        local id = lx_node[lx_sp];
        local tx = lx_text[lx_sp];
        lx_sp -= 1;
        if typ == 1 {
            add tx to lx_parts;
        } elif typ == 3 {
            lx_cur = id;
            lx_row_dispatch;
        } else {
            lx_cur = id;
            lx_node_dispatch;
        }
    }
    lx_out = "";
    local i = 1;
    until i > length(lx_parts) {
        lx_out &= lx_parts[i];
        i += 1;
    }
}

proc lx_node_dispatch {
    local k = nd_kind[lx_cur];
    if k == 0 {
        add lx_num_text(lx_cur) to lx_parts;
    } elif k == 1 {
        local t = nd_txt[lx_cur];
        if length(t) == 1 { add t to lx_parts; }
        else { add ("\\mathrm{" & t & "}") to lx_parts; }
    } elif k == 16 {
        add "\\pi" to lx_parts;
    } elif k == 17 {
        add "e" to lx_parts;
    } elif k == 21 {
        add "\\infty" to lx_parts;
    } elif k == 18 or k == 28 or k == 24 {
        add nd_txt[lx_cur] to lx_parts;
    } elif k == 2 {
        local aa = nd_a[lx_cur];
        local bb = nd_b[lx_cur];
        lx_push_node bb;
        lx_push_text " + ";
        lx_push_node aa;
    } elif k == 3 {
        local a = nd_a[lx_cur];
        local b = nd_b[lx_cur];
        if nd_kind[a] == 0 and nd_den[a] == 1 {
            local n = nd_num[a];
            if n == 1 {
                lx_push_node b;
            } elif n == -1 {
                lx_push_text "0-";
                lx_push_node b;
            } else {
                lx_push_node b;
                lx_push_text " \\cdot ";
                lx_push_num n;
            }
        } else {
            lx_push_node b;
            lx_push_text " \\cdot ";
            lx_push_node a;
        }
    } elif k == 4 {
        local e = nd_num[lx_cur];
        if e < 0 {
            lx_push_text "}}";
            lx_push_num abs(e);
            lx_push_text "^{";
            local aa = nd_a[lx_cur];
        lx_push_node aa;
            lx_push_text "\\frac{1}{";
        } else {
            lx_push_text "}";
            lx_push_num e;
            lx_push_text "^{";
            local aa = nd_a[lx_cur];
        lx_push_node aa;
        }
    } elif k == 19 {
        lx_push_text "}";
        local bb = nd_b[lx_cur];
        lx_push_node bb;
        lx_push_text "^{";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
    } elif k == 11 {
        lx_push_text "}";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "\\sqrt{";
    } elif k == 12 {
        lx_push_text "\\right|";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "\\left|";
    } elif k == 5 {
        lx_push_text "\\right)";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "\\sin\\left(";
    } elif k == 6 {
        lx_push_text "\\right)";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "\\cos\\left(";
    } elif k == 7 {
        lx_push_text "\\right)";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "\\tan\\left(";
    } elif k == 9 {
        lx_push_text "\\right)";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "\\ln\\left(";
    } elif k == 10 {
        lx_push_text "\\right)";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "\\log\\left(";
    } elif k == 8 {
        lx_push_text "}";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "e^{";
    } elif k == 13 {
        lx_push_text "\\right)";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "\\mathrm{asin}\\left(";
    } elif k == 14 {
        lx_push_text "\\right)";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "\\mathrm{acos}\\left(";
    } elif k == 15 {
        lx_push_text "\\right)";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "\\mathrm{atan}\\left(";
    } elif k == 23 {
        lx_push_text "\\right)";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
        lx_push_text "\\mathrm{sgn}\\left(";
    } elif k == 25 {
        local rows = nd_den[lx_cur];
        local first = ct_elems[nd_num[lx_cur]];
        local ismat = nd_kind[first] == 25;
        lx_push_text "\\end{bmatrix}";
        if ismat {
            local r = rows;
            until r < 1 {
                local row = ct_elems[nd_num[lx_cur] + r - 1];
                lx_push_row_cells row;
                if r > 1 { lx_push_text " \\\\ "; }
                r -= 1;
            }
        } else {
            lx_push_row_cells lx_cur;
        }
        lx_push_text "\\begin{bmatrix}";
    } elif k == 26 {
        local n = nd_den[lx_cur];
        lx_push_text "\\right\\}";
        local i = n;
        until i < 1 {
            lx_push_node ct_elems[nd_num[lx_cur] + i - 1];
            if i > 1 { lx_push_text ", "; }
            i -= 1;
        }
        lx_push_text "\\left\\{";
    } elif k == 33 {
        local bb = nd_b[lx_cur];
        lx_push_node bb;
        lx_push_text " < ";
        local aa = nd_a[lx_cur];
        lx_push_node aa;
    } elif k == 34 {
        if nd_num[lx_cur] == 1 { add "\\mathrm{True}" to lx_parts; }
        else { add "\\mathrm{False}" to lx_parts; }
    } elif k == 35 {
        add "\\mathrm{nil}" to lx_parts;
    } else {
        add "\\mathrm{?}" to lx_parts;
    }
}

proc lx_row_dispatch {
    local n = nd_den[lx_cur];
    local i = n;
    until i < 1 {
        lx_push_node ct_elems[nd_num[lx_cur] + i - 1];
        if i > 1 { lx_push_text " & "; }
        i -= 1;
    }
}

proc latex_expr id {
    lx_root = $id;
    lx_print;
}

# Convert the linear matrix form printed by pr_expr, e.g. [[1, 3], [2, 4]],
# into a bmatrix.  This avoids putting container nodes through the generic AST
# printer until it is fully table-aware.
var lmx_out = 0;

func ltx_is_valid_matrix(s) {
    local n = length($s);
    local i = 1;
    until i > n or $s[i] != " " { i += 1; }
    if i > n or $s[i] != "[" { return false; }
    local j = n;
    until j < 1 or $s[j] != " " { j -= 1; }
    if j <= i or $s[j] != "]" { return false; }
    i += 1;
    until i >= j or $s[i] != " " { i += 1; }
    if i >= j or $s[i] != "[" { return false; }
    local expected_cols = -1;
    local row_count = 0;
    until i >= j {
        until i >= j or $s[i] != " " { i += 1; }
        if i >= j or $s[i] != "[" { return false; }
        i += 1;
        local d = 0;
        local cols = 0;
        local cell = "";
        local row_closed = false;
        until i >= j or row_closed {
            local c = $s[i];
            if c == "(" or c == "[" or c == "{" {
                d += 1;
                cell &= c;
            } elif c == ")" or c == "}" {
                if d <= 0 { return false; }
                d -= 1;
                cell &= c;
            } elif c == "]" {
                if d == 0 {
                    row_closed = true;
                } else {
                    d -= 1;
                    cell &= c;
                }
            } elif c == "," and d == 0 {
                local tc = trim(cell);
                if length(tc) == 0 or tc[1] == "[" { return false; }
                cols += 1;
                cell = "";
            } else {
                cell &= c;
            }
            i += 1;
        }
        if not row_closed or d != 0 { return false; }
        local tc = trim(cell);
        if length(tc) == 0 or tc[1] == "[" { return false; }
        cols += 1;
        row_count += 1;
        if expected_cols < 0 { expected_cols = cols; }
        elif cols != expected_cols { return false; }
        until i >= j or $s[i] != " " { i += 1; }
        if i < j {
            if $s[i] != "," { return false; }
            i += 1;
        }
    }
    return row_count >= 1 and expected_cols >= 1;
}

proc latex_matrix_text s {
    local n = length($s);
    local i = 1;
    until i > n or $s[i] != " " { i += 1; }
    if i <= n and $s[i] == "[" { i += 1; }
    until i > n or $s[i] != " " { i += 1; }
    if i <= n and $s[i] == "[" { i += 1; }
    local depth = 0;
    local cell = "";
    local rowdone = false;
    lmx_out = "\\begin{bmatrix}";
    until i > n {
        local c = $s[i];
        if c == "(" or c == "[" or c == "{" {
            depth += 1;
            cell &= c;
            i += 1;
        } elif c == ")" or c == "}" {
            if depth > 0 { depth -= 1; }
            cell &= c;
            i += 1;
        } elif c == "]" {
            if depth == 0 {
                # end of a row: flush the last cell
                if length(trim(cell)) > 0 {
                    if not rowdone {
                        latex_text trim(cell);
                        lmx_out &= ltx_out;
                        rowdone = true;
                    }
                }
                i += 1;
                until i > n or $s[i] != " " { i += 1; }
                if i <= n and $s[i] == "," { i += 1; }
                until i > n or $s[i] != " " { i += 1; }
                if i <= n and $s[i] == "]" {
                    i = n + 1;
                } elif i <= n and $s[i] == "[" {
                    lmx_out &= "\\\\";
                    i += 1;
                } else {
                    i = n + 1;
                }
                rowdone = false;
                cell = "";
            } else {
                depth -= 1;
                cell &= c;
                i += 1;
            }
        } elif c == "," and depth == 0 {
            if length(trim(cell)) > 0 {
                latex_text trim(cell);
                lmx_out &= ltx_out & "&";
            }
            cell = "";
            i += 1;
        } else {
            cell &= c;
            i += 1;
        }
    }
    lmx_out &= "\\end{bmatrix}";
}


# Split the left operand of a "/" out of the already emitted LaTeX text.
var lf_prefix = 0;
var lf_left = 0;
var lf_right = 0;
var lf_next = 0;

proc ltx_split_left {
    local s = ltx_out;
    local n = length(s);
    local e = n;
    until e < 1 or s[e] != " " { e -= 1; }
    local st = e;
    if e >= 1 and s[e] == ")" {
        local d = 0;
        local done = false;
        until e < 1 or done {
            if s[e] == ")" { d += 1; }
            if s[e] == "(" { d -= 1; }
            if d == 0 { done = true; }
            else { e -= 1; }
        }
        local q = e - 1;
        until q < 1 or not (s[q] in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ\\") { q -= 1; }
        st = q + 1;
    } elif e >= 1 and s[e] == "}" {
        local d = 0;
        local done = false;
        until e < 1 or done {
            if s[e] == "}" { d += 1; }
            if s[e] == "{" { d -= 1; }
            if d == 0 { done = true; }
            else { e -= 1; }
        }
        local q = e - 1;
        until q < 1 or not (s[q] in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ\\") { q -= 1; }
        st = q + 1;
    } else {
        until e < 1 or not (s[e] in "0123456789.abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_") { e -= 1; }
        st = e + 1;
    }
    lf_prefix = substr(s, 1, st - 1);
    lf_left = substr(s, st, n);
}

proc ltx_take_operand s, i {
    local n = length($s);
    local p = $i;
    until p > n or $s[p] != " " { p += 1; }
    local st = p;
    if p <= n and ($s[p] == "(" or $s[p] == "[" or $s[p] == "{") {
        local open = $s[p];
        local close = ")";
        if open == "[" { close = "]"; }
        if open == "{" { close = "}"; }
        local d = 0;
        local done = false;
        until p > n or done {
            if $s[p] == open { d += 1; }
            if $s[p] == close { d -= 1; }
            p += 1;
            if d == 0 { done = true; }
        }
    } else {
        if p <= n and $s[p] == "-" { p += 1; }
        until p > n or not ($s[p] in "0123456789.abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_") { p += 1; }
        if p <= n and $s[p] == "(" {
            local d = 0;
            local done = false;
            until p > n or done {
                if $s[p] == "(" { d += 1; }
                if $s[p] == ")" { d -= 1; }
                p += 1;
                if d == 0 { done = true; }
            }
        }
    }
    # An exponent belongs to this operand: 1/x^2 is 1/(x^2), not (1/x)^2.
    local more = true;
    until not more {
        more = false;
        if p <= n and $s[p] == "^" {
            p += 1;
            more = true;
            if p <= n and ($s[p] == "(" or $s[p] == "[" or $s[p] == "{") {
                local eopen = $s[p];
                local eclose = ")";
                if eopen == "[" { eclose = "]"; }
                if eopen == "{" { eclose = "}"; }
                local ed = 0;
                local edone = false;
                until p > n or edone {
                    if $s[p] == eopen { ed += 1; }
                    if $s[p] == eclose { ed -= 1; }
                    p += 1;
                    if ed == 0 { edone = true; }
                }
            } else {
                if p <= n and $s[p] == "-" { p += 1; }
                until p > n or not ($s[p] in "0123456789.abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ") { p += 1; }
            }
        }
    }
    lf_right = substr($s, st, p - 1);
    if length(lf_right) >= 6 and substr(lf_right, 1, 5) == "sqrt(" and lf_right[length(lf_right)] == ")" {
        lf_right = "\\sqrt{" & substr(lf_right, 6, length(lf_right) - 1) & "}";
    }
    lf_next = p;
}


func latex_strip_parens(s) {
    local t = trim($s);
    local n = length(t);
    if n < 2 { return t; }
    if t[1] != "(" or t[n] != ")" { return t; }
    local d = 0;
    local i = 1;
    until i > n {
        if t[i] == "(" { d += 1; }
        if t[i] == ")" { d -= 1; }
        if d == 0 {
            if i < n { return t; }
            return substr(t, 2, n - 1);
        }
        i += 1;
    }
    return t;
}

list pf_terms;
list pf_ops;
# ltx_ prefix: lib/factor.gs already owns a global named pf_vals.
list ltx_pf_vals;

# Is the "+" or "-" at index i the exponent sign of a scientific-notation literal?
func ltx_is_sci_sign(s, i) {
    if $i < 3 { return false; }
    local pv = $s[$i - 1];
    if pv != "e" and pv != "E" { return false; }
    local j = $i - 2;
    local digits = 0;
    local dots = 0;
    until j < 1 or not ($s[j] in "0123456789.") {
        if $s[j] == "." { dots += 1; }
        else { digits += 1; }
        j -= 1;
    }
    if digits == 0 or dots > 1 { return false; }
    if j >= 1 and ($s[j] in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_") { return false; }
    if $i + 1 > length($s) or not ($s[$i + 1] in "0123456789") { return false; }
    return true;
}

# split at top level "+"/"-" (the sign stays with the following term)
proc pf_split_terms s {
    delete pf_terms;
    local cur = "";
    local d = 0;
    local i = 1;
    local prev = "";
    until i > length($s) {
        local ch = $s[i];
        if ch == "(" or ch == "{" or ch == "[" { d += 1; cur &= ch; }
        elif ch == ")" or ch == "}" or ch == "]" { d -= 1; cur &= ch; }
        elif d == 0 and (ch == "+" or ch == "-") and cur != "" and not (prev in "+-*/^(,") and not ltx_is_sci_sign($s, i) {
            add cur to pf_terms;
            cur = ch;
        } else { cur &= ch; }
        prev = ch;
        i += 1;
    }
    add cur to pf_terms;
}

# split one term at top level "*" / "/"
proc pf_split_factors s {
    delete pf_ops;
    delete ltx_pf_vals;
    local cur = "";
    local d = 0;
    local i = 1;
    until i > length($s) {
        local ch = $s[i];
        if ch == "(" or ch == "{" or ch == "[" { d += 1; cur &= ch; }
        elif ch == ")" or ch == "}" or ch == "]" { d -= 1; cur &= ch; }
        elif d == 0 and (ch == "*" or ch == "/") {
            add cur to ltx_pf_vals;
            add ch to pf_ops;
            cur = "";
        } else { cur &= ch; }
        i += 1;
    }
    add cur to ltx_pf_vals;
}

# Does s contain a top-level "+" or "-"?  Used to keep the parentheses of an
# additive factor when a product is typeset: (x+1)*(x+2) must not collapse
# into x+1\cdotx+2.
func ltx_has_top_add(s) {
    local d = 0;
    local i = 1;
    local n = length($s);
    until i > n {
        local ch = $s[i];
        if ch == "(" or ch == "[" or ch == "{" { d += 1; }
        elif ch == ")" or ch == "]" or ch == "}" { d -= 1; }
        elif d == 0 and i > 1 and (ch == "+" or ch == "-") and not ltx_is_sci_sign($s, i) { return true; }
        i += 1;
    }
    return false;
}

# Typeset one multiplicative factor, keeping the parentheses around a sum.
# The additive test must run on the *unwrapped* factor: in "(x + 1)*(x + 2)"
# the plus signs sit one level deep, so testing the raw factor never sees them
# and the parentheses were dropped (x^8+x^4+1 factored into three sums).
func ltx_factor(s) {
    local t = trim($s);
    local inner = latex_strip_parens(t);
    if ltx_has_top_add(inner) {
        return "(" & inner & ")";
    }
    return inner;
}

# one term: a/b*c is \frac{a}{b}\cdotc (division folds left, "*" multiplies)
func latex_term(s) {
    pf_split_factors $s;
    if length(ltx_pf_vals) < 2 { return $s; }
    # A simple 1/b*x term reads better as x/b, matching f(x)=x/3.
    if length(ltx_pf_vals) == 3 and pf_ops[1] == "/" and pf_ops[2] == "*" {
        if latex_strip_parens(ltx_pf_vals[1]) == "1" {
            return "\\frac{" & latex_strip_parens(ltx_pf_vals[3]) & "}{" & latex_strip_parens(ltx_pf_vals[2]) & "}";
        }
    }
    local out = ltx_factor(ltx_pf_vals[1]);
    local i = 2;
    until i > length(ltx_pf_vals) {
        if pf_ops[i - 1] == "/" {
            local v = latex_strip_parens(ltx_pf_vals[i]);
            # The frac bar already groups the numerator.
            out = "\\frac{" & latex_strip_parens(out) & "}{" & v & "}";
        } else {
            out = out & "\\cdot" & ltx_factor(ltx_pf_vals[i]);
        }
        i += 1;
    }
    return out;
}

func latex_prefrac(s) {
    pf_split_terms $s;
    if length(pf_terms) < 2 { return latex_term($s); }
    local out = "";
    local i = 1;
    until i > length(pf_terms) {
        local t = trim(pf_terms[i]);
        local sign = "";
        if length(t) > 1 and (t[1] == "+" or t[1] == "-") {
            sign = t[1];
            t = trim(substr(t, 2, length(t)));
        }
        local body = latex_term(t);
        if i == 1 {
            out &= sign & body;
        } else {
            out &= " " & sign & " " & body;
        }
        i += 1;
    }
    return out;
}

func latex_prefrac_multi(s) {
    local n = length($s);
    if n == 0 { return ""; }
    local d = 0;
    local i = 1;
    local cur = "";
    local out = "";
    local has_sep = false;
    until i > n {
        local c = $s[i];
        if c == "\\" {
            cur &= c;
            i += 1;
            if i <= n {
                cur &= $s[i];
                i += 1;
            }
        } elif c == "(" or c == "[" or c == "{" {
            d += 1;
            cur &= c;
            i += 1;
        } elif c == ")" or c == "]" or c == "}" {
            d -= 1;
            cur &= c;
            i += 1;
        } elif d == 0 and c == "," {
            has_sep = true;
            local tc = trim(cur);
            if length(tc) > 0 { out &= latex_prefrac(tc); }
            out &= ", ";
            cur = "";
            i += 1;
        } elif d == 0 and (ltx_match($s, i, "==") or ltx_match($s, i, "<=") or ltx_match($s, i, ">=") or ltx_match($s, i, "!=")) {
            has_sep = true;
            local op = substr($s, i, i + 1);
            local tc = trim(cur);
            if length(tc) > 0 { out &= latex_prefrac(tc) & " "; }
            out &= op & " ";
            cur = "";
            i += 2;
        } elif d == 0 and (c == "<" or c == ">" or c == "=") {
            has_sep = true;
            local tc = trim(cur);
            if length(tc) > 0 { out &= latex_prefrac(tc) & " "; }
            out &= c & " ";
            cur = "";
            i += 1;
        } else {
            cur &= c;
            i += 1;
        }
    }
    if not has_sep { return latex_prefrac($s); }
    local tc = trim(cur);
    if length(tc) > 0 { out &= latex_prefrac(tc); }
    return out;
}

# Lightweight formatter from CAS's linear output to a LaTeX subset.
# It deliberately does not build an AST: GoboScript's task-stack codegen is
# fragile for deeply nested mutable lists, and the linear result already
# carries everything the terminal needs (matrix results use latex_matrix_text).
var ltx_out = 0;
var ltx_steps = 0;
list ltx_closers;
list ltx_stk_txt;
list ltx_stk_i;
list ltx_stk_out;
list ltx_stk_open;
list ltx_stk_close;

# Index of the last "sqrt(" in s, or 0 when there is none.
func ltx_last_sqrt_call(s) {
    local i = 1;
    local n = length($s);
    local found = 0;
    until i > n {
        if ltx_match($s, i, "sqrt(") and ltx_word_start($s, i) { found = i; }
        i += 1;
    }
    return found;
}

# Index just past the ")" matching the "(" at p.
func ltx_paren_end(s, p) {
    local n = length($s);
    local q = $p;
    local d = 0;
    until q > n {
        if $s[q] == "(" { d += 1; }
        elif $s[q] == ")" { d -= 1; }
        q += 1;
        if d == 0 { return q; }
    }
    return n + 1;
}

# Rewrite sqrt(a) as \sqrt{a} for every remaining occurrence, innermost first,
# so nested roots such as sqrt(1/sqrt(x)) become real radicals instead of the
# literal text "sqrt(x)".
func latex_sqrt_calls(s) {
    local out = $s;
    local guard = 0;
    local p = ltx_last_sqrt_call(out);
    until p == 0 or guard >= 32 {
        guard += 1;
        local end = ltx_paren_end(out, p + 4);
        local inner = substr(out, p + 5, end - 2);
        local head = "";
        if p > 1 { head = substr(out, 1, p - 1); }
        local tail = "";
        if end <= length(out) { tail = substr(out, end, length(out)); }
        out = head & "\\sqrt{" & latex_prefrac(inner) & "}" & tail;
        p = ltx_last_sqrt_call(out);
    }
    return out;
}

# Replace every remaining "*" with " \cdot " (operands copied verbatim into
# \sqrt{...}/\frac{...}{...} never went through the main scan).
func latex_has_slash(s) {
    local i = 1;
    until i > length($s) {
        if $s[i] == "/" { return 1; }
        i += 1;
    }
    return 0;
}

# Turn a parenthesized fractional exponent such as ^(1/3) into
# ^{\frac{1}{3}}.  The normal factor splitter deliberately copies exponent
# text verbatim, so this pass is needed after the main scan.
func latex_exp_frac(s) {
    local out = "";
    local i = 1;
    local n = length($s);
    until i > n {
        if $s[i] == "^" and i < n and $s[i + 1] == "(" {
            local end = ltx_paren_end($s, i + 1);
            if end <= n {
                local inner = substr($s, i + 2, end - 2);
                if latex_has_slash(inner) {
                    out &= "^{" & latex_prefrac(inner) & "}";
                    i = end;
                } else {
                    out &= $s[i];
                    i += 1;
                }
            } else {
                out &= $s[i];
                i += 1;
            }
        } else {
            out &= $s[i];
            i += 1;
        }
    }
    return out;
}

func latex_mul_calls(s) {
    local out = "";
    local i = 1;
    local n = length($s);
    until i > n {
        if $s[i] == "*" { out &= "\\cdot"; }
        else { out &= $s[i]; }
        i += 1;
    }
    return out;
}

# The CAS linear form writes 3*i and i*x, and latex_term() renders products as
# \cdot.  In math typesetting the imaginary unit is a symbol, so drop the
# explicit multiplication dot around a standalone i: 3*i -> 3i,
# (x+1)*i -> (x+1)i, i*x -> ix.  A space after a remaining \cdot delimits the
# control word (\cdotsin(1) would otherwise read as one unknown command).
func latex_imag_unit(s) {
    local out = "";
    local i = 1;
    local n = length($s);
    until i > n {
        if ltx_match($s, i, "\\cdot") {
            local after = i + 5;
            local ni = "";
            if after <= n { ni = $s[after]; }
            local ni2 = "";
            if after + 1 <= n { ni2 = $s[after + 1]; }
            if ni == "i" and (after + 1 > n or is_ident_char(ni2) == false) {
                # 2\cdot i -> 2\complexi
                i = after;
            } else {
                # A control word must stay delimited: \cdotsin(1) would be an
                # unknown command.  reSTeX ignores the space in math mode, so a
                # plain space is enough and adds no gap.
                out &= "\\cdot";
                if after <= n and is_alpha_char($s[after]) { out &= " "; }
                i = after;
            }
        } elif $s[i] == "i" and (i == 1 or is_ident_char($s[i - 1]) == false or (i >= 6 and ltx_match($s, i - 5, "\\cdot"))) and (i + 1 > n or is_ident_char($s[i + 1]) == false) and not (i >= 3 and $s[i - 1] == "{" and $s[i - 2] == "_") {
            out &= "\\complexi";
            local nextp = i + 1;
            if nextp <= n and ltx_match($s, nextp, "\\cdot") {
                nextp += 5;
            }
            # \complexi must be self-delimiting when a letter follows.
            if nextp <= n and is_alpha_char($s[nextp]) {
                out &= " ";
            }
            if i + 1 <= n and ltx_match($s, i + 1, "\\cdot") {
                i += 6;
            } else {
                i += 1;
            }
        } else {
            out &= $s[i];
            i += 1;
        }
    }
    return out;
}

# A control word must not run into a following letter (\intx is an unknown
# command), so a space separates it from the body.  reSTeX drops the space in
# math mode, so this is layout-neutral.
func ltx_delim(s) {
    local t = $s;
    if length(trim(t)) == 0 { return ""; }
    return " ";
}

func ltx_match(s, pos, pat) {
    local j = 1;
    until j > length($pat) {
        if $pos + j - 1 > length($s) { return false; }
        if $s[$pos + j - 1] != $pat[j] { return false; }
        j += 1;
    }
    return true;
}

# Escape literal { } from a result string so the TeX renderer prints them
# instead of treating them as group delimiters (sets like {2, 3}).
func latex_escape_braces(s) {
    local out = "";
    local i = 1;
    local n = length($s);
    until i > n {
        if $s[i] == "{" and (i == 1 or $s[i - 1] != "\\") { out &= "\\{"; }
        elif $s[i] == "}" and (i == 1 or $s[i - 1] != "\\") { out &= "\\}"; }
        else { out &= $s[i]; }
        i += 1;
    }
    return out;
}

# Normalize identifier underscores before bigop expansion:
# leading/consecutive/trailing underscores become "\_", while subscripted
# identifiers like x_12 become "x_{12}" (with any further "_" escaped).
func latex_underscores(s) {
    local out = "";
    local i = 1;
    local n = length($s);
    local alnum = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789";
    until i > n {
        local c = $s[i];
        if c == "\\" {
            out &= c;
            i += 1;
            if i <= n {
                if $s[i] in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ" {
                    until i > n or not ($s[i] in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ") {
                        out &= $s[i];
                        i += 1;
                    }
                } else {
                    out &= $s[i];
                    i += 1;
                }
            }
        } elif c == "_" {
            local prev_ok = i > 1 and ($s[i - 1] in alnum);
            local next_ok = i < n and ($s[i + 1] in alnum);
            if prev_ok and next_ok {
                local j = i + 1;
                local sub = "";
                until j > n or not ($s[j] in alnum or $s[j] == "_") {
                    if $s[j] == "_" { sub &= "\\_"; }
                    else { sub &= $s[j]; }
                    j += 1;
                }
                out &= "_{" & sub & "}";
                i = j;
            } else {
                out &= "\\_";
                i += 1;
            }
        } else {
            out &= c;
            i += 1;
        }
    }
    return out;
}

# Arguments of one big-operator call (see latex_bigops).
list bo_args;

# Infinity aliases used as sum/prod/integral limits.
func latex_big_lim(t) {
    local x = trim($t);
    if x == "oo" or x == "inf" { return "\\infty"; }
    if x == "-oo" or x == "-inf" { return "-\\infty"; }
    return x;
}

# "i=1" -> "i" (the bound variable of the printed sum/prod form).
func bo_lo_var(t) {
    local s = trim($t);
    local n = length(s);
    local i = 1;
    until i > n {
        if s[i] == "=" { return trim(substr(s, 1, i - 1)); }
        i += 1;
    }
    return s;
}

# "i=1" -> "1" (the lower limit of the printed sum/prod form).
func bo_lo_from(t) {
    local s = trim($t);
    local n = length($t);
    local i = 1;
    until i > n {
        if s[i] == "=" { return trim(substr(s, i + 1, length(s))); }
        i += 1;
    }
    return "";
}

proc bo_split s {
    delete bo_args;
    local cur = "";
    local d = 0;
    local i = 1;
    until i > length($s) {
        local ch = $s[i];
        if ch == "(" or ch == "{" or ch == "[" { d += 1; cur &= ch; }
        elif ch == ")" or ch == "}" or ch == "]" { d -= 1; cur &= ch; }
        elif ch == "," and d == 0 {
            add cur to bo_args;
            cur = "";
        } else { cur &= ch; }
        i += 1;
    }
    add cur to bo_args;
}

# integrate(f) / sum(f, x, a, b) / prod(...) become the typeset symbols.
func latex_bigops(s) {
    local out = "";
    local n = length($s);
    local i = 1;
    until i > n {
        local hit = "";
        if ltx_word_start($s, i) {
            if ltx_match($s, i, "integrate(") { hit = "integrate"; }
            elif ltx_match($s, i, "积分(") { hit = "积分"; }
            elif ltx_match($s, i, "sum(") { hit = "sum"; }
            elif ltx_match($s, i, "prod(") { hit = "prod"; }
        }
        if hit == "" {
            out &= $s[i];
            i += 1;
        } else {
            local po = i + length(hit);
            local d = 0;
            local j = po;
            local close = 0;
            until j > n or close > 0 {
                local ch = $s[j];
                if ch == "(" { d += 1; }
                elif ch == ")" {
                    d -= 1;
                    if d == 0 { close = j; }
                }
                j += 1;
            }
            if close == 0 {
                out &= substr($s, i, n);
                i = n + 1;
            } else {
                local inner = substr($s, po + 1, close - 1);
                bo_split inner;
                if hit == "sum" or hit == "prod" {
                    if hit == "sum" { out &= "\\sum"; } else { out &= "\\prod"; }
                    if length(bo_args) >= 4 {
                        out &= "_{" & latex_prefrac(trim(bo_args[2])) & "=" & latex_big_lim(bo_args[3]) & "}^{" & latex_big_lim(bo_args[4]) & "}";
                        out &= latex_prefrac(trim(bo_args[1]));
                    } elif length(bo_args) == 3 {
                        # printed form: sum(body, i=start, stop)
                        out &= "_{" & latex_prefrac(bo_lo_var(trim(bo_args[2]))) & "=" & latex_big_lim(bo_lo_from(trim(bo_args[2]))) & "}^{" & latex_big_lim(trim(bo_args[3])) & "}";
                        out &= latex_prefrac(trim(bo_args[1]));
                    } else {
                        local body0 = latex_prefrac(trim(bo_args[1]));
                        out &= ltx_delim(body0) & body0;
                    }
                } else {
                    # integrate(f, v, a, b): put b upper-right and a lower-right
                    # on the integral sign, textbook display style.
                    out &= "\\int";
                    if length(bo_args) >= 4 and trim(bo_args[3]) != "" and trim(bo_args[4]) != "" {
                        out &= "_{" & latex_big_lim(latex_prefrac(trim(bo_args[3]))) & "}";
                        out &= "^{" & latex_big_lim(latex_prefrac(trim(bo_args[4]))) & "}";
                    }
                    local ibody = latex_prefrac(trim(bo_args[1]));
                    out &= ltx_delim(ibody) & ibody;
                    if length(bo_args) >= 2 and trim(bo_args[2]) != "" {
                        out &= "\\,d" & trim(bo_args[2]);
                    } else {
                        out &= "\\,dx";
                    }
                }
                i = close + 1;
            }
        }
    }
    return out;
}



# Convert a fragment that was already cut out of the expression (the inside of
# an absolute value, ...): the normal pipeline minus the token scan.
func latex_inner(s) {
    local t = latex_prefrac_multi(latex_bigops(latex_underscores(latex_escape_braces(latex_infty_tokens(latex_pi_tokens($s))))));
    t = latex_sqrt_calls(t);
    t = latex_mul_calls(t);
    t = latex_exp_frac(t);
    return t;
}

# abs(x) calls that live inside a sub-expression formatted after the main token
# loop (square-root arguments, fractions built by the "/" branch, exponents, ...)
# never reach the "|" rewriting there, so they stayed literal "abs".  Rewrite
# them on the finished LaTeX text instead, innermost call first.

# Is the call starting at i a standalone word rather than the tail of an identifier?
# A run of letters directly after "\" is a control sequence (\cdot, \sqrt,
# \frac, ...), so "abs(" right after one of those is a call: "\cdotabs(a)"
# used to be skipped because the preceding "t" looked like a name character.
func ltx_word_start(s, i) {
    if $i <= 1 { return true; }
    local pv = $s[$i - 1];
    if not (pv in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_") { return true; }
    if pv in "0123456789_" { return false; }
    local b = $i - 1;
    until b < 1 or not ($s[b] in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ") { b -= 1; }
    if b >= 1 and $s[b] == "\\" { return true; }
    return false;
}

func ltx_abs_ok(s, i) {
    return ltx_word_start($s, $i);
}

func ltx_has_abs(s) {
    local i = 1;
    local n = length($s);
    until i + 3 > n {
        if substr($s, i, i + 3) == "abs(" {
            if ltx_word_start($s, i) { return i; }
        }
        i += 1;
    }
    return 0;
}

func ltx_abs_pass(s) {
    local out = "";
    local n = length($s);
    local i = 1;
    until i > n {
        local hit = 0;
        if i + 3 <= n and substr($s, i, i + 3) == "abs(" {
            if ltx_word_start($s, i) { hit = 1; }
        }
        if hit == 1 {
            local d = 0;
            local j = i + 3;
            local close = 0;
            until j > n or close > 0 {
                if $s[j] == "(" { d += 1; }
                elif $s[j] == ")" {
                    d -= 1;
                    if d == 0 { close = j; }
                }
                j += 1;
            }
            local inner = "";
            if close > 0 { inner = substr($s, i + 4, close - 1); }
            if close > 0 and ltx_has_abs(inner) == 0 {
                out &= "\\left|" & latex_inner(inner) & "\\right|";
                i = close + 1;
            } else {
                out &= $s[i];
                i += 1;
            }
        } else {
            out &= $s[i];
            i += 1;
        }
    }
    return out;
}

func latex_abs(s) {
    local t = $s;
    local k = 0;
    until k > 20 or ltx_has_abs(t) == 0 {
        local t2 = ltx_abs_pass(t);
        if t2 == t {
            k = 99;
        } else {
            t = t2;
            k += 1;
        }
    }
    return t;
}

# Real LaTeX ignores whitespace in math mode, so the generator may use a plain
# space to delimit control words (\int x, \cdot x, \complexi x) without adding
# a gap; reSTeX does the same.  Runs of spaces collapse to one and the ends are
# trimmed, except for the "\ " glue, where the space is part of the token.
func latex_tidy(s) {
    local out = "";
    local n = length($s);
    local i = 1;
    local prev = "";
    until i > n {
        local c = $s[i];
        if c != " " {
            out &= c;
            prev = c;
            i += 1;
        } elif prev == "\\" {
            out &= c;
            prev = c;
            i += 1;
        } else {
            local j = i;
            until j > n or $s[j] != " " { j += 1; }
            if length(out) > 0 and j <= n {
                out &= " ";
                prev = " ";
            }
            i = j;
        }
    }
    return out;
}

# Replace whole-identifier "pi" with \pi before any other rewriting.
func latex_pi_tokens(s) {
    local out = "";
    local i = 1;
    local n = length($s);
    until i > n {
        if $s[i] == "p" and i + 1 <= n and $s[i + 1] == "i" {
            local ok = true;
            if i > 1 {
                local pv = $s[i - 1];
                if pv in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_" { ok = false; }
            }
            if i + 2 <= n {
                local nx = $s[i + 2];
                if nx in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_" { ok = false; }
            }
            if ok {
                out &= "\\pi";
                i += 2;
            } else {
                out &= $s[i];
                i += 1;
            }
        } else {
            out &= $s[i];
            i += 1;
        }
    }
    return out;
}

# Split a printed result at every matrix literal ("[[a, b], [c, d]]"), so a
# matrix that sits in the middle of a sum is still turned into a bmatrix while
# the text around it is converted independently.
list lmx_parts;
list lmx_is_mat;
var lmx_tex = 0;

proc latex_matrix_split s {
    delete lmx_parts;
    delete lmx_is_mat;
    local n = length($s);
    local i = 1;
    local cur = "";
    until i > n {
        local mat_cand = false;
        if $s[i] == "[" {
            local k = i + 1;
            until k > n or $s[k] != " " { k += 1; }
            if k <= n and $s[k] == "[" { mat_cand = true; }
        }
        if mat_cand {
            local d = 0;
            local j = i;
            local close = 0;
            until j > n or close > 0 {
                local ch = $s[j];
                if ch == "(" or ch == "[" or ch == "{" { d += 1; }
                elif ch == ")" or ch == "]" or ch == "}" {
                    d -= 1;
                    if d == 0 and ch == "]" { close = j; }
                }
                j += 1;
            }
            if close == 0 {
                cur &= $s[i];
                i += 1;
            } else {
                local cand = substr($s, i, close);
                if ltx_is_valid_matrix(cand) {
                    if length(cur) > 0 {
                        add cur to lmx_parts;
                        add 0 to lmx_is_mat;
                    }
                    add cand to lmx_parts;
                    add 1 to lmx_is_mat;
                    cur = "";
                } else {
                    cur &= cand;
                }
                i = close + 1;
            }
        } else {
            cur &= $s[i];
            i += 1;
        }
    }
    if length(cur) > 0 {
        add cur to lmx_parts;
        add 0 to lmx_is_mat;
    }
}

# Full result -> LaTeX: text segments go through latex_text, matrix literals
# through latex_matrix_text, and the pieces are concatenated with a space
# around each matrix so operators never touch the bmatrix delimiters.
proc latex_result s {
    latex_matrix_split $s;
    local out = "";
    local k = 1;
    local n = 0;
    until k > length(lmx_parts) {
        local sep = 0;
        if length(out) > 0 and substr(out, length(out), length(out)) != " " { sep = 1; }
        if lmx_is_mat[k] == 1 {
            if sep == 1 { out &= " "; }
            latex_matrix_text lmx_parts[k];
            out &= lmx_out;
        } else {
            latex_text lmx_parts[k];
            if sep == 1 and length(ltx_out) > 0 and ltx_out[1] != " " { out &= " "; }
            out &= ltx_out;
        }
        k += 1;
    }
    lmx_tex = latex_tidy(trim(out));
}

# First top-level "=" (outside (), [] and {}), skipping ==, <=, >=, !=, or 0.
func ltx_find_eq(s) {
    local d = 0;
    local i = 1;
    local n = length($s);
    until i > n {
        local ch = $s[i];
        if ch == "(" or ch == "[" or ch == "{" { d += 1; }
        elif ch == ")" or ch == "]" or ch == "}" { d -= 1; }
        elif ch == "=" and d == 0 {
            local prev_rel = i > 1 and ($s[i - 1] in "=<>!");
            local next_eq = i < n and $s[i + 1] == "=";
            if not prev_rel and not next_eq { return i; }
        }
        i += 1;
    }
    return 0;
}

# An equation is not a fraction numerator.  Split at the top-level "=" and
# typeset each side independently.
# Replace whole-identifier "oo" (the CAS spelling of infinity) with \infty.
func latex_infty_tokens(s) {
    local out = "";
    local i = 1;
    local n = length($s);
    until i > n {
        if $s[i] == "o" and i + 1 <= n and $s[i + 1] == "o" {
            local ok = true;
            if i > 1 {
                local pv = $s[i - 1];
                if pv in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_" { ok = false; }
            }
            if i + 2 <= n {
                local nx = $s[i + 2];
                if nx in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_" { ok = false; }
            }
            if ok {
                out &= "\\infty";
                i += 2;
            } else {
                out &= $s[i];
                i += 1;
            }
        } else {
            out &= $s[i];
            i += 1;
        }
    }
    return out;
}

proc latex_text s {
    local eq = ltx_find_eq($s);
    if eq == 0 {
        latex_text_side $s;
        return 0;
    }
    local left = trim(substr($s, 1, eq - 1));
    local right = trim(substr($s, eq + 1, length($s)));
    latex_text_side left;
    local lhs = ltx_out;
    latex_text_side right;
    ltx_out = lhs & " = " & ltx_out;
}

func ltx_find_close(s, p, open_ch, close_ch) {
    local n = length($s);
    local q = $p;
    local d = 0;
    until q > n {
        if $s[q] == "\\" {
            q += 2;
        } else {
            if $s[q] == $open_ch { d += 1; }
            elif $s[q] == $close_ch { d -= 1; }
            if d == 0 { return q; }
            q += 1;
        }
    }
    return 0;
}

func ltx_find_esc_brace_close(s, p) {
    local n = length($s);
    local q = $p;
    local d = 0;
    until q > n {
        if $s[q] == "\\" and q + 1 <= n {
            if $s[q + 1] == "{" { d += 1; }
            elif $s[q + 1] == "}" {
                d -= 1;
                if d == 0 { return q; }
            }
            q += 2;
        } else {
            q += 1;
        }
    }
    return 0;
}

proc latex_text_side s {
    local root_txt = latex_prefrac_multi(latex_bigops(latex_underscores(latex_escape_braces(latex_infty_tokens(latex_pi_tokens($s))))));
    delete ltx_closers;
    delete ltx_stk_txt;
    delete ltx_stk_i;
    delete ltx_stk_out;
    delete ltx_stk_open;
    delete ltx_stk_close;
    add root_txt to ltx_stk_txt;
    add 1 to ltx_stk_i;
    add "" to ltx_stk_out;
    add "" to ltx_stk_open;
    add "" to ltx_stk_close;
    ltx_out = "";
    ltx_steps = 0;
    until length(ltx_stk_txt) == 0 or ltx_steps > 200000 {
        ltx_steps += 1;
        local sp = length(ltx_stk_txt);
        local txt = ltx_stk_txt[sp];
        local i = ltx_stk_i[sp];
        local n = length(txt);
        if i > n {
            local done_out = ltx_stk_open[sp] & ltx_stk_out[sp] & ltx_stk_close[sp];
            delete ltx_stk_txt[sp];
            delete ltx_stk_i[sp];
            delete ltx_stk_out[sp];
            delete ltx_stk_open[sp];
            delete ltx_stk_close[sp];
            if sp == 1 {
                ltx_out = done_out;
            } else {
                ltx_stk_out[sp - 1] &= done_out;
            }
        } else {
            local c = txt[i];
            if sp < 40 and ltx_match(txt, i, "sqrt(") and ltx_word_start(txt, i) {
                local q = ltx_find_close(txt, i + 4, "(", ")");
                if q > 0 {
                    local inner = substr(txt, i + 5, q - 1);
                    ltx_stk_i[sp] = q + 1;
                    add latex_prefrac_multi(inner) to ltx_stk_txt;
                    add 1 to ltx_stk_i;
                    add "" to ltx_stk_out;
                    add "\\sqrt{" to ltx_stk_open;
                    add "}" to ltx_stk_close;
                } else {
                    ltx_stk_out[sp] &= c;
                    ltx_stk_i[sp] = i + 1;
                }
            } elif sp < 40 and ltx_match(txt, i, "abs(") and ltx_word_start(txt, i) {
                local q = ltx_find_close(txt, i + 3, "(", ")");
                if q > 0 {
                    local inner = substr(txt, i + 4, q - 1);
                    ltx_stk_i[sp] = q + 1;
                    add latex_prefrac_multi(inner) to ltx_stk_txt;
                    add 1 to ltx_stk_i;
                    add "" to ltx_stk_out;
                    add "\\left|" to ltx_stk_open;
                    add "\\right|" to ltx_stk_close;
                } else {
                    ltx_stk_out[sp] &= c;
                    ltx_stk_i[sp] = i + 1;
                }
            } elif sp < 40 and c == "(" {
                local q = ltx_find_close(txt, i, "(", ")");
                if q > 0 {
                    local inner = substr(txt, i + 1, q - 1);
                    local conv = latex_prefrac_multi(inner);
                    local is_exp_frac = i > 1 and txt[i - 1] == "^" and latex_has_slash(inner) == 1;
                    ltx_stk_i[sp] = q + 1;
                    add conv to ltx_stk_txt;
                    add 1 to ltx_stk_i;
                    add "" to ltx_stk_out;
                    if is_exp_frac {
                        add "{" to ltx_stk_open;
                        add "}" to ltx_stk_close;
                    } else {
                        add "(" to ltx_stk_open;
                        add ")" to ltx_stk_close;
                    }
                } else {
                    ltx_stk_out[sp] &= "(";
                    ltx_stk_i[sp] = i + 1;
                }
            } elif sp < 40 and c == "[" {
                local q = ltx_find_close(txt, i, "[", "]");
                if q > 0 {
                    local inner = substr(txt, i + 1, q - 1);
                    ltx_stk_i[sp] = q + 1;
                    add latex_prefrac_multi(inner) to ltx_stk_txt;
                    add 1 to ltx_stk_i;
                    add "" to ltx_stk_out;
                    add "[" to ltx_stk_open;
                    add "]" to ltx_stk_close;
                } else {
                    ltx_stk_out[sp] &= "[";
                    ltx_stk_i[sp] = i + 1;
                }
            } elif sp < 40 and ltx_match(txt, i, "\\{") {
                local q = ltx_find_esc_brace_close(txt, i);
                if q > 0 {
                    local inner = substr(txt, i + 2, q - 1);
                    ltx_stk_i[sp] = q + 2;
                    add latex_prefrac_multi(inner) to ltx_stk_txt;
                    add 1 to ltx_stk_i;
                    add "" to ltx_stk_out;
                    add "\\{" to ltx_stk_open;
                    add "\\}" to ltx_stk_close;
                } else {
                    ltx_stk_out[sp] &= "\\{";
                    ltx_stk_i[sp] = i + 2;
                }
            } elif c == "\\" {
                ltx_stk_out[sp] &= c;
                if i + 1 <= n {
                    ltx_stk_out[sp] &= txt[i + 1];
                    ltx_stk_i[sp] = i + 2;
                } else {
                    ltx_stk_i[sp] = i + 1;
                }
            } elif c == "/" {
                ltx_out = ltx_stk_out[sp];
                ltx_split_left;
                ltx_take_operand txt, i + 1;
                if ltx_match(lf_right, 1, "sqrt(") and length(lf_right) >= 6 and lf_right[length(lf_right)] == ")" {
                    lf_right = "\\sqrt{" & latex_prefrac_multi(substr(lf_right, 6, length(lf_right) - 1)) & "}";
                }
                lf_left = latex_strip_parens(lf_left);
                lf_right = latex_strip_parens(lf_right);
                ltx_stk_out[sp] = lf_prefix & "\\frac{" & lf_left & "}{" & lf_right & "}";
                ltx_stk_i[sp] = lf_next;
            } elif c == "*" {
                ltx_stk_out[sp] &= "\\cdot";
                ltx_stk_i[sp] = i + 1;
            } elif c == "," {
                # A comma that is part of the "\," glue must not grow a space of
                # its own: "\," already is the space.
                ltx_stk_out[sp] &= ",";
                if i == 1 or txt[i - 1] != "\\" { ltx_stk_out[sp] &= " "; }
                ltx_stk_i[sp] = i + 1;
            } else {
                ltx_stk_out[sp] &= c;
                ltx_stk_i[sp] = i + 1;
            }
        }
    }
    if length(ltx_stk_txt) > 0 {
        ltx_out = ltx_stk_out[1];
    }
    ltx_out = latex_sqrt_calls(ltx_out);
    ltx_out = latex_mul_calls(ltx_out);
    ltx_out = latex_imag_unit(ltx_out);
    ltx_out = latex_exp_frac(ltx_out);
    ltx_out = latex_abs(ltx_out);
    ltx_out = latex_tidy(ltx_out);
}
