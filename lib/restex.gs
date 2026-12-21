# reSTeX: a small, box-model math layout engine for the CAS terminal.
# It intentionally replaces STeX's flat token layout for CAS results.
# Nodes are stored in flat lists; every node has width/above/below.

var RT_TEXT = 1;
var RT_ROW = 2;
var RT_FRAC = 3;
var RT_SQRT = 4;
var RT_SUP = 5;
var RT_SUB = 6;
var RT_MAT = 7;
var RT_FENCE = 8;
var RT_DOT = 9;
var RT_PAREN = 10;
var RT_BIGOP = 11;
var RT_PI = 12;
var RT_INF = 13;
var RT_CI = 14;
# Zero-ink horizontal glue (\, \; \: \quad), width in em stored in rt_c.
var RT_GAP = 15;

# TeX-ish math classes, used to space binary operators and relations.
var RC_ORD = 0;
var RC_BIN = 1;
var RC_REL = 2;
var RC_PUNCT = 3;
var RC_OPEN = 4;
var RC_CLOSE = 5;
var RC_OP = 6;

var rt_src = 0;
var rt_i = 1;
var rt_len = 0;
var rt_ret = 0;
var rt_err = 1;
var rt_size = 45;
var rt_height = 0;
var rt_steps = 0;
var rt_dbg_depth = 0;
var rt_track_depth = 0;
var rt_ext_min = 0;
var rt_ext_max = 0;
var rt_fdepth = 0;
var rt_in_matrix = 0;
var rt_ghost = 0;
var rt_capture = 0;
var rt_cap_fence = 0;
var rt_frac_seen = 0;
list rt_savemin;
list rt_savemax;

list rt_kind;
list rt_cls;
list rt_txt;
list rt_a;
list rt_b;
list rt_c;
list rt_n;
list rt_w;
list rt_up;
list rt_dn;
list rt_sz;
list rt_children;
list rt_child_row;
list rt_child_id;
list rt_last_child;
list rt_row_off;
list rt_row_cur;
list rt_flat_children;
list rt_cells;
list rt_cells_row_tmp;
list rt_colw;
list rt_rowoff;
list rt_meta;
list rt_mb;
list rt_fw;
list rt_scan;
list rt_ew;
list rt_estw;
list rt_st;
list rt_ss;
list rt_li;
list rt_lw;
list rt_lup;
list rt_ldn;
list rt_di;
list rt_dx;
list rt_pi;
list rt_pdone;
# Recursion-safe scratch stacks. goboscript locals are a single variable per
# procedure, so a recursive procedure (parser, layout, drawing) must not keep
# state in a local across a recursive call. Values that have to survive one are
# pushed here instead.
list rt_pstack;
# Per-node cursors for matrix layout/drawing (indexed by node id, so nested
# matrices keep their own counters).
list rt_mr;
list rt_mc;
# Staging list for the cells of one matrix (see rt_parse_matrix).
list rt_cells_tmp;
# Absolute end positions of the ( ... ) script groups currently open.
list rt_pstop;
list rt_prow;
list rt_pbase;
list rt_pmore;
list restex_debug;

proc rt_new kind, txt, a, b, c {
    add $kind to rt_kind;
    add $txt to rt_txt;
    add $a to rt_a;
    add $b to rt_b;
    add $c to rt_c;
    add 0 to rt_n;
    add 0 to rt_w;
    add 0 to rt_up;
    add 0 to rt_dn;
    add 0 to rt_sz;
    add 0 to rt_meta;
    add 0 to rt_mb;
    add 0 to rt_fw;
    add 0 to rt_estw;
    add 0 to rt_mr;
    add 0 to rt_mc;
    add 0 to rt_cls;
    add 0 to rt_last_child;
    rt_ret = length(rt_kind);
}

func rt_at() {
    if rt_i > rt_len { return ""; }
    return rt_src[rt_i];
}

func rt_starts(s) {
    local j = 1;
    local n = length($s);
    until j > n {
        if rt_i + j - 1 > rt_len { return false; }
        if rt_src[rt_i + j - 1] != $s[j] { return false; }
        j += 1;
    }
    return true;
}

proc rt_adv n {
    rt_i += $n;
}

proc rt_add_child row, child {
    add $child to rt_children;
    add $row to rt_child_row;
    add $child to rt_child_id;
    rt_n[$row] += 1;
    rt_last_child[$row] = $child;
    rt_estw[$row] += rt_estw[$child];
}

proc rt_index_children {
    delete rt_row_off;
    delete rt_row_cur;
    delete rt_flat_children;
    local m = length(rt_kind);
    local off = 1;
    local r = 1;
    until r > m {
        add off to rt_row_off;
        add off to rt_row_cur;
        off += rt_n[r];
        r += 1;
    }
    local e = length(rt_child_row);
    repeat e { add 0 to rt_flat_children; }
    local k = 1;
    until k > e {
        local row = rt_child_row[k];
        local pos = rt_row_cur[row];
        rt_flat_children[pos] = rt_child_id[k];
        rt_row_cur[row] = pos + 1;
        k += 1;
    }
}

func rt_child(row, idx) {
    if $idx < 0 or $idx >= rt_n[$row] { return 0; }
    return rt_flat_children[rt_row_off[$row] + $idx];
}

proc rt_parse_group {
    rt_adv 1;
    rt_new RT_ROW, 0, 0, 0, 0;
    rt_parse_group_body rt_ret;
}

proc rt_parse_group_body r {
    rt_parse_row "brace", $r;
    if rt_at() == "}" { rt_adv 1; }
    rt_ret = $r;
}

proc rt_parse_atom {
    rt_steps += 1;
    # Runaway guard for malformed input only; CAS results can hold hundreds of
    # atoms (long series / expanded polynomials), so keep this well above that.
    if rt_steps > 20000 { rt_err = "loop"; stop_this_script; }
    rt_ret = 0;
    local c = rt_at();
    if c == "{" {
        rt_parse_group;
        return 0;
    }
    if c == "(" or c == "[" {
        rt_parse_paren_fence c;
        return 0;
    }
    if c == "\\" {
        if rt_starts("\\frac{") {
            rt_adv 5;
            rt_parse_group;
            # The numerator id must survive parsing the denominator, which may
            # itself contain fractions: keep it on the scratch stack.
            add rt_ret to rt_pstack;
            if rt_at() == "{" { rt_parse_group; } else { rt_ret = 0; }
            add rt_ret to rt_pstack;
            rt_new RT_FRAC, 0, rt_pstack[length(rt_pstack) - 1], rt_pstack[length(rt_pstack)], 0;
            delete rt_pstack[length(rt_pstack)];
            delete rt_pstack[length(rt_pstack)];
            return 0;
        }
        if rt_starts("\\sqrt{") {
            rt_adv 5;
            rt_parse_group;
            rt_new RT_SQRT, 0, rt_ret, 0, 0;
            rt_estw[rt_ret] = rt_estw[rt_a[rt_ret]] + rt_size * 0.55;
            return 0;
        }
        if rt_starts("\\mathrm{") {
            rt_adv 7;
            rt_parse_group;
            return 0;
        }
        if rt_starts("\\begin{bmatrix}") {
            rt_adv 15;
            rt_parse_matrix;
            return 0;
        }
        if rt_starts("\\left") {
            rt_adv 5;
            add rt_at() to rt_pstack;
            rt_adv 1;
            rt_new RT_ROW, 0, length(rt_children) + 1, 0, 0;
            add rt_ret to rt_pstack;
            rt_parse_row "right", rt_pstack[length(rt_pstack)];
            if rt_starts("\\right") {
                rt_adv 6;
                rt_adv 1;
            }
            rt_new RT_FENCE, rt_pstack[length(rt_pstack) - 1], rt_pstack[length(rt_pstack)], 0, 0;
            delete rt_pstack[length(rt_pstack)];
            delete rt_pstack[length(rt_pstack)];
            rt_estw[rt_ret] = rt_estw[rt_a[rt_ret]] + rt_size * 0.62;
            return 0;
        }
        if rt_starts("\\{") {
            rt_adv 2;
            rt_new RT_TEXT, "{", 0, 0, 0;
            return 0;
        }
        if rt_starts("\\}") {
            rt_adv 2;
            rt_new RT_TEXT, "}", 0, 0, 0;
            return 0;
        }
        if rt_starts("\\_") {
            rt_adv 2;
            rt_new RT_TEXT, "_", 0, 0, 0;
            rt_estw[rt_ret] = rt_size * 0.2;
            return 0;
        }
        if rt_starts("\\int") {
            rt_adv 4;
            rt_new RT_BIGOP, "int", 0, 0, 0;
            return 0;
        }
        if rt_starts("\\sum") {
            rt_adv 4;
            rt_new RT_BIGOP, "sum", 0, 0, 0;
            return 0;
        }
        if rt_starts("\\prod") {
            rt_adv 5;
            rt_new RT_BIGOP, "prod", 0, 0, 0;
            return 0;
        }
        # Explicit glue.  Whitespace in the source is ignored (as in real
        # LaTeX), so a wanted space is written with one of these.
        if rt_starts("\\quad") {
            rt_adv 5;
            rt_new RT_GAP, 0, 0, 0, 1;
            return 0;
        }
        if rt_starts("\\,") {
            rt_adv 2;
            rt_new RT_GAP, 0, 0, 0, 0.1;
            return 0;
        }
        if rt_starts("\\;") {
            rt_adv 2;
            rt_new RT_GAP, 0, 0, 0, 0.15;
            return 0;
        }
        if rt_starts("\\:") {
            rt_adv 2;
            rt_new RT_GAP, 0, 0, 0, 0.12;
            return 0;
        }
        if rt_starts("\\ ") {
            rt_adv 2;
            rt_new RT_GAP, 0, 0, 0, 0.25;
            return 0;
        }
        if rt_starts("\\cdot") {
            rt_adv 5;
            rt_new RT_DOT, 0, 0, 0, 0;
            return 0;
        }
        if rt_starts("\\times") {
            rt_adv 6;
            rt_new RT_DOT, "x", 0, 0, 0;
            return 0;
        }
        if rt_starts("\\operatorname") {
            rt_adv 13;
            until rt_i > rt_len or rt_at() != " " { rt_adv 1; }
            if rt_at() == "{" {
                rt_adv 1;
                local opw = "";
                until rt_i > rt_len or rt_at() == "}" {
                    opw &= rt_at();
                    rt_adv 1;
                }
                if rt_at() == "}" { rt_adv 1; }
                rt_new RT_TEXT, opw, 0, 0, 0;
                rt_estw[rt_ret] = length(opw) * rt_size * 0.2;
            }
            return 0;
        }
        if rt_starts("\\pi") {
            rt_adv 3;
            rt_new RT_PI, "pi", 0, 0, 0;
            return 0;
        }
        if rt_starts("\\Gamma") {
            switch_costume rt_src[rt_i + 1];
            local is_up_g = costume_number() < 60;
            rt_adv 6;
            if is_up_g { rt_new RT_PI, "Gamma", 0, 0, 0; }
            else { rt_new RT_PI, "gamma_lo", 0, 0, 0; }
            return 0;
        }
        if rt_starts("\\Psi") {
            rt_adv 4;
            rt_new RT_PI, "Psi", 0, 0, 0;
            return 0;
        }
        if rt_starts("\\zeta") {
            rt_adv 5;
            rt_new RT_PI, "zeta", 0, 0, 0;
            return 0;
        }
        if rt_starts("\\infty") {
            rt_adv 6;
            rt_new RT_INF, 0, 0, 0, 0;
            return 0;
        }
        if rt_starts("\\complexi") {
            rt_adv 9;
            rt_new RT_CI, 0, 0, 0, 0;
            return 0;
        }
        # Relation symbols.  The LaTeX writer emits \le, \ge and \ne; accept
        # the longer spellings too.  Longest match first so \leq/\geq/\neq are
        # not read as \le/\ge/\ne followed by a stray letter.
        if rt_starts("\\leq") {
            rt_adv 4;
            rt_new RT_TEXT, "≤", 0, 0, 0;
            rt_estw[rt_ret] = rt_size * 0.2;
            return 0;
        }
        if rt_starts("\\le") {
            rt_adv 3;
            rt_new RT_TEXT, "≤", 0, 0, 0;
            rt_estw[rt_ret] = rt_size * 0.2;
            return 0;
        }
        if rt_starts("\\geq") {
            rt_adv 4;
            rt_new RT_TEXT, "≥", 0, 0, 0;
            rt_estw[rt_ret] = rt_size * 0.2;
            return 0;
        }
        if rt_starts("\\ge") {
            rt_adv 3;
            rt_new RT_TEXT, "≥", 0, 0, 0;
            rt_estw[rt_ret] = rt_size * 0.2;
            return 0;
        }
        if rt_starts("\\neq") {
            rt_adv 4;
            rt_new RT_TEXT, "≠", 0, 0, 0;
            rt_estw[rt_ret] = rt_size * 0.2;
            return 0;
        }
        if rt_starts("\\ne") {
            rt_adv 3;
            rt_new RT_TEXT, "≠", 0, 0, 0;
            rt_estw[rt_ret] = rt_size * 0.2;
            return 0;
        }
        if rt_starts("\\lt") {
            rt_adv 3;
            rt_new RT_TEXT, "<", 0, 0, 0;
            rt_estw[rt_ret] = rt_size * 0.2;
            return 0;
        }
        if rt_starts("\\gt") {
            rt_adv 3;
            rt_new RT_TEXT, ">", 0, 0, 0;
            rt_estw[rt_ret] = rt_size * 0.2;
            return 0;
        }
        # unknown command: render its name as text
        rt_adv 1;
        local word = "";
        local wc = rt_at();
        until rt_i > rt_len or not (wc in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ") {
            word &= wc;
            rt_adv 1;
            wc = rt_at();
        }
        if length(word) > 0 { rt_new RT_TEXT, word, 0, 0, 0; }
        return 0;
    }
    if c == "}" or c == "&" or c == "^" or c == "_" {
        rt_ret = 0;
        return 0;
    }
    if c == "\\" { rt_ret = 0; return 0; }
    # ordinary text run (spaces retained as monospaced advances)
    local run = "";
    local cont = true;
    local stopped = false;
    until not cont {
        local d = rt_at();
        if rt_i > rt_len { cont = false; }
        elif length(rt_pstop) > 0 and rt_i >= rt_pstop[length(rt_pstop)] { cont = false; }
        elif d == "\\" or d == "{" or d == "}" or d == "&" or d == "^" or d == "_" or d == "(" or d == "[" {
            cont = false;
            stopped = true;
        } else {
            run &= d;
            rt_adv 1;
        }
    }
    if length(run) == 0 and not stopped {
        run = c;
        rt_adv 1;
    }
    rt_new RT_TEXT, run, 0, 0, 0;
    rt_estw[rt_ret] = length(run) * rt_size * 0.2;
}

proc rt_parse_frac {
    rt_adv 5;
    rt_parse_group;
    rt_parse_frac_den rt_ret;
}

proc rt_parse_frac_den num {
    if rt_at() == "{" { rt_parse_group; }
    else { rt_ret = 0; }
    local den = rt_ret;
    rt_new RT_FRAC, 0, $num, den, 0;
    local ew = rt_estw[$num];
    if rt_estw[den] > ew { ew = rt_estw[den]; }
    rt_estw[rt_ret] = ew + 2;
}

func rt_row_done(stop) {
    if rt_i > rt_len or rt_steps > 20000 or length(rt_err) > 0 { return true; }
    if length(rt_pstop) > 0 and rt_i >= rt_pstop[length(rt_pstop)] { return true; }
    if rt_at() == "}" and $stop == "brace" { return true; }
    if rt_at() == "&" and $stop == "cell" { return true; }
    if rt_at() == "\\" and $stop == "cell" and rt_starts("\\\\") { return true; }
    if rt_at() == "\\" and $stop == "cell" and rt_starts("\\end{bmatrix}") { return true; }
    if rt_at() == "\\" and $stop == "right" and rt_starts("\\right") { return true; }
    if rt_at() == "\\" and $stop == "matrix" and rt_starts("\\end{bmatrix}") { return true; }
    return false;
}

proc rt_parse_row stop, row {
    until rt_row_done($stop) {
        rt_steps += 1;
        rt_parse_atom;
        local base = rt_ret;
        if base != 0 {
            rt_parse_scripts base, $row;
        } else {
            rt_err = "syntax";
        }
    }
}

# Text runs are monospace blobs (" + y"), but a superscript/subscript belongs to
# the last glyph only: split " + y" into " + " and "y" so "y^2" sits on the y.
proc rt_script_base base, row {
    rt_ret = $base;
    if rt_kind[$base] == RT_TEXT and length(rt_txt[$base]) > 1 {
        local n = length(rt_txt[$base]);
        local head = "";
        local i = 1;
        until i >= n {
            head &= rt_txt[$base][i];
            i += 1;
        }
        rt_new RT_TEXT, head, 0, 0, 0;
        rt_add_text rt_ret, $row;
        rt_new RT_TEXT, rt_txt[$base][n], 0, 0, 0;
    }
}

# Add a text node to a row, splitting long runs (e.g. a 3000 digit integer)
# into chunks so drawing can skip the parts outside the stage.
# --- math spacing -------------------------------------------------------
# TeX ignores whitespace in math mode and spaces operators by class instead.
# Text runs are broken into single-operator atoms here so the gap inserter can
# see them.
func rt_char_class(ch) {
    if $ch == "+" or $ch == "-" { return RC_BIN; }
    if $ch == "=" or $ch == "<" or $ch == ">" or $ch == "≤" or $ch == "≥" or $ch == "≠" { return RC_REL; }
    if $ch == "," or $ch == ";" { return RC_PUNCT; }
    if $ch == "(" or $ch == "[" { return RC_OPEN; }
    if $ch == ")" or $ch == "]" { return RC_CLOSE; }
    return RC_ORD;
}

func rt_node_class(id) {
    local k = rt_kind[$id];
    if k == RT_DOT { return RC_BIN; }
    if k == RT_BIGOP { return RC_OP; }
    if k == RT_GAP { return RC_ORD; }
    if k == RT_SUB or k == RT_SUP {
        local b = rt_a[$id];
        if rt_kind[b] == RT_BIGOP { return RC_OP; }
        return RC_ORD;
    }
    if k == RT_TEXT {
        local t = rt_txt[$id];
        if length(t) == 1 { return rt_char_class(t); }
        if t == "!=" or t == "<=" or t == ">=" or t == "==" { return RC_REL; }
    }
    return RC_ORD;
}

# Glue (em) between two classes: TeX's math spacing table scaled to 0.4, so at
# the terminal's 45-unit size a binary operator gets 4px on each side, a
# relation 5px and punctuation 3px.  Keep the three values in this ratio when
# tuning them ("other spacing" below means these, not the explicit glue).
func rt_gap_em(pcls, ncls) {
    if $pcls == 0 - 1 { return 0; }
    if $ncls == RC_PUNCT { return 0; }
    if $pcls == RC_PUNCT { return 0.07; }
    if $ncls == RC_REL { return 0.11; }
    if $pcls == RC_REL { return 0.11; }
    if $ncls == RC_BIN { return 0.09; }
    if $pcls == RC_BIN { return 0.09; }
    if $pcls == RC_OP { return 0.07; }
    return 0;
}

# Append one atom, inserting the glue its class asks for.  A "+"/"-" with no
# left operand is unary and loses the left gap (and the right one).
proc rt_add_spaced id, row {
    local cls = rt_node_class($id);
    local pcls = 0 - 1;
    if rt_n[$row] > 0 {
        local prev = rt_last_child[$row];
        pcls = rt_cls[prev];
    }
    local eff = cls;
    if cls == RC_BIN {
        if pcls == 0 - 1 or pcls == RC_BIN or pcls == RC_REL or pcls == RC_PUNCT or pcls == RC_OP { eff = RC_ORD; }
    }
    # \cdot sits in a full glyph cell, so extra glue on top of it reads as a
    # gap; keep the cell spacing only.
    if rt_kind[$id] == RT_DOT { eff = RC_ORD; }
    local g = rt_gap_em(pcls, eff);
    if g > 0 {
        rt_new RT_GAP, 0, 0, 0, g;
        rt_add_child $row, rt_ret;
    }
    rt_add_child $row, $id;
    rt_cls[$id] = eff;
}

# Split a text run into atoms (operators stand alone), drop the whitespace and
# append them with their spacing.
proc rt_add_run str, row {
    local n = length($str);
    local i = 1;
    local buf = "";
    until i > n {
        local ch = $str[i];
        local op2 = "";
        if i < n { op2 = ch & $str[i + 1]; }
        if op2 == "!=" or op2 == "<=" or op2 == ">=" or op2 == "==" {
            if length(buf) > 0 {
                rt_new RT_TEXT, buf, 0, 0, 0;
                rt_add_spaced rt_ret, $row;
                buf = "";
            }
            rt_new RT_TEXT, op2, 0, 0, 0;
            rt_add_spaced rt_ret, $row;
            i += 2;
        } elif ch == " " {
            i += 1;
        } elif rt_char_class(ch) == RC_ORD {
            buf &= ch;
            i += 1;
        } else {
            local glued = false;
            if (ch == "-" or ch == "+") and length(buf) >= 2 {
                local pc = buf[length(buf)];
                local pc2 = buf[length(buf) - 1];
                # keep a numeric exponent together: 1.5e-5, 1.5e+20, 1.e-5
                if (pc == "e" or pc == "E") and (pc2 in "0123456789.") {
                    if pc2 != "." or (length(buf) >= 3 and (buf[length(buf) - 2] in "0123456789")) {
                        glued = true;
                    }
                }
            }
            if glued {
                buf &= ch;
                i += 1;
            } else {
                if length(buf) > 0 {
                    rt_new RT_TEXT, buf, 0, 0, 0;
                    rt_add_spaced rt_ret, $row;
                    buf = "";
                }
                rt_new RT_TEXT, ch, 0, 0, 0;
                rt_add_spaced rt_ret, $row;
                i += 1;
            }
        }
    }
    if length(buf) > 0 {
        rt_new RT_TEXT, buf, 0, 0, 0;
        rt_add_spaced rt_ret, $row;
    }
}

proc rt_add_text base, row {
    if rt_kind[$base] == RT_TEXT {
        rt_add_run rt_txt[$base], $row;
    } else {
        rt_add_spaced $base, $row;
    }
}

proc rt_parse_scripts base, row {
    if rt_at() == "^" {
        rt_adv 1;
        rt_parse_script_arg;
        local exp = rt_ret;
        rt_script_base $base, $row;
        local sb = rt_ret;
        # power towers are right associative: b^c^d is b^{c^{d}}
        if rt_kind[sb] == RT_SUP {
            local deep = sb;
            until rt_kind[rt_b[deep]] != RT_SUP { deep = rt_b[deep]; }
            rt_new RT_SUP, 0, rt_b[deep], exp, 0;
            rt_b[deep] = rt_ret;
            rt_ret = sb;
        } else {
            rt_new RT_SUP, 0, sb, exp, 0;
        }
        rt_estw[rt_ret] = rt_estw[rt_a[rt_ret]] + rt_estw[rt_b[rt_ret]] * 0.85;
        rt_parse_scripts rt_ret, $row;
    } elif rt_at() == "_" {
        rt_adv 1;
        rt_parse_script_arg;
        local exp = rt_ret;
        rt_script_base $base, $row;
        rt_new RT_SUB, 0, rt_ret, exp, 0;
        rt_estw[rt_ret] = rt_estw[rt_a[rt_ret]] + rt_estw[rt_b[rt_ret]] * 0.85;
        rt_parse_scripts rt_ret, $row;
    } else {
        rt_add_text $base, $row;
    }
}

proc rt_parse_script_arg {
    if rt_at() == "{" { rt_parse_group; }
    elif rt_at() == "(" { rt_parse_paren_group; }
    elif rt_at() == "\\" {
        # A control sequence is one token, so x^\pi and x^\complexi take the
        # whole command as the script (previously only the "\" was used).
        rt_parse_atom;
        if rt_ret == 0 { rt_parse_script_single; }
    }
    else { rt_parse_script_single; }
}

proc rt_parse_script_single {
    local txt = "";
    local ch = rt_at();
    if ch == "-" { txt &= "-"; rt_adv 1; ch = rt_at(); }
    until rt_i > rt_len or not (ch in "0123456789.abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ") {
        txt &= ch;
        rt_adv 1;
        ch = rt_at();
    }
    # x^sin(x) / 2^sin(1/2): parse argument brackets recursively so \frac, \pi, etc. render in 2D.
    if ch == "(" and length(txt) > 0 {
        rt_new RT_ROW, 0, 0, 0, 0;
        add rt_ret to rt_pstack;
        rt_add_run txt, rt_pstack[length(rt_pstack)];
        rt_parse_paren_fence "(";
        rt_add_spaced rt_ret, rt_pstack[length(rt_pstack)];
        rt_ret = rt_pstack[length(rt_pstack)];
        delete rt_pstack[length(rt_pstack)];
        return 0;
    }
    if length(txt) == 0 and rt_i <= rt_len {
        txt = rt_at();
        rt_adv 1;
    }
    rt_new RT_TEXT, txt, 0, 0, 0;
}

# A literal ( ... ) / [ ... ] group: the delimiter grows when its content is
# taller than a glyph (fractions, exponents, matrices, ...).
proc rt_parse_paren_fence open {
    local closer = ")";
    if $open == "[" { closer = "]"; }
    local d = 1;
    local j = rt_i + 1;
    until j > rt_len or d == 0 {
        if rt_src[j] == $open { d += 1; }
        elif rt_src[j] == closer { d -= 1; }
        j += 1;
    }
    if d > 0 {
        # no matching delimiter: keep it as an ordinary glyph
        rt_adv 1;
        rt_new RT_TEXT, $open, 0, 0, 0;
        return 0;
    }
    # close and the body id live on the scratch stack: a nested bracket /
    # parenthesis re-enters this procedure and would clobber locals.
    add j - 1 to rt_pstack;
    add j - 1 to rt_pstop;
    rt_adv 1;
    rt_new RT_ROW, 0, 0, 0, 0;
    add rt_ret to rt_pstack;
    rt_parse_row "paren", rt_pstack[length(rt_pstack)];
    local body = rt_pstack[length(rt_pstack)];
    local close = rt_pstack[length(rt_pstack) - 1];
    delete rt_pstack[length(rt_pstack)];
    delete rt_pstack[length(rt_pstack)];
    delete rt_pstop[length(rt_pstop)];
    if close <= rt_len { rt_i = close + 1; } else { rt_i = rt_len + 1; }
    rt_new RT_PAREN, $open, body, 0, 0;
}

proc rt_parse_paren_group {
    rt_adv 1;
    # Find the matching ")" by scanning the source: parentheses inside the
    # group (ln(a), f(x), ...) must not close it.
    local d = 1;
    local j = rt_i;
    until j > rt_len or d == 0 {
        if rt_src[j] == "(" { d += 1; }
        elif rt_src[j] == ")" { d -= 1; }
        j += 1;
    }
    local close = j - 1;
    if d > 0 { close = rt_len + 1; }
    add close to rt_pstack;
    add close to rt_pstop;
    rt_new RT_ROW, 0, 0, 0, 0;
    add rt_ret to rt_pstack;
    rt_parse_row "paren", rt_pstack[length(rt_pstack)];
    local row = rt_pstack[length(rt_pstack)];
    local clo = rt_pstack[length(rt_pstack) - 1];
    delete rt_pstack[length(rt_pstack)];
    delete rt_pstack[length(rt_pstack)];
    delete rt_pstop[length(rt_pstop)];
    if clo <= rt_len { rt_i = clo + 1; } else { rt_i = rt_len + 1; }
    rt_ret = row;
}

proc rt_parse_matrix {
    # Frame on rt_pstack: base, rows, cols, max_cols, done, then the current cell id.
    # base is the first rt_cells_tmp slot owned by this matrix.
    add length(rt_cells_tmp) + 1 to rt_pstack;
    add 1 to rt_pstack;
    add 0 to rt_pstack;
    add 0 to rt_pstack;
    add 0 to rt_pstack;
    until rt_i > rt_len or rt_pstack[length(rt_pstack)] == 1 or length(rt_err) > 0 {
        rt_new RT_ROW, 0, length(rt_children) + 1, 0, 0;
        add rt_ret to rt_pstack;
        rt_parse_row "cell", rt_pstack[length(rt_pstack)];
        # Cells are staged in rt_cells_tmp: a nested matrix appends its own
        # cells to rt_cells while this cell is being parsed, so the cells of
        # one matrix can only be moved into rt_cells once they are complete.
        add rt_pstack[length(rt_pstack)] to rt_cells_tmp;
        add rt_pstack[length(rt_pstack) - 4] to rt_cells_row_tmp;
        delete rt_pstack[length(rt_pstack)];
        rt_pstack[length(rt_pstack) - 2] += 1;
        if rt_pstack[length(rt_pstack) - 2] > rt_pstack[length(rt_pstack) - 1] {
            rt_pstack[length(rt_pstack) - 1] = rt_pstack[length(rt_pstack) - 2];
        }
        if rt_at() == "&" {
            rt_adv 1;
        } elif rt_starts("\\\\") {
            rt_adv 2;
            rt_pstack[length(rt_pstack) - 3] += 1;
            rt_pstack[length(rt_pstack) - 2] = 0;
        } elif rt_starts("\\end{bmatrix}") {
            rt_adv 13;
            rt_pstack[length(rt_pstack)] = 1;
        } else {
            rt_pstack[length(rt_pstack)] = 1;
        }
    }
    local fsp = length(rt_pstack);
    local base = rt_pstack[fsp - 4];
    local rows = rt_pstack[fsp - 3];
    local max_cols = rt_pstack[fsp - 1];
    repeat 5 { delete rt_pstack[length(rt_pstack)]; }
    if max_cols < 1 { max_cols = 1; }
    local n = length(rt_cells_tmp) - base + 1;
    local start_cell = length(rt_cells) + 1;
    local k = 0;
    local r = 1;
    until r > rows {
        local c = 0;
        until k >= n or rt_cells_row_tmp[base + k] != r {
            add rt_cells_tmp[base + k] to rt_cells;
            c += 1;
            k += 1;
        }
        until c >= max_cols {
            rt_new RT_ROW, 0, 0, 0, 0;
            add rt_ret to rt_cells;
            c += 1;
        }
        r += 1;
    }
    repeat n {
        delete rt_cells_tmp[length(rt_cells_tmp)];
        delete rt_cells_row_tmp[length(rt_cells_row_tmp)];
    }
    rt_new RT_MAT, 0, start_cell, rows, max_cols;
}

proc rt_parse latex {
    delete rt_kind;
    delete rt_txt;
    delete rt_a;
    delete rt_b;
    delete rt_c;
    delete rt_n;
    delete rt_w;
    delete rt_up;
    delete rt_dn;
    delete rt_sz;
    delete rt_children;
    delete rt_child_row;
    delete rt_child_id;
    delete rt_last_child;
    delete rt_row_off;
    delete rt_row_cur;
    delete rt_flat_children;
    delete rt_cells;
    delete rt_cells_tmp;
    delete rt_cells_row_tmp;
    delete rt_colw;
    delete rt_rowoff;
    delete rt_meta;
    delete rt_mb;
    delete rt_estw;
    delete rt_pstack;
    delete rt_pstop;
    delete rt_mr;
    delete rt_mc;
    rt_src = $latex;
    rt_len = length(rt_src);
    rt_i = 1;
    rt_err = "";
    rt_steps = 0;
    rt_new RT_ROW, 0, 0, 0, 0;
    local root = rt_ret;
    rt_parse_row "matrix", root;
    rt_index_children;
    rt_ret = root;
}

# ---------------------------------------------------------------------------
# Layout
# ---------------------------------------------------------------------------
func rt_has_frac(id) {
    delete rt_scan;
    add $id to rt_scan;
    until length(rt_scan) == 0 {
        local q = rt_scan[length(rt_scan)];
        delete rt_scan[length(rt_scan)];
        if rt_kind[q] == RT_FRAC { return true; }
        if rt_kind[q] == RT_ROW {
            local i = 0;
            until i >= rt_n[q] {
                add rt_child(q, i) to rt_scan;
                i += 1;
            }
        }
    }
    return false;
}

func rt_direct_w(id) {
    if rt_kind[$id] == RT_ROW {
        local n = rt_n[$id];
        local i = 0;
        local sum = 0;
        until i >= n {
            sum += rt_w[rt_child($id, i)];
            i += 1;
        }
        return sum;
    }
    return rt_w[$id];
}

# Thickness of drawn rules (fraction bar, radical strokes).
func rt_rule_w(sz) {
    return $sz * 0.028;
}

# Horizontal ink offset of a delimiter glyph: ( ) and { } bulge sideways from
# the position passed to rt_fence, brackets and | do not.
func rt_fence_dx(kind, sz) {
    if $kind == "{" or $kind == "}" { return $sz * 0.12; }
    return 0;
}

# Right delimiter of a \left ... \right pair: the node only stores the left
# one, so the matching kind is derived here (| .. | for absolute value).
func rt_fence_rk(k) {
    if $k == "[" { return "]"; }
    if $k == "{" { return "}"; }
    if $k == "|" { return "|"; }
    if $k == "<" { return ">"; }
    return ")";
}

# Horizontal padding inside a fence box: absolute-value bars hug their content
# (and grow with it), brackets/braces keep the room the stretch needs.
func rt_fence_pad(k, sz) {
    if $k == "|" { return $sz * 0.13; }
    return $sz * 0.31;
}

# Height of the math axis above the baseline. Text glyphs center a '-' / '+'
# there, and fraction rules are placed on it so they line up with them.
# Very tall parenthesis: straight bar with short rounded bends, pen drawn.
proc rt_paren_arc px, by, up, dn, dir, s {
    # Very tall parenthesis: a long bar with shallow, mostly vertical bends.
    # The bend reaches only a little way inward so it reads as "( )" rather
    # than a bracket with big round corners.
    local hgt = $up + $dn;
    local vy = $s * 0.30;
    if vy > hgt * 0.34 { vy = hgt * 0.34; }
    local hx = $s * 0.09;
    if hx > vy * 0.55 { hx = vy * 0.55; }
    local topy = $by + $up;
    local boty = $by - $dn;
    local pw = rt_rule_w($s);
    local x0 = $px;
    local ax = 0 - $dir * hx;
    local steps = 8;
    local i = 0;
    local ca = 0;
    local cb = 0;
    local qx = 0;
    local qy = 0;
    # top bend: vertical at the bar, horizontal at the tip
    until i > steps {
        local ang = 90 * i / steps;
        qx = x0 + ax * (1 - cos(ang));
        qy = topy - vy + vy * sin(ang);
        if i == 0 {
            ca = qx;
            cb = qy;
        } else {
            rt_line ca, cb, qx, qy, pw;
            ca = qx;
            cb = qy;
        }
        i += 1;
    }
    rt_line x0, topy - vy, x0, boty + vy, pw;
    # bottom bend: mirror image of the top one
    i = 1;
    ca = x0;
    cb = boty + vy;
    until i > steps {
        local ang2 = 90 * i / steps;
        qx = x0 + ax * (1 - cos(ang2));
        qy = boty + vy - vy * sin(ang2);
        rt_line ca, cb, qx, qy, pw;
        ca = qx;
        cb = qy;
        i += 1;
    }
}

# Tall parentheses costumes (2x / 3x the glyph height, same width).
# Source metrics of the ( ) glyphs inside their 24.32 x 45.344 costume box.
var rt_root_size = 45;
var rt_paren_inkh = 29.03;
var rt_paren_boxh = 45.344;
var rt_paren_inkdx = 1.38;

# How many glyph heights the parenthesis should span: 1 = plain glyph,
# 1.5/2/2.5/3 = the tall costumes, 0 = taller than that (drawn with the pen).
func rt_paren_k(ch, sz) {
    # Thresholds are 0.54 * k * size so the chosen costume is stamped close to
    # its nominal size; the intermediate 1.5x / 2.5x costumes keep the glyph
    # from being shrunk too far (which made wide formulas look narrow/small).
    if $ch <= $sz * 0.44 { return 1; }
    if $ch <= $sz * 0.81 { return 1.5; }
    if $ch <= $sz * 1.08 { return 2; }
    if $ch <= $sz * 1.35 { return 2.5; }
    if $ch <= $sz * 1.62 { return 3; }
    return 0;
}

# Overlap of a script with its base: glyphs tuck a bit, delimiters do not.
func rt_script_ov(base) {
    if rt_kind[$base] == RT_PAREN or rt_kind[$base] == RT_FENCE or rt_kind[$base] == RT_BIGOP { return 1; }
    return 0.85;
}

func rt_axis(sz) {
    return $sz * 0.082;
}

# Vertical offset of an exponent baseline above its base baseline. Used by both
# layout and drawing so they cannot drift apart. A function (not inline code) is
# used because neither caller may keep it in a local across a recursive call.
func rt_sup_ey(id) {
    # Baseline shift for a superscript: the exponent's bottom sits about half a
    # character above the base's baseline, however tall the exponent is.
    local b = rt_b[$id];
    return rt_up[rt_a[$id]] * 0.55 + rt_dn[b];
}

# Total height of a matrix's cell block (sum of row heights plus row gaps).
func rt_mat_total(id) {
    local total = 0;
    local j = 1;
    local gapy = rt_sz[$id] * 0.50;
    until j > rt_b[$id] {
        total += rt_rowoff[rt_meta[$id] + (j - 1) * 2] + rt_rowoff[rt_meta[$id] + (j - 1) * 2 + 1];
        if j < rt_b[$id] { total += gapy; }
        j += 1;
    }
    return total;
}

# Baseline of row r relative to the matrix's own baseline.
func rt_mat_rowbase(id, r) {
    local gapy = rt_sz[$id] * 0.50;
    local top = rt_mat_total($id) / 2;
    local j = 1;
    until j >= $r {
        top -= rt_rowoff[rt_meta[$id] + (j - 1) * 2] + rt_rowoff[rt_meta[$id] + (j - 1) * 2 + 1] + gapy;
        j += 1;
    }
    return top - rt_rowoff[rt_meta[$id] + ($r - 1) * 2];
}

# Left edge of column c relative to the matrix's cell origin.
func rt_mat_cellx(id, c) {
    local off = 0;
    local j = 1;
    until j >= $c {
        off += rt_colw[rt_meta[$id] + j - 1] + rt_sz[$id] * 0.30;
        j += 1;
    }
    return off;
}

proc rt_layout id, size {
    rt_sz[$id] = $size;
    local k = rt_kind[$id];
    if k == RT_TEXT {
        rt_w[$id] = length(rt_txt[$id]) * $size * 0.2;
        rt_up[$id] = $size * 0.27;
        rt_dn[$id] = $size * 0.09;
    } elif k == RT_PI {
        # pi is stamped from its own costume, but keeps a letter's metrics
        rt_w[$id] = $size * 0.2;
        rt_up[$id] = $size * 0.27;
        rt_dn[$id] = $size * 0.09;
    } elif k == RT_GAP {
        rt_w[$id] = $size * rt_c[$id];
        rt_up[$id] = 0;
        rt_dn[$id] = 0;
    } elif k == RT_INF {
        # infinity is stamped from its own costume (like pi): keeps a glyph cell
        rt_w[$id] = $size * 0.2;
        rt_up[$id] = $size * 0.27;
        rt_dn[$id] = $size * 0.09;
    } elif k == RT_CI {
        # imaginary unit: a dedicated complex_i costume with i's metrics
        rt_w[$id] = $size * 0.2;
        rt_up[$id] = $size * 0.27;
        rt_dn[$id] = $size * 0.09;
    } elif k == RT_DOT {
        # cdot: one glyph cell; the drawn dot is centered on the math axis
        # (0.09em above the baseline, radius 0.045em) when drawn.
        rt_w[$id] = $size * 0.2;
        rt_up[$id] = rt_axis($size) + $size * 0.02;
        rt_dn[$id] = 0;
    } elif k == RT_ROW {
        rt_layout_row $id, $size, 0, 0, 0, 0;
    } elif k == RT_FRAC {
        # Numerator/denominator ids are re-read from the node after the
        # recursive layout calls: a local would hold a nested fraction's ids.
        rt_layout rt_a[$id], $size;
        rt_layout rt_b[$id], $size;
        local gap = $size * 0.12;
        local rule = $size * 0.05;
        local mw = rt_w[rt_a[$id]];
        if rt_w[rt_b[$id]] > mw { mw = rt_w[rt_b[$id]]; }
        # Rule width: wider part + 1px on each side. Both parts are centered in
        # this box when drawn.
        rt_w[$id] = mw + 2;
        # The rule sits on the math axis (same height as a '-' / '+'), and the
        # box covers both parts completely so lines with fractions do not
        # overlap their neighbours.
        local axis = rt_axis($size);
        rt_up[$id] = axis + gap + rule / 2 + rt_dn[rt_a[$id]] + rt_up[rt_a[$id]];
        rt_dn[$id] = gap + rule / 2 + rt_up[rt_b[$id]] - axis + rt_dn[rt_b[$id]];
        if rt_dn[$id] < 0 { rt_dn[$id] = 0; }
    } elif k == RT_SQRT {
        rt_layout rt_a[$id], $size;
        rt_w[$id] = rt_w[rt_a[$id]] + $size * 0.40;
        rt_up[$id] = rt_up[rt_a[$id]] + $size * 0.07;
        # the radical's foot hangs 0.06 of the size below the radicand
        rt_dn[$id] = rt_dn[rt_a[$id]] + $size * 0.06;
    } elif k == RT_SUP {
        rt_layout rt_a[$id], $size;
        # Both limits of a big operator share the same script size.
        local es = $size * 0.68;
        if es < rt_root_size * 0.45 { es = rt_root_size * 0.45; }
        rt_layout rt_b[$id], es;
        # The script is drawn at rt_w[base] * overlap, so the node width must
        # account for that same tuck.  Using base + script * overlap instead
        # made a long subscript overhang its own width and collide with the
        # following parenthesis.
        rt_w[$id] = rt_w[rt_a[$id]] * rt_script_ov(rt_a[$id]) + rt_w[rt_b[$id]];
        rt_up[$id] = rt_up[rt_a[$id]];
        rt_dn[$id] = rt_dn[rt_a[$id]];
        local isbig = false;
        if rt_kind[rt_a[$id]] == RT_SUB or rt_kind[rt_a[$id]] == RT_SUP {
            if rt_kind[rt_a[rt_a[$id]]] == RT_BIGOP { isbig = true; }
        }
        if isbig {
            local mw = rt_w[rt_b[rt_a[$id]]];
            if rt_w[rt_b[$id]] > mw { mw = rt_w[rt_b[$id]]; }
            rt_w[$id] = rt_w[rt_a[rt_a[$id]]] + mw;
        } else {
            local ey = rt_sup_ey($id);
            if ey + rt_up[rt_b[$id]] > rt_up[$id] { rt_up[$id] = ey + rt_up[rt_b[$id]]; }
        }
    } elif k == RT_SUB {
        rt_layout rt_a[$id], $size;
        local es = $size * 0.68;
        if es < rt_root_size * 0.45 { es = rt_root_size * 0.45; }
        rt_layout rt_b[$id], es;
        rt_w[$id] = rt_w[rt_a[$id]] * rt_script_ov(rt_a[$id]) + rt_w[rt_b[$id]];
        rt_up[$id] = rt_up[rt_a[$id]];
        rt_dn[$id] = rt_dn[rt_a[$id]];
        local isbig2 = false;
        if rt_kind[rt_a[$id]] == RT_SUB or rt_kind[rt_a[$id]] == RT_SUP {
            if rt_kind[rt_a[rt_a[$id]]] == RT_BIGOP { isbig2 = true; }
        }
        if isbig2 {
            local mw2 = rt_w[rt_b[rt_a[$id]]];
            if rt_w[rt_b[$id]] > mw2 { mw2 = rt_w[rt_b[$id]]; }
            rt_w[$id] = rt_w[rt_a[rt_a[$id]]] + mw2;
        } else {
            local sy = rt_dn[rt_a[$id]] * 0.55;
            if sy + rt_dn[rt_b[$id]] > rt_dn[$id] { rt_dn[$id] = sy + rt_dn[rt_b[$id]]; }
        }
    } elif k == RT_PAREN {
        rt_layout rt_a[$id], $size;
        # Tall parentheses keep the glyph shape: 1.5x - 3x costumes, pen beyond.
        local pch = rt_up[rt_a[$id]] + rt_dn[rt_a[$id]];
        local pk = 1;
        if rt_txt[$id] == "(" or rt_txt[$id] == ")" {
            pk = rt_paren_k(pch, $size);
        }
        if pk > 1 {
            rt_w[$id] = rt_w[rt_a[$id]] + $size * 0.44;
            rt_up[$id] = rt_up[rt_a[$id]] + $size * 0.03;
            rt_dn[$id] = rt_dn[rt_a[$id]] + $size * 0.03;
        } elif pk == 0 or pch > $size {
            rt_w[$id] = rt_w[rt_a[$id]] + $size * 0.48;
            rt_up[$id] = rt_up[rt_a[$id]] + $size * 0.07;
            rt_dn[$id] = rt_dn[rt_a[$id]] + $size * 0.07;
        } else {
            rt_w[$id] = rt_w[rt_a[$id]] + $size * 0.4;
            rt_up[$id] = rt_up[rt_a[$id]];
            if $size * 0.27 > rt_up[$id] { rt_up[$id] = $size * 0.27; }
            rt_dn[$id] = rt_dn[rt_a[$id]];
            if $size * 0.09 > rt_dn[$id] { rt_dn[$id] = $size * 0.09; }
        }
    } elif k == RT_BIGOP {
        if rt_txt[$id] == "int" {
            rt_up[$id] = $size * 0.7;
            rt_dn[$id] = $size * 0.62;
            rt_w[$id] = (rt_up[$id] + rt_dn[$id]) * 0.50753;
        } else {
            # Sum / product: drawn with the pen.  The old 0.6/0.5 box made them
            # tower over the rest of the line, so squash them down to 0.46/0.38
            # while keeping the pen width of the glyph.
            rt_up[$id] = $size * 0.46;
            rt_dn[$id] = $size * 0.38;
            rt_w[$id] = $size * 0.72;
        }
    } elif k == RT_FENCE {
        rt_layout rt_a[$id], $size;
        rt_w[$id] = rt_w[rt_a[$id]] + rt_fence_pad(rt_txt[$id], $size) * 2;
        # The bars overshoot their content a little; keep it small so a single
        # text line with |...| does not push the enclosing parentheses into
        # their stretched costumes (they did, and looked huge).
        rt_up[$id] = rt_up[rt_a[$id]] + $size * 0.03;
        rt_dn[$id] = rt_dn[rt_a[$id]] + $size * 0.03;
    } elif k == RT_MAT {
        rt_in_matrix += 1;
        rt_meta[$id] = length(rt_colw) + 1;
        local c = 1;
        until c > rt_c[$id] {
            add 0 to rt_colw;
            c += 1;
        }
        local r = 1;
        until r > rt_b[$id] {
            add 0 to rt_rowoff;
            add 0 to rt_rowoff;
            r += 1;
        }
        # Cell cursors live in per-node lists: laying out a cell can recurse
        # into a nested matrix, which owns different node ids.
        rt_mr[$id] = 1;
        until rt_mr[$id] > rt_b[$id] {
            rt_mc[$id] = 1;
            until rt_mc[$id] > rt_c[$id] {
                rt_layout rt_cells[rt_a[$id] + (rt_mr[$id] - 1) * rt_c[$id] + rt_mc[$id] - 1], $size;
                local cell = rt_cells[rt_a[$id] + (rt_mr[$id] - 1) * rt_c[$id] + rt_mc[$id] - 1];
                if rt_w[cell] > rt_colw[rt_meta[$id] + rt_mc[$id] - 1] { rt_colw[rt_meta[$id] + rt_mc[$id] - 1] = rt_w[cell]; }
                if rt_up[cell] > rt_rowoff[rt_meta[$id] + (rt_mr[$id] - 1) * 2] { rt_rowoff[rt_meta[$id] + (rt_mr[$id] - 1) * 2] = rt_up[cell]; }
                if rt_dn[cell] > rt_rowoff[rt_meta[$id] + (rt_mr[$id] - 1) * 2 + 1] { rt_rowoff[rt_meta[$id] + (rt_mr[$id] - 1) * 2 + 1] = rt_dn[cell]; }
                rt_mc[$id] += 1;
            }
            rt_mr[$id] += 1;
        }
        local w = 0;
        rt_mc[$id] = 1;
        until rt_mc[$id] > rt_c[$id] {
            w += rt_colw[rt_meta[$id] + rt_mc[$id] - 1];
            if rt_mc[$id] < rt_c[$id] { w += $size * 0.30; }
            rt_mc[$id] += 1;
        }
        local h = rt_mat_total($id);
        rt_w[$id] = w + $size * 0.55;
        rt_up[$id] = h / 2 + $size * 0.12;
        rt_dn[$id] = h / 2 + $size * 0.12;
    }
}

proc rt_layout_row id, size, idx, w, up, dn {
    if $idx >= rt_n[$id] {
        rt_w[$id] = $w;
        rt_up[$id] = $up;
        rt_dn[$id] = $dn;
    } else {
        rt_layout rt_child($id, $idx), $size;
        local ch = rt_child($id, $idx);
        local nw = $w + rt_w[ch];
        local nu = $up;
        local nd = $dn;
        if rt_up[ch] > nu { nu = rt_up[ch]; }
        if rt_dn[ch] > nd { nd = rt_dn[ch]; }
        rt_layout_row $id, $size, $idx + 1, nw, nu, nd;
    }
}

proc rt_est_widths root {
    delete rt_ew;
    repeat length(rt_kind) { add 0 to rt_ew; }
    delete rt_st;
    delete rt_ss;
    add $root to rt_st;
    add 0 to rt_ss;
    until length(rt_st) == 0 {
        local d = length(rt_st);
        local id = rt_st[d];
        if rt_ss[d] == 0 {
            rt_ss[d] = 1;
            local k = rt_kind[id];
            if k == RT_ROW {
                local i = 0;
                until i >= rt_n[id] { add rt_child(id, i) to rt_st; add 0 to rt_ss; i += 1; }
            } elif k == RT_FRAC {
                add rt_a[id] to rt_st; add 0 to rt_ss;
                add rt_b[id] to rt_st; add 0 to rt_ss;
            } elif k == RT_SQRT or k == RT_FENCE or k == RT_PAREN {
                add rt_a[id] to rt_st; add 0 to rt_ss;
            } elif k == RT_SUP or k == RT_SUB {
                add rt_a[id] to rt_st; add 0 to rt_ss;
                add rt_b[id] to rt_st; add 0 to rt_ss;
            } elif k == RT_MAT {
                local i = 0;
                until i >= rt_b[id] * rt_c[id] {
                    add rt_cells[rt_a[id] + i] to rt_st;
                    add 0 to rt_ss;
                    i += 1;
                }
            }
        } else {
            local k = rt_kind[id];
            local sz = rt_sz[id];
            if k == RT_TEXT {
                rt_ew[id] = length(rt_txt[id]) * sz * 0.2;
            } elif k == RT_PI {
                rt_ew[id] = sz * 0.2;
            } elif k == RT_GAP {
                rt_ew[id] = sz * rt_c[id];
            } elif k == RT_INF {
                rt_ew[id] = sz * 0.2;
            } elif k == RT_CI {
                rt_ew[id] = sz * 0.2;
            } elif k == RT_DOT {
                rt_ew[id] = sz * 0.2;
            } elif k == RT_ROW {
                local i = 0;
                local sum = 0;
                until i >= rt_n[id] { sum += rt_ew[rt_child(id, i)]; i += 1; }
                rt_ew[id] = sum;
            } elif k == RT_FRAC {
                local mw = rt_ew[rt_a[id]];
                if rt_ew[rt_b[id]] > mw { mw = rt_ew[rt_b[id]]; }
                rt_ew[id] = mw + 2;
            } elif k == RT_SQRT {
                rt_ew[id] = rt_ew[rt_a[id]] + sz * 0.40;
            } elif k == RT_SUP {
                if rt_kind[rt_a[id]] == RT_SUB or rt_kind[rt_a[id]] == RT_SUP {
                    if rt_kind[rt_a[rt_a[id]]] == RT_BIGOP { rt_ew[id] = rt_w[id]; }
                    else { rt_ew[id] = rt_ew[rt_a[id]] * rt_script_ov(rt_a[id]) + rt_ew[rt_b[id]]; }
                } else { rt_ew[id] = rt_ew[rt_a[id]] * rt_script_ov(rt_a[id]) + rt_ew[rt_b[id]]; }
            } elif k == RT_SUB {
                if rt_kind[rt_a[id]] == RT_SUB or rt_kind[rt_a[id]] == RT_SUP {
                    if rt_kind[rt_a[rt_a[id]]] == RT_BIGOP { rt_ew[id] = rt_w[id]; }
                    else { rt_ew[id] = rt_ew[rt_a[id]] * rt_script_ov(rt_a[id]) + rt_ew[rt_b[id]]; }
                } else { rt_ew[id] = rt_ew[rt_a[id]] * rt_script_ov(rt_a[id]) + rt_ew[rt_b[id]]; }
            } elif k == RT_PAREN {
                if rt_up[rt_a[id]] + rt_dn[rt_a[id]] > sz {
                    rt_ew[id] = rt_ew[rt_a[id]] + sz * 0.48;
                } else {
                    rt_ew[id] = rt_ew[rt_a[id]] + sz * 0.4;
                }
            } elif k == RT_BIGOP {
                rt_ew[id] = rt_w[id];
            } elif k == RT_FENCE {
                rt_ew[id] = rt_ew[rt_a[id]] + rt_fence_pad(rt_txt[id], sz) * 2;
            } else {
                rt_ew[id] = rt_w[id];
            }
            delete rt_st[d];
            delete rt_ss[d];
        }
    }
}

# ---------------------------------------------------------------------------
# Drawing
# ---------------------------------------------------------------------------
proc rt_style style {
    if $style == 3 { set_pen_color "#cc2222"; }
    elif $style == 1 { set_pen_color "#111111"; }
    else {
        # line colour = HSV 62 / 100 / 100 (Scratch HSB scale)
        set_pen_color "#0047ff";
        set_pen_hue 62;
        set_pen_saturation 100;
        set_pen_brightness 100;
    }
}

proc rt_line x1, y1, x2, y2, w {
    # Horizontal clipping to the terminal viewport: skip strokes that are
    # completely outside and trim rules that run past the edge.
    local ax = $x1;
    local bx = $x2;
    if rt_capture == 0 and print_clip_on == 1 {
        if $x1 < print_clip_lo and $x2 < print_clip_lo { return 0; }
        if $x1 > print_clip_hi and $x2 > print_clip_hi { return 0; }
        if $y1 == $y2 {
            if ax < print_clip_lo { ax = print_clip_lo; }
            if bx < print_clip_lo { bx = print_clip_lo; }
            if ax > print_clip_hi { ax = print_clip_hi; }
            if bx > print_clip_hi { bx = print_clip_hi; }
        }
    }
    if rt_track_depth > 0 {
        if $x1 < rt_ext_min { rt_ext_min = $x1; }
        if $x2 < rt_ext_min { rt_ext_min = $x2; }
        if $x1 > rt_ext_max { rt_ext_max = $x1; }
        if $x2 > rt_ext_max { rt_ext_max = $x2; }
    }
    if rt_ghost == 0 and rt_cap_fence == 0 {
        add "L" to restex_debug;
        add ax to restex_debug;
    add $y1 to restex_debug;
    add bx to restex_debug;
    add $y2 to restex_debug;
    add $w to restex_debug;
    }
    if rt_capture == 1 { return 0; }
    pen_up;
    goto ax, $y1;
    # The width has to be set before the pen goes down: pen-down itself stamps a
    # dot, and a late size change leaves that dot (and, in some players, the
    # whole segment) at the previous width.
    set_pen_size $w;
    pen_down;
    goto bx, $y2;
    pen_up;
}

proc rt_fence fx, by, up, dn, dir, kind, s {
    if rt_track_depth > 0 {
        if $fx < rt_ext_min { rt_ext_min = $fx; }
        if $fx > rt_ext_max { rt_ext_max = $fx; }
    }
    if rt_ghost == 0 {
        add "F" to restex_debug;
        add $fx to restex_debug;
    add $by to restex_debug;
    add $up to restex_debug;
    add $dn to restex_debug;
    add $dir to restex_debug;
    add $kind to restex_debug;
    add $s to restex_debug;
    }
    # Measuring/caching must never leave pen strokes on the stage.
    if rt_capture == 1 { return 0; }
    local top = $by + $up;
    local mid = $by + ($up - $dn) / 2;
    local bottom = $by - $dn;
    local pw = rt_rule_w($s);
    if rt_capture == 1 { rt_cap_fence = 1; }
    if $kind == "|" {
        rt_line $fx, top, $fx, bottom, pw;
    } elif $kind == "[" or $kind == "]" {
        local tick = $s * 0.12;
        local tx = $fx - tick;
        if $kind == "[" { tx = $fx + tick; }
        rt_line $fx, top, $fx, bottom, pw;
        rt_line $fx, top, tx, top, pw;
        rt_line $fx, bottom, tx, bottom, pw;
    } elif $kind == "{" or $kind == "}" {
        local w = $s * 0.12;
        local i = 0;
        pen_up; goto $fx, top; set_pen_size pw; pen_down;
        repeat 8 {
            i += 1;
            goto $fx + $dir * w * sin(180 * i / 8), top + (mid - top) * i / 8;
        }
        goto $fx, mid;
        i = 0;
        repeat 8 {
            i += 1;
            goto $fx + $dir * w * sin(180 * (1 - i / 8)), mid + (bottom - mid) * i / 8;
        }
        pen_up;
    } else {
        # Stretched ( ... ) : short diagonal, straight bar, short diagonal
        # (  / | \  ), not a big rounded arc.
        local arm = $s * 0.16;
        if arm > ($up + $dn) * 0.28 { arm = ($up + $dn) * 0.28; }
        local ax = 0 - $dir * arm;
        rt_line $fx + ax, top, $fx, top - arm, pw;
        rt_line $fx, top - arm, $fx, bottom + arm, pw;
        rt_line $fx, bottom + arm, $fx + ax, bottom, pw;
    }
    rt_cap_fence = 0;
}

proc rt_draw id, x, base, style {
    local k = rt_kind[$id];
    if k == RT_GAP {
        # pure glue: occupies width, draws nothing
    } elif k == RT_TEXT {
        if rt_track_depth > 0 {
            if $x < rt_ext_min { rt_ext_min = $x; }
            if $x + length(rt_txt[$id]) * rt_sz[$id] * 0.2 > rt_ext_max { rt_ext_max = $x + length(rt_txt[$id]) * rt_sz[$id] * 0.2; }
        }
        if rt_ghost == 0 {
        add "T" to restex_debug;
        add rt_txt[$id] to restex_debug;
        add $x to restex_debug;
        add $base to restex_debug;
        add rt_sz[$id] to restex_debug;
        add $style to restex_debug;
        }
        if rt_ghost == 0 and rt_capture == 0 {
            if $x < 244 and $x + rt_w[$id] > -244 {
                rt_style $style;
                set_style $style;
                print_text rt_txt[$id], rt_sz[$id], $x, $base + rt_sz[$id] * 0.25;
            }
        }
    } elif k == RT_PI {
        if rt_track_depth > 0 {
            if $x < rt_ext_min { rt_ext_min = $x; }
            if $x + rt_sz[$id] * 0.2 > rt_ext_max { rt_ext_max = $x + rt_sz[$id] * 0.2; }
        }
        local gnm = rt_txt[$id];
        if length(gnm) == 0 { gnm = "pi"; }
        local gsz = rt_sz[$id];
        if gnm != "pi" { gsz = rt_sz[$id] * 0.5; }
        if rt_ghost == 0 {
            add "G" to restex_debug;
            add gnm to restex_debug;
            add $x + rt_sz[$id] * 0.1 to restex_debug;
            add $base + rt_sz[$id] * 0.09 to restex_debug;
            add rt_sz[$id] * 0.2 to restex_debug;
            add rt_sz[$id] * 0.36 to restex_debug;
            add gsz to restex_debug;
            add $style to restex_debug;
        }
        if rt_ghost == 0 and rt_capture == 0 {
            if $x < 244 and $x + rt_sz[$id] * 0.2 > -244 {
                rt_style $style;
                set_style $style;
                switch_costume gnm;
                set_size gsz;
                pen_up;
                goto $x + rt_sz[$id] * 0.1, $base + rt_sz[$id] * 0.09;
                stamp;
            }
        }
    } elif k == RT_INF {
        if rt_track_depth > 0 {
            if $x < rt_ext_min { rt_ext_min = $x; }
            if $x + rt_sz[$id] * 0.2 > rt_ext_max { rt_ext_max = $x + rt_sz[$id] * 0.2; }
        }
        if rt_ghost == 0 {
            add "G" to restex_debug;
            add "infty" to restex_debug;
            add $x + rt_sz[$id] * 0.1 to restex_debug;
            add $base + rt_sz[$id] * 0.09 to restex_debug;
            add rt_sz[$id] * 0.2 to restex_debug;
            add rt_sz[$id] * 0.36 to restex_debug;
            add rt_sz[$id] to restex_debug;
            add $style to restex_debug;
        }
        if rt_ghost == 0 and rt_capture == 0 {
            if $x < 244 and $x + rt_sz[$id] * 0.2 > -244 {
                rt_style $style;
                set_style $style;
                switch_costume "infty";
                set_size rt_sz[$id];
                pen_up;
                goto $x + rt_sz[$id] * 0.1, $base + rt_sz[$id] * 0.09;
                stamp;
            }
        }
    } elif k == RT_CI {
        # Imaginary unit: a dedicated costume so i is visually distinct from an
        # ordinary variable.  The cached draw list records it as a generic
        # "G" stamp so replay uses exactly the same costume.
        if rt_track_depth > 0 {
            if $x < rt_ext_min { rt_ext_min = $x; }
            if $x + rt_sz[$id] * 0.2 > rt_ext_max { rt_ext_max = $x + rt_sz[$id] * 0.2; }
        }
        if rt_ghost == 0 {
            add "G" to restex_debug;
            add "complex_i" to restex_debug;
            add $x + rt_sz[$id] * 0.1 to restex_debug;
            add $base + rt_sz[$id] * 0.09 to restex_debug;
            add rt_sz[$id] * 0.2 to restex_debug;
            add rt_sz[$id] * 0.36 to restex_debug;
            add rt_sz[$id] to restex_debug;
            add $style to restex_debug;
        }
        if rt_ghost == 0 and rt_capture == 0 {
            if $x < 244 and $x + rt_sz[$id] * 0.2 > -244 {
                rt_style $style;
                set_style $style;
                switch_costume "complex_i";
                set_size rt_sz[$id];
                pen_up;
                goto $x + rt_sz[$id] * 0.1, $base + rt_sz[$id] * 0.09;
                stamp;
            }
        }
    } elif k == RT_DOT {
        if rt_txt[$id] == "x" {
            local tx_r = rt_sz[$id] * 0.065;
            local tx_cx = $x + rt_sz[$id] * 0.1;
            local tx_cy = $base + rt_axis(rt_sz[$id]);
            local tx_pw = rt_rule_w(rt_sz[$id]);
            rt_style $style;
            rt_line tx_cx - tx_r, tx_cy - tx_r, tx_cx + tx_r, tx_cy + tx_r, tx_pw;
            rt_line tx_cx - tx_r, tx_cy + tx_r, tx_cx + tx_r, tx_cy - tx_r, tx_pw;
        } else {
        # Stamp the round-dot costume: one stamp at the middle of the glyph
        # cell, centered on the math axis (same metrics as print_text's dots).
        if rt_track_depth > 0 {
            if $x < rt_ext_min { rt_ext_min = $x; }
            if $x + rt_sz[$id] * 0.2 > rt_ext_max { rt_ext_max = $x + rt_sz[$id] * 0.2; }
        }
        if rt_ghost == 0 {
            add "G" to restex_debug;
            add "cdot" to restex_debug;
            add $x + rt_sz[$id] * 0.1 to restex_debug;
            add $base + rt_axis(rt_sz[$id]) to restex_debug;
            add rt_sz[$id] * 0.2 to restex_debug;
            add rt_sz[$id] * 0.36 to restex_debug;
            add rt_sz[$id] to restex_debug;
            add $style to restex_debug;
        }
        if rt_ghost == 0 and rt_capture == 0 {
            if $x < 244 and $x + rt_sz[$id] * 0.2 > -244 {
                rt_style $style;
                set_style $style;
                switch_costume "cdot";
                set_size rt_sz[$id];
                pen_up;
                goto $x + rt_sz[$id] * 0.1, $base + rt_axis(rt_sz[$id]);
                stamp;
            }
        }
        }
    } elif k == RT_ROW {
        rt_draw_row $id, 0, $x, $base, $style;
    } elif k == RT_FRAC {
        # The rule spans the wider of numerator/denominator plus 1px on each
        # side, and both parts are centered on it. Everything is read back from
        # the node lists after the recursive calls: procedure locals do not
        # survive a nested fraction.
        rt_style $style;
        rt_line $x, $base + rt_axis(rt_sz[$id]), $x + rt_w[$id], $base + rt_axis(rt_sz[$id]), rt_rule_w(rt_sz[$id]);
        rt_draw rt_a[$id], $x + (rt_w[$id] - rt_w[rt_a[$id]]) / 2, $base + rt_axis(rt_sz[$id]) + rt_sz[$id] * 0.145 + rt_dn[rt_a[$id]], $style;
        rt_draw rt_b[$id], $x + (rt_w[$id] - rt_w[rt_b[$id]]) / 2, $base + rt_axis(rt_sz[$id]) - rt_sz[$id] * 0.145 - rt_up[rt_b[$id]], $style;
    } elif k == RT_SQRT {
        local rw = rt_sz[$id] * 0.40;
        # Start the slanted stroke further left so the radical leans less;
        # the top end stays put by adding the shift to the lean.
        local sx = $x + rw * 0.45;
        local lean = rt_sz[$id] * 0.07 + rw * 0.17;
        local tx2 = sx + lean;
        local top = $base + rt_up[$id];
        local bot = $base - rt_dn[rt_a[$id]] - rt_sz[$id] * 0.06;
        rt_style $style;
        rt_line $x, $base + rt_sz[$id] * 0.10, sx, bot, rt_rule_w(rt_sz[$id]);
        rt_line sx, bot, tx2, top, rt_rule_w(rt_sz[$id]);
        rt_line tx2, top, $x + rt_w[$id], top, rt_rule_w(rt_sz[$id]);
        rt_draw rt_a[$id], $x + rw, $base, $style;
    } elif k == RT_SUP {
        rt_draw rt_a[$id], $x, $base, $style;
        local ex = $x + rt_w[rt_a[$id]] * rt_script_ov(rt_a[$id]);
        local ey = rt_sup_ey($id);
        if rt_kind[rt_a[$id]] == RT_SUB or rt_kind[rt_a[$id]] == RT_SUP {
            if rt_kind[rt_a[rt_a[$id]]] == RT_BIGOP {
                ex = $x + rt_w[rt_a[rt_a[$id]]];
                ey = rt_up[rt_a[rt_a[$id]]] - rt_up[rt_b[$id]];
            }
        }
        # The upper limit of a definite integral also reads too far right at
        # the default big-operator edge; move it left by 0.8 character cells
        # (one cell is size / 5 = 0.2 * size).
        local ubop = rt_a[$id];
        if rt_kind[ubop] == RT_SUB or rt_kind[ubop] == RT_SUP { ubop = rt_a[ubop]; }
        if rt_kind[ubop] == RT_BIGOP and rt_txt[ubop] == "int" {
            ex -= rt_sz[ubop] * 0.10;
        }
        rt_draw rt_b[$id], ex, $base + ey, $style;
    } elif k == RT_SUB {
        rt_draw rt_a[$id], $x, $base, $style;
        local ex = $x + rt_w[rt_a[$id]] * rt_script_ov(rt_a[$id]);
        local sy = 0 - rt_dn[rt_a[$id]] * 0.55;
        if rt_kind[rt_a[$id]] == RT_SUB or rt_kind[rt_a[$id]] == RT_SUP {
            if rt_kind[rt_a[rt_a[$id]]] == RT_BIGOP {
                ex = $x + rt_w[rt_a[rt_a[$id]]];
                sy = rt_dn[rt_b[$id]] - rt_dn[rt_a[rt_a[$id]]];
            }
        }
        # The lower limit of an integral reads too far right at the default
        # big-operator edge; nudge just that limit a little left.
        local bop = rt_a[$id];
        if rt_kind[bop] == RT_SUB or rt_kind[bop] == RT_SUP { bop = rt_a[bop]; }
        if rt_kind[bop] == RT_BIGOP and rt_txt[bop] == "int" {
            ex -= rt_sz[bop] * 0.25;
        }
        rt_draw rt_b[$id], ex, $base + sy, $style;
    } elif k == RT_PAREN {
        # Values needed after rt_draw body are read from the node lists again:
        # a nested ( ... ) re-enters this branch and clobbers the locals.
        local pch = rt_up[rt_a[$id]] + rt_dn[rt_a[$id]];
        local pk = 1;
        if rt_txt[$id] == "(" or rt_txt[$id] == ")" { pk = rt_paren_k(pch, rt_sz[$id]); }
        if pk > 1 {
            rt_draw rt_a[$id], $x + rt_sz[$id] * 0.22, $base, $style;
            if rt_ghost == 0 {
                local body_h = rt_up[rt_a[$id]] + rt_dn[rt_a[$id]];
                pk = rt_paren_k(body_h, rt_sz[$id]);
                # Match the visible ink height of the costume (rt_paren_inkh
                # per k) against the line box.  Using the costume box height
                # (45.344) here made the drawn glyphs only ~64% of the line
                # box, which read as clearly too small next to fractions and
                # superscripts.  The floor keeps the smallest tall glyphs from
                # shrinking below a readable stamp size.
                local pp = body_h * 100 / (rt_paren_inkh * pk);
                if pp < rt_sz[$id] * 0.75 { pp = rt_sz[$id] * 0.75; }
                local cy = $base + (rt_up[$id] - rt_dn[$id]) / 2;
                local bx = $x + rt_sz[$id] * 0.11 - rt_paren_inkdx * pp / 100;
                local bxr = $x + rt_w[$id] - rt_sz[$id] * 0.11 + rt_paren_inkdx * pp / 100;
                local cl = "parenL2";
                local cr = "parenR2";
                if pk == 1.5 {
                    cl = "parenL1_5";
                    cr = "parenR1_5";
                } elif pk == 2.5 {
                    cl = "parenL2_5";
                    cr = "parenR2_5";
                } elif pk == 3 {
                    cl = "parenL3";
                    cr = "parenR3";
                }
                if rt_txt[$id] == "[" {
                    cl = "parenL2";
                } else {
                    add "G" to restex_debug;
                    add cl to restex_debug;
                    add bx to restex_debug;
                    add cy to restex_debug;
                    add pp * 24.32 / 100 to restex_debug;
                    add pp * 45.344 * pk / 100 to restex_debug;
                    add pp to restex_debug;
                    add $style to restex_debug;
                }
                if rt_capture == 0 {
                    rt_style $style;
                    set_style $style;
                    switch_costume cl;
                    set_size pp;
                    goto bx, cy;
                    stamp;
                }
                add "G" to restex_debug;
                add cr to restex_debug;
                add bxr to restex_debug;
                add cy to restex_debug;
                add pp * 24.32 / 100 to restex_debug;
                add pp * 45.344 * pk / 100 to restex_debug;
                add pp to restex_debug;
                add $style to restex_debug;
                if rt_capture == 0 {
                    rt_style $style;
                    set_style $style;
                    switch_costume cr;
                    set_size pp;
                    goto bxr, cy;
                    stamp;
                }
            }
        } elif pk == 0 {
            # very tall: pen drawn bars with rounded bends
            rt_draw rt_a[$id], $x + rt_sz[$id] * 0.24, $base, $style;
            rt_style $style;
            rt_paren_arc $x + rt_sz[$id] * 0.02, $base, rt_up[$id], rt_dn[$id], -1, rt_sz[$id];
            rt_style $style;
            rt_paren_arc $x + rt_w[$id] - rt_sz[$id] * 0.02, $base, rt_up[$id], rt_dn[$id], 1, rt_sz[$id];
        } elif pch > rt_sz[$id] {
            # square brackets: still drawn with the pen
            rt_draw rt_a[$id], $x + rt_sz[$id] * 0.24, $base, $style;
            rt_style $style;
            rt_fence $x + rt_fence_dx(rt_txt[$id], rt_sz[$id]), $base, rt_up[$id], rt_dn[$id], -1, rt_txt[$id], rt_sz[$id];
            if rt_txt[$id] == "[" {
                rt_fence $x + rt_w[$id], $base, rt_up[$id], rt_dn[$id], 1, "]", rt_sz[$id];
            } else {
                rt_fence $x + rt_w[$id] - rt_fence_dx(")", rt_sz[$id]), $base, rt_up[$id], rt_dn[$id], 1, ")", rt_sz[$id];
            }
        } else {
            if rt_ghost == 0 {
                add "T" to restex_debug;
                add rt_txt[$id] to restex_debug;
                add $x to restex_debug;
                add $base to restex_debug;
                add rt_sz[$id] to restex_debug;
                add $style to restex_debug;
                if rt_capture == 0 {
                    rt_style $style;
                    set_style $style;
                    print_text rt_txt[$id], rt_sz[$id], $x, $base + rt_sz[$id] * 0.25;
                }
            }
            rt_draw rt_a[$id], $x + rt_sz[$id] * 0.2, $base, $style;
            if rt_ghost == 0 {
                if rt_txt[$id] == "[" {
                    add "T" to restex_debug;
                    add "]" to restex_debug;
                    add $x + rt_sz[$id] * 0.2 + rt_w[rt_a[$id]] to restex_debug;
                    add $base to restex_debug;
                    add rt_sz[$id] to restex_debug;
                    add $style to restex_debug;
                    if rt_capture == 0 {
                        rt_style $style;
                        set_style $style;
                        print_text "]", rt_sz[$id], $x + rt_sz[$id] * 0.2 + rt_w[rt_a[$id]], $base + rt_sz[$id] * 0.25;
                    }
                } else {
                    add "T" to restex_debug;
                    add ")" to restex_debug;
                    add $x + rt_sz[$id] * 0.2 + rt_w[rt_a[$id]] to restex_debug;
                    add $base to restex_debug;
                    add rt_sz[$id] to restex_debug;
                    add $style to restex_debug;
                    if rt_capture == 0 {
                        rt_style $style;
                        set_style $style;
                        print_text ")", rt_sz[$id], $x + rt_sz[$id] * 0.2 + rt_w[rt_a[$id]], $base + rt_sz[$id] * 0.25;
                    }
                }
            }
        }
    } elif k == RT_BIGOP {
        local s2 = rt_sz[$id];
        local pw2 = rt_rule_w(s2);
        local top = $base + rt_up[$id] - s2 * 0.04;
        local bot = $base - rt_dn[$id] + s2 * 0.04;
        local cy = (top + bot) / 2;
        local wd = rt_w[$id];
        rt_style $style;
        if rt_txt[$id] == "int" {
            # integral sign: the workspace integrate.svg costume
            local cy2 = $base + (rt_up[$id] - rt_dn[$id]) / 2;
            local gh = rt_up[$id] + rt_dn[$id];
            if rt_ghost == 0 {
                add "G" to restex_debug;
                add "big_int" to restex_debug;
                add $x + wd / 2 to restex_debug;
                add cy2 to restex_debug;
                add wd to restex_debug;
                add gh to restex_debug;
                add gh / 111.279 * 100 to restex_debug;
                add $style to restex_debug;
                if rt_capture == 0 {
                    rt_style $style;
                    set_style $style;
                    switch_costume "big_int";
                    set_size gh / 111.279 * 100;
                    goto $x + wd / 2, cy2;
                    stamp;
                }
            }
        } elif rt_txt[$id] == "sum" {
            local lx = $x + wd * 0.14;
            local rx = $x + wd * 0.86;
            local mx = lx + (rx - lx) * 0.55;
            rt_line lx, top, rx, top, pw2;
            rt_line lx, top, mx, cy, pw2;
            rt_line mx, cy, lx, bot, pw2;
            rt_line lx, bot, rx, bot, pw2;
        } else {
            local lx = $x + wd * 0.18;
            local rx = $x + wd * 0.82;
            rt_line lx, top, rx, top, pw2;
            rt_line lx, top, lx, bot, pw2;
            rt_line rx, top, rx, bot, pw2;
        }
    } elif k == RT_FENCE {
        # Values are re-read from the node lists after the recursive draw: a
        # nested fence would clobber any local declared here.
        rt_draw rt_a[$id], $x + rt_fence_pad(rt_txt[$id], rt_sz[$id]), $base, $style;
        rt_style $style;
        rt_fence $x + rt_fence_dx(rt_txt[$id], rt_sz[$id]), $base, rt_up[$id], rt_dn[$id], -1, rt_txt[$id], rt_sz[$id];
        rt_style $style;
        rt_fence $x + rt_w[$id] - rt_fence_dx(rt_fence_rk(rt_txt[$id]), rt_sz[$id]), $base, rt_up[$id], rt_dn[$id], 1, rt_fence_rk(rt_txt[$id]), rt_sz[$id];
    } elif k == RT_MAT {
        rt_in_matrix += 1;
        rt_mr[$id] = 1;
        until rt_mr[$id] > rt_b[$id] {
            rt_mc[$id] = 1;
            until rt_mc[$id] > rt_c[$id] {
                local cell = rt_cells[rt_a[$id] + (rt_mr[$id] - 1) * rt_c[$id] + rt_mc[$id] - 1];
                local cellx = $x + rt_sz[$id] * 0.275 + rt_mat_cellx($id, rt_mc[$id]) + (rt_colw[rt_meta[$id] + rt_mc[$id] - 1] - rt_w[cell]) / 2;
                rt_draw cell, cellx, $base + rt_mat_rowbase($id, rt_mr[$id]), $style;
                rt_mc[$id] += 1;
            }
            rt_mr[$id] += 1;
        }
        rt_style $style;
        local fh = rt_mat_total($id) / 2 + rt_sz[$id] * 0.12;
        rt_fence $x + rt_sz[$id] * 0.10, $base, fh, fh, -1, "[", rt_sz[$id];
        rt_fence $x + rt_w[$id] - rt_sz[$id] * 0.10, $base, fh, fh, 1, "]", rt_sz[$id];
        rt_in_matrix -= 1;
    }
}

proc rt_draw_row id, idx, x, base, style {
    if $idx < rt_n[$id] {
        rt_draw rt_child($id, $idx), $x, $base, $style;
        rt_draw_row $id, $idx + 1, $x + rt_w[rt_child($id, $idx)], $base, $style;
    }
}

# ---------------------------------------------------------------------------
# Entry points
# ---------------------------------------------------------------------------
proc restex_measure_only latex, size {
    delete restex_debug;
    rt_size = $size;
    rt_track_depth = 0;
    rt_fdepth = 0;
    rt_frac_seen = 0;
    rt_parse $latex;
    if length(rt_err) > 0 {
        rt_height = 0;
    } else {
        # No auto-scaling: wide formulas keep their size and are scrolled
        # sideways by the caller.
        rt_root_size = $size;
        local root = rt_ret;
        rt_layout root, $size;
        rt_est_widths root;
        # The distance a formula actually occupies horizontally: the layout
        # width, not the estimate. Underestimating it made wide formulas stop
        # scrolling a little short of their right edge.
        rt_ew[root] = rt_w[root];
        rt_height = rt_up[root] + rt_dn[root];
        rt_ret = root;
    }
}

proc restex_measure latex, size {
    local hit = rt_cache_find($latex, $size);
    if hit > 0 {
        rt_err = "";
        rt_height = rl_hgt[hit];
        rt_ret = 1;
        delete rt_ew;
        add rl_wid[hit] to rt_ew;
        return 0;
    }
    restex_measure_only $latex, $size;
    if length(rt_err) == 0 {
        rt_cache_save $latex, $size, rt_ret, rt_ew[rt_ret], rt_height, rt_up[rt_ret];
    }
}


# ---------------------------------------------------------------------------
# Formula cache (draw-command list)
#
# Measuring a line also produces its complete draw list once: every glyph run,
# pen stroke, fence and stamped costume with coordinates relative to the
# formula's left edge and baseline.  A redraw then just replays that list with
# an offset, so neither the LaTeX nor the node tree is rebuilt.  This also
# makes clipping cheap: a run outside the viewport is skipped without touching
# its characters.
# ---------------------------------------------------------------------------

proc rt_cache_clear {
    delete rl_tex;
    delete rl_size;
    delete rl_up;
    delete rl_wid;
    delete rl_hgt;
    delete rl_off;
    delete rl_cnt;
    delete rl_tok;
    rl_total = 0;
}

# Exact string equality (case-sensitive & safe for >2^53 numeric strings).
func rt_str_exact_eq(a, b) {
    local la = length($a);
    if la != length($b) { return false; }
    if ("#" & $a) != ("#" & $b) { return false; }
    local i = 1;
    until i > la {
        local c1 = $a[i];
        local c2 = $b[i];
        if c1 >= "a" and c1 <= "z" {
            switch_costume c1;
            local n1 = costume_number();
            switch_costume c2;
            if costume_number() != n1 { return false; }
        }
        i += 1;
    }
    return true;
}

func rt_cache_find(tex, size) {
    local i = 1;
    until i > length(rl_tex) {
        if rl_size[i] == $size and rt_str_exact_eq(rl_tex[i], $tex) { return i; }
        i += 1;
    }
    return 0;
}

# Record the draw list of a measured formula (called from restex_measure).
proc rt_cache_save latex, size, root, wid, hgt, up {
    if length(rl_tex) >= 8 or rl_total + 12 * length(rt_kind) > 80000 { rt_cache_clear; }
    local prev_clip_on = print_clip_on;
    local prev_clip_lo = print_clip_lo;
    local prev_clip_hi = print_clip_hi;
    rt_capture = 1;
    rt_cap_fence = 0;
    print_clip_on = 0;
    delete restex_debug;
    rt_draw $root, 0, 0, 2;
    rt_capture = 0;
    print_clip_on = prev_clip_on;
    print_clip_lo = prev_clip_lo;
    print_clip_hi = prev_clip_hi;
    if length(rl_tex) > 0 {
        local dup = rt_cache_find($latex, $size);
        if dup > 0 { return 0; }
    }
    add $latex to rl_tex;
    add $size to rl_size;
    add $up to rl_up;
    add $wid to rl_wid;
    add $hgt to rl_hgt;
    add rl_total + 1 to rl_off;
    add length(restex_debug) to rl_cnt;
    local i = 1;
    until i > length(restex_debug) {
        add restex_debug[i] to rl_tok;
        i += 1;
    }
    rl_total += length(restex_debug);
    delete restex_debug;
}

# Draw a cached formula by replaying its draw list.
func restex_replay(latex, size, x, top, style) {
    local idx = rt_cache_find($latex, $size);
    if idx == 0 { return 0; }
    delete restex_debug;
    add "RESTEX" to restex_debug;
    rt_size = $size;
    rt_track_depth = 0;
    print_clip_lo = 0 - term_clip_x;
    print_clip_hi = term_clip_x;
    print_clip_on = 1;
    local base = $top - rl_up[idx];
    local ox = $x + 1;
    local i = rl_off[idx];
    local e = i + rl_cnt[idx] - 1;
    until i > e {
        local k = rl_tok[i];
        if k == "T" {
            local tx = rl_tok[i + 1];
            local ax = ox + rl_tok[i + 2];
            local ty = base + rl_tok[i + 3];
            local ts = rl_tok[i + 4];
            local tw = length(tx) * ts * 0.2;
            add "T" to restex_debug;
            add tx to restex_debug;
            add ax to restex_debug;
            add ty to restex_debug;
            add ts to restex_debug;
            add $style to restex_debug;
            if rt_capture == 0 {
                if ax < term_clip_x - 8 and ax + tw > 0 - (term_clip_x - 8) {
                    rt_style $style;
                    set_style $style;
                    # print_text stamps every character itself; an extra
                    # stamp here would duplicate the last glyph of each run.
                    print_text tx, ts, ax, ty + ts * 0.25;
                }
            }
            i += 6;
        } elif k == "L" {
            rt_style $style;
            rt_line ox + rl_tok[i + 1], base + rl_tok[i + 2], ox + rl_tok[i + 3], base + rl_tok[i + 4], rl_tok[i + 5];
            i += 6;
        } elif k == "F" {
            rt_style $style;
            rt_fence ox + rl_tok[i + 1], base + rl_tok[i + 2], rl_tok[i + 3], rl_tok[i + 4], rl_tok[i + 5], rl_tok[i + 6], rl_tok[i + 7];
            i += 8;
        } elif k == "G" {
            local gn = rl_tok[i + 1];
            local gx = ox + rl_tok[i + 2];
            local gy = base + rl_tok[i + 3];
            local gw = rl_tok[i + 4];
            local gh = rl_tok[i + 5];
            local gp = rl_tok[i + 6];
            add "G" to restex_debug;
            add gn to restex_debug;
            add gx to restex_debug;
            add gy to restex_debug;
            add gw to restex_debug;
            add gh to restex_debug;
            add gp to restex_debug;
            add $style to restex_debug;
            if rt_capture == 0 and gx < 244 and gx + gw > -244 {
                rt_style $style;
                set_style $style;
                switch_costume gn;
                set_size gp;
                pen_up;
                goto gx, gy;
                stamp;
            }
            i += 8;
        } else {
            i += 1;
        }
    }
    return 1;
}

proc restex_render latex, size, x, top, style {
    delete restex_debug;
    rt_size = $size;
    rt_track_depth = 0;
    add "RESTEX" to restex_debug;
    rt_parse $latex;
    if length(rt_err) > 0 { return 0; }
    rt_root_size = $size;
    rt_layout rt_ret, $size;
    rt_est_widths rt_ret;
    rt_height = rt_up[rt_ret] + rt_dn[rt_ret];
    # Drawing may overshoot the viewport a little: the printer masks the
    # margins with white bars afterwards.
    print_clip_lo = 0 - term_clip_x;
    print_clip_hi = term_clip_x;
    print_clip_on = 1;
    local base = $top - rt_up[rt_ret];
    # $x is the left edge of the formula; wide formulas are shifted by the
    # terminal's horizontal scroll offset.
    rt_draw rt_ret, $x + 1, base, $style;
    return 1;
}
