# STeX-compatible formula engine for the CAS terminal.
# Ported from resgc/SGC-4.13.4_gs/STeX core.gs, with fixed-width metrics
# and a command stream consumed by printer.gs.

var tex3 = 45;
var tex_calci = 0;
var tex_tempj = 0;
var temp = 45;
var temp2 = 7.875;
var temp3 = 6.75;
var temp4 = 0;
var temp7 = 100;
var temp12 = 2;
var pen = 0;
var pen_j = 0;
var tex_error = 1;
var main_i = 1;
var main_temp = 0;
var eqeditor_temp = 0;
var x = 0;
var j = 0;
var tex_x = 0;
var tex_y = 0;
var _2 = 0;
var _3 = 0;
var _5 = 1;

list stex_expr;
list render_stex;
list stex_subexpr;
list temp25;
list temp24;
list temp26;
list temp30;
list temp27 = ["([", "(|"];
list temp28 = [")]", ")|"];
list temp29;
list pen4;
list pen5;
list pen6;
list pen7;
list _108 = ["+", "-", "*", "/", "=", "(", ")", "[", "]", "|", ",", ".", "<", ">", "```", "`longeq"];
list _109 = ["+", "-", "*", "/", "^", "!", "=", ","];
list _143;
list _151 = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0];
list _398 = ["[", "|", "]"];
list stex3 = ["frac", "subsc", "sqrt", "nroot", "overset", "underset", "left", "right", "lfloor", "rfloor", "lceil", "rceil", "mathrm", "overrightarrow", "overline"];
list calc_func = ["sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "ln", "log", "exp", "abs", "sqrt", "cbrt", "floor", "ceil", "round", "sgn", "gcd", "lcm", "max", "min", "det", "transpose", "approx"];
list calc_op = ["+", "-", "*", "/", "^", "=", ",", "<", ">"];

proc _416 _196, _87, i {
    pen = 0;
    repeat length($_196) {
        pen += temp * 0.2;
    }
}

nowarp proc _2101 i, x2, y, _284, i1, _399, _400, _401 {
    tex_calci = $i;
    _402 1;
    if $_399 == "上" {
        _403 $i, $x2 + ($_284 - temp25[$i]) / 2, $y + ($_400 + temp26[$i]);
    }
    else {
        _403 $i, $x2 + ($_284 - temp25[$i]) / 2, $y - ($_401 + temp24[$i]);
    }
    _402 -1;
    _403 $i1, $x2 + ($_284 - temp25[$i1]) / 2, $y;
}

proc _1100 i, x2, y, _399 {
    _404 1, false, "";
    tex_tempj = tex_calci;
    tex_calci = $i;
    _404 1, not false, "";
    _2101 $i, $x2, $y, temp25[tex_tempj], tex_calci, $_399, temp24[tex_calci], temp26[tex_calci];
}

nowarp proc _2102 i, _405, _406, i1, _399, f {
    _407 $i, $f;
    if $_405 > temp25[$i] {
        temp25[tex_calci] = $_405;
    }
    else {
        temp25[tex_calci] = temp25[$i];
    }
    if $_399 == "上" {
        temp24[tex_calci] = temp24[$i] + (temp26[$i1] + temp24[$i1]);
        temp26[tex_calci] = temp26[$i];
    }
    else {
        temp24[tex_calci] = temp24[$i];
        temp26[tex_calci] = temp26[$i] + (temp26[$i1] + temp24[$i1]);
    }
}

nowarp proc _1101 i, _399, f {
    _402 1;
    _407 $i, $f;
    _402 -1;
    _2102 tex_calci, temp25[$i], temp24[$i] + temp26[$i], $i, $_399, $f;
}

nowarp proc _408 i, _409, _412, i22, f {
    _407 $i, $f;
    if $_409 > temp25[$i] {
        temp25[tex_calci] = $_409;
    }
    else {
        temp25[tex_calci] = temp25[$i];
    }
    temp26[tex_calci] = temp26[$i22 - 1] + (temp24[$i] + temp26[$i]) - temp2 / 2;
    temp24[tex_calci] = $_412;
    _402 -1;
}

proc _413 x2, y, _414, _284, _328, _182, _415 {
    add "()" to render_stex;
    add temp to render_stex;
    add temp3 to render_stex;
    add $x2 to render_stex;
    add $y to render_stex;
    add $_414 to render_stex;
    add $_284 to render_stex;
    add $_328 to render_stex;
    add $_182 to render_stex;
    add $_415 to render_stex;
}

proc x_y _190, x2, y, size_2, color2, fonts {
    if $_190 == "`space0" {}
    else {
        add "Text" to render_stex;
        add temp to render_stex;
        add temp3 to render_stex;
        add $_190 to render_stex;
        add $x2 to render_stex;
        add $y to render_stex;
        add $size_2 to render_stex;
        add $color2 to render_stex;
        add $fonts to render_stex;
    }
}

proc _407 i, f {
    if stex_expr[$i][1] == "T" and stex_expr[$i][2] == "[" {
        _matrix_measure $i, $f;
    }
    else {
    tex_calci += 1;
    temp24[$i] = 0;
    temp26[$i] = 0;
    until stex_expr[tex_calci][2] == "]" or stex_expr[tex_calci][2] == "|" {
        _417 tex_calci, $f;
        temp25[$i] += temp25[tex_calci];
        if temp24[tex_calci] > temp24[$i] {
            temp24[$i] = temp24[tex_calci];
        }
        if temp26[tex_calci] > temp26[$i] {
            temp26[$i] = temp26[tex_calci];
        }
        tex_calci += 1;
    }
    }
}

proc _417 i, f {
    temp2 = temp * 0.175;
    if stex_expr[$i][2] == "[" {
        if stex_expr[$i][1] == "T" {
            _matrix_measure $i, $f;
        }
        if stex_expr[$i][1] == "空" {
            _418 $i, $f;
        }
        if stex_expr[$i][1] == "S" {
            sqrt_ $i, $f;
        }
        if stex_expr[$i][1] == "O" {
            over $i, $f, stex_expr[$i][3];
        }
        if stex_expr[$i] == "P[" {
            _419 $i, "", $f;
        }
        if stex_expr[$i] == "B[" {
            _419 $i, 1, $f;
        }
        if stex_expr[$i] == "Z[" {
            mathrm $i, $f;
        }
        if stex_expr[$i][1] == "A" {
            _420 $i, $f;
        }
        if stex_expr[$i][1] == "F" {
            _421 $i, $f;
        }
        if stex_expr[$i][1] == "L" {
            _422 $i, $f;
        }
        if stex_expr[$i][1] == "(" {
            _423 $i, $f;
        }
        if stex_expr[$i][1] == "R" {
            _424 $i, $f;
        }
        if stex_expr[$i][1] == "U" {
            _1101 $i, "上", $f;
        }
        if stex_expr[$i][1] == "D" {
            _1101 $i, "下", $f;
        }
    }
    elif stex_expr[$i] == "=>" {
        temp24[$i] = temp24[$i - 1];
        temp26[$i] = temp26[$i - 1];
    }
    elif stex_expr[$i] in pen4 {
        temp25[$i] = pen5[stex_expr[$i] in pen4] * (temp / 100);
        temp24[$i] = pen6[stex_expr[$i] in pen4] * (temp2 / 20);
        temp26[$i] = pen7[stex_expr[$i] in pen4] * (temp2 / 20);
        if stex_expr[$i + 1] == "B[" {
            if stex_expr[$i] == "`int" {
                temp24[$i] = temp * 0.2;
                temp26[$i] = temp * 0.04;
            }
            elif stex_expr[$i] == "`sum" or stex_expr[$i] == "`prod" {
                temp24[$i] = temp * 0.17;
                temp26[$i] = temp * 0.01;
            }
        }
        temp30[$i] = 3;
    }
    elif stex_expr[$i] == "!-" or stex_expr[$i] == "?-" {
        temp25[$i] = 10 * (temp / 100);
        temp24[$i] = temp * 0.175 / 20;
        temp26[$i] = 0;
    }
    elif stex_expr[$i][1] == "`" {
        if stex_expr[$i] == "` " {
            temp25[$i] = 4 * (temp / 100);
            temp24[$i] = 20 * (temp2 / 20);
            temp26[$i] = 0;
        }
        else {
            _416 stex_expr[$i], 1, $i;
            temp25[$i] = pen - 5.5 * (temp / 100);
            temp24[$i] = temp * 0.45;
            temp30[$i] = 1;
        }
    }
    elif stex_expr[$i] in calc_func {
        _416 stex_expr[$i], 1, $i;
        temp25[$i] = pen;
        temp24[$i] = temp * 0.45;
        temp30[$i] = 1;
    }
    elif stex_expr[$i] == "-" and "([" in stex_expr[$i - 1] {
        temp25[$i] = 0.095 * temp;
        temp24[$i] = temp * 0.45;
        temp30[$i] = 1;
    }
    elif stex_expr[$i] in "+-*/=" and temp12 == 2 {
        _416 stex_expr[$i], 2, $i;
        temp25[$i] = pen + 5 * (temp / 100);
        temp24[$i] = temp * 0.45;
        temp30[$i] = 1;
    }
    else {
        _416 stex_expr[$i], $f, $i;
        if stex_expr[$i - 1] in calc_func or not (stex_expr[$i - 1][2] in _398) and not (temp30[$i] == temp30[$i - 1]) {
            temp25[$i] = pen + temp3 / 10;
        }
        else {
            temp25[$i] = pen;
        }
        temp24[$i] = temp * 0.45;
        temp30[$i] = $f;
    }
}

nowarp proc _402 _425 {
    temp12 += $_425;
    temp7 = (2 / (temp12 - 1) + 0.75) * 50;
    temp = temp7 * (tex3 / 100);
    temp2 = temp * 0.175;
    temp3 = temp * 0.15;
}

proc _426 {
    temp12 = 2;
    temp7 = 100;
    _402 0;
    delete temp25;
    delete temp24;
    delete temp26;
    delete temp30;
    repeat length(stex_expr) {
        add 0 to temp25;
        add 0 to temp24;
        add 0 to temp26;
        add 0 to temp30;
    }
    tex_calci = 0;
    _407 1, 2;
}

proc sqrt_ i, f {
    _407 $i, $f;
    temp25[tex_calci] = temp25[$i] + (temp3 + 1);
    temp24[tex_calci] = temp24[$i] + temp2 / 10;
    temp26[tex_calci] = temp26[$i];
}

proc _419 i, _427, f {
    _402 1;
    _407 $i, $f;
    if $_427 == 1 {
        _408 tex_calci, temp25[$i], temp24[$i - 1] + (temp24[$i] + temp26[$i]) - temp2 / 2, $i, $f;
    }
    else {
        temp25[tex_calci] = temp25[$i];
        temp24[tex_calci] = temp24[$i - 1] + (temp24[$i] + temp26[$i]) - temp2 / 2;
        _402 -1;
    }
}

proc _428 i, _429, x2, y {
    set_pen_color "#000000";
    if $_429[2] == "[" {
        if $_429[1] == "空" {
            _430 $i, $x2, $y;
        }
        if $_429[1] == "Z" {
            _431 $i, $x2, $y;
        }
        if $_429[1] == "S" {
            _432 $i, $x2, $y;
        }
        if $_429[1] == "P" {
            _433 $i, $x2, $y;
        }
        if $_429[1] == "A" {
            _434 $i, $x2, $y;
        }
        if $_429[1] == "F" {
            _435 $i, $x2, $y;
        }
        if $_429[1] == "O" {
            over2 $i, $x2, $y, $_429[3];
        }
        if $_429[1] == "B" {
            _436 $i, $x2, $y;
        }
        if $_429[1] == "L" {
            _1102 $i, $x2, $y;
        }
        if $_429[1] == "(" {
            _437 $i, $x2, $y;
        }
        if $_429[1] == "R" {
            _438 $i, $x2, $y;
        }
        if $_429[1] == "U" {
            _1100 $i, $x2, $y, "上";
        }
        if $_429[1] == "D" {
            _1100 $i, $x2, $y, "下";
        }
    }
    elif $_429 == "=>" {
        if _2 == 0 {
            tex_x = $x2;
            tex_y = $y;
        }
        else {
            add "gb" to render_stex;
            add temp to render_stex;
            add temp3 to render_stex;
            add $x2 to render_stex;
            add $y to render_stex;
            add temp24[$i] to render_stex;
            add temp26[$i] to render_stex;
        }
    }
    elif stex_expr[$i] in _108 or stex_expr[$i] == "-" and "([" in stex_expr[$i - 1] {
        x_y $_429, $x2 + temp3 / 2, $y + temp2 / 2, temp, "", 1;
    }
    elif stex_expr[$i] in "+-*/=" and temp12 == 2 {
        x_y $_429, $x2 + (temp3 / 2 + 2.5 * (temp / 100)), $y + temp2 / 2, temp, "", 1;
    }
    elif stex_expr[$i][1] == "`" {
        if stex_expr[$i] in pen4 {
            x_y $_429, $x2 + temp3 / 2, $y + temp2 / 2, temp, "", 1;
        }
        else {
            substr2 $_429, 2, length($_429);
            x_y strreturn, $x2 + temp3 / 2, $y + temp2 / 2, temp, "", 1;
        }
    }
    elif stex_expr[$i - 1] in calc_func or not (stex_expr[$i - 1][2] in _398) and not (temp30[$i] == temp30[$i - 1]) {
        x_y $_429, $x2 + (temp3 / 2 + temp3 / 10), $y + temp2 / 2, temp, "", temp30[$i];
    }
    else {
        x_y $_429, $x2 + temp3 / 2, $y + temp2 / 2, temp, "", temp30[$i];
    }
    x = $x2;
}

proc _432 i, x2, y {
    _403 $i, $x2 + temp3, $y;
    _439 $i, $x2, $y, "", "";
}

nowarp proc _433 i, x2, y {
    _402 1;
    _403 $i, $x2 + temp25[$i - 1], $y + (temp24[$i - 1] - temp24[$i]);
    _402 -1;
}

nowarp proc _434 i, x2, y {
    _403 $i, $x2 + temp3 / 2, $y + "";
    _413 $x2 + temp3 / 4, $y, temp24[$i] + temp26[$i], "", -1, "|", temp26[$i];
    _413 $x2 + temp25[$i] + temp3 / 4 * 3, $y, temp24[$i] + temp26[$i], "", 1, "|", temp26[$i];
}

nowarp proc _420 i, f {
    _407 $i, $f;
    temp25[tex_calci] = temp25[$i] + temp3;
    temp24[tex_calci] = temp24[$i] + "";
    temp26[tex_calci] = temp26[$i] + 0;
}

nowarp proc _421 i, f {
    _407 $i, $f;
    _440 tex_calci, temp25[$i], temp24[$i] + temp26[$i] + 2, $f;
}

nowarp proc _440 i22, _441, _442, f {
    _407 $i22, $f;
    if $_441 > temp25[$i22] {
        temp25[tex_calci] = $_441 + temp3 / 4;
    }
    else {
        temp25[tex_calci] = temp25[$i22] + temp3 / 4;
    }
    temp24[tex_calci] = $_442 + temp2 / 2;
    temp26[tex_calci] = temp24[$i22] + temp26[$i22] + 2 - temp2 / 2;
}

proc _443 _441, i, x2, y {
    tex_calci = $i;
    _403 tex_calci, $x2 + ($_441 - temp25[tex_calci]) / 2, $y + temp * 0.5;
    _403 tex_calci, $x2 + ($_441 - temp25[tex_calci]) / 2, $y - temp * 0.5;
    add "FracLine" to render_stex;
    add temp to render_stex;
    add temp3 to render_stex;
    add $x2 to render_stex;
    add $y to render_stex;
    add $_441 to render_stex;
}

proc _422 i, f {
    _402 1;
    _407 $i, $f;
    temp25[tex_calci] = temp25[$i];
    temp26[tex_calci] = temp26[$i - 1] + (temp24[$i] + temp26[$i]) - temp2 / 2;
    temp24[tex_calci] = temp24[$i - 1];
    _402 -1;
}

nowarp proc _1102 i, x2, y {
    _402 1;
    if "int" in stex_expr[$i - 1] or "int" in stex_expr[$i - 2] and stex_expr[$i - 1] == "=>" {
        _403 $i, $x2 - temp / 12, $y - temp26[$i - 1] - temp24[$i] + temp2 / 2;
    }
    else {
        _403 $i, $x2, $y - temp26[$i - 1] - temp24[$i] + temp2 / 2;
    }
    _402 -1;
}

proc _423 i, f {
    _407 $i, $f;
    temp25[tex_calci] = temp25[$i];
    temp24[tex_calci] = temp24[$i] + 0;
    temp26[tex_calci] = temp26[$i] + 0;
    if stex_expr[$i][1] == "(" and (stex_expr[$i][2] == "[" and not (stex_expr[$i][3] == "!")) {
        temp25[tex_calci] += temp3 / 1.8;
    }
    if stex_expr[tex_calci][1] == ")" and stex_expr[tex_calci][2] == "]" and not (stex_expr[tex_calci][3] == "!") {
        temp25[tex_calci] += temp3 / 1.8;
    }
    if temp24[$i] < temp * 0.175 {
        temp24[$i] = temp * 0.175;
    }
}

proc _437 i, x2, y {
    if stex_expr[$i][1] == "(" and (stex_expr[$i][2] == "[" and not (stex_expr[$i][3] == "!")) {
        _413 $x2 + temp3 / 4 * 1.2, $y - temp26[$i], temp24[$i] + temp26[$i], "", 1, stex_expr[tex_calci][3], temp26[$i];
        _403 $i, $x2 + temp3 / 1.8, $y;
    }
    else {
        _403 $i, $x2, $y;
    }
    if not (stex_expr[tex_calci] == ")]!") and stex_expr[tex_calci][1] == ")" {
        if stex_expr[$i] == "([!" {
            _413 $x2 + temp25[$i] + (0.5 * (temp3 / 2) + temp3 * 0.0555555), $y - temp26[$i], temp24[$i] + temp26[$i], "", -1, stex_expr[tex_calci][3], temp26[$i];
        }
        else {
            _413 $x2 + temp25[$i] + (1.5 * (temp3 / 2) + temp3 * 0.0555555), $y - temp26[$i], temp24[$i] + temp26[$i], "", -1, stex_expr[tex_calci][3], temp26[$i];
        }
    }
}

proc _444 i {
    tex = 0;
    tex2 = 0;
    tex_calci += 1;
    until tex_calci > length(stex_expr) or (stex_expr[tex_calci][2] == "|" or stex_expr[tex_calci][2] == "]") {
        if stex_expr[tex_calci][2] == "[" {
            if stex_expr[tex_calci][1] == "L" {
                _445 "L";
            }
            if stex_expr[tex_calci][1] == "P" {
                _445 "P";
            }
            if stex_expr[tex_calci][1] == "B" {
                _445 "B";
            }
            _446 tex, tex2;
        }
        if stex_expr[tex_calci] in temp27 {
            stex_expr[tex_calci] = "([" & stex_expr[tex_calci][3];
            tex2 += 1;
        }
        if stex_expr[tex_calci] in temp28 {
            stex_expr[tex_calci] = ")]" & stex_expr[tex_calci][3];
            if tex2 == 0 {
                tex += 1;
            }
            else {
                tex2 += -1;
            }
        }
        tex_calci += 1;
    }
    repeat tex {
        insert "([!" at stex_expr[$i + 1];
        tex_calci += 1;
    }
    repeat tex2 {
        insert ")]!" at stex_expr[tex_calci];
        tex_calci += 1;
    }
    if $i + 1 == tex_calci {
        insert "?-" at stex_expr[$i + 1];
        tex_calci += 1;
    }
    if $i + 2 == tex_calci and stex_expr[$i + 1] == "=>" {
        stex_expr[$i + 1] = "!-";
    }
}

proc _446 _447, _448 {
    if length(stex_expr) > 2 {
        until tex_calci > length(stex_expr) or stex_expr[tex_calci][2] == "]" {
            _444 tex_calci;
        }
        tex = $_447;
        tex2 = $_448;
    }
    if tex_calci > length(stex_expr) {
        tex_error = "Error";
    }
}

proc _449 {
    delete temp25;
    delete temp24;
    delete temp26;
    tex_calci = 1;
    until tex_calci > length(stex_expr) {
        if stex_expr[tex_calci] in temp29 {
delete stex_expr[tex_calci];
        }
        elif stex_expr[tex_calci] in _143 {
            stex_expr[tex_calci] = stex_expr[tex_calci][1];
        }
        elif stex_expr[tex_calci][1] == "(" and not (" " in stex_expr[tex_calci]) and length(stex_expr[tex_calci]) == 3 {
            stex_expr[tex_calci] = stex_expr[tex_calci][1] & (" " & stex_expr[tex_calci][3]);
        }
        elif stex_expr[tex_calci][1] == ")" and not (" " in stex_expr[tex_calci]) and length(stex_expr[tex_calci]) == 3 {
            stex_expr[tex_calci] = stex_expr[tex_calci][1] & (" " & stex_expr[tex_calci][3]);
        }
        else {
            tex_calci += 1;
        }
    }
}

nowarp proc _450 i, _414, _284, _451, f {
    _407 $i, $f;
    _402 1;
    temp24[tex_calci] = temp24[$i] + $_414 - temp2 / 2;
    _402 -1;
    temp = $_451;
    temp25[tex_calci] = temp25[$i] + (temp3 - temp3 / 4) + $_284;
    temp26[tex_calci] = temp26[$i];
}

nowarp proc _438 i, x2, y {
    _404 1, false, "";
    _452 $i, temp26[$i], $x2, $y;
}

nowarp proc _452 i, _414, x2, y {
    tex_calci = $i;
    temp_k = $i;
    _404 1, not false, "";
    temp_h1 = temp24[tex_calci];
    tex_calci = temp_k;
    _402 1;
    _403 tex_calci, $x2 + "", $y + ($_414 + temp_h1) - temp2 / 2;
    _402 -1;
    _439 tex_calci, $x2 + (temp25[$i] - temp3 / 2), $y, "", "";
    _403 tex_calci, $x2 + (temp25[$i] + temp3 / 2), $y;
}

proc _439 i, x2, y, _414, _284 {
    add "RootSym" to render_stex;
    add temp to render_stex;
    add temp3 to render_stex;
    add $x2 to render_stex;
    add $y to render_stex;
    add temp24[$i] to render_stex;
    add temp26[$i] to render_stex;
    add temp25[$i] to render_stex;
}

nowarp proc _436 i, x2, y {
    _404 1, not false, "";
    _453 $i, $x2, $y, temp24[tex_calci], temp26[$i], "int" in stex_expr[$i - 1] or "int" in stex_expr[$i - 2] and stex_expr[$i - 1] == "=>";
}

nowarp proc _453 i, x2, y, _406, _415, _454 {
    _402 1;
    tex_calci = $i;
    _403 tex_calci, $x2 + temp25[$i - 1], $y + ($_415 + temp24[$i - 1] - temp2 / 2);
    if $_454 {
        _403 tex_calci, $x2 + temp25[$i - 1] - temp / 10, $y - ($_406 + temp26[$i - 1]) + temp2 / 2;
    }
    else {
        _403 tex_calci, $x2 + temp25[$i - 1], $y - ($_406 + temp26[$i - 1]) + temp2 / 2;
    }
    _402 -1;
}

nowarp proc _445 i {
    if stex_expr[tex_calci - 1] in _109 or (stex_expr[tex_calci - 1][2] == "[" or stex_expr[tex_calci - 1][2] == "|" or stex_expr[tex_calci - 1] == $i & "]") {
        insert "?-" at stex_expr[tex_calci];
        tex_calci += 1;
    }
    if stex_expr[tex_calci - 1] == "=>" and (stex_expr[tex_calci - 2] in _109 or (stex_expr[tex_calci - 2][2] == "[" or (stex_expr[tex_calci - 2][2] == "|" or stex_expr[tex_calci - 2] == $i & "]"))) {
        stex_expr[tex_calci - 1] = "!-";
    }
}

proc _404 _328, _455, _456 {
    temp4 = $_328;
    until temp4 == 0 or $_455 and (temp4 == $_328 and stex_expr[tex_calci][2] == "|") and not ($_456 == tex_calci) {
        tex_calci += $_328;
        if stex_expr[tex_calci][2] == "[" {
            temp4 += 1;
        }
        if stex_expr[tex_calci][2] == "]" {
            temp4 += -1;
        }
    }
}

proc _403 i, x2, y {
    x = $x2;
    tex_calci += 1;
    until stex_expr[tex_calci][2] == "]" or stex_expr[tex_calci][2] == "|" {
        if stex_expr[tex_calci][1] == "T" and stex_expr[tex_calci][2] == "[" {
            _matrix_draw tex_calci, x, $y;
        }
        else {
            _428 tex_calci, stex_expr[tex_calci], x, $y;
        }
        x += temp25[tex_calci];
        tex_calci += 1;
    }
}

proc _457 {
    _449;
    tex_calci = 1;
    _446 0, 0;
    if length(tex_error) > 0 {
        delete stex_expr;
        add "[[" to stex_expr;
        add "STeX SyntaxError: missing token" to stex_expr;
        add "]]" to stex_expr;
    }
    tex_calci = 0;
    temp7 = 100;
    temp12 = 2;
    _402 0;
    _426;
    temp7 = 100;
    temp12 = 2;
    _402 0;
    x = 0;
    tex_calci = 1;
    _403 1, x, 0;
}

nowarp proc _424 i, f {
    _402 1;
    _407 $i, $f;
    _402 -1;
    _450 tex_calci, temp24[$i] + temp26[$i], temp25[$i], temp, $f;
}

proc latexstex _190, _458 {
    main303 $_190, "\\+-*/^()[],_{}=` &<>|";
    _matrix_prepass;
    main_i = 1;
    tex_error = "";
    until main_i > length(stex_expr) or length(tex_error) > 0 {
        if stex_expr[main_i] == "=" {
            if stex_expr[main_i + 1] == "=" {
                stex_expr[main_i + 1] = "`longeq";
delete stex_expr[main_i];
            }
            elif stex_expr[main_i + 1] == ">" {
                stex_expr[main_i + 1] = "`Rightarrow";
delete stex_expr[main_i];
            }
        }
        elif stex_expr[main_i] == "-" {
            if stex_expr[main_i + 1] == ">" {
                stex_expr[main_i + 1] = "`rightarrow";
delete stex_expr[main_i];
            }
        }
        elif stex_expr[main_i] == "_" {
            if main_i == length(stex_expr) {
                tex_error = "syntax error";
                stop_this_script;
            }
            if stex_expr[main_i + 1] == "{" {
                _459 main_i + 1, false;
                if stex_expr[i + 1] == "^" {
                    _460 main_i + 1;
delete stex_expr[main_i + 1];
                    _459 main_i + 1, false;
                    stex_expr[main_i] = "^";
                    repeat length(stex_subexpr) {
                        insert stex_subexpr["last"] at stex_expr[i + 1];
delete stex_subexpr["last"];
                    }
                    insert "_" at stex_expr[i + 1];
                    stex_expr[i] = "B|";
delete stex_expr[i + 1];
                    _151[52] = i + 1;
                    if stex_expr[i + 1] == "{" {
                        _459 i + 1, false;
                    }
                    elif $_458 == 1 {
                        insert "}" at stex_expr[i + 1];
                        insert "{" at stex_expr[i + 1];
                        _459 i + 1, false;
                    }
                    else {
                        tex_error = "syntax error";
                        stop_this_script;
                    }
                    stex_expr[i] = "B]";
delete stex_expr[_151[52]];
                    stex_expr[main_i + 1] = "B[";
delete stex_expr[main_i];
                    main_i += -1;
                }
                else {
                    stex_expr[i] = "L]";
                    stex_expr[main_i + 1] = "L[";
delete stex_expr[main_i];
                    main_i += -1;
                }
            }
            else {
                insert "L]" at stex_expr[main_i + 2];
                stex_expr[main_i] = "L[";
                main_i += 1;
            }
        }
        elif stex_expr[main_i] in "[]" and length(stex_expr[main_i]) == 1 {
            if stex_expr[main_i] == "[" {
                stex_expr[main_i] = "( [";
            }
            else {
                stex_expr[main_i] = ") ]";
            }
        }
        elif stex_expr[main_i] == "^" {
            if main_i == length(stex_expr) {
                tex_error = "syntax error";
                stop_this_script;
            }
            if stex_expr[main_i + 1] == "{" {
                _459 main_i + 1, false;
                if stex_expr[i + 1] == "_" {
                    stex_expr[i] = "B|";
delete stex_expr[i + 1];
                    _151[52] = i + 1;
                    if stex_expr[i + 1] == "{" {
                        _459 i + 1, false;
                    }
                    elif $_458 == 1 {
                        insert "}" at stex_expr[i + 1];
                        insert "{" at stex_expr[i + 1];
                        _459 i + 1, false;
                    }
                    else {
                        tex_error = "syntax error";
                        stop_this_script;
                    }
                    stex_expr[i] = "B]";
delete stex_expr[_151[52]];
                    stex_expr[main_i + 1] = "B[";
delete stex_expr[main_i];
                    main_i += -1;
                }
                else {
                    stex_expr[i] = "P]";
                    stex_expr[main_i + 1] = "P[";
delete stex_expr[main_i];
                    main_i += -1;
                }
            }
            else {
                insert "P]" at stex_expr[main_i + 2];
                stex_expr[main_i] = "P[";
                main_i += 1;
            }
        }
        elif stex_expr[main_i] == "`" or stex_expr[main_i] == "\\" {
            if stex_expr[main_i + 1] == "}" or main_i == length(stex_expr) {
                tex_error = "syntax error";
                stop_this_script;
            }
            if stex_expr[main_i + 1] in stex3 {
                if stex_expr[main_i + 1] in "left right" {
                    if stex_expr[main_i + 2] == "." {
                        stex_expr[main_i + 2] = "";
                    }
                    else {
                        if stex_expr[main_i + 2] == "{" {
                            stex_expr[main_i + 2] = "( {";
                        }
                        elif stex_expr[main_i + 2] == "}" {
                            stex_expr[main_i + 2] = ") }";
                        }
                        elif stex_expr[main_i + 2] == "<" {
                            stex_expr[main_i + 2] = "( <";
                        }
                        elif stex_expr[main_i + 2] == ">" {
                            stex_expr[main_i + 2] = ") >";
                        }
                        elif stex_expr[main_i + 2] == "|" {
                            if stex_expr[main_i + 1] == "left" {
                                stex_expr[main_i + 2] = "( |";
                            }
                            else {
                                stex_expr[main_i + 2] = ") |";
                            }
                        }
delete stex_expr[main_i];
delete stex_expr[main_i];
                        main_i += -2;
                    }
                }
                elif stex_expr[main_i + 1] in "lfloor" {
                    stex_expr[main_i + 1] = "( f";
delete stex_expr[main_i];
                }
                elif stex_expr[main_i + 1] in "rfloor" {
                    stex_expr[main_i + 1] = ") f";
delete stex_expr[main_i];
                }
                elif stex_expr[main_i + 1] in "lceil" {
                    stex_expr[main_i + 1] = "( r";
delete stex_expr[main_i];
                }
                elif stex_expr[main_i + 1] in "rceil" {
                    stex_expr[main_i + 1] = ") r";
delete stex_expr[main_i];
                }
                else {
                    if stex_expr[main_i + 2] == "{" or stex_expr[main_i + 1] & stex_expr[main_i + 2] == "sqrt[" {}
                    else {
                        tex_error = "syntax error";
                        stop_this_script;
                    }
                    _459 main_i + 2, false;
                    if stex_expr[main_i + 1] == "overset" {
                        stex_expr[i] = "U|";
                        stex_expr[main_i + 2] = "U[";
                        main_temp = i + 1;
                        if stex_expr[i + 1] == "{" {
                            _459 i + 1, false;
                        }
                        else {
                            tex_error = "syntax error";
                            stop_this_script;
                        }
                        stex_expr[i] = "U]";
                        stex_expr[main_temp] = "U[";
delete stex_expr[main_temp];
delete stex_expr[main_i];
delete stex_expr[main_i];
                        main_i += -3;
                    }
                    elif stex_expr[main_i + 1] == "underset" {
                        stex_expr[i] = "D|";
                        stex_expr[main_i + 2] = "D[";
                        main_temp = i + 1;
                        if stex_expr[i + 1] == "{" {
                            _459 i + 1, false;
                        }
                        else {
                            tex_error = "syntax error";
                            stop_this_script;
                        }
                        stex_expr[i] = "D]";
                        stex_expr[main_temp] = "D[";
delete stex_expr[main_temp];
delete stex_expr[main_i];
delete stex_expr[main_i];
                        main_i += -3;
                    }
                    elif stex_expr[main_i + 1] == "subsc" {
                        stex_expr[i] = "B|";
                        stex_expr[main_i + 2] = "B[";
                        main_temp = i + 1;
                        if stex_expr[i + 1] == "{" {
                            _459 i + 1, false;
                        }
                        else {
                            tex_error = "syntax error";
                            stop_this_script;
                        }
                        stex_expr[i] = "B]";
                        stex_expr[main_temp] = "B[";
delete stex_expr[main_temp];
delete stex_expr[main_i];
delete stex_expr[main_i];
                        main_i += -3;
                    }
                    elif stex_expr[main_i + 1] == "frac" {
                        stex_expr[i] = "F|";
                        stex_expr[main_i + 2] = "F[";
                        main_temp = i + 1;
                        if stex_expr[i + 1] == "{" {
                            _459 i + 1, false;
                        }
                        elif $_458 == 1 {
                            insert "}" at stex_expr[i + 1];
                            insert "{" at stex_expr[i + 1];
                            _459 i + 1, false;
                        }
                        else {
                            tex_error = "syntax error";
                            stop_this_script;
                        }
                        stex_expr[i] = "F]";
                        stex_expr[main_temp] = "M[";
delete stex_expr[main_temp];
delete stex_expr[main_i];
delete stex_expr[main_i];
                        main_i += -3;
                    }
                    elif stex_expr[main_i + 1] == "sqrt" {
                        if stex_expr[main_i + 2] == "[" {
                            stex_expr[main_i + 1] = "R[";
                            _459 main_i + 2, not false;
                            stex_expr[i] = "R|";
                            if stex_expr[i + 1] == "{" {
                                j = i;
                                _459 i + 1, false;
                            }
                            else {
                                tex_error = "syntax error";
                                stop_this_script;
                            }
                            stex_expr[i] = "R]";
                            stex_expr[main_i + 2] = "{";
delete stex_expr[main_i];
delete stex_expr[j];
delete stex_expr[main_i + 1];
                        }
                        else {
                            _461 "S", "";
                        }
                    }
                    elif stex_expr[main_i + 1] == "mathrm" {
                        _461 "Z", "";
                    }
                    elif stex_expr[main_i + 1] == "overrightarrow" {
                        _461 "O", 0;
                    }
                    elif stex_expr[main_i + 1] == "overline" {
                        _461 "O", 1;
                    }
                    elif stex_expr[main_i + 1] == "nroot" {
                        stex_expr[i] = "R|";
                        stex_expr[main_i + 2] = "R[";
                        main_temp = i + 1;
                        if stex_expr[i + 1] == "{" {
                            _459 i + 1, false;
                        }
                        else {
                            tex_error = "syntax error";
                            stop_this_script;
                        }
                        stex_expr[i] = "R]";
                        stex_expr[main_temp] = "M[";
delete stex_expr[main_temp];
delete stex_expr[main_i];
delete stex_expr[main_i];
                        main_i += -3;
                    }
                }
            }
            elif stex_expr[main_i + 1] == " " {
                stex_expr[main_i + 1] = "` ";
delete stex_expr[main_i];
            }
            elif not (stex_expr[main_i + 1][2] in "[|]") {
                stex_expr[main_i] = "`" & stex_expr[main_i + 1];
delete stex_expr[main_i + 1];
                main_i += -1;
            }
        }
        if "(" in stex_expr[main_i] {
            if ")" in stex_expr[main_i + 1] {
                insert "`space0" at stex_expr[main_i + 1];
            }
        }
        main_i += 1;
    }
    _462 "`left";
    _462 "`right";
    _462 "`left.";
    _462 "`right.";
    _462 " ";
    until not ("{" in stex_expr) {
        stex_expr["{" in stex_expr] = "空[";
    }
    until not ("}" in stex_expr) {
        stex_expr["}" in stex_expr] = "空]";
    }
    insert "[[" at stex_expr[1];
    add "]]" to stex_expr;
}

proc _459 i, _463 {
    i = $i;
    eqeditor_temp = 0;
    tex_error = "";
    until i > length(stex_expr) or eqeditor_temp == 0 and not ($i == i) {
        if $_463 {
            if stex_expr[i] == "[" {
                eqeditor_temp += -1;
            }
            if stex_expr[i] == "]" {
                eqeditor_temp += 1;
            }
        }
        else {
            if stex_expr[i] == "{" {
                eqeditor_temp += -1;
            }
            if stex_expr[i] == "}" {
                eqeditor_temp += 1;
            }
        }
        i += 1;
        if i > length(stex_expr) + 1 {
            tex_error = "syntax error";
            stop_this_script;
        }
    }
    i += -1;
}

proc main303 _196, _197 {
    delete stex_expr;
    _5 = 1;
    _3 = "";
    repeat length($_196) {
        if $_196[_5] in $_197 {
            if length(_3) > 0 {
                add _3 to stex_expr;
                _3 = "";
            }
            add $_196[_5] to stex_expr;
        }
        else {
            _3 &= $_196[_5];
        }
        _5 += 1;
    }
    if length(_3) > 0 {
        add _3 to stex_expr;
    }
}

nowarp proc _230 _256, _116, _87 {
    if $_87 == "sy" {
        i9 = 0;
        j5 = 1;
        until j5 * 2 > length(font2) {
            j5 *= 2;
        }
        until j5 < 1 {
            if i9 + j5 < length(font2) and font[font2[i9 + j5]][1] < $_256 {
                i9 += j5;
            }
            j5 /= 2;
        }
        i9 += 1;
        if not ($_116 == 1) and font[font2[i9 + 1]][1] == $_256 {
            i9 += 1;
        }
        i9 = font2[i9];
    }
    else {
        i9 = 0;
        j5 = 1;
        until j5 * 2 > length(_126) {
            j5 *= 2;
        }
        until j5 < 1 {
            if i9 + j5 < length(_126) and italicfont[_126[i9 + j5]][1] < $_256 {
                i9 += j5;
            }
            j5 /= 2;
        }
        i9 += 1;
        if not ($_116 == 1) and italicfont[_126[i9 + 1]][1] == $_256 {
            i9 += 1;
        }
        i9 = _126[i9];
    }
}

nowarp proc mathrm i, f {
    _407 $i, 1;
    temp25[tex_calci] = temp25[$i];
    temp24[tex_calci] = temp24[$i];
    temp26[tex_calci] = temp26[$i];
}

nowarp proc _431 i, x2, y {
    _403 $i, $x2, $y;
}

nowarp proc _418 i, f {
    _407 $i, $f;
    temp25[tex_calci] = temp25[$i];
    temp24[tex_calci] = temp24[$i] + 0;
    temp26[tex_calci] = temp26[$i] + 0;
}

nowarp proc _430 i, x2, y {
    _403 $i, $x2, $y;
}

nowarp proc _464 _465, _406, _415, _284 {
    add $_465 to pen4;
    add $_406 to pen6;
    add $_415 to pen7;
    add $_284 to pen5;
}

proc _460 i {
    delete stex_subexpr;
    i = $i;
    eqeditor_temp = 0;
    tex_error = "";
    until i > length(stex_expr) or eqeditor_temp == 0 and not ($i == i) {
        if stex_expr[i] == "{" {
            eqeditor_temp += -1;
        }
        if stex_expr[i] == "}" {
            eqeditor_temp += 1;
        }
        add stex_expr[i] to stex_subexpr;
        i += 1;
        if i > length(stex_expr) + 1 {
            tex_error = "syntax error";
            stop_this_script;
        }
    }
    repeat length(stex_subexpr) {
delete stex_expr[$i];
    }
    i += -1;
}

nowarp proc _435 i, x2, y {
    _404 1, false, "";
    _443 temp25[tex_calci], $i, $x2, $y;
}

proc over i, f, type {
    _407 $i, $f;
    temp25[tex_calci] = temp25[$i];
    if $type == 0 {
        temp24[tex_calci] = temp24[$i] + temp2 / 6;
    }
    else {
        temp24[tex_calci] = temp24[$i] + temp2 / 10;
    }
    temp26[tex_calci] = temp26[$i];
}

nowarp proc _461 name2, tag {
    stex_expr[i] = $name2 & "]" & $tag;
    stex_expr[main_i + 2] = $name2 & "[" & $tag;
delete stex_expr[main_i];
delete stex_expr[main_i];
    main_i += -2;
}

nowarp proc over2 i, x2, y, over3 {
    _403 $i, $x2, $y;
    add "-over" & $over3 to render_stex;
    add temp to render_stex;
    add temp3 to render_stex;
    add $x2 to render_stex;
    add $y to render_stex;
    add temp24[$i] to render_stex;
    add temp26[$i] to render_stex;
    add temp25[$i] to render_stex;
}

proc _462 i {
    until not ($i in stex_expr) {
delete stex_expr[$i in stex_expr];
    }
}

proc substr2 str, start, end {
    strtemp = $start;
    strreturn = "";
    repeat $end - $start + 1 {
        strreturn &= $str[strtemp];
        strtemp += 1;
    }
}

# ---------------------------------------------------------------------------
# Matrix support: \begin{matrix|pmatrix|bmatrix|Bmatrix|vmatrix|cases} ... \end
# Internal form: T[kind R[ C[ ... C] C[ ... C] R] ... T]
# First version deliberately does not nest matrices.
# ---------------------------------------------------------------------------
var mat_nr = 0;
var mat_nc = 0;
var mat_w = 0;
var mat_h = 0;
var mat_pad = 0;
var mat_kind = 0;
var mat_hgap = 6;
var mat_vgap = 4;
var mat_mp_i = 1;
list stex_expr2;
list mat_env;
list mat_colw;
list mat_rowa;
list mat_rowd;

proc _matrix_prepass {
    delete stex_expr2;
    delete mat_env;
    local mi = 1;
    until mi > length(stex_expr) {
        local tok = stex_expr[mi];
        if tok == "\\" and stex_expr[mi + 1] == "begin" and stex_expr[mi + 2] == "{" {
            local env = stex_expr[mi + 3];
            local kind = "n";
            if env == "pmatrix" { kind = "p"; }
            if env == "bmatrix" { kind = "b"; }
            if env == "vmatrix" { kind = "v"; }
            if env == "cases" { kind = "c"; }
            if env == "array" { kind = "b"; }
            if length(mat_env) > 0 {
                tex_error = "nested matrix";
            }
            add env to mat_env;
            add ("T[" & kind) to stex_expr2;
            add "R[" to stex_expr2;
            add "C[" to stex_expr2;
            mi += 5;
        } elif tok == "\\" and stex_expr[mi + 1] == "end" and stex_expr[mi + 2] == "{" {
            if length(mat_env) == 0 {
                tex_error = "matrix end without begin";
            } else {
                delete mat_env[length(mat_env)];
            }
            add "C]" to stex_expr2;
            add "R]" to stex_expr2;
            add "T]" to stex_expr2;
            mi += 5;
        } elif tok == "&" {
            if length(mat_env) == 0 {
                tex_error = "alignment outside matrix";
            }
            add "C]" to stex_expr2;
            add "C[" to stex_expr2;
            mi += 1;
        } elif tok == "\\" and stex_expr[mi + 1] == "\\" {
            if length(mat_env) == 0 {
                tex_error = "row break outside matrix";
            }
            if not (stex_expr[mi + 2] == "\\" and stex_expr[mi + 3] == "end") {
                add "C]" to stex_expr2;
                add "R]" to stex_expr2;
                add "R[" to stex_expr2;
                add "C[" to stex_expr2;
            }
            mi += 2;
        } else {
            add tok to stex_expr2;
            mi += 1;
        }
    }
    if length(mat_env) > 0 {
        tex_error = "matrix missing end";
    }
    delete stex_expr;
    local ci = 1;
    until ci > length(stex_expr2) {
        add stex_expr2[ci] to stex_expr;
        ci += 1;
    }
}

proc _mat_layout i, f, measure {
    mat_kind = stex_expr[$i][3];
    mat_pad = temp3 * 0.3;
    if not (mat_kind == "n") {
        mat_pad = temp3 * 0.8;
    }
    mat_hgap = temp3 * 1.0;
    mat_vgap = temp3 * 0.8;
    mat_nr = 0;
    mat_nc = 0;
    # pass 1: measure each cell (or just walk over it)
    tex_calci = $i + 1;
    until stex_expr[tex_calci] == "T]" {
        if stex_expr[tex_calci] == "R[" {
            mat_nr += 1;
            local c = 0;
            tex_calci += 1;
            until stex_expr[tex_calci] == "R]" {
                if stex_expr[tex_calci] == "C[" {
                    c += 1;
                    if $measure == 1 {
                        _407 tex_calci, $f;
                    } else {
                        _404 1, false, "";
                    }
                }
                tex_calci += 1;
            }
            if c > mat_nc {
                mat_nc = c;
            }
        }
        tex_calci += 1;
    }
    if mat_nr == 0 {
        mat_nc = 0;
        mat_w = 0;
        mat_h = 0;
    }
    delete mat_colw;
    delete mat_rowa;
    delete mat_rowd;
    repeat mat_nc {
        add 0 to mat_colw;
    }
    repeat mat_nr {
        add 0 to mat_rowa;
        add 0 to mat_rowd;
    }
    # pass 2: column widths and row heights
    tex_calci = $i + 1;
    local r = 0;
    until stex_expr[tex_calci] == "T]" {
        if stex_expr[tex_calci] == "R[" {
            r += 1;
            local c = 0;
            tex_calci += 1;
            until stex_expr[tex_calci] == "R]" {
                if stex_expr[tex_calci] == "C[" {
                    c += 1;
                    if temp25[tex_calci] > mat_colw[c] {
                        mat_colw[c] = temp25[tex_calci];
                    }
                    if temp24[tex_calci] > mat_rowa[r] {
                        mat_rowa[r] = temp24[tex_calci];
                    }
                    if temp26[tex_calci] > mat_rowd[r] {
                        mat_rowd[r] = temp26[tex_calci];
                    }
                    _404 1, false, "";
                }
                tex_calci += 1;
            }
        }
        tex_calci += 1;
    }
    mat_w = 0;
    mat_h = 0;
    local ci = 1;
    until ci > mat_nc {
        mat_w += mat_colw[ci];
        if ci < mat_nc {
            mat_w += mat_hgap;
        }
        ci += 1;
    }
    local ri = 1;
    until ri > mat_nr {
        mat_h += mat_rowa[ri] + mat_rowd[ri];
        if ri < mat_nr {
            mat_h += mat_vgap;
        }
        ri += 1;
    }
}

proc _matrix_measure i, f {
    _mat_layout $i, $f, 1;
    temp25[$i] = mat_w + 2 * mat_pad;
    temp24[$i] = mat_h / 2 + mat_pad;
    temp26[$i] = mat_h / 2 + mat_pad;
}

func _matrix_fence_type(kind, side) {
    if $kind == "b" { if $side == 0 { return "["; } return "]"; }
    if $kind == "p" { if $side == 0 { return "("; } return ")"; }
    if $kind == "B" { if $side == 0 { return "{"; } return "}"; }
    if $kind == "v" { return "|"; }
    if $kind == "V" { return "|"; }
    if $kind == "c" { if $side == 0 { return "{"; } return "none"; }
    return "none";
}

proc _matrix_draw i, x2, y {
    _mat_layout $i, 0, 0;
    local top = $y + mat_h / 2;
    local r = 0;
    tex_calci = $i + 1;
    until stex_expr[tex_calci] == "T]" {
        if stex_expr[tex_calci] == "R[" {
            r += 1;
            local c = 0;
            local cx = $x2 + mat_pad;
            local rowcenter = top - (mat_rowa[r] + mat_rowd[r]) / 2;
            tex_calci += 1;
            until stex_expr[tex_calci] == "R]" {
                if stex_expr[tex_calci] == "C[" {
                    c += 1;
                    local cellx = cx;
                    if mat_kind != "c" {
                        cellx = cx + (mat_colw[c] - temp25[tex_calci]) / 2;
                    }
                    local cellbase = rowcenter + (temp24[tex_calci] - temp26[tex_calci]) / 2;
                    _403 tex_calci, cellx, cellbase;
                    cx += mat_colw[c] + mat_hgap;
                }
                tex_calci += 1;
            }
            top -= mat_rowa[r] + mat_rowd[r] + mat_vgap;
        }
        tex_calci += 1;
    }
    # fences
    if mat_nr > 0 and mat_kind != "n" {
        local lx = $x2 + mat_pad * 0.25;
        local rx = $x2 + temp25[$i] - mat_pad * 0.25;
        local lk = _matrix_fence_type(mat_kind, 0);
        local rk = _matrix_fence_type(mat_kind, 1);
        local fh = mat_h / 2 + mat_pad * 0.4;
        if lk != "none" {
            _413 lx, $y, fh, "", -1, lk, fh;
        }
        if rk != "none" {
            _413 rx, $y, fh, "", 1, rk, fh;
        }
    }
    tex_calci = $i;
    _404 1, false, "";
}
