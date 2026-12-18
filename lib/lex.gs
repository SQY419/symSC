list tk_big;
func substr(s, a, b) {
    local i = $a;
    local buf = "";
    until i > $b {
        buf &= $s[i];
        i++;
    }
    return buf;
}

var lex_big = false;

proc lex_num_text t {
    local i = 1;
    lex_big = false;
    local n = 0;
    local d = 1;
    local dot = false;
    local digits = 0;
    until i > length($t) {
        local c = $t[i];
        if c == "." {
            if dot {
                set_err "数字格式错误";
                i = length($t) + 1;
            } else {
                dot = true;
                i++;
            }
        } elif is_digit_char(c) {
            local v = digit_value(c);
            if v < 0 {
                set_err "数字格式错误";
                i = length($t) + 1;
            } else {
                safe_mul n, 10;
                if sok == false {
                    lex_big = true;
                    err = "";
                    i = length($t) + 1;
                } else {
                    local p = sa;
                    safe_add p, v;
                    if sok == false {
                        lex_big = true;
                        err = "";
                        i = length($t) + 1;
                    } else {
                        n = sa;
                        if dot {
                            safe_mul d, 10;
                            if sok == false {
                                lex_big = true;
                                err = "";
                                i = length($t) + 1;
                            } else {
                                d = sa;
                            }
                        }
                        digits++;
                        i++;
                    }
                }
            }
        } else {
            set_err "数字格式错误";
            i = length($t) + 1;
        }
    }
    if digits == 0 {
        set_err "数字缺少数字位";
        lex_ok = false;
    } elif lex_big {
        lex_n = 0;
        lex_d = 1;
    } elif err == "" {
        rat_norm n, d;
        if rok == false {
            lex_ok = false;
        } else {
            lex_n = rn;
            lex_d = rd;
        }
    } else {
        lex_ok = false;
    }
}

proc add_token t, text, pos {
    token_count++;
    if token_count > length(tk_type) {
        add $t to tk_type;
        add $text to tk_text;
        add $pos to tk_pos;
        add lex_n to tk_num;
        add lex_d to tk_den;
        add lex_big to tk_big;
    } else {
        tk_type[token_count] = $t;
        tk_text[token_count] = $text;
        tk_pos[token_count] = $pos;
        tk_num[token_count] = lex_n;
        tk_den[token_count] = lex_d;
        tk_big[token_count] = lex_big;
    }
}

func lex_need_mul(a, atxt, b) {
    if $a == T.Op and ("#" & $atxt) == "#!" {
        return $b == T.Num or $b == T.Sci or $b == T.Ident or $b == T.LP;
    }
    if $a == T.Num or $a == T.Sci {
        return $b == T.Ident or $b == T.LP;
    }
    if $a == T.RP or $a == T.RBracket or $a == T.RBrace {
        return $b == T.Num or $b == T.Sci or $b == T.Ident or $b == T.LP;
    }
    return 0;
}

list im_type;
list im_text;
list im_pos;
list im_num;
list im_den;
list im_big;

proc lex_implicit_mul {
    delete im_type;
    delete im_text;
    delete im_pos;
    delete im_num;
    delete im_den;
    delete im_big;
    local out = 0;
    local i = 1;
    until i > token_count {
        if i > 1 and lex_need_mul(tk_type[i - 1], tk_text[i - 1], tk_type[i]) == 1 {
            out++;
            add T.Op to im_type;
            add "*" to im_text;
            add tk_pos[i] to im_pos;
            add 0 to im_num;
            add 1 to im_den;
            add false to im_big;
        }
        out++;
        add tk_type[i] to im_type;
        add tk_text[i] to im_text;
        add tk_pos[i] to im_pos;
        add tk_num[i] to im_num;
        add tk_den[i] to im_den;
        add tk_big[i] to im_big;
        i++;
    }
    delete tk_type;
    delete tk_text;
    delete tk_pos;
    delete tk_num;
    delete tk_den;
    delete tk_big;
    i = 1;
    until i > out {
        add im_type[i] to tk_type;
        add im_text[i] to tk_text;
        add im_pos[i] to tk_pos;
        add im_num[i] to tk_num;
        add im_den[i] to tk_den;
        add im_big[i] to tk_big;
        i++;
    }
    token_count = out;
}

proc lex s {
    delete tk_type;
    delete tk_text;
    delete tk_pos;
    delete tk_num;
    delete tk_den;
    delete tk_big;
    token_count = 0;
    lex_ok = true;
    local i = 1;
    until i > length($s) or lex_ok == false {
        local c = $s[i];
        if is_space(c) {
            i++;
        } elif is_digit_char(c) or c == "." {
            local start = i;
            local dot = false;
            local digits = 0;
            local scanning = true;
            local sci = false;
            until scanning == false or i > length($s) {
                local d = $s[i];
                if is_digit_char(d) {
                    digits++;
                    i++;
                } elif d == "." and dot == false {
                    dot = true;
                    i++;
                } else {
                    scanning = false;
                }
            }
            if digits > 0 and i <= length($s) and ($s[i] == "e" or $s[i] == "E") {
                local ec = $s[i];
                local j = i + 1;
                local has_sign = false;
                if j <= length($s) and ($s[j] == "+" or $s[j] == "-") {
                    has_sign = true;
                    j++;
                }
                local ed = 0;
                local sc2 = true;
                until sc2 == false or j > length($s) {
                    if is_digit_char($s[j]) {
                        ed++;
                        j++;
                    } else {
                        sc2 = false;
                    }
                }
                if ed > 0 {
                    i = j;
                    sci = true;
                } elif has_sign or i == length($s) or (ec == "E" and not is_alpha_char($s[i + 1]) and $s[i + 1] != "_") or (not is_alpha_char($s[i + 1]) and $s[i + 1] != "_" and $s[i + 1] != "^") {
                    set_err "数字格式错误";
                    lex_ok = false;
                }
            }
            local text = substr($s, start, i - 1);
            if digits == 0 {
                set_err "数字缺少数字位";
                lex_ok = false;
            } elif sci {
                add_token T.Sci, text, start;
            } else {
                lex_num_text text;
                if lex_ok {
                    add_token T.Num, text, start;
                }
            }
        } elif is_alpha_char(c) or c == "_" {
            local start = i;
            local scanning = true;
            until scanning == false or i > length($s) {
                if is_ident_char($s[i]) {
                    i++;
                } else {
                    scanning = false;
                }
            }
            local text = substr($s, start, i - 1);
            add_token T.Ident, text, start;
        } elif c == "+" or c == "-" or c == "*" or c == "/" or c == "^" or c == "%" {
            add_token T.Op, c, i;
            i++;
        } elif c == "<" or c == ">" {
            if i < length($s) and $s[i + 1] == "=" {
                add_token T.Op, c & "=", i;
                i += 2;
            } else {
                add_token T.Op, c, i;
                i++;
            }
        } elif c == "!" {
            if i < length($s) and $s[i + 1] == "=" {
                add_token T.Op, "!=", i;
                i += 2;
            } else {
                add_token T.Op, "!", i;
                i++;
            }
        } elif c == "=" {
            if i < length($s) and $s[i + 1] == "=" {
                add_token T.Op, "==", i;
                i += 2;
            } else {
                add_token T.Op, "=", i;
                i++;
            }
        } elif c == "(" {
            add_token T.LP, c, i;
            i++;
        } elif c == ")" {
            add_token T.RP, c, i;
            i++;
        } elif c == "," {
            add_token T.Comma, c, i;
            i++;
        } elif c == "[" {
            add_token T.LBracket, c, i;
            i++;
        } elif c == "]" {
            add_token T.RBracket, c, i;
            i++;
        } elif c == "{" {
            add_token T.LBrace, c, i;
            i++;
        } elif c == "}" {
            add_token T.RBrace, c, i;
            i++;
        } else {
            set_err "未知字符 " & c;
            lex_ok = false;
        }
    }
    if lex_ok {
        lex_implicit_mul;
        lex_n = 0;
        lex_d = 1;
        add_token T.End, "", i;
    }
    lex = 0;
}
