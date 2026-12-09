# Minimal support code for compiling lib/big.gs as a standalone sprite.
# Only the helpers that big.gs actually calls: trim/substr/set_err.

var err = "";

proc set_err msg {
    if err == "" {
        err = $msg;
    }
}

func trim(s) {
    local a = 1;
    local b = length($s);
    until a > b or $s[a] != " " {
        a++;
    }
    until b < a or $s[b] != " " {
        b--;
    }
    local buf = "";
    until a > b {
        buf &= $s[a];
        a++;
    }
    return buf;
}

func substr(s, a, b) {
    local i = $a;
    local buf = "";
    until i > $b {
        buf &= $s[i];
        i++;
    }
    return buf;
}

