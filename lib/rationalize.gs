# Rationalize simple square-root denominators (AST walker in lang/alg.sl;
# big-int Pell norm helper and numeric/complex zero check stay native here).

var ra_s_c = "0";
var ra_s_d = "0";

func ra_int_str(n) {
    if nd_kind[$n] == K.Big {
        return bi_norm(nd_txt[$n]);
    }
    if nd_kind[$n] == K.Num and nd_den[$n] == 1 {
        return nd_num[$n] & "";
    }
    return "";
}

proc ra_int_node s {
    local t = bi_norm($s);
    local body = t;
    if length(body) > 0 and body[1] == "-" { body = substr(body, 2, length(body)); }
    if length(body) <= 15 {
        mk_num t + 0, 1;
        ra_int_node = mk_num;
    } else {
        mk_big t;
        ra_int_node = mk_big;
    }
}

func ra_surd_info(n) {
    ra_s_c = "";
    ra_s_d = "";
    if nd_kind[$n] == K.Sqrt and nd_kind[nd_a[$n]] == K.Num and nd_den[nd_a[$n]] == 1 {
        ra_s_c = "1";
        ra_s_d = nd_num[nd_a[$n]] & "";
        return 1;
    }
    if nd_kind[$n] == K.Mul {
        local a = nd_a[$n];
        local b = nd_b[$n];
        if nd_kind[a] == K.Sqrt and nd_kind[nd_a[a]] == K.Num and nd_den[nd_a[a]] == 1 {
            local ca = ra_int_str(b);
            if ca != "" {
                ra_s_c = ca;
                ra_s_d = nd_num[nd_a[a]] & "";
                return 1;
            }
        }
        if nd_kind[b] == K.Sqrt and nd_kind[nd_a[b]] == K.Num and nd_den[nd_a[b]] == 1 {
            local cb = ra_int_str(a);
            if cb != "" {
                ra_s_c = cb;
                ra_s_d = nd_num[nd_a[b]] & "";
                return 1;
            }
        }
    }
    return 0;
}

proc ra_surd_add k, c, d {
    ra_surd_add = 0;
    local kk = bi_norm($k);
    local cc = bi_norm($c);
    local dd = bi_norm($d);
    bi_mul_str kk, kk;
    local k2 = bi_mul_str;
    bi_mul_str cc, cc;
    local c2 = bi_mul_str;
    bi_mul_str dd, c2;
    local dc2 = bi_mul_str;
    bi_sub_str k2, dc2;
    local norm = bi_sub_str;
    if norm == "1" or norm == "-1" {
        local nk = kk;
        local nc = cc;
        if norm == "-1" {
            if length(nk) > 0 and nk[1] == "-" { nk = substr(nk, 2, length(nk)); }
            else { nk = "-" & nk; }
            if length(nc) > 0 and nc[1] == "-" { nc = substr(nc, 2, length(nc)); }
            else { nc = "-" & nc; }
        }
        if length(nc) > 0 and nc[1] == "-" { nc = substr(nc, 2, length(nc)); }
        else { nc = "-" & nc; }
        local out = 0;
        if bi_norm(nk) != "0" {
            ra_int_node nk;
            out = ra_int_node;
        }
        if bi_norm(nc) != "0" {
            local sq = 0;
            if bi_norm(nc) == "1" or bi_norm(nc) == "-1" {
                mk_num dd + 0, 1;
                mk_func K.Sqrt, mk_num;
                sq = mk_func;
                if bi_norm(nc) == "-1" {
                    mk_neg sq;
                    sq = mk_neg;
                }
            } else {
                ra_int_node nc;
                local cn = ra_int_node;
                mk_num dd + 0, 1;
                mk_func K.Sqrt, mk_num;
                local sv = mk_func;
                mk_mul cn, sv;
                sq = mk_mul;
            }
            if out == 0 { out = sq; } else { mk_add out, sq; out = mk_add; }
        }
        if out == 0 { mk_num 0, 1; out = mk_num; }
        ra_surd_add = out;
    }
}

func ra_try_add_terms(a, b) {
    if ra_surd_info($a) == 1 {
        local k = ra_int_str($b);
        if k != "" {
            ra_surd_add k, ra_s_c, ra_s_d;
            return ra_surd_add;
        }
    }
    if ra_surd_info($b) == 1 {
        local k2 = ra_int_str($a);
        if k2 != "" {
            ra_surd_add k2, ra_s_c, ra_s_d;
            return ra_surd_add;
        }
    }
    return 0;
}

func ra_cmp_zero_pair(a, b, den) {
    local saved_err = err;
    local eq_zero = -1;
    err = "";
    env_clear;
    eval_expr $a;
    local oka = (err == "") and is_finite_num(eval_expr);
    local va = eval_expr;
    err = "";
    eval_expr $b;
    local okb = (err == "") and is_finite_num(eval_expr);
    local vb = eval_expr;
    err = "";
    if oka and okb {
        local sv = abs(va + vb);
        local dv = abs(va - vb);
        if sv < dv { eq_zero = 1; }
        elif dv < sv { eq_zero = 0; }
        elif sv == 0 and dv == 0 {
            if is_zero($a) and is_zero($b) { eq_zero = 1; }
        }
    } elif cx_needs($den) {
        cx_pair $a;
        local coka = (err == "") and cx_pok;
        local ar = cx_pr; local ai = cx_pi;
        err = "";
        cx_pair $b;
        local cokb = (err == "") and cx_pok;
        local br = cx_pr; local bi = cx_pi;
        err = "";
        if coka and cokb {
            eval_expr ar; local ok_ar = (err == ""); local var_v = eval_expr; err = "";
            eval_expr ai; local ok_ai = (err == ""); local vai_v = eval_expr; err = "";
            eval_expr br; local ok_br = (err == ""); local vbr_v = eval_expr; err = "";
            eval_expr bi; local ok_bi = (err == ""); local vbi_v = eval_expr; err = "";
            if ok_ar and ok_ai and ok_br and ok_bi {
                local csv = abs(var_v + vbr_v) + abs(vai_v + vbi_v);
                local cdv = abs(var_v - vbr_v) + abs(vai_v - vbi_v);
                if csv < cdv { eq_zero = 1; }
                elif cdv < csv { eq_zero = 0; }
                elif csv == 0 and cdv == 0 {
                    if is_zero($a) and is_zero($b) { eq_zero = 1; }
                }
            }
        }
    }
    err = saved_err;
    return eq_zero;
}

proc rationalize_expr root {
    rationalize_expr = vm_alg_run(4, $root, 0, 0);
}
