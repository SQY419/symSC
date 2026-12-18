costumes "blank.svg";
%include data/cases
list results;
list finished;
var cas_result = "";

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

proc run_cases {
    if length(results) > 0 {
        delete results;
    }
    if length(finished) > 0 {
        delete finished;
    }
    local i = 1;
    until i > length(cases) {
        run_command cases[i];
        add cas_result to results;
        i++;
    }
    add 1 to finished;
}

onflag {
    run_cases;
}
