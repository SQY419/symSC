# Smoke test for the standalone big-integer library.
#
# Press the green flag after opening the project.  Each result is appended to
# `big_results` in the same order as the calls below, and `big_done` is set to 1
# when the run finishes.  Feel free to edit or delete this script; the
# procedures defined by lib/big.gs are what this project is for.

list big_results;
var big_done = 0;

onflag {
    delete big_results;
    # big.gs uses err == "" to mean "no error yet".
    err = "";

    # 99999999999999999999 + 88888888888888888888
    bi_add_str "99999999999999999999", "88888888888888888888";
    add bi_add_str to big_results;

    # 100000000000000000000 - 1
    bi_sub_str "100000000000000000000", "1";
    add bi_sub_str to big_results;

    # 99999999999999999999 * 88888888888888888888
    bi_mul_str "99999999999999999999", "88888888888888888888";
    add bi_mul_str to big_results;

    # 1000000000000000000000000000000 / 123456789
    bi_div_str "1000000000000000000000000000000", "123456789";
    add bi_div_str to big_results;

    # 1000000000000000000000000000000 mod 123456789
    bi_mod_str "1000000000000000000000000000000", "123456789";
    add bi_mod_str to big_results;

    # 12345678901234567890 ^ 7
    bi_pow_str "12345678901234567890", "7";
    add bi_pow_str to big_results;

    # gcd(123456789012345678901234567890, 98765432109876543210)
    bi_gcd_str "123456789012345678901234567890", "98765432109876543210";
    add bi_gcd_str to big_results;

    # lcm(12345678901234567890, 9876543210)
    bi_lcm_str "12345678901234567890", "9876543210";
    add bi_lcm_str to big_results;

    # sqrt(10000) = 100
    bi_root_str "10000", "2";
    add bi_root_str to big_results;

    # Legacy decimal-list path (kept for comparison with the chunk path).
    bi_add_dec "99999999999999999999", "1";
    add bi_add_dec to big_results;

    bi_sub_dec "100000000000000000000", "1";
    add bi_sub_dec to big_results;

    bi_mul_dec "99999999999999999999", "9";
    add bi_mul_dec to big_results;

    add "err=" & err to big_results;
    big_done = 1;
}
