"""Exact checks for TipFilter. No numerical area inputs or estimates."""
from fractions import Fraction as Q
from math import comb, factorial


def constant_checks():
    # T = t*pi^2. The surviving odd sum is pi^4/96.
    t = Q(3, 8)
    assert Q(16, 96) / t**2 == Q(32, 27)
    assert Q(24, 4**4 * 384) / t**2 == Q(1, 576)
    assert Q(6, 4**4) * Q(2, 27) == Q(1, 576)
    lo, hi = Q(27, 10), Q(68, 25)
    # Enclose e using an explicit geometric majorant.
    lower = sum(Q(1, factorial(k)) for k in range(9))
    assert lo < lower < lower + Q(10, 9 * factorial(9)) < hi
    pi_lo, pi_hi = Q(157, 50), Q(22, 7)
    t_lo, t_hi = t * pi_lo**2, t * pi_hi**2
    assert Q(369, 100) < t_lo < t_hi < Q(371, 100)

    def gamma_tail(k, e):
        return sum(Q(k**j, factorial(j)) for j in range(4)) / e**k

    w_lower = 96 / pi_hi**4 * (gamma_tail(2, hi) - gamma_tail(7, lo))
    assert w_lower > Q(3, 4)
    assert 1 / (2 * w_lower - 1) < 2

    # The two coefficients for j>0 sum to 1/6 and 1/7.
    assert Q(9, 64) * pi_hi / t_lo**5 < Q(1, 38)**2
    assert 4 / (t_lo * lo)**2 < Q(1, 24)
    assert 512 / lo**42 < Q(1, 100) and 81 / lo**112 < Q(1, 100)
    tail = Q(1, 168) + Q(1, 228) + 512 * Q(3, 8)**14 / Q(99, 100)**2
    q = Q(29, 100)
    assert (1 + q + q*q/2) / hi**4 - tail > Q(1, 75)


def polynomial_blocks():
    # Multiplying by (1-x)^4 leaves two short end polynomials.
    # x^n sum_{r=0}^3 C(n+r-1,r)(1-x)^r is the normalized tail.
    for n in list(range(1, 21)) + [64, 127, 256]:
        f = [comb(k + 3, 3) if k >= n else 0 for k in range(4 * n)]
        for _ in range(4):
            f = [a - b for a, b in zip(f + [0], [0] + f)]
        rhs = [0] * len(f)
        for t, sign in [(n, 1), (4 * n, -1)]:
            for r in range(4):
                for j in range(r + 1):
                    rhs[t + j] += sign * comb(t + r - 1, r) * comb(r, j) * (-1)**j
        assert f == rhs


def phase_and_taylor():
    for k in range(1, 10):
        modulus = 4**k
        shift = modulus // 4
        for q in range(1, modulus, 2):
            if k == 1:
                assert q*q % modulus == 1
            else:
                assert ((q + shift)**2 - q*q) % modulus == modulus // 2
    # Verify cancellation of every nonconstant coefficient through order
    # 100 in the product of the denominator and the binomial expansion.
    for exponent in [1, 2, 4, 8, 16, 32, 256, 65536]:
        for k in range(101):
            assert sum((-1)**j * comb(exponent, j)
                       * comb(exponent + k - j - 1, k - j)
                       for j in range(min(k, exponent) + 1)) == (k == 0)


if __name__ == "__main__":
    constant_checks()
    polynomial_blocks()
    phase_and_taylor()
    print("Tip normalization, inverse estimates, block endpoints and phases passed.")
