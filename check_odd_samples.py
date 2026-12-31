"""Exact finite checks for OddSamples.md. Requires python-flint and check_sampling.py."""

from fractions import Fraction as F
from math import comb, isqrt, prod

from flint import fmpq as Q

from check_sampling import prepare


def parameter_prefix():
    """Use X_4=1 modulo x^15 with X_{i+1}=X_i^2+x^(2^(i+1)-1) X."""
    x = [F(1)]
    for n in range(1, 15):
        x.append(F(0))
        row = x
        for i in range(4):
            offset = 2 ** (i + 1) - 1
            row = [
                sum(row[t] * row[j - t] for t in range(j + 1))
                + (x[j - offset] if j >= offset else 0)
                for j in range(n + 1)
            ]
        x[n] = -row[n] / 16
    return {k: -k * x[k + 1] for k in range(1, 14)}


def amplitude(j):
    k = 2 * j + 3
    v = 2 * (k + 1) - (k + 1).bit_count()
    return F(2 * k, 2**v)


def residue(j):
    return F(comb(2 * j, j), 4**j * (2 * j - 3))


def product_at(j, z):
    return prod(F(3 + 2 * i - z, 10 + 4 * i - z) for i in range(j))


def check():
    original = parameter_prefix()
    assert [original[k] for k in (3, 5, 7, 9, 11, 13)] == [
        F(-45, 128),
        F(235, 1024),
        F(-6909, 32768),
        F(33057, 262144),
        F(671319, 4194304),
        F(8962915, 33554432),
    ]
    seed = F(189, 2048)
    correction = F(-3, 4096)
    assert F(-39, 128) ** 2 == original[3] ** 2 + seed * residue(0)
    assert F(85, 1024) ** 2 == original[5] ** 2 + (seed + correction) * residue(1)
    assert [abs(product_at(j, 3 + 2 * j)) for j in range(1, 5)] == [
        F(2, 5),
        F(8, 21),
        F(16, 15),
        F(128, 77),
    ]

    bounds = [0, 20, 70, 75, 126, 252, 537, 1144, 2519, 5738, 12914, 28959]
    ratios = {}
    for j in range(1, 12):
        normalizer = product_at(j, 2 * j + 3)
        assert abs(product_at(j, 0) / normalizer) <= 1
        largest = max(
            abs(product_at(j, 3 + 2 * i) / normalizer) for i in range(j, 2 * j + 3)
        )
        assert largest <= bounds[j]
        if j == 1:
            assert largest * abs(correction) == F(15, 1024)
            continue
        ratios[j] = bounds[j] * amplitude(j) / residue(j)
        k = 2 * j + 3
        square_limit = original[k] ** 2 if j <= 5 else k
        max_size = F(2, 5) if j <= 5 else F(6)
        assert square_limit + residue(j) / 5 < (max_size - amplitude(j) / 4) ** 2
    assert [ratios[j] for j in range(2, 6)] == [
        F(245, 3072),
        F(405, 8192),
        F(99, 8192),
        F(91, 16384),
    ]
    assert sum(ratios[j] for j in range(2, 6)) < F(149, 1000)
    assert sum(ratios[j] for j in range(6, 12)) < F(1, 2000)
    assert F(12**4, 4**12) / (1 - F(13, 12) ** 4 / 4) < F(1, 500)
    assert F(15, 1024) + F(2, 5) * F(149, 1000) + F(6, 2000) + F(1, 500) < F(8, 100)
    assert F(9, 100) < seed < F(1, 5) - F(9, 100)
    print("Exact prefix, finite amplification, rounding and tail budgets verified.")


def gamma(j):
    return Q(comb(2 * j, j), 4**j * (2 * j - 3))


def prod_at(J, z):
    q = Q(1)
    for i in range(J):
        q *= Q(3 + 2 * i - z, 10 + 4 * i - z)
    return q


def check_ray():
    *_, b = prepare(520)
    seed = Q(189, 2048)
    delta = {}
    diffs = {}
    for j in range(6):
        k = 3 + 2 * j
        A = -k * b[k]
        coef = seed + sum(
            v * prod_at(i, k) / prod_at(i, 3 + 2 * i) for i, v in delta.items()
        )
        prospective = A * A + coef * gamma(j)
        unit = Q(k, 2 ** (2 * (k + 1) - (k + 1).bit_count()))
        if j < 2:
            change = [Q(-39, 128), Q(85, 1024)][j]
        else:
            u2 = prospective / unit**2
            integer = isqrt(int(u2.p) // int(u2.q))
            odd = integer + 1 - (integer % 2)
            assert (odd - 1) ** 2 < u2 < (odd + 1) ** 2
            change = odd * unit * (1 if A > 0 else -1)
        d = (change**2 - prospective) / gamma(j)
        if j == 0:
            assert d == 0
        else:
            delta[j] = d
        diffs[k] = (change - A) / k
    assert delta[1] == -Q(3, 4096)
    D = diffs
    assert list(D.values()) == [
        Q(1, 64),
        -Q(15, 512),
        -Q(161, 16384),
        Q(445, 131072),
        Q(783, 524288),
        Q(7359, 16777216),
    ]
    partial = D[3] + Q(3, 4) * (D[5] - D[9]) - Q(9, 10) * D[11]
    assert partial == -Q(53677, 5242880)
    assert D[3] > 0 > D[5] and min(D[9], D[11], D[13]) > 0
    assert partial < -Q(1, 100)
    bound = Q(0)
    for j in range(6, 257):
        k = 2 * j + 3
        A = -k * b[k]
        sign = 0 if k % 7 == 0 else (1 if k % 7 in (1, 3, 5) else -1)
        if sign * A > 0:
            bound += gamma(j) / (10 * k * abs(A))
    assert 96**2 * 5 > 200**2
    assert bound < Q(1, 200)

    print("Exact real ray test passed.")


if __name__ == "__main__":
    check()
    check_ray()
