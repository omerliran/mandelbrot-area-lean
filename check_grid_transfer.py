"""Exact checks of the two derivative transfer profiles, without area numerics."""
from fractions import Fraction as F
from math import factorial

from check_depth_block import layer, odd_cosine, power_cosine


def adjacent(j):
    a, b, c = (layer(n, j) for n in (5, 6, 7))
    return F(405, 8) * (2 * a - b + F(104, 7) * (2 * a - 3 * b + c))


def restored(j):
    # The three factors (1-cos) have frequencies (4,d,d) in this unit.
    unit = F(2) ** (-3 - j)
    value = sum(
        factor * a * b * odd_cosine(6, (4 * i + d * k) * unit)
        for d, factor in ((1, 736), (2, -53))
        for i, a in power_cosine(1).items()
        for k, b in power_cosine(2).items()
    )
    return F(4) ** j * F(8, 3) ** 3 * F(27, 14) * value


def check_profiles():
    assert [layer(n, 1) for n in (5, 6, 7)] == [
        F(47, 25920), F(37, 12960), F(83, 17280)]
    coefficient = F(27, 14) * F(4, 3)
    assert coefficient * 736 / 12 ** 2 == 46 * F(2, 7)
    assert coefficient * 53 / 3 ** 2 == 53 * F(2, 7)
    assert (46 - 53) * F(2, 7) == -2
    absolute_mean = F(2 * (2 ** 5 - 4), factorial(5))
    a, b = (2 - 4 * absolute_mean / d for d in (8, 4))
    assert (a, b) == (F(53, 30), F(23, 15))
    assert 46 * a == 53 * b
    for j in range(-8, 13):
        assert adjacent(j) == (j == 0) - F(j == 1, 16)
        assert restored(j) == (j == 0)


def check_divided_difference():
    # Carry (P_i(c)-P_i(-2))/(c+2) and (J_i(c)-J_i(-2))/(c+2).
    for c in map(F, (-2, -1, 0, F(-9, 5), F(1, 4))):
        p, z, diff_p = c, F(-2), F(1)
        y, v, diff_y = F(1), F(1), F(0)
        for n in range(1, 9):
            diff_y = 2 * (p * diff_y + v * diff_p)
            diff_p = (p + z) * diff_p + 1
            y, v = 2 * p * y, 2 * z * v
            p, z = p * p + c, z * z - 2
            assert z == 2 and v == -4 ** n
            assert (c + 2) * diff_p == p - z
            d = -diff_y / v
            assert (c + 2) * d == 1 - y / v
            if c == -2:
                # Logarithmic derivative -J_n'(-2)/J_n(-2).
                assert d == F(1, 2) + sum(
                    F(2 * 4 ** i + 1, 6) for i in range(1, n))


if __name__ == "__main__":
    check_profiles()
    check_divided_difference()
    print("Exact grid profiles, integral, normalization and divided differences passed.")
