"""Exact finite checks for VelocityPairs.md. No numerical area estimate."""
from fractions import Fraction as F
from math import gcd


def test_angles():
    cases = 0
    for q in range(2, 23):
        for k in range(1, q):
            if gcd(k, q) != 1:
                continue
            for sign in (-1, 1):
                for h in (4, 7, 11):
                    n = h * q + (-sign * pow(k, -1, q)) % q
                    a = (k * n + sign) // q
                    b = a - k
                    assert abs(a * (n - q) - n * b) == 1
                    for s, d in [(1, 2), (5, 8), (2, 7)]:
                        num = a * s + b * (d - s)
                        den = n * s + (n - q) * (d - s)
                        assert gcd(num, den) == 1 and den <= n * d
                        start = int(sign < 0)
                        for r in range(1, n + 1):
                            change = num * r // den - (k * r - start) // q
                            assert change == (sign if r == n else 0)
                        cases += 1
    return cases


def shifted_coefficient(coeffs, j, size):
    """Use the exact mean of a character at (l+1/2)/size."""
    return sum(a * (-1 if (i - j) // size % 2 else 1)
               for i, a in coeffs.items() if (i - j) % size == 0)


def norm(coeffs, size):
    return sum(shifted_coefficient(coeffs, j, size) ** 2 * F(1, j)
               for j in range(1, size + 1))


def test_energy():
    main = {1: F(1, 2), 2: F(-1, 2)}
    disk = {1: F(1, 4)}
    together = {1: F(3, 4), 2: F(-1, 2)}
    for size in range(2, 33):
        for index in range(1, 4 * size + 1):
            j = 1 + (index - 1) % size
            assert shifted_coefficient({index: 1}, j, size) == (
                -1 if ((index - 1) // size) % 2 else 1)
        split = norm(main, size) + norm(disk, size)
        assert split == F(7, 16)
        assert norm(together, size) == F(11, 16)
        assert all(shifted_coefficient(main, j, size) +
                   shifted_coefficient(disk, j, size) ==
                   shifted_coefficient(together, j, size)
                   for j in range(1, size + 1))


if __name__ == "__main__":
    print("Farey turn tests", test_angles())
    test_energy()
    print("Fourier aliases and both exact energies checked")
