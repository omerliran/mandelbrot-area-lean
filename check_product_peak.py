"""Finite exact checks for ProductPeak.md and PairedRoots.md.

Only the Python standard library and the polynomial recurrence in
check_return_trace.py are needed. No area estimate or root approximations.
"""

from fractions import Fraction as Q
from itertools import permutations
from math import comb

from check_return_trace import derivative, forward


def analytic_witness():
    for n, (p, y) in enumerate(forward((0, 1), 10)):
        if n < 2:
            continue
        d = 2**n - 1
        dp = derivative(p)
        assert len(dp) == len(y) == d + 1 and dp[d] == y[d] == 2**n
        for target in (Q(1), Q(3, 8), Q(-1, 64)):
            # Reduce 2 P_n' modulo Y - target.
            reduced = [2 * (u - v) for u, v in zip(dp, y)]
            reduced[0] += 2 * target
            assert reduced[d] == 0 and reduced[d - 1] == y[d]


def cubic():
    # J_2 = 4c^2(c+1). Gaussian integers below the exact binary limit.
    roots = (1, -1 + 1j, -1 - 1j)
    for c in roots:
        assert 4 * c**2 * (c + 1) == 8
    # Scaled inverses 40/J_2'(c), with no division in complex arithmetic.
    inv = (2, -1 + 2j, -1 - 2j)
    for c, z in zip(roots, inv):
        assert z * (12 * c**2 + 8 * c) == 40
    assert sum(inv) == 0
    assert sum(z * c for z, c in zip(inv, roots)) == 0
    assert sum(z * c.conjugate() for z, c in zip(inv, roots)) == 8
    # The derivative of sum (Im c)^2 with respect to target r, for the
    # positive real root t, is (3t+1)/(4t(3t+2)) at this simple fiber.
    t = Q(1)
    assert (3 * t + 1) / (4 * t * (3 * t + 2)) == Q(8, 40)
    # Simultaneous permutation of the rows and columns of uv*.
    for i in range(3):
        for j in range(3):
            entry = sum(
                inv[s[i]] * roots[s[j]].conjugate()
                for s in permutations(range(3))
            )
            assert entry == (16 if i == j else -8)


def disks():
    # Choose the stationary radius rho = (b^d r)^(1/d) so that rho^2 = r.
    for d in range(3, 17):
        for q in (Q(1), Q(1, 2), Q(3, 4)):
            b, r = q ** (d - 2), q ** (2 * d)
            rho = q**d
            assert (rho / b) ** d == r and rho**2 == r
            # The residue at the j-th power of a d-th root of unity uses
            # c/(d r) = 1 / Y'(c). Exponents are reduced modulo d.
            for j in range(d - 2):
                for k in range(d - 2 - j):
                    angular = int((j - k) % d == 0)
                    paired = angular * rho ** (2 + j + k) / (k + 1)
                    assert paired == (rho ** (2 * k + 2) / (k + 1) if j == k else 0)
                    assert (j + k + 2) % d != 0


def elevation():
    for m in (1, 2, 4, 8, 16, 32):
        n = 2 * m
        original = [Q((k + 3) ** 2, 1 + k**2) for k in range(m + 1)]
        raised = []
        for i in range(n + 1):
            law = {
                k: Q(comb(m, k) * comb(m, i - k), comb(n, i))
                for k in range(max(0, i - m), min(m, i) + 1)
            }
            assert sum(law.values()) == 1
            assert sum(p * Q(k, m) for k, p in law.items()) == Q(i, n)
            var = sum(p * (Q(k, m) - Q(i, n)) ** 2 for k, p in law.items())
            assert var == Q(i * (n - i), n**2 * (n - 1))
            raised.append(sum(original[k] * p for k, p in law.items()))

        def evaluate(a, x):
            degree = len(a) - 1
            return sum(
                v * comb(degree, i) * x**i * (1 - x) ** (degree - i)
                for i, v in enumerate(a)
            )

        for i in range(n + 1):
            x = Q(i, n)
            assert evaluate(original, x) == evaluate(raised, x)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks.")
    analytic_witness()
    cubic()
    disks()
    elevation()
    print("Exact checks passed for the recurrence, cubic, disks and degree elevation.")
