"""Rational identities for FlowDeterminant and BackwardFlow.

Substitute t=i*x, s=i*y in the Taylor series of the divided kernels on
the triangle. Complex conjugation on the original real line becomes a
simultaneous sign change of the two formal variables. No area estimates.
"""

from fractions import Fraction as Q
from math import comb, factorial

from check_chordal_heat import solve, square
from check_chordal_kernel import inverse_log


def add_term(p, i, j, value):
    p[i, j] = p.get((i, j), 0) + value


def flow_kernels(rho, last):
    # Coefficients are ordinary, not exponential. The integration in the
    # one-sided convolution is accounted for by the factorial quotient.
    forward, backward = {}, {}
    f = [rho[i] / factorial(i) for i in range(last + 1)]
    power = f[:]
    for k in range(last + 1):
        for i, value in enumerate(power):
            if not value or i + k > last:
                continue
            for j in range(i + 1):
                a = value * comb(i, j) * (-1)**j / factorial(k + 1)
                add_term(forward, i - j, j + k, a)
                add_term(backward, i - j + k, j, (-1)**k * a)
        new = [Q(0)] * (last + 1)
        for i, v in enumerate(power):
            for j in range(last - i):
                new[i + j + 1] += (v * f[j] * factorial(i) * factorial(j)
                                   / factorial(i + j + 1))
        power = new
    return forward, backward


def triangular_tests(last):
    rho = [-v for v in solve(5)[2:]]
    f, g = flow_kernels(rho, last)
    kernel = inverse_log(
        {(i + 1, j + 1): rho[i + j]
         for i in range(last + 1) for j in range(last + 1 - i)},
        last + 1
    )
    # The row product C C* has integration from zero to y.
    chi = f.copy()
    for (i, j), a in f.items():
        for (k, l), b in f.items():
            if i + j + k + l + 2 <= last:
                add_term(chi, i, k + j + l + 2,
                         a * b * (-1)**(k + l) / (j + l + 2))
    for i in range(last + 1):
        for j in range(last + 1 - i):
            expected = kernel.get((i + 1, j + 1), 0) * (-1)**j
            assert chi.get((i, j), 0) * factorial(i) * factorial(j) == expected

    # The triangular product C C^{-1} integrates from y to x.
    error = g.copy()
    for (i, j), a in f.items():
        add_term(error, i, j, -a)
        for (k, l), b in g.items():
            if i + j + k + l + 2 <= last:
                m = j + k + 2
                add_term(error, i + m, l, a * b / m)
                add_term(error, i, l + m, -a * b / m)
    assert not any(error.values())
    return [g.get((i, 0), 0) * factorial(i) for i in range(last + 1)]


def fractional_power(p, exponent, last):
    # Compute p^exponent from p*y' = exponent*y*p'.
    assert p[0] == 1
    y = [Q(1)]
    for n in range(1, last + 1):
        value = sum(((exponent + 1) * k - n) * p[k] * y[n - k]
                    for k in range(1, min(n + 1, len(p))))
        y.append(value / Q(n))
    return y


def orbit_tests(moments):
    def ell(p):
        return sum(v * moments[j] for j, v in enumerate(p))

    assert moments[0] == Q(7, 8)
    p = [Q(-1, 2), Q(1)]
    for n in range(1, 6):
        d = 2**n
        p = square(p, d)
        p[0] -= Q(1, 2)
        p[1] += 1
        high = min(len(moments) - 1, 2 * d - 4)
        pos = fractional_power(p[::-1], Q(1, d), high + 2)
        neg = fractional_power(p[::-1], Q(-1, d), high)
        assert pos[1] == 0
        assert [pos[i + 2] + neg[i] for i in range(high + 1)] == moments[:high + 1]
        derivative = [i * p[i] for i in range(1, d + 1)]
        if d <= len(moments):
            assert ell(derivative) == (Q(1, 2) if n == 1 else 0)
        if 2*d <= len(moments):
            assert sum(v * w * moments[i+j] for i, v in enumerate(p)
                       for j, w in enumerate(derivative)) == -moments[0] / 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    orbit_tests(triangular_tests(14))
    print("Exact triangular products, two time directions and orbit moments passed.")
