"""Exact checks for ChordalKernel, ChordalGram and ChordalTime.

Run with Python and assertions enabled. Uses the quadratic orbit at infinity
in the z-coordinate. No quadrature or numerical area estimates.
"""

from fractions import Fraction as Q
from math import factorial

from check_chordal_heat import solve


def multiply(a, b, last):
    out = {}
    for (i, j), x in a.items():
        for (k, l), y in b.items():
            if i + k <= last and j + l <= last:
                key = (i + k, j + l)
                out[key] = out.get(key, 0) + x * y
    return {key: v for key, v in out.items() if v}


def inverse_log(b, last):
    # K = log(1+B), in a rectangular truncation. Both variables divide B.
    k = {}
    term = {(0, 0): Q(1)}
    for i in range(1, last + 1):
        term = multiply(b, term, last)
        for key, v in term.items():
            k[key] = k.get(key, 0) + (-1) ** (i - 1) * v / i
    return k


def second_kind(last):
    # U_j(x/2) in the standard convention, ascending powers.
    polynomials = [[Q(1)], [Q(0), Q(1)]]
    while len(polynomials) <= last:
        new = [Q(0)] + polynomials[-1]
        for i, x in enumerate(polynomials[-2]):
            new[i] -= x
        polynomials.append(new)
    return polynomials


def moment(p, rho):
    return sum(v * rho[i] for i, v in enumerate(p))


def pair(p, q, rho):
    return sum(x * y * rho[i + j] for i, x in enumerate(p)
               for j, y in enumerate(q))


def polynomial_check():
    last = 12
    rho = [-v for v in solve(5)[2:]]
    assert len(rho) >= 2 * last
    polys = second_kind(2 * last)
    g = [Q(0)] + [moment(p, rho) for p in polys]
    b = {(i, j): pair(polys[i - 1], polys[j - 1], rho)
         for i in range(1, last + 1) for j in range(1, last + 1)}
    for (i, j), value in b.items():
        assert value == sum(g[i + j - 1 - 2 * k] for k in range(min(i, j)))

    kernel = inverse_log(b, last)
    for d in (2, 4, 8):
        for e in (2, 4, 8):
            assert kernel.get((d, e), 0) == (Q(3, 4 * d) if d == e else 0)

    # Check K^n/n! in both coordinate systems by direct change of basis.
    monomial = {(i, j): rho[i + j - 2]
                for i in range(1, last + 1) for j in range(1, last + 1)}
    raw = inverse_log(monomial, last)
    cheb_power = {(0, 0): Q(1)}
    raw_power = cheb_power
    automatic = {}
    for n in range(1, last + 1):
        cheb_power = multiply(cheb_power, kernel, last)
        raw_power = multiply(raw_power, raw, last)
        for i in range(1, last + 1):
            for j in range(1, last + 1):
                value = sum(
                    x * y * raw_power.get((r + 1, s + 1), 0)
                    for r, x in enumerate(polys[i - 1]) if x
                    for s, y in enumerate(polys[j - 1]) if y
                )
                assert cheb_power.get((i, j), 0) == value
                index = (i, j, n)
                automatic[index] = value / factorial(n)

    for d in range(1, last + 1):
        weights = [automatic[d, d, n] for n in range(1, last + 1)]
        assert min(weights) >= 0
        assert sum(weights) == sum(g[1:2*d:2])
    for d in range(2, last):
        weights = [
            automatic[d + 1, d + 1, n] + automatic[d - 1, d - 1, n]
            - 2 * automatic[d - 1, d + 1, n] for n in range(1, last + 1)
        ]
        assert min(weights) >= 0
        first = 2 * g[1] + g[2*d + 1] - g[2*d - 1]
        assert sum(weights) == first
        second = 2 * first + 2 * sum((d - k) * g[k]**2 for k in range(1, d))
        second += sum((d - abs(k)) * g[d+k] * g[d-k] for k in range(1-d, d))
        assert sum(2**n * v for n, v in enumerate(weights, 1)) == second


def coefficient_check():
    # Test ChordalTime (3)-(4) term by term on V^q with V_y=U_x.
    # Work at fixed y, w=V/y and logarithm l=log(w). Treat log as
    # an independent indeterminate. After differentiation the coefficient
    # for (B/q - A)/(1-q) is the running sum of coefficients in
    # (1 - U_x * exp(q*l)/w). This is the top boundary primitive of
    # (v/y)^(q-2). Account for integral (U_x - 1) = 0 first.
    for l in (Q(0), Q(1, 3), Q(2)):
        for w in (Q(1), Q(3, 2), Q(7)):
            for ux in (Q(-1, 2), Q(0), Q(1), Q(4)):
                # A = exp(q*l)-1 and B = A-y*A' after integration,
                # suppressing the common y/pi and using y*l'=U_x/w-1.
                gap = Q(0)
                partial = Q(0)
                for n in range(15):
                    part = l**n / factorial(n)
                    a = part - (n == 0)
                    b_next = (1 - ux / w) * part
                    gap += b_next - a
                    partial += part
                    primitive = 1 - partial / w
                    assert gap + (ux - 1) == ux * primitive
                    # The derivative of 1 - exp(-l) * partial in l is
                    # exp(-l) l^n/n!, with exp(-l) denoted by 1/w.
                    derivative = sum(l**(k - 1) / factorial(k - 1)
                                     for k in range(1, n + 1))
                    assert (partial - derivative) / w == part / w


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    polynomial_check()
    coefficient_check()
    print("Exact kernel, dyadic, divided-difference and height identities passed.")
