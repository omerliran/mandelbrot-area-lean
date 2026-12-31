"""Check the order k interpolation and first omitted term of SquareRule.

Use python-flint 0.9 with check_one_exterior from this directory.
All computations are over the rationals. No area approximations.
"""

from math import comb
from flint import fmpq as Q
from check_one_exterior import (
    c, centers, exact_div, mult, newton, orbit, zero
)


def weights(k):
    """The [t^j u^h] table for 1 minus the product of Q_k(t u^d)."""
    scale = sum(j*j for j in range(1, k))
    coeff = [Q(-(k-j)**2, scale) for j in range(1, k)]
    terms = {(0, 0): Q(1)}
    for d in range(1, k+1):
        prod = terms.copy()
        for (j, h), value in terms.items():
            for a, b in enumerate(coeff, 1):
                pair = j+a, h+d*a
                prod[pair] = prod.get(pair, Q(0)) + value*b
        terms = {pair: x for pair, x in prod.items() if x}
    assert terms.pop((0, 0)) == 1
    return {pair: -x for pair, x in terms.items()}


def test(p, m, k, n):
    assert m % p == 0 and n >= k >= 2
    terms = weights(k)
    x = orbit(m)
    order = k + int(n > k)
    modulus = x**order
    rn = n*(m//p)
    base, linear = mult[p][:2]
    exponent = rn*max(h for _, h in terms)
    denominator = base**exponent
    working = denominator*modulus
    working = working / working.leading_coefficient()
    precision = (x**2)*working
    z, marks = zero, [zero]
    for i in range(1, m*(n*max(j for j, _ in terms)+1)+1):
        z = (z**2+c) % precision
        if i % m == 0:
            marks.append(z)
    traces = {}
    numerator = zero
    for (j, h), weight in sorted(terms.items()):
        t = rn*h
        if t not in traces:
            traces[t] = newton(p, t)*base**(exponent-t)
        y = exact_div((marks[n*j+1]**2-marks[n*j]**2) % precision, x**2)
        numerator += weight*((traces[t]*y) % working)
    value = exact_div(numerator % working, denominator)
    assert not (value-1) % centers[p]**k
    assert not value % exact_div(modulus, centers[p]**order)
    if n > k:
        # v = -base/linear to first order on every selected chart.
        catalan = Q(comb(2*k, k), 4**k*(k+1))
        error = (value-1)*linear**k + catalan*(-base)**k
        assert not error % centers[p]**order


if __name__ == "__main__":
    for p in (1, 2, 3):
        for m in sorted({p, 2*p, 6}):
            for k in range(2, 5 if m == p else 4):
                for n in (k, k+1):
                    test(p, m, k, n)
            print(f"p={p}, M={m} passed")
