"""Exact stress tests for the two critical-orbit constructions (python-flint 0.9).

These checks concern polynomial identities only. No area approximations.
"""

from functools import cache
from itertools import combinations
from math import comb

from flint import fmpq as Q, fmpq_poly as Poly


c = Poly([0, 1])
one = Poly(1)
zero = Poly(0)
centers = {1: c, 2: c + 1, 3: c**3 + 2*c**2 + c + 1}
# Coefficients of the monic polynomial of multipliers at period p,
# in order from the constant term to the leading term.
mult = {1: [4*c, Poly(-2), one],
        2: [-4*(c+1), one],
        3: [64*centers[3], -8*(c+2), one]}


def exact_div(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


@cache
def orbit(n):
    return zero if n == 0 else orbit(n-1)**2 + c


@cache
def newton(p, t):
    """Constant term to power t times sum of inverse t-th powers."""
    assert t > 0
    f = mult[p]
    r = zero
    for i in range(1, min(t + 1, len(f))):
        sub = Poly(t) if t == i else newton(p, t - i)
        r -= f[i] * f[0]**(i-1) * sub
    return r


def gamma(h):
    return Q(comb(2*h, h), 4**h)


@cache
def selector(p, h, n):
    exponent = n*h*(h+1)//2
    base = mult[p][0]
    numerator = zero
    for j in range(1, h+1):
        i = n*j
        y = exact_div(orbit(p*(i+1)) - orbit(p*i), orbit(p))
        for chosen in combinations(range(1, h+1), j):
            t = n * sum(chosen)
            numerator += (-1)**(j-1)*y*newton(p, t)*base**(exponent-t)
    z = exact_div(numerator, base**exponent)
    assert z.degree() <= orbit(p*(n*h+1)).degree()
    assert (1 << (p*exponent)) % int(z.denom()) == 0
    assert z % centers[p] == Poly(1 - gamma(h))
    if p > 1:
        assert not z % centers[1]
    return z


def accelerated(p, k, n, tau):
    # Polynomial arithmetic modulo z^(k+1), reusing c as the dummy z.
    modulus = c**(k+1)
    series = sum(((tau*c)**j for j in range(k+1)), zero)
    xi = (1 - (1-c)**2*series) % modulus
    geom = sum((c**j for j in range(k+1)), zero)
    wt = [0] * (k+2)
    for j in range(1, k+1):
        geom = (geom * xi) % modulus
        wt[j] = geom[k] / (1 - gamma(k)*tau**k)
    z = sum(((wt[h]-wt[h+1])*selector(p, h, n)
             for h in range(1, k+1)), zero)
    assert z % centers[p] == one
    return z


@cache
def center(n):
    a = orbit(n)
    for d in range(1, n):
        if n % d == 0:
            a = exact_div(a, center(d))
    return a


def cross_period(p, k):
    """Independently factor the finite denominator of CriticalFilter (12)."""
    from math import gcd
    # Coefficients of the shift operator as polynomials in y=1/m.
    powers = [0, k] + [j for j in range(1, k) for _ in range(2)]
    ds, v = [one], one
    for d in powers:
        ds = [a - c**d * b for a, b in zip(ds+[zero], [zero]+ds)]
        if d:
            v = (v * sum((c**(d*j) for j in range(k)), zero)) % (c**k)
    rev = Poly([v[i] for i in reversed(range(k))])
    weights = [2*c**(k*k-k+1)*rev*d for d in ds]
    ex = 2*k*k
    base = mult[p][0]
    nums = [sum((w[t]*newton(p, t)*base**(ex-t)
                 for t in range(1, ex+1)), zero) for w in weights]
    assert not sum(nums, zero)
    # Sum rational functions with no prior cancellation assumption.
    a, b = zero, one
    for j, num in enumerate(nums, k):
        x = orbit(p*j)
        a, b = a*x + b*num*x.derivative(), b*x
    b *= base**ex
    g = a.gcd(b)
    a, b = exact_div(a, g), exact_div(b, g)
    assert 2*(b.degree()-a.degree()-1) >= p*(k*k-k+1)
    assert b.gcd(b.derivative()) == 1
    # Partial fractions predicted from grouped reciprocal powers.
    # Multiplication by b/center(d) avoids any root ordering.
    residual = a
    for d in range(1, 3*p*k+1):
        e = center(d)
        r = d // gcd(d, p)
        if d == p:
            tau = one
        elif 2 <= r <= 3*k and any(j % r == 0 for j in range(k, 3*k+1)):
            g, inv, _ = (base**ex).xgcd(e)
            assert g == 1
            tau = sum((w for j, w in enumerate(nums, k) if j % r == 0), zero)
            tau = (tau * inv) % e
        else:
            assert b.gcd(e) == 1
            continue
        # tau may vanish at some roots, so compare reduced fractions.
        s = (tau * e.derivative()) % e
        r = s.gcd(e)
        residual -= exact_div(s, r) * exact_div(b, exact_div(e, r))
    assert not residual



def block_jet(p, m, k, n, ell):
    """Reconstruct the whole selector modulo x_m^J by truncated division."""
    assert m % p == 0
    length = 2*ell + 2
    j_order = (k + length//2)//length
    assert n >= j_order >= 1
    b = (1 - c)*Poly([gamma(i) for i in range(ell+1)])
    xi = 1-b**2
    geom = Poly([1]*(k+1))
    w = [0]*(k+2)
    for h in range(1, k+1):
        geom = (geom * xi) % (c**(k+1))
        w[h] = geom[k]
    x = orbit(m)
    modulus = x**j_order
    base = mult[p][0]
    rn = n*(m//p)
    exponent = rn*k*(k+1)//2
    denominator = base**exponent
    working = denominator * modulus
    z, marks = zero, [zero]
    for i in range(1, m*(n*k+1)+1):
        z = (z**2+c) % (x*working)
        if i % m == 0:
            marks.append(z)
    numerator = zero
    for h in range(1, k+1):
        if w[h] == w[h+1]:
            continue
        for j in range(1, h+1):
            y = exact_div(marks[n*j+1]-marks[n*j], x)
            for chosen in combinations(range(1, h+1), j):
                t = rn*sum(chosen)
                a = newton(p, t)*base**(exponent-t)
                numerator += (-1)**(j-1)*(w[h]-w[h+1])*((a*y) % working)
    result = exact_div(numerator % working, denominator)
    old = centers[p]**j_order
    assert not (result-1) % old
    # Includes period six when m=6, without computing its multiplier equation.
    assert not result % exact_div(modulus, old)


if __name__ == "__main__":
    for p in [1, 2, 3]:
        assert centers[p] == center(p)
        for n in range(1, 4):
            for k in range(1, 6):
                if p*(n*k+1) <= 11:
                    for tau in [Q(1, 3), Q(7, 8)]:
                        accelerated(p, k, n, tau)
        for k in range(1, 1 + 4//p):
            cross_period(p, k)
        print(f"period {p}: selectors, center values, partial fractions passed")
        for m in (p, 2*p, 6):
            block_jet(p, m, 6, 2, 1)
            block_jet(p, m, 5, 3, 0)
        print(f"period {p}: higher derivatives at all block centers passed")
