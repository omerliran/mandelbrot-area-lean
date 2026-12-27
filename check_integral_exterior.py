"""Exact checks for IntegralExterior.md. Requires sympy."""
from fractions import Fraction
from sympy import symbols, Poly, Rational as R, expand, QQ, binomial


def division():
    x, a, e = symbols("x a e")
    f = a+e
    for r in range(1, 5):
        s = 2**r
        f = expand(f*f+x)
        # Divide by a^(s-2) and separate the first three powers.
        top = a**s + s*e*a**(s-1) + (binomial(s, 2)*e**2+R(s,2)*x)*a**(s-2)
        assert Poly(f-top, a).degree() <= s-3
        # Weighted degree of the remainder, for all D >= 4L+5.
        for (i,j,k), coeff in Poly(f-top, a, e, x).terms():
            if coeff == 0:
                continue
            assert i <= s-3
            assert 4*(i-s+3) + j <= 3
            assert 5*(i-s+3) + k <= 1
    print("Laurent division and order bounds for gaps through 4 OK")


def valuation(x):
    if x == 0:
        return float("inf")
    x = Fraction(x)
    def at_two(i):
        return (i & -i).bit_length()-1
    return at_two(abs(x.numerator)) - at_two(x.denominator)


def denominators():
    t = symbols("t")
    for a in [1+t/2, 1+t+3*t**2/4, 1+t**3/2-3*t**6/4,
              1+4*t-5*t**5/8+t**9/4, 1-7*t**4/2+t**6/4+t**9/8]:
        A = Poly(a, t, domain=QQ)
        B = A
        theta, j = max((Fraction(-valuation(u), k), -k)
                       for (k,), u in A.terms() if k)
        j = -j
        h = j.bit_length()
        for m in range(1, 9):
            B = B**2 + A*Poly(t**(2**m-1), t, domain=QQ)
            if m >= 7:
                k = 2**(m-h)
                assert valuation(B.nth(j*k)) == h-theta*j*k < 0
    print("Denominator growth with simple and tied maximal slopes OK")


def low():
    t = symbols("t")
    # Solve s^8 P_3(X(1/s)) = 1 modulo s^6 by triangular substitution.
    def residual(vals):
        x = Poly(1 + sum(c*t**j for j, c in enumerate(vals, 1)), t)
        u = x
        for i in range(1,4):
            u = u**2 + x*Poly(t**(2**i-1), t)
        return u
    vals = []
    for j in range(1, 6):
        vals.append(-residual(vals).nth(j)/R(8))
    assert vals == [-R(1,2), R(1,8), -R(1,4), R(15,128), 0]
    b = vals[1:]
    # At each step lower coefficients have already been fixed.
    cases = [([], [])]
    for j in range(1, 5):
        new = []
        for d, al in cases:
            P = 1-t/2+sum(v*t**k for k,v in enumerate(al, 2))
            corr = sum(v*t**k/P**k for k,v in enumerate(d, 1))
            center = b[j-1] - (corr.series(t, 0, j+1).coeff(t, j) if d else 0)
            lo = int(center)
            for integer in range(lo-2, lo+3):
                trial = al + [center-integer]
                if sum(k*x**2 for k,x in enumerate(trial,1)) < 1:
                    new.append((d+[integer], trial))
        cases = new
    assert cases == [([0,0,0,0], b)]
    print("Laurent jets and area theorem leave only identity OK")


if __name__ == "__main__":
    division()
    denominators()
    low()
