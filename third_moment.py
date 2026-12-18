"""Two independent numerical evaluations of the normalized period-three area.

The main evaluation performs the coefficient arithmetic exactly in a cubic
field. Truncation and final real evaluation are numerical. The second
evaluation uses a boundary integral and ordinary double precision.
"""

from cmath import exp
from decimal import Decimal, localcontext
from fractions import Fraction
from math import fsum, pi, sqrt
from typing import NamedTuple


class Element(NamedTuple):
    """Represent u + v*a + w*a^2 with a^3 + 2 a^2 + 3 a + 1 = 0."""

    u: Fraction
    v: Fraction
    w: Fraction

    def __add__(self, other):
        return Element(self.u + other.u, self.v + other.v, self.w + other.w)

    def __mul__(self, other):
        x, y, z = self
        u, v, w = other
        cubic, quartic = y*w + z*v, z*w
        return Element(x*u - cubic + 2*quartic,
                       x*v + y*u - 3*cubic + 5*quartic,
                       x*w + y*v + z*u - 2*cubic + quartic)

    def trace(self):
        return 3*self.u - 2*self.v - 2*self.w

    def at(self, a):
        u, v, w = (Decimal(t.numerator) / Decimal(t.denominator) for t in self)
        return u + a*(v + a*w)


ZERO = Element(0, 0, 0)
INV = Element(Fraction(18, 23), Fraction(17, 23), Fraction(10, 23))


def moment_terms(order):
    """Return n times the sum of the three absolute coefficient squares.

    Solve P(a+t) = -lambda/8, with P(a) = 0, recursively in lambda.
    The parameter map is c = -(a+t)^2 - (a+t) - 2.
    """
    assert Element(3, 4, 3) * INV == (1, 0, 0)
    t, square = [ZERO], [ZERO]
    for n in range(1, order + 1):
        square.append(sum((t[i]*t[n-i] for i in range(1, n)), ZERO))
        cube = sum((square[i]*t[n-i] for i in range(2, n)), ZERO)
        forcing = Element(Fraction(1, 8), 0, 0) if n == 1 else ZERO
        t.append(Element(-1, 0, 0) * INV * (forcing + Element(2, 3, 0)*square[n] + cube))
        b = Element(-1, -2, 0)*t[n] + Element(-1, 0, 0)*square[n]
        assert b.trace() == 0
        # If the three conjugates are x, y, conjugate(y), then their
        # sum is zero and x^2 + 2|y|^2 = 3*x^2 - Tr(b^2).
        sq = b*b
        yield Element(3*n, 0, 0)*sq + Element(-n*sq.trace(), 0, 0)


def root():
    """Real zero of P. Decimal precision is chosen by the caller."""
    a = Decimal("-0.5")
    for _ in range(12):
        a -= (((a+2)*a+3)*a+1) / ((3*a+4)*a+3)
    return a


def moments(order):
    """Normalized Taylor area at two truncation orders."""
    with localcontext() as ctx:
        ctx.prec = 95
        a = root()
        terms = list(moment_terms(order))
        return [sum(terms[:n], ZERO).at(a) for n in (order // 2, order)]


def boundary(samples):
    """Green's formula using all three inverse branches at each sample."""
    a = float(root())
    x = (-2-a)/2
    y = sqrt(-1/a - x*x)
    values = []
    for j in range(samples):
        lam = exp(2j*pi*j/samples)
        roots = []
        for z in [a, complex(x, y), complex(x, -y)]:
            for _ in range(10):
                z -= ((((z+2)*z+3)*z+1) + lam/8) / ((3*z+4)*z+3)
            assert abs((((z+2)*z+3)*z+1) + lam/8) < 1e-13
            assert all(abs(z-s) > 0.1 for s in roots)
            roots.append(z)
            c = -z*z-z-2
            dc = (2*z+1)/(8*((3*z+4)*z+3))
            values.append((c.conjugate()*lam*dc).real)
    return fsum(values) / samples


if __name__ == "__main__":
    lo, hi = moments(48)
    print("Taylor sums at orders 24 and 48", lo, hi, sep="\n")
    assert abs(hi - lo) < Decimal("1e-37")
    for samples in (128, 512):
        check = boundary(samples)
        print("Boundary integral", samples, check)
        assert abs(check - float(hi)) < 1e-15
    print("Area divided by pi", hi)
    print("Area", pi*float(hi))
