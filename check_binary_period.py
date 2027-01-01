"""Rational checks for BinaryPeriod. Run with python3 -B check_binary_period.py."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, factorial

from check_jump_modes import valuation, weight
from check_laplace_step import inverse, successor


@dataclass(frozen=True)
class Quadratic:
    """Q(sqrt(-7)), including the place where (-3+sqrt(-7))/8 is odd."""
    a: Q
    b: Q = Q(0)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Quadratic) else Quadratic(Q(x))

    def __add__(self, other):
        y = self.lift(other)
        return Quadratic(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Quadratic(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        y = self.lift(other)
        return Quadratic(self.a*y.a - 7*self.b*y.b, self.a*y.b + self.b*y.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = self.lift(other)
        norm = y.a**2 + 7*y.b**2
        return self * Quadratic(y.a/norm, -y.b/norm)

    def __rtruediv__(self, other):
        return self.lift(other) / self

    def __pow__(self, j):
        assert j >= 0
        v = ONE
        for _ in range(j):
            v *= self
        return v

    def v(self):
        """Lift the square root starting at 11 modulo 16 until resolved."""
        if self.b == 0:
            return valuation(self.a) if self.a else float("inf")
        x, m = 11, 16
        vb = valuation(self.b)
        while True:
            y = self.a + self.b*x
            if y and valuation(y) < vb + (m.bit_length()-1):
                return valuation(y)
            if (x*x + 7) % (4*m):
                x += m
            m *= 2
            assert (x*x + 7) % (2*m) == 0

ZERO, ONE = Quadratic(Q(0)), Quadratic(Q(1))
ROOT = Quadratic(Q(0), Q(1))
U = (-3+ROOT)/8
LAM = (1+3*ROOT)/32
B = (3+ROOT)/8


def choose(x, k):
    value = Q(1)
    for i in range(k):
        value *= (x - i) / (i + 1)
    return value


def check_labels():
    """Full finite odd labels, including the contributions with even index."""
    h = [1, 0]
    for _ in range(6):
        h = successor(h)
    t, r = [0], [Q(1)]
    samples = [ONE]
    for n in range(1, 9):
        q = 2*n-1
        b = inverse(h, q)
        c = Q(comb(2*n, n)**2, 4*q)
        t.append(4*16**q*weight(h, q))
        r.append(-q*b*(-16)**n/comb(2*n, n))
        z = t[n] - c*r[n]**2
        assert not z or valuation(z) >= 2*n+1
        assert valuation(t[n]) == 2*bin(n).count("1")-2
        if n % 2 == 0:
            assert valuation(t[n]-t[n//2]) == valuation(t[n])+valuation(n)
        samples.append(U**(2*n) * (t[n]/c))
    assert r[4] == Q(-987, 5)
    assert (t[1], t[3]) == (9, 105620)
    return samples


def test_periods(length):
    """Coefficients of x^j E^(j) in K,E at x=lambda."""
    assert 16*LAM*U**2 == ONE
    assert B**2 == LAM and -(1-B)**2/(4*B) == LAM
    assert 1-LAM == -16*LAM**2
    assert U.v() == 0 and (U-1).v() >= 3 and LAM.v() == -4
    a, b = [ZERO, -ONE/2], [ONE, ONE/2]
    for j in range(length-1):
        for row in (a, b):
            row.append((-(j+1-(2*j+1)*LAM)*row[j+1]
                        + LAM*(j*j-Q(1,4))*row[j])/(1-LAM))
    # Independent power series in v with x=lambda*(1+v), using (10).
    for col, k0, e0 in ((a, ONE, ZERO), (b, ZERO, ONE)):
        k, e, div = k0, e0, ZERO
        for j in range(length+1):
            assert e*factorial(j) == col[j]
            div = (e + LAM*div)/(1-LAM)
            k, e = ((div/2-(j+Q(1,2))*k)/(j+1),
                    ((e-k)/2-j*e)/(j+1))
            assert b[j].v() == -j
            assert (a[j]/b[j]-j).v() >= 1
    return a, b


def difference(x, j):
    return sum((-1)**(j-i)*comb(j, i)*x[i] for i in range(j+1))


def cutoff(n, m):
    """Coefficient of z^n in (1-z)^(m/3-1)."""
    return (-1)**n * choose(Q(m, 3)-1, n)


def check_reduction(samples, a, b):
    for n in range(1, len(samples)):
        coeff = []
        for j in range(n+1):
            delta = difference(samples, j)
            if j:
                assert delta.v() == 3 + valuation(j)
            coeff.append(delta * sum((-1)**i * comb(j, i) * cutoff(n, i)
                                     for i in range(j+1)) / factorial(j))
        # Check directly against binomial averaging at integer samples.
        for k in range(n+4):
            left = sum(coeff[j]*factorial(j)*comb(k, j) for j in range(n+1))
            right = sum(comb(k, m)*samples[m] * sum(
                (-1)**i*comb(m, i)*cutoff(n, k-m+i) for i in range(m+1))
                        for m in range(min(n,k)+1))
            assert left == right
            if k and k < len(samples):
                bound = valuation(n+1)+valuation(k)-2*(k.bit_length()-1)
                assert (left-samples[k]).v() >= bound

        aa = sum(d*a[j] for j, d in enumerate(coeff))
        bb = sum(d*b[j] for j, d in enumerate(coeff))
        jj = 3*n+1
        factor = bb/b[jj]
        assert bb-factor*b[jj] == ZERO
        if n >= 4:
            expected = 3-n-valuation(factorial(n-1))
            assert bb.v() == expected
            assert (aa-factor*a[jj]).v() == expected
            assert factor.v() >= n+4


def check_weights():
    # Integrate the finite geometric expansion for g_m, keeping log(2)
    # as a symbol. Compare the coefficient recurrence for H.
    h, alternating = Q(0), Q(0)
    for m in range(1, 50):
        h += Q(2*(m-1), (m-1)**2-Q(1,4)) - Q(2, m)
        alternating += Q(1,2*m-1)-Q(1,2*m)
        assert h == 4*alternating-2-Q(2,2*m-1)
    # Endpoint in the logarithmic continuation test.
    endpoint = 1 - 1/(1-LAM)**3
    assert endpoint.a**2+7*endpoint.b**2 == Q(47,64)**2


def check_controls():
    # Test the double zeros at y = ±1 and ±i from the two repeated factors
    # (5v-1) and (3v+1) in v = y^2/(4+y^2).
    p = [1, -4, -26, 60, 225]
    for v in (Q(1, 5), -Q(1, 3)):
        assert sum(c*v**i for i, c in enumerate(p)) == 0
        assert sum(i*c*v**(i-1) for i, c in enumerate(p) if i) == 0
    h = len(p)-1
    k = 6
    for start in (3, 5, 9):
        common = 1
        for j in range(1, h+1):
            common *= 3-2*start-2*j
        coeff = [common*a*choose(Q(1,2), start)/choose(Q(1,2), start+j)
                 for j, a in enumerate(p)]
        assert all(c.denominator == 1 for c in coeff)
        for n in range(1, start+h+9):
            f = (-1)**(n+1)*Q(comb(2*n-2, n-1), n*2**(4*n-1))
            g = sum(c*comb(n, start+j) for j, c in enumerate(coeff))
            # Expand P(v)G_start(y) directly at zero.
            right = sum(common*a*choose(Q(1,2), start) *
                        choose(Q(1,2)-start-j, n-start-j)/4**n
                        for j, a in enumerate(p) if n >= start+j)
            assert f*g == right
            shift = 2**(k+valuation(factorial(start+h)))*g
            assert shift == 0 or valuation(shift) >= k+valuation(n)
            if n < start:
                assert shift == 0
            if n == start:
                assert shift != 0


def check_denominators(samples):
    """Test (30) and the determinant estimates at the other prime."""
    def star(t):
        return Quadratic(t.a, -t.b)
    powers = [8, 16, 31, 32, 63, 64]
    a, b = test_periods(3*max(powers)+1)
    xi = (LAM-1)/LAM
    assert star(xi).v() == 4
    for n in powers:
        jj = 3*n+1
        r = a[jj]/b[jj]
        k = (n+1).bit_length()-1
        m = 5 if n == 2**k else k+4
        for j in range(n+1):
            val = star((a[j]-r*b[j])*xi**j/factorial(j)).v()
            if j == n:
                assert val == m
            else:
                assert val+8*(n-j) > m
        # At n=8 use the actual coefficients. For larger n, to test the
        # proof that valuations alone suffice, keep Z_1=8 and use R=1,
        # Z_j=0 for j>1 in (2) throughout this model list.
        seq = samples if n == 8 else [U**(2*i)*(9 if i == 1 else 1)
                                      for i in range(n+1)]
        values = [cutoff(n,i) for i in range(n+1)]
        projected = ZERO
        for j in range(n+1):
            projected += difference(seq,j)*values[0]*(a[j]-r*b[j])/factorial(j)
            values = [x-y for x,y in zip(values,values[1:])]
        real = (projected/B).a
        assert valuation(real) == m-1-8*n
        if n == 2**k:
            delta = (a[n]-r*b[n])*xi**n/factorial(n)
            assert (real*2**(8*n-4) - star(delta/(32*B))).v() >= k+2


def main():
    samples = check_labels()
    rows = test_periods(3*len(samples)+1)
    check_reduction(samples, *rows)
    check_denominators(samples)
    check_weights()
    check_controls()
    print("Label, field, period reduction, projection and control checks passed.")


if __name__ == "__main__":
    main()
