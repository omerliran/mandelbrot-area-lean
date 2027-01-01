"""Exact checks for TangentMap.md and TangentCapacity.md. Python standard library."""

from fractions import Fraction as F
from math import comb, factorial


def check_estimates():
    # 3 < pi < 22/7. Compare squares for positive square roots.
    pi_upper = F(22, 7)
    for width, s in [(F(55, 64), F(95, 64)), (F(31, 64), F(51, 64))]:
        bound = (1 / width + 1 / s) / (128 * s)
        q = bound / (1 - bound)
        area = 2 * width * s
        assert 0 < bound < F(1, 2)
        if width == F(55, 64):
            assert q < F(1, 100)
            assert area * pi_upper * q**2 < F(1, 32**2)
            assert pi_upper / 8 + F(1, 10) < F(1, 2)
            assert (F(10, 32) / F(99, 100))**2 < F(3, 25)
            assert F(6, 5) * pi_upper / 11 < F(1, 2)
            assert 2 * F(4, 5) * 3 / 11 > F(2, 5)
            assert pi_upper**2 / 11 < 1
            assert pi_upper**4 / 176 * (F(5, 2) + F(6, 5) * F(5, 2)**2) / 5 < 2
        else:
            assert q < F(1, 29)
            radius = F(1, 2) - pi_upper / 8
            assert area * (q / ((1 - q) * radius))**2 < F(1, 9)
            assert 1 - (pi_upper**2 / 6)**2 / 6 > F(1, 2)


class Poly:
    """Rational polynomial in pi^2 (empty index) and formal zeta tuples."""

    def __init__(self, terms):
        self.terms = {key: F(value) for key, value in terms.items() if value}

    @staticmethod
    def lift(value):
        return value if isinstance(value, Poly) else Poly({(): value})

    def __add__(self, other):
        data = self.terms.copy()
        for key, value in Poly.lift(other).terms.items():
            data[key] = data.get(key, 0) + value
        return Poly(data)

    __radd__ = __add__

    def __mul__(self, other):
        data = {}
        for left, a in self.terms.items():
            for right, b in Poly.lift(other).terms.items():
                key = tuple(sorted(left + right))
                data[key] = data.get(key, 0) + a * b
        return Poly(data)

    __rmul__ = __mul__

    def __truediv__(self, number):
        return self * (1 / F(number))

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __eq__(self, other):
        return self.terms == Poly.lift(other).terms

    def __pow__(self, n):
        assert n >= 0
        value = Poly.lift(1)
        for _ in range(n):
            value *= self
        return value

    def nested(self):
        return Poly({key: value for key, value in self.terms.items()
                     if any(len(word) > 1 for word in key)})


PI2 = Poly({((),): 1})


def zeta(*word):
    assert word and min(word) >= 2
    if word == (2,):
        return PI2 / 6
    if word == (4,):
        return PI2**2 / 90
    return Poly({(word,): 1})


def product(a, b):
    assert len(a) == len(b)
    return [sum(a[j] * b[n-j] for j in range(n+1)) for n in range(len(a))]


def unit_quotient(num, den):
    assert den[0] == 1 and len(den) == len(num)
    out = []
    for n, value in enumerate(num):
        out.append(value - sum(den[j] * out[n-j] for j in range(1, n+1)))
    return out


def sine_quotient(num, scale, y):
    """num / (y sinc(e sqrt(scale) y)) as a truncated e-series."""
    power = list(y)
    square = product(y, y)
    den = list(y)
    for j in range(1, (len(y) + 1) // 2):
        power = product(power, square)
        factor = (-scale)**j / factorial(2*j+1)
        for n in range(2*j, len(y)):
            den[n] += factor * power[n-2*j]
    return unit_quotient(num, den)


def wall(order):
    # y = 2 (1 - sqrt(1 - e/(1+e/4))) / e
    y = [F(1)]
    for n in range(1, order+1):
        y.append(F(-1, 4)**n + sum(y[j] * y[n-1-j] for j in range(n))/4)
    return sine_quotient([F(1)] + [F(0)] * order, PI2 / 16, y)


def taylor(poles, n, ell):
    if n == 0:
        return int(ell == 1)
    if ell <= 0 or ell % 2 == 0:
        return 0
    total = Poly.lift(0)
    for (m, b, word), coeff in poles[n].items():
        paired = F(2 * (-1)**m * comb(m+ell-1, ell), 2**(m+ell))
        total += paired * coeff * zeta(m+ell+b, *word)
    return total


def pole_rows(a):
    """Each (m,b,word) represents pole order m and k^-b times a strict sum below k."""
    order = len(a) - 1
    powers = [[F(1)] + [F(0)] * order]
    tail = [F(0)] + a[1:]
    for _ in range(order//2):
        powers.append(product(powers[-1], tail))
    poles = [{}, {}]
    for n in range(2, order+1):
        row = {}

        def add(m, b, word, value):
            if value != 0:
                key = (m, b, word)
                row[key] = row.get(key, 0) + value

        for j in range(2, n+1):
            sign = (-1)**j
            for q in range(1, j//2+1):
                d = Poly.lift(powers[q][j]) / factorial(q)
                if d == 0:
                    continue
                for ell in range(q, j):
                    factor = factorial(ell) // factorial(ell-q)
                    add(j-ell, 0, (), sign * d * factor * taylor(poles, n-j, ell))
                for (old, b, word), coeff in poles[n-j].items():
                    derivative = (-1)**q * factorial(old+q-1) // factorial(old-1)
                    for m in range(1, old+q+1):
                        index = old+q-m
                        binomial = (-1)**index * comb(j-q+index-1, index)
                        exponent = j+old-m
                        value = coeff * d * derivative * binomial / 2**exponent
                        add(m, b+exponent, word, -value)
                        if sign == -1:
                            assert exponent >= 2
                            add(m, 0, (b+exponent, *word), -2*value)
        poles.append({k: v for k, v in row.items() if v != 0})
    return poles


def capacity_series(poles):
    length = len(poles)
    derivative = [Poly.lift(0)] * length
    ratio = derivative.copy()
    for n in range(length):
        for d in range(0, length-n, 2):
            term = taylor(poles, n, d+1) * (PI2 / 16)**(d//2)
            derivative[n+d] += (d+1)*term
            ratio[n+d] += term
    return sine_quotient(derivative, PI2**2 / 16, ratio)


def check_coefficients():
    a = wall(8)
    assert a[:4] == [1, 0, (PI2 - 6) / 96, F(-1, 64)]
    p = pole_rows(a)
    assert p[2] == {(1, 0, ()): a[2]}
    assert p[3] == {(2, 0, ()): -a[3]}
    c = capacity_series(p)
    x2 = PI2 / 16
    assert c[:4] == [1, 0, PI2*x2 / 6, 0]
    assert c[4] == PI2**2 * (7*x2**2 - 11*a[2]*x2) / 360
    assert c[5] == x2 * (3*zeta(5) + PI2*zeta(3)) / 384
    z6 = 3*zeta(2, 4) + 4*zeta(3, 3) + 3*zeta(4, 2)
    z8 = 3*zeta(4, 4) + 8*zeta(5, 3) + 10*zeta(6, 2)
    assert c[8].nested() == x2*a[3]**2 * (PI2*z6/24 + z8/16)
    assert x2*a[3]**2/4 == PI2 / 2**18


if __name__ == "__main__":
    check_estimates()
    check_coefficients()
    print("Verified strip bounds, initial coefficients and nested terms at order eight.")
