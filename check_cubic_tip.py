"""Exact normalizations of CubicTip.md. Requires sympy."""
from sympy import symbols, pi, Rational as R, simplify, gamma, zeta, sqrt
from fractions import Fraction


def check():
    q, s = symbols("q s", positive=True)  # s = 2^(-j)
    C = 3*pi**2 / 8
    u = C*q**2*s**2
    d, A = pi*q*s/2, sqrt(2/(3*u))/s
    width = u*s
    assert simplify(s*A/2 - 1/(3*d)) == 0
    assert simplify(d / A - width) == 0
    length = simplify(d*width/u**2)
    assert simplify(length * (pi*q/4) - R(1,3)) == 0
    weight = simplify(4/(3*pi*d**2*u**2) * pi*width**2/4)
    assert simplify(weight - s**2/(3*d**2)) == 0
    assert simplify(weight - 1/(2*C*q**2)) == 0

    def moment(p):
        return simplify(2*gamma(R(p+3, 2)) / (sqrt(pi)*gamma(R(p+4, 2))))

    def total(p):
        scaled = simplify(weight*length**p * moment(p)*q**(p+2))
        assert q not in scaled.free_symbols
        return simplify(scaled * (1-R(1, 2**(p+2))) * zeta(p+2))

    assert moment(0) == 1 and moment(2) == R(3,4)
    assert simplify(weight*length**2*moment(2) - 1/(4*C**2*q**4)) == 0
    assert total(0) == R(1,6)
    assert total(2) == R(1,54)
    print("Slit constants, first and cubic weights, beta and zeta normalizations OK")

    derivative = 1
    orbit = -2
    for m in range(1, 13):
        derivative = 2*orbit*derivative + 1
        orbit = orbit**2 - 2
        D = 2**m
        assert Fraction(derivative, D) + Fraction(2*D, 3) == -Fraction(1, 3*D)
    print("Tip Chebyshev moment subtraction through D=4096 OK")


if __name__ == "__main__":
    check()
