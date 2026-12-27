"""Symbolic checks of the normalizations in TipLattice.md. Requires sympy."""
from fractions import Fraction as F
from sympy import (Poly, symbols, pi, Rational as R, diff, chebyshevt, exp,
                   integrate, oo, simplify, sqrt, gamma, log)


def return_coefficients():
    b, z = symbols("b z")
    # Work as polynomials in the center before specializing it to a root.
    P = Poly(b, b)
    J = Poly(1, b)
    formal = Poly(b + z**2, z, b)
    for n in range(1, 7):
        J = 2 * P * J
        P = P**2 + Poly(b, b)
        formal = formal**2 + Poly(b, z, b)
        assert Poly(formal.as_expr().coeff(z, 0), b) == P
        assert Poly(formal.as_expr().coeff(z, 2), b) == J
        delta = 1/(P.diff().as_expr()*J.as_expr())
        assert simplify(delta*diff(formal.as_expr().subs(z, 0), b)*J.as_expr()) == 1
    y = symbols("y")
    orbit = y
    for r in range(1, 8):
        orbit = (orbit**2 - 2).expand()
        assert (orbit - 2*chebyshevt(2**r, y/2)).expand() == 0
        if r >= 2:
            assert orbit.coeff(y, 0) == 2
            assert orbit.coeff(y, 2) == -(2**(r-1))**2
    print("Return derivatives through p=7 and terminal cosines through degree 128 OK")


def lattice():
    x, q = symbols("x q", real=True, positive=True)
    # Derivative of the radial mean. Test all modes together.
    N, l, s = symbols("N l s", positive=True)
    h = s + log(x*x + q*q)/(2*N)
    for m in [1, -l]:
        B = lambda u: exp(2*m*u)
        A = lambda u: m*B(u)
        assert simplify(N*diff(B(h), q) - 2*q*A(h)/(x*x+q*q)) == 0
    # Direct lattice integration for z=-2j, also the mass at z=0.
    for j in range(7):
        z = -2*j
        kernel = (x**2+q**2)**(-j) * q / (pi*(x**2+q**2))
        mass = integrate(2*kernel, (x, 0, oo))
        integrated = integrate(mass, (q, 1, 2))
        exact = ((R(2)**(1+z)-1)/(1+z) *
                 gamma(R(1-z, 2))/(sqrt(pi)*gamma(1-R(z, 2))))
        assert simplify(integrated - exact) == 0
    print("Angular weights and gamma factors at z=0,-2,...,-12 OK")


def margins():
    # Exponents in base two per n. Polynomial factors are kept separately.
    cap, rate, N = F(25,16), F(3,2), F(1,64)
    assert cap / 2 < F(4,5)
    return_size = -2 + cap + 4*N
    assert return_size == -F(3,8)
    assert return_size + cap - rate == -F(5,16)
    assert F(1,2) + 3*(cap-2) < -F(5,16)
    assert N + cap - rate - F(1,4) == -F(11,64)
    assert N + rate - cap < -F(1,32)
    assert -F(1,32) < -N
    print("Exponential error margins OK")


if __name__ == "__main__":
    return_coefficients()
    lattice()
    margins()
