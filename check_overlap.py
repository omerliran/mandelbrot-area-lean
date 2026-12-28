"""Exact checks for FoldedMarks.md and OverlapRoots.md. Requires SymPy."""
from math import isqrt
from sympy import (I, Poly, Rational as R, cancel, conjugate, diff, expand,
                   oo, pi, resultant, simplify, sqrt, symbols)


def test_parabola():
    v, s, c, z = symbols("v s c z", real=True)
    p = (c**2 + c)**2 + c
    w = p.subs(c, -2 + v**2 + I*v)
    q = s**7-8*s**6+32*s**5-76*s**4+108*s**3-76*s**2+25
    assert expand(w*conjugate(w) - 4 - (s*q).subs(s, v**2)) == 0
    assert Poly(q, s).count_roots(0, oo) == 0
    assert expand(resultant(p-z, diff(p, c), c) +
                  256*z**3 + 368*z**2 + 104*z + 23) == 0
    assert 256*8 > 368*4 + 104*2 + 23


def test_period_three():
    x, u = symbols("x u")
    r = 2/(x-1)
    turns = [r, -1-1/r, -1/(r+1)]
    t = sum(turns)/2
    c = -t**2-t-2
    z = [t - turns[(i+1) % 3] for i in range(3)]
    for i in range(3):
        assert cancel(z[i]**2+c-z[(i+1) % 3]) == 0
    assert cancel(4*z[0]+1 - (x+8*x/(x*x-1))) == 0
    w = -x + 8*x/(x*x-1)
    assert cancel(4*t+3-w) == 0
    assert cancel(16*c+(w-1)**2+28) == 0
    assert cancel(diff(4*z[0], x)*(x**2-1)**2 - (x**4-10*x**2-7)) == 0
    a = 5-4*sqrt(2)
    assert expand(a**2-10*a-7) == 0
    assert simplify((u*(-1+8/(u-1))**2).subs(u, a) + 11+8*sqrt(2)) == 0
    assert simplify((11+8*sqrt(2)-29)/16 - (-9+4*sqrt(2))/8) == 0


def test_resultants():
    x, z, h = symbols("x z h")
    c = -2+x-x*x
    p = c
    for m in range(4):
        lifted = Poly(resultant(x**2-h*x+z+2, p, x), z)
        assert lifted.degree() == 2**(m+1) and lifted.LC() == 1
        assert expand(lifted.as_expr().subs(h, 1) - orbit(z, m)**2) == 0
        reflected = lifted.as_expr().subs(h, 2-h)
        # G_{2-h}(1-x) = G_h(x)+1-h.
        assert expand(reflected.subs(z, z+1-h) - lifted.as_expr()) == 0
        p = expand(p*p+c)


def orbit(z, m):
    p = z
    for j in range(m):
        p = p*p+z
    return p


def test_maximum():
    v = symbols("v")
    g = (1-v)**2/(1+v)**6
    f = v**4*g
    assert cancel(diff(f, v) - 4*v**3*(1-v)*(1-2*v)/(1+v)**7) == 0
    bound = f.subs(v, R(1, 4))
    assert bound == R(9, 15625)
    assert f.subs(v, R(1, 2)) == R(1, 729)
    assert max(R(1, 729*81), g.subs(v, R(1, 4))/625,
               g.subs(v, R(4, 9))/81) < bound
    assert simplify(bound/(3*pi**2/8)**2 - 64/(15625*pi**4)) == 0


def test_critical_escape():
    # Each pair (a, b) encloses [a/S, b/S]. Use floor and ceiling.
    S = 1 << 320

    def add(x, y):
        return x[0]+y[0], x[1]+y[1]

    def scale(x, n):
        return min(n*x[0], n*x[1]), max(n*x[0], n*x[1])

    def mul(x, y):
        p = [a*b for a in x for b in y]
        return min(p)//S, -((-max(p))//S)

    def root(x):
        return isqrt(x[0]*S), 1 + isqrt(x[1]*S)

    def eighth(x):
        return x[0]//8, -((-x[1])//8)

    def integer(n):
        return n*S, n*S

    u = root(integer(2))
    cr = eighth(add(integer(-9), scale(u, 4)))
    ci = eighth(root(add(integer(11), scale(u, 8))))
    x, y = cr, ci
    for step in range(40):
        xx, yy = mul(x, x), mul(y, y)
        norm = add(xx, yy)
        if step == 39:
            assert norm[0] > 4*S
        else:
            assert norm[1] < 4*S
        x, y = add(cr, add(xx, scale(yy, -1))), add(ci, scale(mul(x, y), 2))


if __name__ == "__main__":
    for check in (test_parabola, test_period_three, test_resultants,
                  test_maximum, test_critical_escape):
        check()
        print(check.__name__, "passed")
