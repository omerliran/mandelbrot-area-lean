"""Exact sample identities for CycleTest.md, using SymPy."""
from sympy import Rational as Q, Poly, symbols, ZZ, integrate, log

c, z, w, r = symbols("c z w r")


def f(x):
    return x**2+c


def orbit(x, steps):
    values = [Poly(x, z, c, domain=ZZ)]
    for _ in range(steps):
        values.append(f(values[-1]).as_poly(z, c))
    return values


def portrait_test():
    it = orbit(z, 5)
    dyn = {}
    for j in range(1, 5):
        p = it[j]-it[0]
        for i in range(1, j):
            if j % i == 0:
                p = p.exquo(dyn[i])
        dyn[j] = p
        assert p.LC() == 1
        h = Poly(1, z, c, domain=ZZ)
        for i in range(1, j+1):
            if j % i == 0:
                h *= dyn[i].compose(it[1]).exquo(dyn[i])
        assert h == it[j]+it[0]
        u = p
        for q in range(1, 6-j):
            v = p.compose(it[q])
            d = v.exquo(u)
            assert d.degree(z) == 2**(q-1)*p.degree(z)
            assert d.compose(it[2])*d.compose(it[1])*u.compose(it[1]) == v.compose(it[2])
            u = v


def cycle_test():
    it = orbit(z, 5)
    for p in range(1, 5):
        mod = it[p]-it[0]
        # H=(z-c) f(z) (f(z)+z), U=z (f(z)-z)/(z-c).
        num = it[0]*(it[1]-it[0])
        den = it[0]-c
        h = den*it[1]*(it[1]+it[0])
        assert h*num*den.compose(it[1]) == it[0]**3*num.compose(it[1])*den
        lhs = rhs = Poly(1, z, c, domain=ZZ)
        for i in range(p):
            lhs = (lhs*h.compose(it[i])).rem(mod)
            rhs = (rhs*it[i]**3).rem(mod)
        # On exact periods > 1 the factor (f(z)-z) is invertible.
        if p > 1:
            assert (lhs-rhs).rem(mod.exquo(it[1]-it[0])).is_zero


def chart_test():
    def weighted(cmap, j):
        squared = sum(k*k*h*h*r**(2*k-2)
                      for (k,), h in Poly(cmap, w).terms() if k)
        return integrate(2*r*log(r)*squared/j, (r, 0, 1))
    one = w/2-w**2/4
    two = -1+w/4
    assert (f(w/2)-w/2).subs(c, one).expand() == 0
    assert (4*(c+1)).subs(c, two) == w
    i1, i2 = weighted(one, 1), weighted(two, 2)
    assert (i1, i2, i2-i1) == (-Q(5, 32), -Q(1, 64), Q(9, 64))


if __name__ == "__main__":
    portrait_test()
    cycle_test()
    chart_test()
    print("Portrait, transfer, periodic product and chart tests passed.")
