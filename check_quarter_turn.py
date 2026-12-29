"""Exact algebra checks for QuarterTurn.md. Requires Python 3 and SymPy."""

import sympy as sp

c, z, w, t = sp.symbols("c z w t")


def trace(poly, element):
    """Trace of multiplication by element modulo monic poly in z."""
    return sum((element * z**j).rem(poly).nth(j) for j in range(poly.degree()))


def compare_leading_powers(n, q1, qi, qm):
    # Newton identities via the difference of the monic polynomials.
    p = sp.Poly(qi*qm - q1**2, c)
    base = sp.Poly(q1**2, c)
    assert p.degree() == base.degree() - 2*n
    moment = -n*p.LC()/base.LC()
    assert moment == sp.Rational(2*n, 3)*(2*(-1)**n/sp.Integer(4)**n + 1/sp.Integer(8)**n)


def check_iterate(n, f):
    fixed = f - z
    v = sp.diff(f, z)
    degree = n * 2**(n - 1)
    q = sp.resultant(fixed, v - w, z)
    poly = sp.Poly(q, c)
    assert poly.degree() == degree and abs(poly.LC()) == 4**degree
    q1, qi, qm = [sp.expand(q.subs(w, a)) for a in [1, sp.I, -sp.I]]
    assert sp.expand(q1 - (-1)**(n == 1) * sp.discriminant(fixed, z)) == 0
    assert sp.expand(qi * qm - sp.resultant(fixed, v**2 + 1, z)) == 0
    assert sp.expand(sp.diff(q, w).subs(w, 1)) == 0

    compare_leading_powers(n, q1, qi, qm)

    # Exact inverse trace in the fixed algebra over Q(c). Compare with
    # the logarithmic derivative of the resultant in the multiplier.
    fixed_poly = sp.Poly(fixed, z, domain=sp.QQ.frac_field(c))
    dv = fixed_poly.diff() + 1
    if n <= 3:
        cube = sp.cancel(-sp.diff(q, w, 3).subs(w, 1)/(2*q1))
        inv = fixed_poly.diff().invert(fixed_poly)
        assert sp.cancel(trace(fixed_poly, (inv**3).rem(fixed_poly)) - cube) == 0

    if n > 2:
        return
    for b in [3, 4]:
        denominator = (1 - dv**b).rem(fixed_poly)
        value = trace(fixed_poly, denominator.invert(fixed_poly))
        cyclic = sp.Poly(w**b - 1, w, domain=sp.QQ.frac_field(c))
        q_poly = sp.Poly(q, w, domain=cyclic.domain)
        # The constant term modulo w^b - 1 extracts the root average.
        mean = (w * q_poly.diff() * q_poly.invert(cyclic)).rem(cyclic).nth(0)
        assert sp.cancel(value - mean) == 0

    bases = sp.roots(q1, c)
    assert sum(bases.values()) == degree
    signed = sum(sp.conjugate(a)*sp.residue(cube, c, a) for a in bases)
    assert signed == (0 if n == 1 else sp.Rational(3, 32))
    u = sp.symbols("u", real=True)
    if n == 1:
        roots = [u / 2 - u**2 / 4]
    else:
        roots = [u / 2 - u**2 / 4, -u / 2 - u**2 / 4] + [u**2 / 4 - 1] * 2
    assert sp.expand(q.subs(w, u**n) - poly.LC()*sp.prod(c - r for r in roots)) == 0
    # On |u|=1 inversion gives the conjugate.
    moment = sp.expand(sum(r*r.subs(u, 1/u) for r in roots))
    at_i = moment.subs(u, sp.I if n == 1 else (1+sp.I)/sp.sqrt(2))
    assert sp.simplify((at_i - moment.subs(u, 1))/2) == sp.Rational(1, 8 if n == 1 else 2)


def main():
    error = (sp.log(1+t**2)/2 - sp.log(1-t)) - t/(1-t)
    assert sp.series(error, t, 0, 4).removeO() == -2*t**3/3
    f = z
    for n in range(1, 5):
        f = sp.expand(f**2 + c)
        check_iterate(n, f)
    print("Resultants and moments n=1..4, cubic trace n=1..3, residues and quadrature n=1..2 passed.")


if __name__ == "__main__":
    main()
