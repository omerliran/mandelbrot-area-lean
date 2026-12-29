"""Exact finite checks for ShiftPair.md. Run with Python 3 and SymPy."""

from math import isqrt

import sympy as sp


def pair_factor_test():
    x, y, h, b = sp.symbols("x y h b", real=True)

    def squared(s):
        return (x * x + (s - b) ** 2) * (x * x + (s + b) ** 2)

    assert (
        sp.expand(
            squared(y + h)
            - squared(y - h)
            - 8 * h * y * (x * x + y * y + h * h - b * b)
        )
        == 0
    )


def newton_second(p):
    assert p.is_monic and p.degree() >= 2
    d = p.degree()
    return p.nth(d - 1) ** 2 - 2 * p.nth(d - 2)


def shifted(p, h):
    z = p.gens[0]
    return sp.Poly(p.as_expr().subs(z, z + sp.I * h), z, domain=sp.QQ_I)


def real_member(a, t, target):
    z = a.gens[0]
    h, k = sp.expand_complex((1 + sp.I * t) * a.as_expr()).as_real_imag()
    assert sp.expand(h + sp.I * k - (1 + sp.I * t) * a.as_expr()) == 0
    return sp.Poly(h - target, z, domain=sp.QQ)


def verify_wronskian(p, h):
    a, b = shifted(p, h), shifted(p, -h)
    d = p.degree()
    num = a.diff() * b.diff().diff() - b.diff() * a.diff().diff()
    # Divide by d^3 A B in the displayed determinant.
    assert num.degree() == 2 * d - 4
    assert sp.expand(num.LC() - 2 * sp.I * h * d**2 * (d - 1)) == 0


def one_phase(p):
    z = p.gens[0]
    d = p.degree()
    target = sp.Rational(3 * d + 1, 3)
    h = p + sp.Poly(target * z, z, domain=sp.QQ)
    r = h.diff()
    assert r.gcd(r.diff()).degree() == 0
    coeff = (3 * r).all_coeffs()
    assert coeff[0] % 3 == 0 and coeff[0] % 9 != 0 and coeff[-1] % 3 != 0
    assert all(a % 3 == 0 for a in coeff[:-1])
    assert -h.rem(r).nth(d - 2) / r.LC() == sp.Rational(1, 4 * d)
    if d <= 16:
        for w in (0, 1, sp.Rational(-2, 3)):
            fiber = h - target * w
            # Sum of the inverse derivative squares over F(z) = w.
            inv = sp.invert(r, fiber)
            q = target**2 * (r * inv**2).rem(fiber).nth(d - 1) / fiber.LC()
            # Partial fractions over F'(b) = 0.
            dual = target**2 * sp.invert(-fiber, r).nth(d - 2) / r.LC()
            assert q == dual
    g = h.monic()
    assert g.nth(d - 1) == d // 2
    assert g.nth(d - 2) == d * (d - 2) // 8


def main():
    pair_factor_test()
    z = sp.Symbol("z", real=True)
    init = sp.Poly(z, z, domain=sp.QQ)
    p = init
    checks = 0
    for m in range(1, 7):
        p = p * p + init
        d = 2**m
        assert p.degree() == d and p.nth(d - 1) == d // 2
        if m >= 2:
            one_phase(p)
        target = 2 ** (d // isqrt(m))
        h = sp.Rational(1, 2 ** (m // 2))
        verify_wronskian(p, h)
        a = shifted(p, h)
        doubled = shifted(p * p + init, h)
        v = sp.Poly(sp.expand_complex(a.as_expr()).as_real_imag()[1], z, domain=sp.QQ)
        base = newton_second(real_member(a, 0, target))
        for t in (1, -1, sp.Rational(2, 3)):
            q = real_member(a, t, target)
            assert newton_second(q) - base == -d * t * h + d**2 * t**2 * h**2
            assert (
                real_member(doubled, t, target**2)
                == q * q + 2 * target * q - (1 + t * t) * v * v + init - t * h
            )
            if m >= 2:
                joint = newton_second(real_member(shifted(p, 2 * h), t, target))
                joint += newton_second(p - target)
                joint -= newton_second(real_member(doubled, t, target**2))
                assert joint == -2 * d * h * h
            checks += 1
        if m <= 4:
            a = shifted(p, 4)
            for t in (0, 1, sp.Rational(-2, 3)):
                q = real_member(a, t, target)
                assert sum(mult for _, mult in q.intervals()) == d
    print("Pair, Wronskian, real roots, Eisenstein, and rational traces passed.")
    print(f"Checked {checks} exact second power differences through degree {d}.")


if __name__ == "__main__":
    main()
