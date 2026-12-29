"""Exact real-root checks for the two-cycle trace. Requires python-flint."""

from itertools import pairwise

from flint import fmpz_mpoly_ctx, fmpz_poly


def cycle_polynomial(n, shifted):
    # s=z+w and y=z²+w²+8s+7, so zw=(s²+8s+7−y)/2.
    ring = fmpz_mpoly_ctx.get(("s", "y"))
    s, y = ring.gens()
    prod2 = s**2 + 8 * s + 7 - y
    # Z_j(z)=(a z+b)/den modulo z²−s z+zw.
    a = ring.constant(0)
    b = ring.constant(0)
    den = 1
    for _ in range(n):
        a, b, den = (
            2 * (s * a**2 + 2 * a * b + den**2),
            2 * b**2 - prod2 * a**2,
            2 * den**2,
        )
    k = 4 ** (n - 1)
    p = a.resultant(b + k * den * (s + 8 if shifted else 8), 0)
    out = fmpz_poly()
    for (j, i), c in p.to_dict().items():
        assert j == 0
        out[i] = c
    out = out // out.content()
    assert abs(out.leading_coefficient()) == 1
    return out if out.leading_coefficient() > 0 else -out


def changes(p):
    signs = [int(a > 0) for a in p if a]
    return sum(i != j for i, j in pairwise(signs))


def positive_count(p):
    # Descartes with exact integer subdivision, (0,1) and (1,infinity).
    total = 0
    x = fmpz_poly([1, 1])
    work = [p]
    while work:
        f = work.pop()
        n = changes(f)
        if n <= 1:
            total += n
            continue
        g = f(x)
        total += int(g[0] == 0)
        work.extend([g, fmpz_poly(list(f)[::-1])(x)])
    return total


def real_count(p):
    assert p.gcd(p.derivative()).degree() == 0
    return int(p[0] == 0) + positive_count(p) + positive_count(p(fmpz_poly([0, -1])))


def check(n):
    d = 2 ** (n - 1)
    m = d // 2
    deg = d * (d - 1) // 2
    poly, base = (cycle_polynomial(n, b) for b in (True, False))
    for p in (poly, base):
        assert p.degree() == deg and p[deg - 1] == 0
        assert real_count(p) == m
    # Newton identities translate the first difference in power sums
    # into the first difference in coefficients of the monic polynomials.
    delta = poly - base
    assert delta.degree() == deg - m
    assert delta.leading_coefficient() == -(d**2) * ((2**m - d) * (7 * d - 8) + d)
    print(f"n={n}, degree={deg}, simple real roots={m}, first difference={m}", flush=True)


if __name__ == "__main__":
    for n in [4, 5, 6]:
        check(n)
