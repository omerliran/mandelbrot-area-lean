"""Exact tests for FirstMoment.md. Requires python-flint."""

from itertools import pairwise
from math import factorial

from flint import fmpz_mpoly_ctx, fmpz_poly

ctx = fmpz_mpoly_ctx.get(("y", "x"))
y, x = ctx.gens()


def mul(p, q):
    a, b = p
    c, d = q
    return a * c - b * d, a * d + b * c


def equations(n, den):
    # X=(z+w+i(z-w))/2 gives z=x+(1+i)y, w=x+(1-i)y.
    z = (x + y, y)
    q = (ctx.constant(1), ctx.constant(0))
    f = (ctx.constant(0), ctx.constant(0))
    a = (ctx.constant(2**n * den), ctx.constant(0))
    for j in range(1, n + 1):
        v, w = mul(f, f)
        f = (v + z[0], w + z[1])
        a = mul(a, f)
        v, w = mul(q, z)
        q = (v + factorial(n) // factorial(n - j), w)
    v, w = mul(a, q)
    return (v - q[0], w + q[1]), q


def eliminate(g, h):
    d = g.resultant(h, 0)
    assert d.degrees()[0] == 0
    out = fmpz_poly()
    for (j, k), a in d.to_dict().items():
        assert j == 0
        out[k] = a
    return out // out.content()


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
    d = 2**n - 1
    a, q = equations(n, (n + 1) ** 4)
    large, bad = eliminate(*a), eliminate(*q)
    assert (large.degree(), bad.degree()) == ((d + n) ** 2, n**2)
    P, r = divmod(large, bad)
    assert not r and P.degree() == d * (d + 2 * n)
    count = real_count(P)
    assert count == d
    print(f"n={n}, degree={P.degree()}, simple real roots={count}", flush=True)


if __name__ == "__main__":
    for n in [1, 2, 3, 4, 5]:
        check(n)
