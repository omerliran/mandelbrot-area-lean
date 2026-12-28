"""Exact resultant and real-root checks for Shear.md. Requires python-flint."""
from flint import fmpz_poly, fmpz_mpoly_ctx

ctx = fmpz_mpoly_ctx.get(("r", "u"))
r, u = ctx.gens()


def parts(m, A, T):
    # With omega = i, Cayley coordinate y = (1-iu)/(1+iu),
    # put z = -A + r(1+iu) in (1+iu) P(z) - iT(1-iu).
    x, b = r-A, r*u
    v, w = x, b
    for _ in range(m):
        v, w = v*v-w*w+x, 2*v*w+b
    return v-u*w-T*u, w+u*v-T


def eliminate(g, h):
    d = g.resultant(h, 0)
    assert d.degrees()[0] == 0
    out = fmpz_poly()
    for (j, k), a in d.to_dict().items():
        assert j == 0
        out[k] = a
    return out


def changes(p):
    signs = [int(a > 0) for a in p if a]
    return sum(i != j for i, j in zip(signs, signs[1:]))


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
    return (int(p[0] == 0) + positive_count(p)
            + positive_count(p(fmpz_poly([0, -1]))))


def check(m, size, scale):
    D = 2**m
    A, T = D**size, scale*D**3
    g, h = parts(m, A, T)
    C = eliminate(g, h)
    assert C.degree() == D**2+2*D
    assert C % fmpz_poly([1, 0, 1]) == fmpz_poly([2**(D*D+D)*T**D])
    n = real_count(C)
    print("D", D, "A", A, "scale", scale, "degree", C.degree(), "real", n, flush=True)
    v = -A
    for _ in range(m):
        v = v*v-A
    assert n == D+2*int(abs(v) < T)


if __name__ == "__main__":
    for m in (1, 2, 3, 4):
        for size, scale in [(2, 1), (2, 2), (1, 1)]:
            check(m, size, scale)
