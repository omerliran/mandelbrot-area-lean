"""Exact checks for CyclicGamma.md and CyclicBeta.md, using python-flint 0.9.0."""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod

from flint import fmpq_poly as Poly
from flint import fmpz_mat

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def indices(n, degree):
    """All ordered weak compositions."""
    if n == 1:
        yield (degree,)
        return
    for i in range(degree + 1):
        for rest in indices(n - 1, degree - i):
            yield (i, *rest)


def rising(x, k):
    return prod(x + j for j in range(k))


def check_parameters(n, cutoff):
    """Compute x_i from the cyclic quadratics before taking fractional powers."""
    D = 2**n
    d = D - 1
    b = [F(2 ** (n - 1 - j), d) for j in range(n)]
    zero = (0,) * n
    terms = [k for m in range(cutoff + 1) for k in indices(n, m)]
    splits = {
        k: [
            (j, tuple(x - y for x, y in zip(k, j)))
            for j in product(*(range(x + 1) for x in k))
        ]
        for k in terms
    }
    x = [{zero: F(1)} for _ in range(n)]
    for k in terms[1:]:
        e = [
            int(k[i] == 1 and sum(k) == 1)
            + sum(x[i][u] * x[i][v] for u, v in splits[k] if u != zero and v != zero)
            for i in range(n)
        ]
        for i in range(n):
            x[i][k] = -sum(b[j] * e[(i + j) % n] for j in range(n))
        assert all(x[(i + 1) % n][k] == 2 * x[i][k] + e[i] for i in range(n))

    def multiply(f, g):
        return {k: sum(f[u] * g[v] for u, v in pairs) for k, pairs in splits.items()}

    def power(f, r):
        # Use f (Euler derivative of g) = r g (Euler derivative of f).
        assert f[zero] == 1
        g = {zero: F(1)}
        for k in terms[1:]:
            g[k] = sum(
                ((r + 1) * F(sum(u), sum(k)) - 1) * f[u] * g[v]
                for u, v in splits[k]
                if u != zero
            )
        return g

    vd = x[0]
    for f in x[1:]:
        vd = multiply(vd, f)
    index = power({k: (D * vd[k] - int(k == zero)) / d for k in terms}, -1)
    weights = {
        k: [sum(k[(i - 1 - j) % n] * b[j] for j in range(n)) for i in range(n)]
        for k in terms
    }

    def coefficient(k, shifts):
        return prod(
            rising(1 + a + s, m) / F(factorial(m))
            for a, s, m in zip(weights[k], shifts, k)
        )

    for r in (F(-3, 2), F(-1), F(0), F(2, 3), F(1)):
        direct = multiply(index, power(vd, -r))
        for k in terms:
            assert direct[k] == coefficient(k, [r] * n)
    for i in range(n):
        for t in (F(1), F(3, 5)):
            direct = power(x[i], -t)
            shifts = [t * b[(j - i) % n] for j in range(n)]
            for k in terms:
                assert direct[k] == t / (2 * d * weights[k][i] + t) * coefficient(
                    k, shifts
                )
    print(
        f"n={n} independent parameters: {len(terms)} multi-indices, degree <= {cutoff}"
    )


def loops(n, h):
    """Integer path counts for (12) and the point insertion (13)."""
    p = [1] + [0] * h
    q = [1] + [0] * h
    point = [F(0)] * (h + 1)
    for start in range(1, h + 1):
        paths = {(start, start): (1, 1)}
        for step in range(1, n):
            extended = {}
            for (i, cost), (u, v) in paths.items():
                for j in range((i + 1) // 2, h - cost - (n - 1 - step) + 1):
                    key = j, cost + j
                    a, b = extended.get(key, (0, 0))
                    extended[key] = (
                        a + u * comb(2 * j, i),
                        b + v * comb(2 * j + 1, i + 1),
                    )
            paths = extended
        for (i, cost), (u, v) in paths.items():
            p[cost] += u * comb(2 * start, i)
            q[cost] += v * comb(2 * start + 1, i + 1)
            point[cost] += u * F(comb(2 * start - 1, i), 2 * start - 1)
    assert all(x.denominator == 1 for x in point)
    assert all(2**n * a >= b for a, b in zip(p, q))
    return Poly(p), Poly(q), Poly([int(x) for x in point])


def divide(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def check_autonomous(maximum):
    """Compare the entire rational n K_n by clearing critical denominators."""
    c, one = Poly([0, 1]), Poly([1])
    z = Poly()
    centers = [one]
    d = [one]
    logarithm = [Poly()]
    for n in range(1, maximum + 1):
        z = z**2 + c
        divisors = [p for p in range(1, n) if n % p == 0]
        centers.append(divide(z, prod((centers[p] for p in divisors), start=one)))
        d.append(2 * d[-1] * z)
        den = prod(centers[p] ** (n // p) for p in [*divisors, n])
        h = den.degree()
        # Independently expand t S'/S, clearing d_n.
        logarithm.append(
            n * one
            - sum(logarithm[k] * divide(d[n], d[k] * d[n - k]) for k in range(1, n))
        )
        assert divide(d[n], d[n].gcd(logarithm[n])).degree() == h
        deg = max(h, 12)
        p, q, point = loops(n, deg)
        # g = c/z_* = 1-z_* from the Catalan expansion.
        g = Poly([1] + [-(comb(2 * j, j) // (j + 1)) for j in range(deg)])
        assert (z * (g + point) - c) % c ** (deg + 2) == 0
        assert (p * (one - (2 * (one - g)) ** n) - one) % c ** (deg + 1) == 0
        num = divide(den, c**n) * (g**n + c**n * (2**n * p - q)) % c**h
        assert num * d[n] == 2**n * den * logarithm[n]
        print(
            f"n={n} autonomous loops: point coefficients through {deg - 1}, full rational identity with denominator degree {h}"
        )


def check_beta(n):
    """Check change of variables on the zero-sum lattice and both Mellin shifts."""

    def shift(a):
        return [2 * y - x for x, y in zip(a, a[1:] + a[:1])]

    def balance(a):
        return a + [-sum(a)]

    basis = [balance([int(j == i) for j in range(n - 1)]) for i in range(n - 1)]
    assert abs(fmpz_mat([shift(v)[:-1] for v in basis]).det()) == 2**n - 1
    rho = F(3, 4 * n)
    assert F(1, n) - rho > 0 and F(2, n) - rho + F(1, 2) < 1
    for v in basis:
        for sign in [-1, 1]:
            a = [F(1, n) + F(sign * m, 2) for m in v]
            s = shift(a)
            assert sum(s) == 1
            assert 2**n * prod((x - rho) / (x + t - rho) for x, t in zip(a, s)) == prod(
                (x - rho) / (x - rho / 2) for x in a
            )
    assert sum(
        F((-1) ** j * comb(3, j), 1) / (rho + j) for j in range(4)
    ) == 6 / rising(rho, 4)


if __name__ == "__main__":
    for n in range(1, 6):
        check_parameters(n, 6)
    check_autonomous(7)
    for n in range(3, 21):
        check_beta(n)
    print("Cyclic beta checks passed for n=3,...,20.")
