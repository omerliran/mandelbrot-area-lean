"""Exact checks of the critical-orbit filter. Requires python-flint 0.9.

All centers at a chosen period are treated at once in Q[b]/(center equation).
We lift the marked equation and the multiplier equation independently of
any assertions about Koenigs maps or their logarithmic coefficients.
"""
from math import comb
from flint import fmpq as Q, fmpq_poly as Poly

b = Poly([0, 1])


def center_equation(p):
    eq = {}
    orbit = Poly(0)
    for i in range(1, p + 1):
        orbit = orbit**2 + b
        h = orbit
        for d in range(1, i):
            if i % d == 0:
                h, remainder = divmod(h, eq[d])
                assert not remainder
        eq[i] = h
    return eq[p]


def check(p, largest):
    modulus = center_equation(p)

    def inv(a):
        gcd, x, _ = a.xgcd(modulus)
        assert gcd == 1
        return x % modulus

    def coefficient(x, y, n):
        return sum((x[j] * y[n-j] for j in range(n + 1)), Poly(0)) % modulus

    def orbit(z, c):
        n = len(c)
        lam = [Poly(1)] + [Poly(0)] * (n - 1)
        for _ in range(p):
            lam = [2 * coefficient(lam, z, j) for j in range(n)]
            z = [coefficient(z, z, j) + c[j] for j in range(n)]
        return z, lam

    # F(z,c)=f_c^p(z) at z=0 and a formal exact center b.
    # F_z=0, F_c=t, multiplier gradient in (z,c) is (2d,0).
    x, t, d = Poly(0), Poly(0), Poly(1)
    for i in range(p):
        if i:
            d = (d * 2 * x) % modulus
        t = (2 * x * t + 1) % modulus
        x = (x*x + b) % modulus
    assert x == 0
    ideriv, it = inv(2 * d), inv(t)

    # Need the coefficient at k after a total possible backward
    # shift of k^2 + 2(1+...+k-1) + k. Each X_j has one zero.
    n = 2 * largest**2 + largest + 2
    z, c = [Poly(0)], [b % modulus]
    for j in range(1, n):
        z.append(Poly(0))
        c.append(Poly(0))
        value, lam = orbit(z, c)
        z[j] = (ideriv * (int(j == 1) - lam[j])) % modulus
        c[j] = (it * (z[j] - value[j])) % modulus
    value, lam = orbit(z, c)
    assert value == z and lam[1] == 1 and not any(lam[2:])
    assert not lam[0]

    x = [Poly(0)] * n
    logs = {}
    for j in range(1, 3 * largest + 1):
        x, _ = orbit(x, c)
        assert x[0] == 0 and x[1] == ideriv
        # y = m * d log(X_j/m) / dm, from y * (X_j/m) = m * (X_j/m)'.
        y = [Poly(0)]
        for i in range(1, n - 1):
            y.append(Poly(0))
            y[i] = ((i * x[i+1] - coefficient(y, x[1:], i)) * inv(x[1])) % modulus
        logs[j] = y

    for k in range(1, largest + 1):
        # Multiply out (1-E)(1-m^(-k)E) times the repeated factors.
        terms = {(0, 0): 1}
        for d in [0, k] + list(range(1, k))*2:
            for (clock, back), scale in list(terms.items()):
                key = (clock + 1, back + d)
                terms[key] = terms.get(key, 0) - scale
        assert max(back for _, back in terms) == k*k
        offset = k*k
        raw = {}
        for i in range(-2 * offset, k + 1):
            total = Poly(0)
            for (clock, back), scale in terms.items():
                index = i + offset + back
                if index >= 0:
                    total += 2 * scale * logs[k+clock][index]
            raw[i] = total
            if i < 0:
                assert total == 0, (p, k, i, total)
        # Reciprocal of W_k through order k. Its last entry is
        # excluded from the filter and used for the predicted defect.
        v = [1] + [0] * k
        for d in list(range(1, k+1)) + list(range(1, k)):
            for j in range(d, k+1):
                v[j] += v[j-d]
        out = [sum((raw[i-j] * v[j] for j in range(min(i+1, k))), Poly(0))
               for i in range(k+1)]
        assert out[0] == 1 and not any(out[1:k]), (p, k, out)
        defect = k + v[k] + Q(comb(2*k, k), 2 * 4**k)
        assert out[k] == -defect, (p, k, out[k], -defect)
    print(f"Period {p} ({modulus.degree()} centers), k=1 to {largest} passed")


if __name__ == "__main__":
    for period, size in [(1, 6), (2, 5), (3, 4), (4, 3)]:
        check(period, size)
