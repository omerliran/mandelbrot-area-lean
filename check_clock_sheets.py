"""Exact local tests for ClockSheets, ClockRadial and CycleBlocks.

Python 3.10+, python-flint 0.9.0. Coefficients are computed at all centers
of an exact period together, using the quotient by their monic polynomial.
"""

from flint import fmpq as Q
from flint import fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("Please enable assertions.")

X = Poly([0, 1])
zero, one = Poly([]), Poly([1])


def orbit(n):
    """Compute the ordinary polynomials in c independently of any center."""
    p, d, q = X, one, [one]
    for j in range(n):
        d = d * (2 * p)
        q = [a * (2 * p) for a in q] + [one]
        p = p * p + X
    assert d == q[0] and sum(q) == p.derivative()
    assert X * sum(a * (2**i) for i, a in enumerate(q)) == p * 2**n
    return p, q


def centers(pmax):
    result = {}
    for p in range(1, pmax + 1):
        h = orbit(p - 1)[0]
        for j in range(1, p):
            if p % j == 0:
                h, rem = divmod(h, result[j])
                assert not rem
        assert h.gcd(h.derivative()) == 1
        result[p] = h
    return result


class Jets:
    """Taylor polynomials in x=c-b with coefficients in Q[b]/(modulus)."""

    def __init__(self, modulus):
        self.modulus = modulus

    def inv(self, a):
        d, u, _ = a.xgcd(self.modulus)
        assert d == 1
        return u % self.modulus

    def product(self, a, b, count):
        out = [zero for _ in range(count)]
        for i, u in enumerate(a[:count]):
            if u:
                for j, v in enumerate(b[: count - i]):
                    if v:
                        out[i + j] = out[i + j] + u * v
        return [v % self.modulus for v in out]

    def reciprocal(self, a):
        u = self.inv(a[0])
        b = [u]
        for i in range(1, len(a)):
            b.append(
                (-u * sum(b[i - j] * a[j] for j in range(1, i + 1))) % self.modulus
            )
        return b

    def compose(self, a, b):
        y = [zero] * len(b)
        for u in a[::-1]:
            y = self.product(y, b, len(b))
            y[0] = (y[0] + u) % self.modulus
        return y

    def translate(self, f, count):
        a = []
        for j in range(count):
            a.append(f % self.modulus)
            f = f.derivative() / (j + 1)
        return a

    def cycle(self, p, m):
        """Return the actual multiplier jet and the partial products on the cycle."""
        count = m + 1
        c = self.translate(X, count)
        z = c[:]
        for _ in range(m + 1):
            e = [[one] + [zero] * m]
            y = z[:]
            for i in range(p):
                e.append(self.product(e[-1], [2 * v for v in y], count))
                y = [a + b for a, b in zip(self.product(y, y, count), c)]
            if y == z:
                break
            z = y
        else:
            raise AssertionError("Cycle lift did not converge")
        assert not e[-1][0] and e[-1][1]
        return e

    def reverse(self, a):
        assert not a[0]
        inv = self.inv(a[1])
        y = [zero, inv] + [zero] * (len(a) - 2)
        for i in range(2, len(a)):
            y[i] = (-inv * self.compose(a, y)[i]) % self.modulus
        assert self.compose(a, y) == [zero, one] + [zero] * (len(a) - 2)
        return y

    def local_factor(self, q, m, n):
        """Lift the monic degree-m cluster from t=0 via polynomial division."""
        full = self.translate(q[0], m * (n + 1))
        assert not any(full[:m])
        companions = [full[m:]]
        inverse = self.reciprocal(companions[0][:m])
        local = [[zero] * m + [one]]

        for j in range(1, n + 1):
            count = m * (n + 1 - j)
            f = self.translate(q[j], count)
            for i in range(1, j):
                mixed = self.product(local[i], companions[j - i], count)
                f = [a - b for a, b in zip(f, mixed)]
            local.append(self.product(f, inverse, m) + [zero])
            correction = self.product(local[j], companions[0], count)
            diff = [(a - b) % self.modulus for a, b in zip(f, correction)]
            assert not any(diff[:m])
            companions.append(diff[m:])
        return [[row[m - i] for row in local] for i in range(m + 1)]

    def check_cluster(self, p, q):
        n = len(q) - 1
        m = n // p
        coeff = self.local_factor(q, m, n)
        e = self.cycle(p, m)
        inverse = self.reverse(e[-1])
        power = [one] + [zero] * m
        sums = [None]
        for j in range(1, n + 2):
            power = self.product(power, inverse, m + 1)
            s = [-j * u for u in coeff[j]] if j <= m else [zero] * (n + 1)
            for i in range(1, min(m, j - 1) + 1):
                term = self.product(coeff[i], sums[j - i], n + 1)
                s = [a - b for a, b in zip(s, term)]
            s = [u % self.modulus for u in s]
            assert s == [-power[k // p] if k % p == 0 else zero for k in range(n + 1)]
            sums.append(s)
        self.check_tail(n, p, e, q)

    def check_tail(self, n, p, e, q):
        """Verify (4),(6),(8) near the center with the common block removed."""
        m, rest = divmod(n, p)
        count = m + 1
        lam = e[-1]

        def mult(a, b):
            return self.product(a, b, count)

        suffix = one
        z = orbit(m * p)[0]
        for _ in range(rest):
            suffix = suffix * 2 * z
            z = z * z + X
        s = self.reciprocal(self.translate(suffix, count))
        units = [self.reciprocal(a) for a in e[:-1]]

        for t in (Q(1), Q(2, 3), Q(-3, 4)):
            q_t = sum(a * t**i for i, a in enumerate(q))
            raw = mult(s, self.translate(q_t, count))
            z = [a / (t**p) for a in lam]
            lhs = [(a - b) / (t ** (m * p)) for a, b in zip(raw, mult(raw, z))]
            rhs = [zero] * count
            for i, u in enumerate(units):
                term = u if i <= rest else mult(z, u)
                rhs = [a + (t**i) * b for a, b in zip(rhs, term)]
            assert lhs == rhs


def cusp():
    v = X
    a = (1 - v) ** 2 * (1 - 2 * v + 2 * v**2)
    b = (1 - 2 * v) * (1 - 2 * v + 4 * v**2 - 4 * v**3 + 2 * v**4)
    assert b - a == v**2 * (1 - 6 * v + 8 * v**2 - 4 * v**3)

    def second(v, d):
        return 2 * v * v * d / (1 - 2 * v + 2 * v * v)

    assert second(Q(1, 4), 1) == Q(1, 5)
    assert second(Q(3, 16), 2) == Q(18, 89)
    assert Q(36, 89) - Q(1, 5) - Q(1, 8) < Q(1, 5)


if __name__ == "__main__":
    cusp()
    cs = centers(5)
    for depth in (5, 6, 7, 8):
        _, q = orbit(depth)
        for p, h in cs.items():
            Jets(h).check_cluster(p, q)
    print(
        "Exact cluster moments, cycle lifts, reversed sums and cusp identities verified."
    )
