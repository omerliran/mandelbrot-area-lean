"""Exact algebra and coefficient checks for RationalHankel.md and HankelPoles.md.

Run with Python 3.10 or newer, SymPy and assertions enabled.
"""

from math import prod

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def hole_test():
    """Check the two simple zeros symbolically, then exclude other early zeros."""
    x = sp.Symbol("q")
    c = [0, 1]
    u = [1]
    for k in range(1, 5):
        if k > 1:
            c.append(
                sp.cancel(
                    sum(c[j] * c[k - j] for j in range(1, k)) / (2 * (1 - x ** (k - 1)))
                )
            )
        u.append(sp.cancel(-sum(c[k - j] * x**j * u[j] for j in range(k)) / (1 - x**k)))
    b4 = sum(u[j] * u[4 - j] for j in range(5))
    assert sp.cancel(u[2] - (x - sp.Rational(1, 2)) / ((1 - x) * (1 - x**2))) == 0
    assert (
        sp.cancel(
            4 * b4 * prod(1 - x**k for k in range(1, 5))
            - x**3 * (4 * x**2 - 1) * (5 * x - 3)
        )
        == 0
    )

    modulus = 1_000_000_007

    def inv(a):
        y = pow(a, -1, modulus)
        assert a * y % modulus == 1
        return y

    q = inv(2)
    c, u, b = [0, 1], [1], [1]
    for k in range(1, 120):
        h = pow(q, k - 1, modulus)
        if k > 1:
            c.append(
                sum(c[j] * c[k - j] for j in range(1, k)) * inv(2 * (1 - h)) % modulus
            )
        v = inv(1 - q * h)
        u.append(
            -sum(c[k - j] * pow(q, j, modulus) * u[j] for j in range(k)) * v % modulus
        )
        b.append(-2 * h * sum(c[k - j] * b[j] for j in range(k)) * v % modulus)
        assert b[k] == sum(u[j] * u[k - j] for j in range(k + 1)) % modulus
    assert [k for k, y in enumerate(u) if not y] == [2]
    assert [k for k, y in enumerate(b) if not y] == [4]
    # The outer circle bound is smaller at 120. The ratio decreases thereafter.
    k = 120
    assert 2**88 * 2 ** (2 * k) * k**5 < 3 ** (2 * k)
    assert 4 * (k + 1) ** 5 < 9 * k**5
    print(
        "Simple missing nodes 2 and 4 only through index 119. Tail inequalities verified."
    )


def hankel(values, n, shift):
    return sp.Matrix(n, n, lambda i, j: values(i + j + shift))


def radial_models():
    """Test the early normalization, scalar quotient and residual norms."""
    for lam in (sp.Rational(-2, 5), sp.Rational(3, 7)):
        for d in range(1, 5):
            for m in range(1, 4):
                n = m * d

                def uniform(j, d=d, lam=lam):
                    if j % d:
                        return 0
                    return d / (1 - lam ** (j // d))

                def early(j, uniform=uniform, lam=lam, m=m, d=d):
                    return uniform(j) * (1 - lam ** (m * (j // d)))

                ratio = hankel(uniform, n, 2).det() / hankel(early, n, 2).det()
                assert ratio == prod(
                    (1 - lam ** (1 + i + j)) ** (1 - d) / (1 - lam ** (2 + i + j))
                    for i in range(m)
                    for j in range(m)
                )

                u = sp.Rational(2, 3)

                def model(j, lam=lam, u=u, m=m, d=d):
                    if j % d:
                        return 0
                    return d * u ** (-m) / (1 - u * lam ** (j // d))

                shift = hankel(model, n + 1, 0).det() / hankel(model, n, 2).det()
                assert shift == d / (1 - u) * prod(
                    ((1 - lam**j) / (1 - u * lam**j)) ** 2 for j in range(1, m + 1)
                )

        for m in range(1, 6):

            def y(j, lam=lam, m=m):
                return lam ** (-m * j) / (1 - lam**j)

            gram = hankel(y, m + 1, 1)
            lead = (-1) ** m * lam ** (m * (m + 1) // 2)
            coeff = (-lead * gram[:m, :m].inv() * gram[:m, m]).col_join(
                sp.Matrix([lead])
            )
            expected = prod(
                (1 - lam**j) / (1 - lam ** (m + j)) for j in range(1, m + 1)
            )
            assert coeff[0] == expected
            assert (coeff.T * gram * coeff)[0] == expected**2 / (1 - lam ** (2 * m + 1))
    print("Complete-level determinant identities and residual norms verified.")


def partial_levels():
    """Recover (14) by series inversion, including the mixed term."""
    lam = sp.Rational(-2, 5)
    for d in range(2, 7):
        b = [1] + [sp.Rational((-3) ** i, 2 * i + 1) for i in range(1, d)]
        for m in (1, 2):
            n = m * d
            y = sp.Symbol("Y")
            co = sp.Poly(prod(1 - lam**k * y for k in range(1, m + 1)), y)
            rows = sp.zeros(n + d, d)
            for a in range(d):
                for k in range(m + 1):
                    rows[a + k * d, a] = co.nth(k)

            def value(j, d=d, m=m):
                if j % d or j == 0:
                    return 0  # constant-constant not used
                s = j // d
                return d * lam ** (-m * s) / (1 - lam**s)

            gram = [b[h] * hankel(value, n + d, h) for h in range(d)]
            e = slice(1, n + 1)
            inv = gram[0][e, e].inv()
            pair = [rows.T * g * rows for g in gram]
            rhs = [g[e, :] * rows for g in gram]
            solution = []
            for h in range(d):
                v = rhs[h].copy()
                for j in range(1, h + 1):
                    v -= gram[j][e, e] * solution[h - j]
                solution.append(inv * v)
                for j in range(h + 1):
                    pair[h] -= rhs[j].T * solution[h - j]
                for a in range(d):
                    for k in range(d):
                        if a + k and (a + k + h) % d:
                            assert not pair[h][a, k]

            F = prod((1 - lam**j) / (1 - lam ** (m + j)) for j in range(1, m + 1))
            N = F**2 / (1 - lam ** (2 * m + 1))
            for a in range(d):
                for k in range(1, min(d, d - a + 1)):
                    h = d - a - k
                    assert pair[h][a, k] == d * N * b[h] / (1 if a else F)
    print("Incomplete levels and the constant-row coefficient verified.")


def pade_and_signs():
    """Test the negative-index conventions and reversal against direct systems."""
    a = [1]
    c = sp.Rational(3, 5)
    x = 0
    for _ in range(12):
        x = x * x + c
        a.append(a[-1] / x)

    for p in (1, 2):

        def value(j, p=p):
            return a[j] ** p if j >= 0 else 0

        for n in range(2, 6):
            H = hankel(value, n, 2 - p)
            Q = hankel(value, n + 1, -p)
            mat = Q[1:, :]
            den = [1] + list(-mat[:, :-1].inv() * mat[:, -1])[::-1]
            assert mat * sp.Matrix(den[::-1]) == sp.zeros(n, 1)
            num = sum(den[j] * value(n - p - j) for j in range(n + 1))
            assert num / den[-1] == Q.det() / H.det()
            t = sp.Symbol("s")
            J = hankel(value, n, 3 - p)
            W = H.inv() * J[:, n - 1]
            polynomial = 1 - sum(W[n - 1 - i] * t ** (i + 1) for i in range(n))
            assert sp.cancel((H - t * J).det() / H.det() - polynomial) == 0
            for k in range(n + 2 - p, 2 * n + 2 - p):
                assert (
                    sum(polynomial.coeff(t, j) * value(k - j) for j in range(n + 1))
                    == 0
                )
    print("Subdiagonal Pade and the shifted determinant checked.")


if __name__ == "__main__":
    hole_test()
    radial_models()
    partial_levels()
    pade_and_signs()
