"""Exact checks for OneFrequency.md. Run with Python 3.10+ and SymPy.

The checks exercise the finite identities, without estimating any area.
Lists of field elements are Taylor series in increasing powers.
"""

from math import factorial, isqrt

import sympy as sp
from sympy.polys.agca.extensions import MonogenicFiniteExtension

x = sp.Symbol("x")


def orbit(s):
    c = sp.Poly(x, x, domain=sp.QQ)
    z = c
    for _ in range(1, s):
        z = z * z + c
    return z


def add(p, q):
    return [a + b for a, b in zip(p, q)]


def scale(p, a):
    return [v * a for v in p]


def mul(p, q):
    n = min(len(p), len(q))
    out = [p[0] * 0] * n
    for i, a in enumerate(p[:n]):
        if a:
            for j, b in enumerate(q[: n - i]):
                if b:
                    out[i + j] += a * b
    return out


def invert(p):
    b = p[0].inverse()
    out = [b]
    for j in range(1, len(p)):
        t = b * 0
        for i in range(1, j + 1):
            t += p[i] * out[j - i]
        out.append(-b * t)
    return out


def deriv(p):
    return [j * p[j] for j in range(1, len(p))]


def first_return(c, beta, d):
    z = beta
    v = [c[0] * 0] * len(c)
    v[0] += 1
    for _ in range(d):
        v = scale(mul(z, v), 2)
        z = add(mul(z, z), c)
    return z, v


def germs(field, d, n):
    a = field.generator
    z = field.zero
    b = field.one
    dz = z
    for _ in range(d):
        dz = 2 * z * dz + 1
        b = 2 * (b if not z else b * z)
        z = z * z + a
    assert not z and b and dz
    c = [a]
    beta = [field.zero]
    # b = partial_z multiplier, dz = partial_c x_d. At a center
    # partial_z f_c^d and partial_c multiplier are zero at z=0.
    for j in range(1, n):
        c.append(field.zero)
        beta.append(field.zero)
        y, v = first_return(c, beta, d)
        beta[j] = (field.one * int(j == 1) - v[j]) * b.inverse()
        c[j] = (beta[j] - y[j]) * dz.inverse()
    y, v = first_return(c, beta, d)
    assert y == beta
    assert v == [field.zero, field.one] + [field.zero] * (n - 2)
    return c, beta, dz


def principal(field, d, m, J, terminal_input=False, ell=0):
    n = 2 * m + 5
    c, beta, dz = germs(field, d, n)
    # Read kappa/w twice by successively applying f_c^d at z=0.
    y = [field.zero] * n
    for h in range(1, m + 3):
        for _ in range(d):
            y = add(mul(y, y), c)
        delta = add(y, scale(beta, -1))
        assert not any(delta[: h + 1])
        if h == m + 1:
            k = delta[h + 1 : h + 1 + m]
        if h == m + 2:
            assert delta[h + 1 : h + 1 + m] == k
    Q = mul(deriv(c), invert(k))
    assert Q[0] * dz == field.one * (-2)
    xi, v = first_return(c, beta, d - ell)
    end, mu = first_return(c, xi, ell)
    assert (
        end == beta
        and mu[0]
        and mul(v, mu) == [field.zero, field.one] + [field.zero] * (n - 2)
    )
    # Check leading terms of the partial-return expansion at 0.
    Z = [field.zero] * n
    for _ in range(m * d - ell):
        Z = add(mul(Z, Z), c)
    delta = add(Z, scale(xi, -1))
    assert not any(delta[: m + 1])
    assert delta[m + 1 : 2 * m] == mul(k, invert(mu))[: m - 1]
    Q = mul(Q, mu)
    if terminal_input:
        h = int(d == 1)
        gamma = add(mul(xi, xi), c)
        Q = mul(Q, mul(gamma[h:], invert(c[h:])))
    P = [q if j <= J else field.zero for j, q in enumerate(Q)]
    # In the parameter c the principal part is sum A_t/(c-a)^(t+1).
    e = c[:m].copy()
    e[0] = field.zero
    p = mul(P, deriv(c))
    A = []
    for _ in range(m):
        A.append(p[m - 1])
        p = mul(p, e)
    if terminal_input and ell == 1:
        assert not A[-1] and A[-2]
    else:
        assert A[-1]
    # Keep one extra coefficient for the case of a shared center.
    T = invert(c[1 : m + 2])
    power = T
    check = [field.zero] * (m + 1)
    for t, u in enumerate(A):
        check = add(check, [field.zero] * (m - t - 1) + scale(power[: t + 2], u))
        power = mul(power, T)
    assert check[:m] == P
    return c[: m + 1], P, A, check


def centers(d):
    poly = orbit(d)
    for h in range(1, d):
        if d % h == 0:
            poly = poly.exquo(centers(h))
    return poly


def rational_power(B, gamma, n):
    """Compute the first n+1 terms of B^gamma by B p' = gamma B' p."""
    assert B[0] == 1
    p = [sp.S.One]
    for k in range(1, n + 1):
        p.append(
            sum(
                ((gamma + 1) * h - k) * B[h] * p[k - h]
                for h in range(1, min(k + 1, len(B)))
            )
            / k
        )
    return p


def exterior(s, L):
    D = 2 ** (s - 1)
    B = orbit(s).all_coeffs()
    n = D + L
    assert n < 2 * D - 1
    # C=t Psi(1/t). Apply inversion to x_s(c)^(1/D) at infinity.
    C = [sp.S.One, -sp.S.Half]
    for j in range(1, n):
        C.append(-rational_power(B, sp.Rational(j, D), j + 1)[j + 1] / j)
    # Verify the inverse substitution through n, independently.
    powers = [[sp.S.One] + [sp.S.Zero] * n]
    for _ in range(n):
        powers.append(mul(C, powers[-1]))

    def at_psi(coeffs, k):
        deg = len(coeffs) - 1
        return sum(b * powers[deg - h][k - h] for h, b in enumerate(coeffs[: k + 1]))

    assert all(at_psi(B, k) == int(k == 0) for k in range(n + 1))
    F = {}
    for i in range(D - 1, n + 1):
        F[i] = rational_power(B, sp.Rational(i, D), i)
        factor = rational_power(B, sp.Rational(i - D, D), i)
        assert F[i] == mul(B + [sp.S.Zero] * n, factor)
        assert all(at_psi(F[i], k) == int(k == 0) for k in range(i + 1))
    return C, F


def compare(d, m, J, C, F):
    field = MonogenicFiniteExtension(centers(d))
    g, P, A, _ = principal(field, d, m, J)
    denom = [field.one * v for v in C]
    denom[1] -= field.generator
    U = [field.zero] + invert(denom[:-1])
    power = U
    r = [field.zero] * len(C)
    for a in A:
        r = add(r, scale(power, a))
        power = mul(power, U)
    for i, coeffs in F.items():
        # Differentiate F_i(g(w)) after substitution.
        value = [field.zero] * (m + 1)
        for coeff in coeffs:
            value = mul(value, g)
            value[0] += field.one * coeff
        assert r[i] * i == mul(P, deriv(value))[-1]
    return len(F)


def power_sums(coeffs, n):
    """Newton sums through order n at most the degree, leading coefficient first."""
    degree = len(coeffs) - 1
    assert n <= degree
    inv = coeffs[0].inverse()
    sums = [(inv * coeffs[0]) * degree]
    for j in range(1, n + 1):
        v = j * coeffs[j]
        for i in range(1, j):
            v += coeffs[i] * sums[j - i]
        sums.append(-v * inv)
    return sums


def terminal(d, s, J):
    m = (s + d - 1) // d
    ell = m * d - s
    field = MonogenicFiniteExtension(centers(d))
    g, _, A, check = principal(field, d, m, J, terminal_input=True, ell=ell)
    c, beta, _ = germs(field, d, m + 3)
    xi, _ = first_return(c, beta, d - ell)
    gamma = add(mul(xi, xi), c)
    numerator = add(mul(c, deriv(xi)), scale(mul(xi, deriv(c)), -sp.S.Half))
    # w U(xi) is regular even over the shared center.
    if not gamma[0]:
        assert gamma[1]
        wU = mul(numerator, invert(gamma[1:]))
    else:
        wU = [field.zero] + mul(numerator, invert(gamma))
    # Compute positive and reciprocal power sums of the translated
    # roots of x_(s+1)(c)/c. Here z=c-a, a the formal center.
    D = 2 ** (s - 1)
    linear = [field.generator, field.one] + [field.zero] * (2 * D - 1)
    X = linear
    for _ in range(1, s):
        X = add(mul(X, X), linear)
    T0 = add(mul(X, X), linear)
    # Divide by z+a starting with the leading term.
    for j in range(2 * D, 0, -1):
        T0[j - 1] -= field.generator * T0[j]
    assert not T0[0]
    T0 = T0[1:]
    # Omit this one center in the individual residue identity.
    if ell == 1:
        assert not T0[0] and T0[1]
        T0 = T0[1:]
    pos = power_sums(T0[::-1], D + 5)
    neg = power_sums(T0, m)
    S = {j: v for j, v in enumerate(pos)}
    S.update({-j: v for j, v in enumerate(neg)})
    # For six holomorphic tests compare the actual root sum with
    # the residues computed in the multiplier chart.
    f = scale(X, sp.S.Half)
    w = mul(wU, check)
    for k in range(6):
        assert not any(f[D + k + 1 :])
        total = field.zero
        for t, u in enumerate(A):
            for i, coeff in enumerate(f[: D + k + 1]):
                total += u * coeff * S[i - t - 1]
        assert total == w[m], (d, k, total, w[m])
        f = mul(f, linear)
        w = mul(w, g)


def main():
    n = 3
    s = factorial(n)
    D = 2 ** (s - 1)
    L = isqrt(D * D // s)
    C, F = exterior(s, L)
    print(f"Checked inverse and Faber substitutions through degree {D + L}.")
    for J in (n * n, 1):
        for d in range(1, n + 1):
            count = compare(d, s // d, J, C, F)
            print(
                f"d={d}, J={J}, {count} matching coefficients over the exact center algebra."
            )

    assert centers(7) == orbit(7).exquo(orbit(1))
    assert centers(7).is_sqf
    for d in range(1, n + 1):
        terminal(d, s, n * n)
        print(
            f"d={d}, six holomorphic tests matched the nonzero period-seven root trace."
        )

    for d, j in ((2, 7), (3, 7), (3, 8)):
        terminal(d, j, n * n)
        print(f"d={d}, orbit length {j}, all six partial-return tests passed.")


if __name__ == "__main__":
    main()
