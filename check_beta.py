"""Check Beta (8), (9), (12), (13) in exact rational time layers.

Requires python-flint.  The identities are checked at finite degrees only.
"""

from flint import fmpq as Q, fmpq_poly as P

ONE = P([1])
T = P([0, 1])


def product(a, b):
    return [sum(a[j] * b[k-j] for j in range(k+1)) for k in range(len(a))]


def power(a, exponent):
    # f = a^exponent, a f' = exponent a' f, differentiating in x.
    assert a[0] == 1
    out = [a[0]]
    for k in range(1, len(a)):
        term = sum(((exponent+1)*j-k) * a[j] * out[k-j] for j in range(1, k+1))
        out.append(term / k)
    return out


def family(n):
    # F(t)^2 = F(x t^2) - x t^2 C, C = F(1), x = 1/W.
    f = [ONE]
    for k in range(1, n+1):
        known = sum(f[j][k-j] * T**(2*(k-j)) for j in range(k))
        known -= f[k-1](1) * T**2
        f.append((known - sum(f[j]*f[k-j] for j in range(1, k))) / 2)
    c = [P([p(1)]) for p in f]
    a = [p - T*q for p, q in zip(f, c)]
    j = [p // (1-T) for p in a]
    assert all((1-T)*u == p for p, u in zip(a, j))
    return f, c, a, j, [p-T*p.derivative() for p in f]


def moments(k, first, total):
    result = [Q(1)]
    for j in range(k):
        result.append(result[-1] * (first+j)/(total+j))
    return result


def weights(nodes, mu):
    # Exact integration of the Lagrange basis.
    poly = ONE
    for x in nodes:
        poly *= T-x
    result = []
    for x in nodes:
        p = poly // (T-x)
        result.append(sum(a*b for a, b in zip(p, mu))/p(x))
    assert sum(result) == 1
    return result


def at(data, t):
    return [[f(t) for f in row] for row in data]


def interaction(u, v, alpha):
    _, _, a, j, ap = u
    _, _, b, k, bp = v
    t, s = 1-a[0], 1-b[0]
    num = [(m-n)/(s-t) for m, n in zip(product(a, bp), product(b, ap))]
    den = [(s*m-t*n)/(s-t) for m, n in zip(a, b)]
    return product(product(num, power(den, -1)),
                   product(power(j, -alpha), power(k, alpha-1)))

def check_bilinear(n, alpha):
    data = family(n)
    left = [Q(j, 2*n+2) for j in range(2*n+1)]
    right = [-Q(j+1, 2*n+2) for j in range(2*n+1)]
    values = [[interaction(at(data, t), at(data, s), alpha) for s in right]
              for t in left]
    unit = [1] + [0]*n
    for lam in (alpha, Q(-2, 9), Q(3, 13), alpha+1):
        wt = weights(left, moments(2*n, alpha-lam, 1-lam))
        ws = weights(right, moments(2*n, 1-alpha+lam, 1+lam))
        assert [sum(a*b*values[i][j][h]
                    for i, a in enumerate(wt) for j, b in enumerate(ws))
                for h in range(n+1)] == unit


def check_projection(n, alpha):
    f, c, _, j, a = family(n)
    opposite = [p(-T) for p in j]
    out = product(product(c, product(a, power(f, -1))),
                  product(power(j, -alpha), power(opposite, alpha-1)))
    # Map t = 2u-1, u distributed as Beta(alpha, 1-alpha).
    mu = moments(2*n, alpha, 1)
    for k, row in enumerate(out):
        assert row.degree() <= 2*k and row(0) == c[k][0]
        transformed = row(2*T-1)
        assert sum(a*b for a, b in zip(mu, transformed)) == (1 if k == 0 else 0)
    if alpha != Q(1, 2):
        return

    # Independently construct B(x,v) by divided differences.
    b = [ONE] + [P() for _ in range(n)]
    for k, p in enumerate(f):
        for d in range(1, p.degree()+1):
            for r in range(1, min(d, n-k+1)):
                b[k+r] -= p[d] * T**(d-r)
    direct = product(product(c, power(b, Q(-1, 2))), product(a, power(j, -1)))
    base = power([Q(1), Q(-1)] + [Q(0)]*(n-1), Q(1, 2))
    for k, row in enumerate(direct):
        assert row.degree() <= 2*k and row(0) == c[k][0]
        assert row(1) == base[k]
    # Reinsert v=x t^2 and compare with (1-v) Xi.
    for k in range(n+1):
        rebuilt = sum(direct[h][k-h]*T**(2*(k-h)) for h in range(k+1))
        assert rebuilt == out[k] - (T**2*out[k-1] if k else 0)


if __name__ == "__main__":
    for a in (Q(1, 2), Q(1, 3), Q(3, 5)):
        check_bilinear(6, a)
        check_projection(24, a)
    print("Complementary beta pairings through x^6 and projections through x^24 passed.")
