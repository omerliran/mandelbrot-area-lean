"""Exact algebra checks for HeatSystem. Run Python 3.9+ without -O."""

from fractions import Fraction as Q

from check_laplace_step import inverse, mul, power_coeff, successor


def mat(n, f):
    # Match the paper's indices.
    return [[f(i, j) for j in range(1, n+1)] for i in range(1, n+1)]


def ident(n):
    return mat(n, lambda i, j: Q(i == j))


def transpose(a):
    return [list(v) for v in zip(*a)]


def dot(x, y):
    assert len(x) == len(y)
    return sum((u*v for u, v in zip(x, y)), Q(0))


def mm(a, b):
    cols = transpose(b)
    return [[dot(row, col) for col in cols] for row in a]


def add(a, b, scale=1):
    assert len(a) == len(b)
    return [[u + scale*v for u, v in zip(x, y)] for x, y in zip(a, b)]


def deriv(p):
    # Polynomials in ascending order, except the monic input h.
    return [i*x for i, x in enumerate(p) if i]


def poly(*terms):
    n = max(len(p) for _, p in terms)
    out = [Q(0)] * n
    for a, p in terms:
        for k, x in enumerate(p):
            out[k] += a*x
    return out


def expand(p, basis):
    """Resolve p in the given sequence of monic basis polynomials."""
    p = p + [Q(0)] * max(0, len(basis)-len(p))
    out = [Q(0)]*len(basis)
    for i in reversed(range(len(basis))):
        assert len(basis[i]) == i+1 and basis[i][-1] == 1
        out[i] = p[i]
        p = poly((1, p), (-out[i], basis[i]))
    assert not any(p)
    return out

def data(h):
    d = len(h)-1
    p = h[::-1]
    a = [[power_coeff(h, Q(i, d), i-j)/i for j in range(i+1)]
         for i in range(1, d)]
    basis = [deriv(b) for b in a]
    m, c = [], []
    for i, (b, u) in enumerate(zip(a, basis), 1):
        m.append(expand(poly((1, mul(p, u)), (-Q(i, d), mul(deriv(p), b))), basis))
        c.append(expand(poly((1, [0]+u), (-Q(i == d-1, d), deriv(p))), basis))
    assert mm(c, m) == mm(m, c)
    assert [row[::-1] for row in m] == transpose([row[::-1] for row in m])
    return a, m, c


def amplitudes(m, count):
    n = len(m)
    g = [ident(n)]
    for k in range(1, count+1):
        t = mm(m, g[-1])
        g.append(mat(n, lambda i, j: t[i-1][j-1]/(k+Q(i-j, n+1))))
    return g


def check_heat(h, m, g):
    n, d = len(m), len(m)+1
    # Normalize each V column in (4) by deleting d Gamma(1+j/d)/j^2.
    for j in range(1, d):
        p = Q(j, d)
        factor, gamma = Q(1), Q(1)
        u_last = None
        for k, block in enumerate(g):
            col = [row[j-1] for row in block]
            v = mat(n, lambda a, b: factor * col[a-1]*col[b-1])
            u = mat(n, lambda a, b: (p-k)*v[a-1][b-1])
            lower = mm(mm(m, u_last), transpose(m)) if k else mat(n, lambda a, b: 0)
            for i in range(n):
                for l in range(n):
                    assert ((k-p+Q(i+l+2, d))*u[i][l] + lower[i][l]
                            == Q((i+1)*(l+1), d*d)*v[i][l])
            if k:
                r = k*d-j
                scalar = -r*inverse(h, r)**2*gamma
            else:
                scalar = Q(j == 1)
            assert Q(d, j*j)*u[0][0] == scalar
            u_last = u
            gamma /= p-k
            factor *= p-k
    # Bilinear conservation (20).
    s = ident(n)[::-1]
    for k in range(1, len(g)):
        out = mat(n, lambda i, j: 0)
        for r in range(k+1):
            term = mm(mm(transpose(g[k-r]), s), g[r])
            out = add(out, term, (-1)**r)
        assert not any(map(any, out))


def check_square(h, a, m, b, mm0, c0):
    q = len(h)-1
    d = 2*q
    r = mat(q-1, lambda i, j: Q(q-j, q+i-j)*m[i-1][j-1])
    assert b[:q-1] == a
    assert b[q-1] == [Q(x, q) for x in h[::-1]]
    for i, p in enumerate(a, 1):
        u = poly((Q(i, q+i), mul(h[::-1], p)),
                 *((Q(i*j, (q+i)*(q+i-j))*m[i-1][j-1], v)
                   for j, v in enumerate(a, 1)))
        assert u == b[q+i-1]
        slope = poly((1, mul(h[::-1], deriv(p))),
                     *((-x, deriv(v)) for x, v in zip(r[i-1], a)))
        assert deriv(u) == slope
    left = m + [[0]*(q-1)] + mm(add(m, r, -1), m)
    right = [x+[0]+y for x, y in zip(r, ident(q-1))]
    if q > 1:
        assert mm0 == mm(left, right)
    else:
        assert mm0 == [[0]]
    co = {-1: Q(1), 0: -Q(h[1], q)}
    for k in range(1, d-1):
        co[k] = inverse(h, k)
    assert c0 == mat(d-1, lambda i, j: co.get(i-j, 0))
    check_start(h, m, mm0, r)
    return r


def check_displacement(h, count):
    q, d = len(h)-1, 2*(len(h)-1)
    a, m, _ = data(h)
    square = mul(h, h)
    b, at_zero, c0 = data(square)
    r = check_square(h, a, m, b, at_zero, c0)
    n = d-1
    dc = mat(n, lambda i, j: -Q(i == n and j == 1, d))
    dm = mat(n, lambda i, j: (1+Q(i-j, d))*c0[i-1][j-1])
    second = mat(n, lambda i, j: (1+Q(i-j, d))*dc[i-1][j-1]/2)
    # Build G_k(lambda) by polynomial integration of C G_{k-1}.
    initial = amplitudes(at_zero, count)
    polys = [[initial[0]]]
    zero = mat(n, lambda i, j: Q(0))
    for k in range(1, count+1):
        last = polys[-1]
        coeff = [initial[k]]
        for l in range(1, len(last)+2):
            z = mm(c0, last[l-1]) if l <= len(last) else zero
            if l > 1:
                z = add(z, mm(dc, last[l-2]))
            coeff.append([[v/l for v in row] for row in z])
        polys.append(coeff)
    for lam in (Q(0), Q(1), -Q(2, 3)):
        pp = square[:]
        pp[-2] += lam
        aa, mm1, c1 = data(pp)
        assert aa[:-1] == b[:-1] and aa[-1] == poly((1, b[-1]), (lam/d, [1]))
        assert c1 == add(c0, dc, lam)
        assert mm1 == add(add(at_zero, dm, lam), second, lam**2)
        g = amplitudes(mm1, count)
        for k, coefficients in enumerate(polys):
            val = zero
            for i, coefficient in enumerate(coefficients):
                val = add(val, coefficient, lam**i)
            assert val == g[k]
            if k:
                dv = zero
                for i, coefficient in enumerate(coefficients[1:], 1):
                    dv = add(dv, coefficient, i*lam**(i-1))
                assert mm(mm1, dv) == mm(c1, mm(mm1, g[k-1]))
        if q <= 4 or lam == 1:
            check_heat(pp, mm1, g)
    return r


def loss(row):
    d = len(row)+1
    return sum(Q(d-k, (1+d-k)**2)*x*x for k, x in enumerate(row, 1))


def check_forcing(h, r):
    q = len(h)-1
    _, m, _ = data(h)
    _, new, _ = data(successor(h))
    if q == 1:
        assert loss(new[0]) == Q(1, 64)
        return
    d = 2*q
    v = mm([m[0]], r)[0] + [Q(0)]
    force = [-Q(1, 2), 1-Q(1, d)] + [0]*(q-2)
    assert new[0] == [x+y for x, y in zip(v, force)] + m[0]
    weights = [Q(d-k, (1+d-k)**2) for k in range(1, q+1)]
    direct = Q(5, 4*d)-Q(9, 4*d*d)
    assert dot(weights, [x*x for x in force]) == direct
    mixed = dot(weights, [x*(x+2*y) for x, y in zip(v, force)])
    assert loss(new[0]) - loss(m[0]) == mixed + direct



def laurent_vectors(m, count):
    """Coefficient of u^(d*s-1) in the differentiated Faber expansion."""
    d = len(m)+1
    out = {}
    g = amplitudes(m, count)
    for j in range(1, d):
        a = Q(1)
        for k, block in enumerate(g):
            s = Q(j, d)-k
            out[s] = [a*row[j-1] for row in block]
            a *= 1-s
    return out


def mv(m, v):
    return [dot(row, v) for row in m]


def check_start(h, m, mm0, r):
    """Test (9)-(10) in all sectors through k=2 at the pure square.

    With s = 2*j/d - 2*k, the common Mellin factor is
    Gamma(s/2) t^(-s/2)/2 for the Gaussian pulled back under squaring.
    The coefficient of U_0 is p_s p_s^T/q, and V_0 adds 1/s.
    The cross terms for X,W have vectors p_(s-1),p_s (see HeatSystem §7).
    """
    q = len(h)-1
    old, new = laurent_vectors(m, 5), laurent_vectors(mm0, 2)
    zero = [Q(0)]*(q-1)
    for sigma, derivative in new.items():
        s = 2*sigma
        u, y = old.get(s, zero), old.get(s-1, zero)
        middle = Q(q if s == 1 else 0)
        # Verify M_0 Z(f) = U_0(Jf) - L_0 V_0(Jf).
        if s != 1:
            assert mv(m, u) == [(1-Q(j, q)/(s-1))*x for j, x in enumerate(y, 1)]
        else:
            assert u == y == zero
        # T1 on the vector for the derivative blocks.
        upper = [x-a for x, a in zip(y, mv(r, u))]
        assert u + [middle/q] + upper == derivative
        first = [x/s for x in u]
        last = [x/(s-1) for x in y] if s != 1 else zero
        upper = []
        for i in range(1, q):
            z = Q(i, q+i)*last[i-1]
            for j, x in enumerate(first, 1):
                z += Q(i*j, (q+i)*(q+i-j))*m[i-1][j-1]*x
            upper.append(z)
        # T0 on the vector for the primitive blocks.
        assert first + [middle/q] + upper == [x/s for x in derivative]


def main():
    h = [1, 0]
    for count in (8, 6, 5, 3):
        r = check_displacement(h, count)
        check_forcing(h, r)
        h = successor(h)
        print("degree", len(h)-1, "through k =", count)
    for h in ([1, -2], [1, 0, 1, -3], [1, 3, 2, -1, 7]):
        check_displacement(h, 3)
    print("HeatSystem algebra checks passed.")


if __name__ == "__main__":
    main()
