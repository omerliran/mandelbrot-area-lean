"""Exact finite tests for PrefixArea and OrbitRank. Run on Python 3.9+.

No numerical area estimate is used. These check algebra, integer angle
orders and signs. They do not prove any limiting claim.
"""
from fractions import Fraction as Q
from math import factorial, gcd


def product(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def derivative(a):
    return [k * v for k, v in enumerate(a)][1:]


def evaluate(a, c):
    v = Q(0)
    for x in reversed(a):
        v = v * c + x
    return v


def check_prefix():
    """Compare two differentiated recurrences with the expanded polynomials."""
    for c in [Q(-3, 4), Q(1, 4), Q(-2), Q(2, 5)]:
        p, d = [0, 1], [1]
        x, y, v, w, t = c, Q(1), Q(0), Q(1), Q(0)
        values = [Q(1)]
        derivatives = [Q(0)]
        for k in range(1, 9):
            d = [2 * z for z in product(p, d)]
            p = product(p, p)
            p[1] += 1
            w, t = 2 * x * w, 2 * (x * t + y * w)
            x, y, v = x*x + c, 2*x*y + 1, 2*(y*y + x*v)
            values.append(values[-1] + 1/w)
            derivatives.append(derivatives[-1] - t/w**2)
            assert (x, y, v) == tuple(evaluate(row, c) for row in
                                      (p, derivative(p), derivative(derivative(p))))
            assert (w, t) == (evaluate(d, c), evaluate(derivative(d), c))
            assert values[-1] == y/w
            assert derivatives[-1] == (v*w-y*t)/w**2
            if y and derivatives[-1]:
                assert derivatives[-1]/values[-1] == v/y - t/w

        def ratio(s, u):
            a, b = s[3]-2*s[2]+s[1], s[5]-2*s[4]+s[3]
            da, db = u[3]-2*u[2]+u[1], u[5]-2*u[4]+u[3]
            return a*b, a*db-b*da

        num, den = ratio(values, derivatives)
        r, z = ratio([w*s for s in values],
                     [t*s+w*u for s, u in zip(values, derivatives)])
        assert z and den and num*z == den*r


def check_shapes():
    # In a, the two limits of S have coefficients proportional to these.
    satellite = [-Q(1, factorial(j+2)) for j in range(5)]
    primitive = [Q((-1)**j * 4**(j+1), factorial(2*j+3))
                 for j in range(5)]
    assert satellite[1]/satellite[0] == Q(1, 3)
    assert primitive[1]/primitive[0] == Q(-1, 5)
    assert 3*Q(-1, 5)+2*Q(1, 3) == Q(1, 15)

    def second(row, center, step):
        return [a * ((center+1)**(2+step*j) - 2*center**(2+step*j)
                     + (center-1)**(2+step*j))
                / 8**(2+step*j) for j, a in enumerate(row)]

    sat = second(satellite, 2, 1)
    assert product(sat, [Q(1, 4**j*factorial(j)) for j in range(5)])[:5] == (
        second(satellite, 4, 1))
    # In the primitive case the initial power in s is 3.
    def prim(center):
        return [a*((center+1)**(3+2*j) - 2*center**(3+2*j)
                   + (center-1)**(3+2*j))/8**(3+2*j)
                for j, a in enumerate(primitive)]

    assert product(prim(2), [Q(2*(-1)**j, 4**j*factorial(2*j))
                             for j in range(5)])[:5] == prim(4)

    for q in range(2, 81):
        d = (Q(1, q)-1)/2
        assert 3*Q(1, 3)+2*d == Q(1, q)
        # The spatial return derivative at the short prefix.
        assert Q(q+1, q)-1 == Q(1, q)
        for p in range(1, 8):
            m = p*q
            # Parent velocity normalized to one, child velocity -1/q².
            child = -Q(1, q*q)
            assert m*(1-q)*child == p+m*child

    for m in range(1, 51):
        for v in [Q(1, m), Q(2, 2*m+1), Q(1, m+1)]:
            t = sum(-24*k + 72*k*k*v - 48*k**3*v*v for k in range(1, m+1))
            assert t == 12*m*(m+1)*(1-m*v)*((m+1)*v-1)
            assert 0 <= t <= 6


def child(p, left, right, k, q):
    """Two one-sided mechanical words, including their full length-p blocks."""
    B = 1 << p
    out = []
    for offset in [-1, 0]:
        x = 0
        for i in range(1, q+1):
            bit = ((i+1)*k+offset)//q - (i*k+offset)//q
            x = B*x + (left, right)[bit]
        out.append(x)
    assert out[1]-out[0] == (B-1)*(right-left)
    return p*q, *out


def cyclic(x, p):
    return [(x << i) % (2**p-1) for i in range(p)]


def rank_poly(p, x, y):
    a, b = cyclic(x, p), cyclic(y, p)
    return [0] + [int(b[-r] < y) - int(a[-r] < x) for r in range(1, p)]

def parent_test(orbit, p):
    m = len(orbit)
    if p >= m or m % p:
        return False
    groups = [sorted(orbit[i::p]) for i in range(p)]
    M = 2**m - 1
    for i, group in enumerate(groups):
        doubles = [(2*x) % M for x in group]
        start = doubles.index(min(doubles))
        if doubles[start:] + doubles[:start] != groups[(i+1) % p]:
            return False
        for earlier in groups[:i]:
            entries = sorted([(x, 0) for x in group] + [(x, 1) for x in earlier])
            if sum(entries[k][1] != entries[k-1][1] for k in range(len(entries))) != 2:
                return False
    return True


def check_angles():
    parents = [(1, 0, 1), (3, 3, 4)]
    parents.extend(child(1, 0, 1, k, q)
                   for q in range(2, 7) for k in range(1, q) if gcd(k, q) == 1)
    parents.extend(child(2, 1, 2, k, q)
                   for q in range(2, 5) for k in range(1, q) if gcd(k, q) == 1)
    cases = 0
    for p, a, b in parents:
        kp = rank_poly(p, a, b)
        for q in range(2, 11):
            for k in range(1, q):
                if gcd(k, q) != 1:
                    continue
                m, x, y = child(p, a, b, k, q)
                u, v = cyclic(x, m), cyclic(y, m)
                rank = {z: j for j, z in enumerate(sorted(u))}
                assert len(rank) == m and set(rank) == set(v)
                assert [d for d in range(1, m) if parent_test(u, d)] == [p]
                assert (u.index(y) * k) % m == p
                jumps = [rank[h]-rank[l] for l, h in zip(u, v)]
                assert not sum(jumps)
                assert jumps[:m-2*p+1] == [1]*(m-2*p+1)
                assert jumps[m-p] == 1-q
                # The cancellation holds inside each group separately.
                assert all(sum(jumps[r::p]) == 0 for r in range(p))
                assert rank_poly(m, x, y) == (
                    [-z for z in kp] + [1] + kp[1:] + [0]*(m-2*p))
                cases += 1
    return cases


def check_carries():
    for n in range(1, 12):
        M = 2**n - 1
        for x in range(M):
            shifts = cyclic(x, n)
            left = M*sum(y < x for y in shifts)
            right = n*x - sum(shifts) + sum((y-x) % M for y in shifts)
            assert left == right


def reduce_over_monic(a, f):
    a = a[:]
    for j in reversed(range(len(a)-len(f)+1)):
        b = a[len(f)-1+j]
        for i, x in enumerate(f):
            a[j+i] -= b*x
    return (a + [0]*len(f))[:len(f)-1]


def solve(matrix, target):
    """Small exact systems over the rationals."""
    rows = [[Q(x) for x in row] + [Q(rhs)] for row, rhs in zip(matrix, target)]
    for i in range(len(rows)):
        p = next(k for k in range(i, len(rows)) if rows[k][i])
        rows[i], rows[p] = rows[p], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j in range(len(rows)):
            if j != i:
                rows[j] = [x-rows[j][i]*y for x, y in zip(rows[j], rows[i])]
    return [r[-1] for r in rows]


def multiplication(a, f):
    columns = [reduce_over_monic([0]*i+a, f) for i in range(len(f)-1)]
    return list(zip(*columns))


def check_trace():
    for c in [Q(i, 9) for i in range(-22, 23)]:
        # f_c^2(z)-z and inverse of its z-derivative.
        f = [c*c+c, -1, 2*c, 0, 1]
        m = solve(multiplication(derivative(f), f), [1, 0, 0, 0])
        square = reduce_over_monic(product(m, m), f)
        cube = reduce_over_monic(product(square, m), f)
        u = 1-4*c
        t2 = 4*(u+2)/(u*(u-4)**2)
        t3 = -24/(u*(u-4)**3)
        for a, trace in [(m, 0), (square, t2), (cube, -t3)]:
            assert sum(r[i] for i, r in enumerate(multiplication(a, f))) == trace
        assert m[-1] == t2 and square[-1] == -t3
        assert t3/t2 == 1/(4*c+3)-1/(4*c-3)

    # Leading terms of the double and triple poles at every tested contact.
    for q in range(2, 65):
        for d in [Q(2, 3), Q(-1, 4), Q(3)]:
            h = (Q(1, q*q)-1)/d**3
            t = (1+Q(1, q))/d**2
            assert h/t == -(q-1)/(q*d)


if __name__ == "__main__":
    check_prefix()
    check_shapes()
    check_carries()
    check_trace()
    print("Checked polynomial identities, rescaled shapes, cubic kernel, carries and two fixed point traces")
    print("Satellite pairs checked", check_angles())
