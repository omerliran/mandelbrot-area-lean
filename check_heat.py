"""Exact finite checks for HeatCurve, HeatReal, HeatPairs and AreaSpeed. Requires SymPy."""
from itertools import combinations
from math import comb, factorial, prod

import sympy as sp

X, t = sp.symbols("X t")
R = sp.Rational


def check_heat_reduction(coefficients, N):
    """Direct heat exponential versus the two Hermite rows and their resultant."""
    d = len(coefficients) - 1
    assert coefficients[0] and coefficients[-1] == 1
    Q = sum(q * X**j for j, q in enumerate(coefficients))
    h = [sp.Integer(1), X]
    for j in range(1, N + d):
        h.append(sp.expand(X * h[j] - t * R(j, N) * h[j - 1]))
    F = sp.expand(sum(q * h[N + j] for j, q in enumerate(coefficients)))
    direct = sum(
        (-t / (2 * N))**k * sp.diff(X**N * Q, X, 2 * k) / factorial(k)
        for k in range((N + d) // 2 + 1)
    )
    assert sp.expand(F - direct) == 0
    rows = [(sp.Integer(1), sp.Integer(0)), (sp.Integer(0), sp.Integer(1))]
    for j in range(1, d):
        rows.append(tuple(sp.expand(X * rows[j][k] - t * R(N + j, N) *
                                    rows[j - 1][k]) for k in range(2)))
    A, B = [sum(q * row[k] for q, row in zip(coefficients, rows)) for k in range(2)]
    w, u = sp.symbols("w u")
    L = (A+w*B).subs({X: w+u, t: w*u})
    V, total, index = Q, sp.Integer(0), 0
    while V != 0:
        total += (-w*u/N)**index * V.subs(X, w)
        quotient = sp.div(V, (X-w)*(X-u), X)[0]
        V = sp.diff(X*quotient, X)
        index += 1
    assert sp.expand(L - total) == 0
    C = sp.expand(A**2 + X*A*B + t*(1+R(1, N))*B**2 +
                  t/N*(B*sp.diff(A, X) - A*sp.diff(B, X)))
    assert sp.Poly(C, X).degree() == d
    assert sp.Poly(C, X).LC() == coefficients[0]
    assert sp.expand(B*sp.diff(F, X) - N/t*C*h[N] -
                     (sp.diff(B, X)-N/t*A)*F) == 0
    disc = sp.discriminant(F, X)
    initial = sp.discriminant(h[N], X)
    sign = (-1)**comb(d, 2)
    assert sp.expand(disc * t**d * sp.resultant(B, A, X) -
                     initial * sign * N**d * sp.resultant(F, C, X)) == 0
    degree = N*d + comb(d, 2)
    K = sp.Poly(sp.cancel(disc / initial), t)
    assert K.degree() == degree and K.TC()
    assert K.LC() == R(prod(k**k for k in range(N+1, N+d+1)), N**degree)


def check_velocities(roots):
    """Kinetic identity with the triangle circumradius correction."""
    n = len(roots)
    velocities = [sp.expand_complex(sum(1/(x-y) for y in roots if x != y)/n)
                  for x in roots]
    norm = lambda z: sp.simplify(z * sp.conjugate(z))
    energy = sum(map(norm, velocities)) / n
    pairs = sum(2/norm(x-y) for x, y in combinations(roots, 2))
    triangles = sum(
        4*sp.im((y-x)*sp.conjugate(z-x))**2 /
        (norm(x-y)*norm(y-z)*norm(z-x))
        for x, y, z in combinations(roots, 3)
    )
    assert sp.simplify(n**3 * energy - pairs - triangles) == 0
    for x, u in zip(roots, velocities):
        lhs = 2 * sum((u-v)/(x-y) for y, v in zip(roots, velocities) if x != y) / n
        rhs = u**2 + 3 * sum(1/(x-y)**2 for y in roots if x != y) / n**2
        assert sp.simplify(lhs - rhs) == 0


def check_rectangle():
    """Rational inequalities from the two angular sectors of AreaSpeed."""
    z = -1 + sp.I
    p = z
    for _ in range(3):
        p = sp.expand(p*p + z)
    assert p == -9 - 5*sp.I
    lower_log9 = 4 * sum(R(1, 2)**k / k for k in [1, 3, 5])
    assert lower_log9/8 > R(35, 128)
    assert 1 + R(11, 80)**2 < R(525, 512) == 2*R(15, 8)*R(35, 128)
    assert R(1, 8)-R(1, 80) > R(1, 10)
    assert R(11, 80)**2 + R(1, 10)**2 < R(1, 4)**2
    assert R(89, 90)**2 - R(4, 45)**2 == R(97, 100) > R(31, 32)
    assert R(49, 64)*sum(R(1, factorial(k)) for k in range(4)) > 2
    poly = X**2 * (X-1)**2 - X
    x0 = R(9, 4)
    assert poly.subs(X, x0) == R(1449, 256)
    assert sum(R(7, 4)**k / factorial(k) for k in range(7)) > R(1449, 256)
    slope = (sp.diff(poly, X) / poly).subs(X, x0)
    assert R(11, 4) <= slope == R(4784, 1449) <= R(10, 3)
    assert R(11, 8)**2-R(7, 4)-R(7, 12)**2/4 > 0


if __name__ == "__main__":
    for coeffs in [[-2, 1], [3, 2, 1], [-1, 1, 0, 1], [16, 1, 1, 2, 1],
                   [4, -1, 2, 1, -2, 1]]:
        for N in [1, 2, 3, 6]:
            check_heat_reduction(coeffs, N)
    check_velocities([sp.Integer(k) for k in [-5, -2, 0, 1, 4]])
    check_velocities([sp.I, 2 - sp.I, sp.Integer(0), sp.Integer(-1), 1+3*sp.I])
    check_rectangle()
    print("Exact checks passed for Hermite reduction, divided differences, velocity identities and rectangle.")
