"""Exact finite checks of Sections.md, Half.md, Pivots.md and Jets.md. Requires SymPy."""

from itertools import combinations
from math import factorial

import sympy as sp

x, u, v, s = sp.symbols("x u v s")


def orbit(n):
    p = x
    for _ in range(n):
        p = sp.expand(p**2 + x)
    return p


def gaussian(t, size):
    return sp.diag(*(factorial(j) / t**(j + 1) for j in range(size)))


def multiply(p, width):
    poly = sp.Poly(p, x)
    return sp.Matrix(width + poly.degree(), width,
                     lambda i, j: poly.nth(i - j) if i >= j else 0)


def det(matrix):
    return sp.expand(matrix.det(method="domain-ge"))


def schur(polynomial, depth):
    """Jacobi-Trudi via the reciprocal of the reversed monic polynomial."""
    poly = sp.Poly(polynomial, x)
    d = poly.degree()
    h = [sp.Integer(1)]
    for k in range(1, d + depth):
        h.append(-sp.expand(sum(poly.nth(d-j)*h[k-j]
                                for j in range(1, min(k, d)+1))))

    def evaluate(partition):
        def entry(i, j):
            k = partition[i] - i + j
            return h[k] if k >= 0 else 0
        return det(sp.Matrix(d, d, entry))

    return evaluate


def check_shift(n, width, t):
    p = orbit(n)
    d = 2**n
    dim = d + width
    h = gaussian(t, dim)
    b = multiply(p-u, width)
    gram = b.subs(u, v).T * h * b
    ratio = sp.prod(h[k, k]/h[width+k, width+k] for k in range(d))
    direct = sp.Poly(det(gram)*ratio / det(h[:width, :width]), u, v)
    evaluate = schur(p-u, width)
    total = 0
    diagonal = 0
    for levels in combinations(range(dim), d):
        shape = [k - i for i, k in enumerate(levels)][::-1]
        rows = [k for k in range(dim) if k not in levels]
        minor = det(b.extract(rows, range(width)))
        value = evaluate(shape)
        assert sp.expand(minor - (-1)**sum(shape)*value) == 0
        w = t**sum(shape) / sp.prod(factorial(k)/sp.factorial(i)
                                    for i, k in enumerate(levels))
        total += w*value*value.subs(u, v)
        for (k,), c in sp.Poly(value, u).terms():
            if c:
                assert shape[-1] <= k <= sum(shape)//d and c.is_Integer
                diagonal += w*k*c**2*s**k
    assert direct.as_expr() == sp.expand(total)
    expected = sum(k*c*s**k for (k, j), c in direct.terms() if j == k)
    assert sp.expand(diagonal - expected) == 0


def check_trace(n, width, t):
    h = gaussian(t, width)
    b = multiply(orbit(n), width)
    gram = b.T * gaussian(t, width + 2**n) * b
    graph = sp.Matrix.vstack(sp.eye(width), b)
    metric = sp.diag(s*h, gaussian(t, width + 2**n))
    functional = (graph.T * metric * graph).inv() * graph.T * metric
    proj = graph*functional
    first = sp.trace(proj[:width, :width])
    assert sp.cancel(first - s*sp.diff(det(s*h+gram), s)/det(s*h+gram)) == 0
    assert sp.cancel(sp.trace(proj) - width) == 0


def check_jets(t, m):
    left = sp.zeros(m+1)
    for k in range(m):
        left[k, k+1] = 1
    weights = sp.diag(*(t**k/sp.factorial(k) for k in range(m+1)))
    matrix = weights.copy()
    kernel = sp.zeros(m+1)
    kernel[0, 0] = 1
    j = 0
    while 2**(2**j) <= m:
        ell = 2**(2**j)
        scale = sp.Integer(2)**(3+2**(7*j//8))
        q = sp.Poly((orbit(j)/scale)**ell, x)
        shift = sum((q.nth(r)*left**r for r in range(m+1)),
                    sp.zeros(m+1))
        matrix -= shift.T*weights*shift
        coeffs = sp.Matrix([q.nth(k) for k in range(m+1)])
        kernel -= coeffs*coeffs.T
        j += 1
    series = sum((weights[r, r]*(left.T**r)*kernel*(left**r)
                  for r in range(m+1)), sp.zeros(m+1))
    assert matrix == series


def check_rows(n, width, t, radius):
    d = 2**n
    h = gaussian(t, width + d)
    matrix = sp.Matrix.vstack(radius*sp.eye(width),
                              multiply(orbit(n), width))
    weights = [h[i, i] for i in range(width)] + list(h.diagonal())
    rows = list(range(matrix.rows))
    columns = list(range(width))
    gram = matrix.T*sp.diag(*weights)*matrix
    inverse = gram.inv()
    for m in range(1, width):
        error = inverse[:m, :m] - gram[:m, :m].inv()
        assert error.rank() <= d-1
    total = 0
    for selection in combinations(rows, width):
        block = matrix.extract(selection, columns)
        old = det(block)
        if not old:
            continue
        weight = old**2*sp.prod(weights[i] for i in selection)
        total += weight
        ratios = matrix * block.inv()
        for i in rows:
            if i in selection:
                continue
            for j, selected in enumerate(selection):
                new = list(selection)
                new[j] = i
                direct = det(matrix.extract(new, columns))**2
                direct *= sp.prod(weights[k] for k in new)
                via_swap = weight*ratios[i, j]**2*weights[i]/weights[selected]
                assert direct == via_swap
    assert total == det(gram)


def check_order(p, f):
    """On polynomials Z=x, d=partial_x. There is no terminal shift."""
    def adjoint(q, vector):
        return sp.expand(sum(sp.conjugate(c)*sp.diff(vector, x, k)
                             for (k,), c in sp.Poly(q, x).terms()))

    dp = sp.diff(p, x)
    norm_product = 0
    wronskians = 0
    for k in range(sp.degree(p, x)+1):
        pk = sp.diff(p, x, k)
        weight = adjoint(pk, f)/factorial(k)
        norm_product += pk*weight
        wronskians += (dp*pk - p*sp.diff(pk, x))*weight
    assert sp.expand(adjoint(p, p*f) - norm_product) == 0
    assert sp.expand(dp*adjoint(p, p*f) - p*adjoint(p, dp*f) - wronskians) == 0


def check_half():
    def phi(a):
        return a**2/2 - a**3/3

    assert sp.expand((1-u)*v*(v-u) - (phi(v)-phi(u))
                     - (v-u)**2*(sp.Rational(1, 2)+(v-u)/3)) == 0
    for p in [orbit(1), orbit(2), orbit(3), (1+sp.I)*x**5+3*x**3-sp.I]:
        check_order(p, 1+u*x+v*x**2+x**7)


if __name__ == "__main__":
    for n, width in [(0, 4), (1, 5), (2, 4), (3, 2)]:
        check_shift(n, width, sp.Rational(7, 3))
        check_trace(n, width, sp.Rational(5, 2))
    for m in [1, 2, 6, 15, 16, 20]:
        check_jets(sp.Rational(4, 3), m)
    for n, width in [(0, 3), (1, 4), (2, 3)]:
        check_rows(n, width, sp.Rational(5, 3), 7)
    check_half()
    print("Passed oscillator ordering, trace, minor, Schur, target degree, jet, rank and exchange checks.")
