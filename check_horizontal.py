"""Small exact checks for Horizontal.md. Requires python-flint."""
from collections import Counter
from itertools import product
from math import gcd

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz


def field_elements(p, k):
    F = fq_default_ctx(p, k, "a")
    return F, [F(list(v)) for v in product(range(p), repeat=k)]


def order_of_trace(w, N, F):
    # If w=z+1/z then C_j(w)=z^j+z^(-j).
    # C_j(w)=2 iff (z^j-1)^2=0 iff z^j=1.
    a, b = F(2), w
    for j in range(1, N+2):
        if b == F(2):
            return j
        a, b = b, w*b-a
    raise AssertionError(w)


def horizontal(p, k):
    F, elements = field_elements(p, k)
    N = p**k
    orders = [order_of_trace(w, N, F) for w in elements]
    counts = Counter(orders)
    for j in range(1, N+2):
        expected = 0
        if (N+1) % j == 0 or (N-1) % j == 0:
            phi = sum(gcd(t, j) == 1 for t in range(1, j+1))
            expected = 1 if j <= 2 else phi//2
        assert counts[j] == expected

    def chi(y):
        if y == F(0):
            return 0
        return 1 if y**((N-1)//2) == F(1) else -1

    for x in elements:
        terms = Counter()
        for w, n in zip(elements, orders):
            terms[n] += chi(w+x)-chi(-w-x)
        assert sum(terms.values()) == 0
    return N


def centers(q):
    F, elements = field_elements(2, q)
    periods = Counter()
    for b in elements:
        y = F(0)
        first = None
        for i in range(1, q+1):
            y = y*y+b
            if y == F(0) and first is None:
                first = i
        if y == F(0):
            assert q % first == 0
            periods[first] += 1
    assert sum(periods.values()) == 2**(q-1)
    for i in periods:
        assert sum(d for t, d in periods.items() if i % t == 0) == 2**(i-1)
    return periods[q]


def period_three():
    # This is a check of the two answers for one prime. No claim that
    # its residue degree was computed in the sufficient auxiliary field.
    p = 5138279
    assert fmpz(p).is_prime() and p % 60 == 59
    L = fq_default_ctx(p, 2, "z")
    R = fq_default_poly_ctx(L)
    X = R.gen()
    F = X**3+2*X**2+X+1
    H = F//F.gcd(X.pow_mod(p, F)-X)
    assert H.degree() == 2
    Y = X.pow_mod(p, H)
    assert Y.pow_mod(p, H) == X
    i = L(-1).sqrt()

    def u(t):
        return (8*t**3*(t+1)*(3*t**2+4*t+1)).inverse_mod(H)

    shift = (-(X*u(Y)+Y*u(X))*pow(4, -1, p)+(X-Y)*i*pow(2**17, -1, p)) % H
    a = pow(5, (p+1)//4, p)
    assert a*a % p == 5
    ws = [[2], [-2], [-1], [0], [(s*a-1)*pow(2, -1, p) % p for s in [1, -1]], [1]]
    answers = []
    for row in ws:
        total = L(0)
        for w in row:
            y = shift+w
            assert y.gcd(H) == R(1)
            r = y.pow_mod((p-1)//2, H)
            total += r[0]+((X*r) % H)[1]
        answers.append(next(j for j in range(-4, 5) if total == L(j)))
    assert answers == [2, -2, -2, 2, 0, 2]
    return answers


if __name__ == "__main__":
    fields = [(p, 1) for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]]
    fields += [(3, 2), (3, 3), (3, 4), (3, 5), (5, 2), (5, 3), (7, 2)]
    print("Fields and shifts checked", len(fields), sum(horizontal(*f) for f in fields))
    print("Exact center counts in characteristic two", [centers(q) for q in range(3, 13)])
    print("Period three signature sums", period_three())
