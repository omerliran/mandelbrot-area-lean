"""Finite checks for SquarefreePairs.md. Requires python-flint."""
from math import factorial, gcd
from flint import fmpz_poly as poly

one = poly([1])
x = poly([0, 1])


def exact(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def split(seq):
    # seq[n] = product of ans[d] for d | n.
    ans = [None]
    for n in range(1, len(seq)):
        v = seq[n]
        for d in range(1, n):
            if n % d == 0:
                v = exact(v, ans[d])
        ans.append(v)
    return ans


def squarefree(v):
    assert v.gcd(v.derivative()) == one


def portraits():
    P = [x]
    for _ in range(9):
        P.append(P[-1]**2+x)
    centers = split([None] + P)
    seen = one
    rows = []
    for k in range(8):
        D = split([None]+[P[k+p]+P[k] for p in range(1, 9-k)])
        rows.append(D)
        for p in range(2, len(D)):
            assert D[p].degree() == 2**(k+1)*centers[p].degree()
            center = centers[p] if (k+1) % p == 0 else one
            W = exact(D[p], center)
            squarefree(W)
            assert W[0] == 1
            assert seen.gcd(W) == one
            assert W.gcd(P[p-1]) == one
            seen *= W
    # A small exact instance for agreement at 0 alone. The degree
    # correction is the unused k=0, p=2 factor.
    u = one
    for k in range(2, 6):
        u *= rows[k][2]
    u = exact(u, centers[2]**2)*rows[0][2]
    v = exact(P[7], P[3])
    assert (u.degree(), v.degree(), u[0], v[0]) == (120, 120, 1, 1)
    squarefree(u)
    squarefree(v)
    assert abs(u.resultant(v)) == 1


def bits(m):
    return [i for i in range(m.bit_length()) if (m >> i) & 1]


def test_schedule(s, t, i, r):
    # The orbit polynomials at these indices are not expanded.
    assert t % s == 0 and t > s
    P = [p for p in range(1, t+1) if t % p == 0 and s % p]
    degree = [0]
    for n in range(1, t+1):
        degree.append(2**(n-1)-sum(degree[j] for j in range(1, n) if n % j == 0))
    gap = sum(degree[p] for p in P)
    assert gap == 2**(t-1)-2**(s-1)
    bound = 2*t*(i+t+1)
    assert r > bound and all(r % k for k in range(2, r))
    M = factorial(bound)*r*r
    T = 2*r*r
    W = 2**(r*r)-2**r
    L = M*W*2**T
    idx = bits(M*gap)
    assert max(idx)+1 < r*r
    assert W*sum(2**(T+j) for j in idx) == L*gap
    rows = []
    for p in P:
        assert (L*p)//p == L
        for b in bits(2*degree[p]):
            n = i+b+1
            N = n+L*p
            assert N % n == 0 and gcd(N, r) == 1
            for m, K, q in rows:
                assert n*q != m*p
                assert gcd(N, K) == gcd(n, m)
            rows.append((n,N,p))


if __name__ == "__main__":
    portraits()
    test_schedule(2, 6, 7, 173)
    test_schedule(3, 12, 9, 541)
    print("Checked portrait factors, a squarefree unit pair, and two degree corrections.")
