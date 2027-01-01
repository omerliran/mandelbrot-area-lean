"""Verify the character identities over exact rational polynomial rings.

The short table in check_first_shift covers all small coefficient bounds
needed by the proof. The other finite checks are regression tests only.
No approximation to the area is computed.
"""

from fractions import Fraction as Q
from math import comb


def square(a, degree):
    return [sum(a[i] * a[j-i] for i in range(max(0, j-len(a)+1),
                                              min(j+1, len(a))))
            for j in range(degree+1)]


def check_first_shift():
    # R_n(x) = P_n(x - x^2) through x^10.
    c = [0, 1, -1] + [0]*8
    row = c[:]
    maxima = [0]*5
    for _ in range(1, 10):
        row = [a+b for a, b in zip(square(row, 10), c)]
        for k in range(1, 6):
            value = sum((-1)**m * comb(2*k-1, m-1) * 2**(2*k-m) * row[m]
                        for m in range(1, 2*k+1))
            maxima[k-1] = max(maxima[k-1], abs(value))
    assert maxima == [2, 12, 208, 2535, 36092]
    assert all(8*maximum <= 16**k for k, maximum in enumerate(maxima, 1))
    # b_3 = P_3(1/4). Bound pi below by 3 in the Gaussian estimate.
    b3 = Q(1, 4)
    for _ in range(3):
        b3 = b3*b3 + Q(1, 4)
    assert b3 == Q(24305, 65536)
    assert (3/(4*b3))**2 < Q(3, 4) * (6-Q(1, 2))


def translate(p, a):
    return [sum(comb(i, j)*a**(i-j)*p[i] for i in range(j, len(p)))
            for j in range(len(p))]

def principal(p, lag):
    """Only the singular terms of the selected nonzero Fourier mode."""
    b = Q(1, 4)
    d = len(p)-1
    H = [x*(-b)**j for j, x in enumerate(translate(p, b))]
    H[0] = 0
    G = [2*sum(Q(comb(2*s+2*i-1, 2*i), lag**(2*s+2*i))*H[s]
               for s in range(1, d+1)) for i in range(d)]
    S = [Q(0)] + [(-4)**j*sum(H[j+i]*G[i] for i in range(d-j+1))
                  for j in range(1, d+1)]
    assert G[0] == S[-1] < 0
    return translate(S, -b), [x*(-b)**i/G[0] for i, x in enumerate(G)]


def decode(S):
    """Decode from the principal part alone, independent of the lag."""
    b = Q(1, 4)
    d = len(S)-1
    p = [0]*d + [1]
    delta = [Q(1)]
    h = [Q(1)]
    for k in range(1, d):
        # h[k] is the c^(-k) coefficient before adding delta[k].
        h.append(sum(delta[i]*comb(k-1, i-1)*b**(k-i)
                     for i in range(1, k)))
        z = S[d-k]/S[d] - sum(p[d-k+i]*h[i] for i in range(1, k+1))
        p[d-k] = round(z)
        assert abs(z-p[d-k]) < Q(1, 2)
        delta.append(z-p[d-k])
        h[k] += delta[k]
    return p, delta

def power(a, r, m):
    """A^r via A (A^r)' = r A' A^r at the origin."""
    assert a[0] == 1
    c = [Q(1)]
    for i in range(1, m+1):
        c.append(sum(((r+1)*j-i)*a[j]*c[i-j]
                     for j in range(1, min(i+1, len(a)))) / i)
    return c


def check_faber(p, S, delta):
    d = len(p)-1
    b = Q(1, 4)
    y = [a/S[d] for a in reversed(S)]
    for k in range(1, d-1):
        alpha = Q(k, d)
        u = power(p[::-1], alpha, k+1)
        v = power(y, alpha, k+1)
        h = power(delta, alpha, k+1)
        # The first k+1 polar terms account for the full difference.
        rhs = sum(h[j] * sum(u[k+1-j-l]*comb(j+l-1, l)*b**l
                             for l in range(k+2-j))
                  for j in range(1, k+2))
        assert v[k+1]-u[k+1] == rhs


def main():
    check_first_shift()
    p = [0, 1]
    for n in range(6):
        d = 2**n
        for lag in sorted({1, 2, 3, d, 2*d}):
            S, mult = principal(p, lag)
            assert decode(S) == (p, mult)
            check_faber(p, S, mult)
        p = square(p, 2*d)
        p[1] += 1
    print("Integer certificate, exact single-mode inversion and Faber identity passed.")


if __name__ == "__main__":
    main()
