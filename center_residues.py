"""Exact checks for CenterResidues.md using python-flint 0.9.0.

Run with assertions enabled. N counts the period times the Taylor index.
The parameter polynomials have exponential degree in N.
"""
if not __debug__:
    raise RuntimeError("Use Python without optimization to keep the assertions.")

from flint import fmpq_poly as Poly
from math import prod

X, one = Poly([0, 1]), Poly([1])
N = 9

def quotient(a, b):
    q, r = divmod(a, b)
    assert not r
    return q

def inverse(a, b):
    d, u, v = a.xgcd(b)
    assert d == 1
    return u % b

P, d, centers = [X], [one], [one]
for p in range(1, N+1):
    centers.append(quotient(P[-1], prod(centers[i] for i in range(1, p) if p%i == 0)))
    d.append(2*d[-1]*P[-1])
    P.append(P[-1]**2 + X)

# Numerators of n L_n and of [t^n]1/S with common denominator d_n.
L, W = [0*one], [one]
for n in range(1, N+1):
    coeff = [quotient(d[n], d[k]*d[n-k]) for k in range(n)]
    L.append(n*one - sum(L[k]*coeff[k] for k in range(n)))
    W.append(-sum(W[k]*coeff[k] for k in range(n)))
    assert L[n].degree() == d[n].degree() - n
    assert 2**n * L[n].leading_coefficient() == (-1)**(n+1)*d[n].leading_coefficient()
    expected = prod(centers[p]**(n//p) for p in range(1, n+1) if n%p == 0)
    assert quotient(d[n], L[n].gcd(d[n])).degree() == expected.degree()
    assert (L[n]*expected)%d[n] == 0

def residue(num, den, p, order):
    # Expand at X=b+h. Use derivative coefficients to divide after h^order.
    ring = centers[p]
    def shift(a, j, k):
        result = []
        for i in range(j+k):
            if i>=j:
                result.append(a % ring)
            a = a.derivative()/(i+1)
        return result
    a = shift(num, 0, order)
    b = shift(den, order, order)
    u = inverse(b[0], ring)
    q = []
    for k in range(order):
        q.append(((a[k]-sum(q[i]*b[k-i] for i in range(k)))*u) % ring)
    return q[-1]

def multiply(a, b, mod):
    return [sum(a[i]*b[k-i] for i in range(k+1)) % mod for k in range(len(a))]

def multiplier(p, m):
    # Over Q[X]/C_p compute multiplier of f_{X+h} through 0 to order m.
    ring = centers[p]
    c = [X % ring, one] + [Poly() for _ in range(m-1)]
    z = [Poly() for _ in range(m+1)]
    for _ in range(m+1):
        lam = [one] + [Poly() for _ in range(m)]
        for i in range(p):
            lam = multiply(lam, [2*v for v in z], ring)
            z = [v+a for v, a in zip(multiply(z,z,ring), c)]
    return lam

for p in range(1, N+1):
    C = centers[p]
    m = N//p
    lam = multiplier(p,m)
    assert lam[0] == 0 and lam[1] == d[p].derivative() % C
    u = inverse(lam[1], C)
    g = [Poly() for _ in range(m+1)]
    for j in range(1,m+1):
        # Solve lambda(g(t)-b)=t successively.
        v = g[:]
        term = Poly()
        for k in range(2,j+1):
            v = multiply(v, g, C)
            term += lam[k]*v[j]
        g[j] = (u*((1 if j==1 else 0)-term)) % C
        n = p*j
        assert residue(L[n], n*d[n], p, j) == g[j]
    A = [inverse(d[r], C) for r in range(p)]
    h = []
    for i in range(N-p+1):
        a = (1 if i==0 else -1 if i==p else 0)*one
        h.append((a - sum(A[r]*h[i-r] for r in range(1,min(p,i+1)))
                  + (sum(A[r]*h[i-p-r] for r in range(min(p,i-p+1)))/2
                     if i>=p else 0)) % C)
        n = p+i
        R = quotient(d[n], C**(n//p-1))
        w = quotient(W[n], C**(n//p-1))
        assert residue(w, R, p, 1) == (-u*h[i])%C
    print('Period',p, 'centers',C.degree(),'inverse coefficients checked through',m)
    if p==3:
        print(C,u)
        def trace(v):
            return sum(((v*X**i)%C)[i] for i in range(3))
        norm = (trace(u)**3-3*trace(u)*trace(u*u)+2*trace(u**3))/6
        E = (u**2+2*inverse(u,C)*norm)%C
        assert E == (15*X**2 + 9*X - 4)/1472
        print('E3',E,'at the unique real root')

def real_count(c):
    """Sturm count from the signs at the two infinities."""
    seq = [c, c.derivative()]
    while seq[-1].degree():
        r = -(seq[-2] % seq[-1])
        seq.append(r / abs(r.leading_coefficient()))
    def changes(direction):
        signs = [t.leading_coefficient() * direction**t.degree() > 0 for t in seq]
        return sum(i != j for i, j in zip(signs, signs[1:]))
    return changes(-1) - changes(1)

real = {p: real_count(centers[p]) for p in range(1, N+1, 2)}
for p in real:
    assert sum(q * real[q] for q in real if p % q == 0) == 2**(p-1)
print("Real centers by odd period", real)

def valuation(n, l):
    assert n > 0
    value = 0
    while n % l == 0:
        n //= l
        value += 1
    return value

for ell in (3, 5, 7, 11, 13, 1093, 3511):
    loss = valuation(2**(ell - 1) - 1, ell) - 1
    for k in (1, 2, 3, 4):
        # Compute v_ell of the real count using only modular powers.
        p = ell**k
        exponent = p - p//ell
        test = pow(2, exponent, ell**(k+loss+1)) - 1
        assert valuation(test, ell) == k + loss
    print("Odd prime", ell, "lost powers", loss)
