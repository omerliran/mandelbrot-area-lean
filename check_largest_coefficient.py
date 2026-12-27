"""Finite identities in LargestCoefficient and ResultantIndex.
Only Python's standard library is needed. No area approximation is performed.
"""
from fractions import Fraction
from itertools import permutations
from math import factorial, prod
from collections import defaultdict

def orbit_coefficients(m):
    p = [0, 1]
    for _ in range(m):
        c = [0] * (2*len(p)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(p):
                c[i+j] += x*y
        c[1] += 1
        p = c
    return p

def sylvester(p, L, signed):
    D = len(p)-1
    zero = (0,) * (L+2)
    state = {0: {zero: 1}}
    for row in range(L+D):
        follow = defaultdict(lambda: defaultdict(int))
        for mask, polynomial in state.items():
            offsets = range(D+1) if row < L else range(L+1)
            for k in offsets:
                col = row + k if row < L else row - L + k
                if (mask >> col) & 1:
                    continue
                f = (p[k] if k else (-1 if signed else 1)) if row < L else 1
                if signed and ((mask >> (col+1)).bit_count() & 1):
                    f = -f
                j = (0 if not k else None) if row < L else k+1
                target = follow[mask | (1 << col)]
                for a,val in polynomial.items():
                    b = list(a)
                    if j is not None:
                        b[j] += 1
                    target[tuple(b)] += f*val
        state = follow
    return {a:v for a,v in state[(1 << (D+L))-1].items() if v}

def independent_resultant(m, t, v):
    # Reduce P_m - t modulo the second polynomial and take the determinant
    # of multiplication on the smaller quotient. D is even.
    L = len(v)-1
    def remainder(poly):
        a = list(poly)
        while len(a) > L:
            q = a.pop()/Fraction(v[-1])
            for j in range(L):
                a[len(a)-L+j] -= q*v[j]
        return a+[0]*(L-len(a))
    z = remainder([0,1])
    x = z
    for _ in range(m):
        u = z+[0]*L
        for i,g in enumerate(x):
            for j,h in enumerate(x):
                u[i+j] += g*h
        x = remainder(u)
    x[0] -= t
    A = [remainder([0]*k+x) for k in range(L)]
    det = sum((-1)**sum(i>j for a,i in enumerate(s) for j in s[a+1:]) *
              prod(A[i][j] for i,j in enumerate(s))
              for s in permutations(range(L)))
    return v[-1]**(2**m)*det

def evaluate(polynomial, vals):
    return sum(c*prod(y**k for y,k in zip(vals,a))
               for a,c in polynomial.items())

def maximum_term_squared(p,L,s,T):
    D = len(p)-1
    state = {0: 1}
    for i in range(L+D):
        follow = defaultdict(int)
        entries = [T*T]+[v*v for v in p[1:]] if i<L else [
                    Fraction(s**j,factorial(j)) for j in range(L+1)]
        for mask,c in state.items():
            for j,w in enumerate(entries):
                col = j+(i if i<L else i-L)
                b = mask | (1 << col)
                if b != mask:
                    follow[b] = max(follow[b],c*w)
        state = follow
    return state[(1 << (L+D))-1]

def check(m,L):
    D = 2**m
    p = orbit_coefficients(m)
    coeff = sylvester(p,L,True)
    upper = sylvester(p,L,False)
    assert all(sum(a[1:])==D and 0<=a[0]<=L and
               a[0]*D<=sum(j*k for j,k in enumerate(a[1:])) and
               abs(c)<=upper[a] for a,c in coeff.items())
    for b in (1,2,3,5):
        v = [(-1)**(j+b)*(b+j*j+2) for j in range(L+1)]
        assert evaluate(coeff,[b]+v)==independent_resultant(m,b,v)
        for s in (1,D,2*D):
            T = 2**b
            phi = prod(max([T*T]+[p[k]**2*Fraction(i,s)**k
                                 for k in range(1,D+1)]) for i in range(1,L+1))
            exact = Fraction(s**L, factorial(L))**D*phi
            assert maximum_term_squared(p,L,s,T)==exact
    print(f'D={D}, L={L}, determinant and maximum product checked')

if __name__ == '__main__':
    for parameters in ((1,3),(2,3),(2,4),(3,2),(3,3)):
        check(*parameters)
