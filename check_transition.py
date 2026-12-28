"""Finite exact tests of Transition, Activity and Loops. Requires python-flint."""
from flint import fmpz_poly as Poly, fmpq as Q, fmpq_mat as Mat
from functools import lru_cache
from itertools import combinations, product
from math import prod, comb


def circle(d):
    """Enumerate every subset in Z[z]/(z^(2d)+1), d a power of two."""
    def mon(k):
        i, j = divmod(k, 2*d)
        return Poly([0]*j + [1 if i % 2 == 0 else -1])

    P = Poly([1] + [0]*(2*d-1) + [1])
    nodes = list(range(1, 4*d, 2))
    dist = {(i,j): 2-mon(i-j)-mon(j-i) for i,j in combinations(nodes,2)}
    mass = [Poly() for _ in range(d//2+1)]
    xmom = [Poly() for _ in mass]
    ymom = [Poly() for _ in mass]
    for s in combinations(nodes, d):
        w = Poly([1])
        for ij in combinations(s, 2):
            w = (w*dist[ij]) % P
        l = sum(4*d-i in s for i in s)//2
        xr = sum(mon(i)+mon(-i) for i in s)
        yi = sum(mon(i)-mon(-i) for i in s)
        mass[l] += w
        xmom[l] += (w*xr*xr) % P
        ymom[l] -= (w*yi*yi) % P
    assert all(p.degree()<=0 for p in mass+xmom+ymom)
    m, x, y = (Poly([int(p[0]) for p in row]) for row in (mass,xmom,ymom))
    q = Poly([0,1])
    assert m(1) == (2*d)**d
    assert m*(2*d)**(d//2) == m(1)*prod(
            2*d-(2*j+1)+(2*j+1)*q for j in range(0,d,2))
    assert x*(3+(2*d-3)*q) == m*(4*d)*q
    assert y*(2*d-1+q) == m*(4*d)
    return comb(2*d,d)


def vand(z):
    return prod(b-a for a,b in combinations(z,2))


def split_product(nodes, signs):
    return prod(vand([x for x,d in zip(nodes,signs) if d == k]) for k in (1,-1))


def pfaff(a):
    @lru_cache(None)
    def calc(I):
        if not I:
            return Q(1)
        return sum((-1)**(j+1)*a[I[0],I[j]]*calc(I[1:j]+I[j+1:])
                   for j in range(1,len(I)))
    return calc(tuple(range(a.nrows())))


def gas(z):
    """Activity (4) at arbitrary ordered abscissas with rational site weights."""
    n = len(z)
    b = [Q(i+2, n+3) for i in range(n)]
    u = [Q(2*i+1, i+4) for i in range(n)]  # exponentials of the sources
    value = Q(0)
    count = 0
    for t in product([-1,0,1],repeat=n):
        if sum(t):
            continue
        v = prod(b[i]*u[i]**k for i,k in enumerate(t) if k)
        v *= prod(Q(z[j]-z[i])**(t[j]*t[i])
                  for i,j in combinations(range(n),2))
        value += v
        count += 1
    s = Mat(n,n)
    c = Mat(n,n)
    for i,j in combinations(range(n),2):
        s[i,j] = 1
        s[j,i] = -1
        c[i,j] = b[i]*b[j]*(u[i]/u[j]+u[j]/u[i])/(z[j]-z[i])
        c[j,i] = -c[i,j]
    assert value == pfaff(s.inv()-c)/pfaff(s.inv())
    return count


def matchings(I):
    if not I:
        yield ()
        return
    for k in range(1,len(I),2):
        for a in matchings(I[1:k]):
            for b in matchings(I[k+1:]):
                yield ((I[0],I[k]),) + a + b


def signs(n):
    for p in combinations(range(n),n//2):
        yield tuple(1 if i in p else -1 for i in range(n))


def loops(z):
    """Check Loops (4) and (5) with integer Vandermondes by the incidence matrix."""
    n = len(z)
    ms = list(matchings(tuple(range(n))))
    ss = list(signs(n))
    c = Mat([[int(all(d[i]!=d[j] for i,j in m)) for m in ms] for d in ss])
    a = Mat([[split_product(z,d)] for d in ss])
    w = (c.transpose()*c).solve(c.transpose()*a)
    assert c*w == a and all(v>=0 for v in w.entries())
    sub = {m0 for m in ms for k in range(n//2+1) for m0 in combinations(m,k)}
    v = vand(z)
    count = 0
    for m0 in sub:
        remaining = [i for i in range(n) if all(i not in e for e in m0)]
        zr = [z[i] for i in remaining]
        factor = prod(z[j]-z[i] for i,j in m0) * vand(zr)
        for d in signs(len(remaining)):
            tagged = dict(zip(remaining,d))
            lhs = sum(w[k,0] for k,m in enumerate(ms)
                      if set(m0).issubset(m) and
                      all(i not in tagged or tagged[i]!=tagged[j] for i,j in m))
            assert lhs**2 * factor <= v * split_product(zr,d)**2
            count += 1
    return count


if __name__ == "__main__":
    z = [0,1,3,6,7,20,31,55,56,73]
    print("Circular subsets",sum(circle(d) for d in (2,4,8)))
    print("Neutral assignments",sum(gas(z[:n]) for n in (4,6,8)))
    print("Deletion estimates",sum(loops(z[:n]) for n in (4,6,8,10)))
