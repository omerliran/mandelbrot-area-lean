"""Exact tests of the disk moments. Requires python-flint."""
from flint import fmpq_mat as Mat, fmpq as Q, fmpz_poly as Poly
from itertools import combinations, product
from math import factorial as fact


def direct(d, g, order):
    """Sum all sign strings in Z[x]/(x^(2d)+1). d is a power of two."""
    def mon(k):
        i, j = divmod(k, 2*d)
        return Poly([0]*j + [1 if i % 2 == 0 else -1])

    p = Poly([1] + [0]*(2*d-1) + [1])
    moments = [Poly() for _ in range(order+1)]
    for signs in product([-1, 1], repeat=d):
        a = [sign*(2*i+1) for i, sign in enumerate(signs)]
        weight = Poly([1])
        for i, j in combinations(a, 2):
            weight = (weight * (2-mon(i-j)-mon(j-i))) % p
        mark = sum(b*(mon(i*k)-mon(-i*k)) for k,b in g.items() for i in a)
        for k in range(order+1):
            moments[k] += weight
            weight = (weight * mark) % p
    assert all(x.degree() <= 0 for x in moments)
    return [Q(x[0], fact(k)*moments[0][0]) for k,x in enumerate(moments)]


def add_entry(a, n, j, v):
    q, k = divmod(n, a.nrows())
    a[k,j] += v if q % 2 == 0 else -v


def tridiagonal(d, g, order, limiting):
    """Exponential by iterated commutators, then the determinant by traces."""
    b = Mat(2*d, d)
    a = Mat(d, 2*d)
    for j in range(d):
        add_entry(b, j, j, 1)
        a[j,j] = 1 if j == 0 else Q(1,2)
        if j:
            add_entry(b, -j, j, 1)
            a[j,2*d-j] = Q(-1,2)
    assert a*b == Mat(d, d, [int(i==j) for i in range(d) for j in range(d)])

    def coeff(p):
        k = (p+2*d) % (4*d) - 2*d
        return Q(1 if k>0 else -1,2) - (0 if limiting else Q(k,4*d))

    l = Mat(2*d,2*d)
    f = Mat(2*d,2*d)
    for j in range(2*d):
        add_entry(l, j+1, j, coeff(2*j+1))
        add_entry(l, j-1, j, -coeff(2*j-1))
        for k,v in g.items():
            add_entry(f, j+k, j, v)
            add_entry(f, j-k, j, -v)
    m = [(a*l*b)]
    for n in range(1,order+1):
        l = (f*l-l*f)/n
        t = a*l*b
        if n % 2:
            assert t == Mat(d,d)
        if limiting:
            # Discard the spurious jump at the far wall of the frequency grid.
            for i in range(d):
                for j in range(d):
                    if max(i,j) >= d//2:
                        t[i,j] = 0
            assert all(not t[d//2-1,j] and not t[j,d//2-1] for j in range(d))
        m.append(t)
    inv = [m[0].inv()]
    series = [Q(1)]
    # z'/z = tr(M' M^{-1})/2
    deriv = []
    for n in range(1, order+1):
        t = Mat(d,d)
        u = Mat(d,d)
        for i in range(1,n+1):
            prod = m[i]*inv[n-i]
            t += prod
            u += prod*i
        inv.append(-inv[0]*t)
        deriv.append(sum(u[i,i] for i in range(d))/2)
        series.append(sum(deriv[j]*series[n-1-j] for j in range(n))/n)
    return series


if __name__ == "__main__":
    for d in [2,4,8]:
        for g in [{1:1},{1:2,2:-1,3:2},{2:1,3:-3,5:1,8:2}]:
            assert direct(d,g,8) == tridiagonal(d,g,8,False)
    print("Sign string enumerations agree with the Pfaffian square through order 8.")
    for g in [{1:3},{1:2,2:-1,3:2},{2:1,3:-3,5:1}]:
        h = -sum(k*v*v for k,v in g.items())
        expected = [Q(h**(j//2),fact(j//2)) if j%2==0 else Q(0) for j in range(9)]
        assert tridiagonal(16*max(g)+10,g,8,True) == expected
    print("Limiting determinant agrees with the Gaussian through order 8.")
