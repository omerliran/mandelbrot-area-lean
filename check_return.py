"""Exact finite checks of Return.md. Run with python-flint."""

from math import comb
from flint import fmpq as Q, fmpq_mpoly_ctx

ring = fmpq_mpoly_ctx.get(("c", "d"))
c, d = ring.gens()  # independent variables c and conjugate(c)
one, zero = c**0, c*0


def matrix(n):
    return [[zero]*n for _ in range(n)]


def identity(n):
    return [[one if i == j else zero for j in range(n)]
            for i in range(n)]


def product(a, b):
    bt = list(zip(*b))
    return [[sum((x*y for x,y in zip(row,col) if x and y), zero)
             for col in bt] for row in a]


def restrict(a, ids):
    return [[a[i][j] for j in ids] for i in ids]


def weighted_matrix(n, dyadic):
    size = 2**n
    a = matrix(size)
    for i in range(size):
        k = ((i+1) & -(i+1)).bit_length()-1
        if i+1 < size:
            a[i+1][i] = one*Q(2,2**k)
        for r in range(1,k+1):
            a[i+2-2**r][i] = -one*Q(2,2**r)
        if dyadic:
            for j in range(size):
                a[j][i] = a[j][i]*Q(2**j.bit_length(),2**i.bit_length())
    return a


def direct(n, dyadic, order):
    j = weighted_matrix(n,dyadic)
    size = len(j)
    b = matrix(2*size)
    for a in range(size):
        for k in range(size):
            b[a][size+k] = b[size+k][a] = j[a][k]
        b[a][size+a] -= c
        b[size+a][a] -= d
    ids = [0,1,size-1,size,size+1,2*size-1]
    value = identity(2*size)
    out = [restrict(value,ids)]
    for _ in range(order):
        value = product(value,b)
        out.append(restrict(value,ids))
    return out


def join(left, right, n, dyadic):
    # In the doubled self-adjoint matrix there are four crossing entries.
    x = Q(1,2**n)
    u, v = (-4*x*x,8*x) if dyadic else (-2*x,4*x)
    edges = [(1,11,u),(11,1,u),(6,5,v),(5,6,v)]
    free = [[a+[zero]*6 for a in l]+[[zero]*6+b for b in r]
            for l,r in zip(left,right)]
    keep = [0,1,8,3,4,11]
    cols = [[row[j] for j in keep] for row in free[0]]
    out = [cols]
    # First crossing. Store just columns at the new marked vertices.
    for k in range(1,len(free)):
        cols = [[row[j] for j in keep] for row in free[k]]
        for t in range(k):
            rem = out[k-1-t]
            for src,dst,w in edges:
                for i,row in enumerate(free[t]):
                    if not row[src]:
                        continue
                    a = row[src]*w
                    for j,y in enumerate(rem[dst]):
                        if y:
                            cols[i][j] += a*y
        out.append(cols)
    return [[part[i] for i in keep] for part in out]


def contraction(n, order):
    j = weighted_matrix(n,True)
    size = len(j)
    a = [row[:] for row in j]
    b = list(map(list,zip(*j)))
    for i in range(size):
        a[i][i] -= c
        b[i][i] -= d
    h = product(a,b)
    for i in range(size):
        for k in range(size):
            h[i][k] = int(i==k)-h[i][k]*Q(1,64)
    h0 = restrict(h,list(range(1,size)))
    p, p0 = identity(size), identity(size-1)
    m, trace = [one], [zero]
    for _ in range(order):
        p, p0 = product(h,p), product(h0,p0)
        m.append(p[0][0])
        trace.append(sum(p[i][i] for i in range(size))
                     -sum(p0[i][i] for i in range(size-1)))
    return m, trace


def traces(m):
    # Coefficients of s m'(s)/m(s).
    out = [zero]
    for k in range(1,len(m)):
        out.append(k*m[k]-sum(out[j]*m[k-j] for j in range(1,k)))
    return out


def moments(marked):
    return [sum(comb(k,j)*Q(-1,64)**j*marked[2*j][0][0]
                for j in range(k+1))
            for k in range(len(marked)//2+1)]


def extrapolate(rows):
    # Nodes 2^(-n), 2^(-n-1), ... . Eliminate each power in turn.
    for j in range(1,len(rows)):
        ratio = 2**j
        rows = [(b*ratio-a)*Q(1,ratio-1) for a,b in zip(rows,rows[1:])]
    return rows[0]


def project(poly):
    return sum((v*Q(4**(i+1),i+1)
                for (i,j),v in poly.to_dict().items() if i == j),Q(0))


def returns(m):
    u = [zero]
    for k in range(1,len(m)):
        u.append(m[k]-sum(u[j]*m[k-j] for j in range(1,k)))
    assert u[1] == 1-c*d*Q(1,64)
    assert u[2] == c*d*Q(1,256)
    return u


def verify(order):
    a, b = direct(2,False,2*order), direct(2,True,2*order)
    rows = {2:moments(b)}
    for n in range(3,6*order+5):
        a, b = join(a,a,n,False), join(b,a,n,True)
        rows[n] = moments(b)
        if n <= 4:
            assert a == direct(n,False,2*order)
            assert b == direct(n,True,2*order)
            m, delta = contraction(n,order)
            assert m == rows[n] and delta == traces(m)

    m = [one]
    for k in range(1,order+1):
        values = [rows[n][k] for n in range(2*k+2,6*k+5)]
        exact = extrapolate(values[:-2])
        assert exact == extrapolate(values[1:-1]) == extrapolate(values[2:])
        m.append(exact)
    u = returns(m)
    # Independently expand s U'/(1-U).
    delta = [zero]
    for k in range(1,order+1):
        delta.append(k*u[k]+sum(u[j]*delta[k-j] for j in range(1,k)))
    assert traces(m) == delta
    assert all(0 <= project(v) <= 4 for v in u+delta)
    assert project(delta[1]) == Q(31,8)
    # First dyadic tail that is absent in finite principal compressions.
    # ||J*e1||^2 = 16 + sum_{k>=1} 16^{1-k} = 256/15.
    # The diagonal entry J[1,1] = -1 contributes the two linear terms.
    assert u[3] == c*d*Q(1,256)*(1-(c*d+c+d+Q(256,15))*Q(1,64))
    print("Two sizes passed all direct matrix and polynomial tests.")
    print(order, "exact dyadic extrapolations and trace identities passed.")


if __name__ == "__main__":
    verify(10)
