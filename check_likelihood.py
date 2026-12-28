"""Exact checks of the binomial and stopping identities. Needs python-flint.

Use check_cells.py from this directory. Run with python -B check_likelihood.py.
"""
from math import comb, factorial as fact
from flint import fmpq as Q, fmpq_mat as Matrix
from check_cells import colors, inverse, multiply


def rising(n, k):
    return fact(n+k-1) // fact(n-1)


def normalized_kernel(n, scale, weight):
    # Same diagonal gauge as check_cells.py. The adjoint must include
    # the Gram matrix of that change of coordinates.
    data, phases = colors(n)
    a = Matrix(n,n)
    gram = Matrix(n,n)
    for j in range(n):
        gram[j,j] = 2 if j%2 else 1
        hop = 1 if j%2 else 2
        for k in range(j+1,n):
            _, b, c, d = multiply(inverse(data[j]),data[k])
            dist = k-j
            g = (-1)**(dist//2)*phases[j]*phases[k]*weight**dist / scale
            a[j,k] = g*b if not dist%2 else -g*hop*((d-c)//2)
    return a, gram.inv()*a.transpose()*gram


def identity(n):
    m = Matrix(n,n)
    for j in range(n):
        m[j,j] = 1
    return m


def trace(m):
    return sum(m[j,j] for j in range(m.nrows()))


def reciprocal(d, a, ast, cutoff):
    # Logarithmic derivative of 1/det(I - sD - tA - uA*).
    n = a.nrows()
    letters = (d, a, ast)
    powers = {(0,0,0): identity(n)}
    series = {(0,0,0): Q(1)}
    traces = {}
    for order in range(1, 2*cutoff+1):
        new = {}
        for key, p in powers.items():
            for i, m in enumerate(letters):
                nxt = tuple(x + int(i==j) for j,x in enumerate(key))
                if nxt[0] + max(nxt[1:]) > cutoff:
                    continue
                if nxt in new:
                    new[nxt] += p*m
                else:
                    new[nxt] = p*m
        powers = new
        for key, p in powers.items():
            value = trace(p)
            if value:
                traces[key] = value
        for key in powers:
            acc = Q(0)
            for (b,l,r), t in traces.items():
                acc += t*series.get((key[0]-b,key[1]-l,key[2]-r),0)
            if acc:
                series[key] = acc/order
    return {(s,b):series.get((s,b,b),Q(0))
            for s in range(cutoff+1) for b in range(cutoff-s+1)}


def symmetric_sizes(u, a, ast, cutoff):
    # Convert (8) from monomials to powers of (1-x)/x.
    sizes = {}
    aa = [a**i for i in range(cutoff+1)]
    ab = [ast**i for i in range(cutoff+1)]
    for l in range(cutoff+1):
        for p in range(l+1):
            size = sum((-1)**(l-b-p)*comb(l-b,p)*u[l-b,b]
                       for b in range(l-p+1))
            assert size >= 0
            sizes[l,p] = size
        assert sizes[l,0] == int(l == 0)
        if l:
            assert sizes[l,1] == trace(ab[l]*aa[l])
        if l >= 2:
            # Direct trace on symmetric pairs using (I + swap)/2.
            s = Q(0)
            for i in range(1,l):
                for j in range(1,l):
                    x, y = ab[i]*aa[j], ab[l-i]*aa[l-j]
                    s += trace(x)*trace(y)+trace(x*y)
            assert 2*sizes[l,2] == s
    return sizes


def check_binomial(n, m, cutoff, u, w, sizes):
    for j in range(cutoff+1):
        val = Q(0)
        val2 = Q(0)
        for l in range(j+1):
            for b in range(l+1):
                val += (comb(j,l)*fact(l)*(-1)**(l-b)*rising(n-m,b)
                        *u[l-b,b]/rising(n,l+b))
                val2 += (comb(j,l)*fact(l)*(-1)**b*rising(l+m,b)
                         *rising(n-m,l-b)*sizes[l,b]/rising(n,2*l))
        assert val == val2 and val >= 0
        # The factor scale^(-2m) cancels in this comparison.
        integral = val*fact(n-m-1)*fact(j+m-1)/(fact(n-1)*fact(j))
        bernoulli = sum(w[j-b,b]*fact(j+m-1)*fact(n+b-m-1)
                        / fact(n+b+j-1) for b in range(j+1))
        assert integral == bernoulli


def check_stops(n, cutoff, w):
    survivors = {}
    direct = [Q(0),Q(0)]
    for t in range(n+cutoff+1):
        section = [Q(0),Q(0)]
        for j in range(t+1):
            f = t-j
            new = w.get((j-f+n,f-n),Q(0))
            total = (int(t==0)+survivors.get((j-1,f),Q(0))
                     +survivors.get((j,f-1),Q(0)))
            assert 0 <= new <= total <= comb(t,j)
            survivors[j,f] = total-new
            if f >= n:
                for m in (1,2):
                    beta = Q(fact(j+m-1)*fact(f-m-1),fact(t-1))
                    direct[m-1] += beta*new
                    section[m-1] += beta*(comb(t,j)-survivors[j,f])
        assert direct == section
    return len(survivors)


def check_case(n, weight, scale, cutoff):
    a, ast = normalized_kernel(n, scale, weight)
    u = reciprocal(ast*a, a, ast, cutoff)
    w = reciprocal(identity(n)-ast*a, a, ast, cutoff)
    sizes = symmetric_sizes(u, a, ast, cutoff)
    for m in (1,2):
        check_binomial(n, m, cutoff, u, w, sizes)
    return check_stops(n, cutoff, w)


if __name__ == "__main__":
    cells = 0
    for n,cutoff in ((4,10),(8,9),(16,6)):
        for weight,scale in ((Q(1),2*n),(Q(1,2),4),(Q(3,4),8)):
            cells += check_case(n,weight,scale,cutoff)
    print("Nine exact tests of both moments and symmetric pair traces passed.")
    print(cells, "stopping cells and all total-time sections passed.")
