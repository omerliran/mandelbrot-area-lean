"""Exact test of the displacement formula, using only rational matrices and SymPy."""
from math import comb, factorial
import sympy as sp


def angular_mean(p, x):
    """Constant coefficient of p((z+1/z)/2)."""
    return sum(v*sp.Rational(comb(k, k//2), 2**k)
               for (k,), v in sp.Poly(p, x).terms() if k % 2 == 0)


def check(a, b, order=4):
    """Source a cos(theta) + b cos(2 theta) through degree 2*order."""
    n = 4*order + 2
    size = n + 4*order
    L = sp.zeros(size)
    X = sp.zeros(size)
    G = sp.zeros(n)
    for k in range(1, size):
        X[k,k-1] = X[k-1,k] = sp.Rational(1, 2)
        L[k,k-1] = sp.Rational(1, 2)
        L[k-1,k] = -L[k,k-1]
        if k < n:
            G[k,k-1] = sp.Rational(2*k+1, 4)
            G[k-1,k] = -G[k,k-1]
    U = a*X + b*(2*X*X-sp.eye(size))
    comm = [L]
    for j in range(1, 2*order+1):
        A = comm[-1]
        comm.append((U*A-A*U)/j)
    inverse = [L[:n,:n].inv()]
    x = sp.symbols("x")
    for k in range(1, order+1):
        inverse.append(-inverse[0]*sum(
            (comm[2*i][:n,:n]*inverse[k-i] for i in range(1,k+1)), sp.zeros(n)))
        trace = (inverse[k]*G).trace()/2
        jumps = angular_mean((1-x*x)**(k-1)*(a+2*b*x)**(2*k), x)
        expected = sp.Rational(2**(2*k), 8*factorial(2*k))*jumps
        if k == 1:
            expected += sp.Rational(a*a+4*b*b, 8)
        # The characteristic function uses v = i(a sin(theta) + b sin(2 theta)).
        expected *= (-1)**k
        assert trace == expected, (a,b,k,trace,expected)
    return order


if __name__ == "__main__":
    print("Trace coefficients", sum(check(a,b) for a,b in
          ((1,0), (0,1), (1,1), (2,-3), (-1,4))))
