"""Exact checks of the companion and the block balance equations. Requires sympy."""
from fractions import Fraction as Q
from sympy import Matrix, symbols, Poly


def extend(H, x):
    left = 1 / (x * H[-1])
    right = x / H[0]
    return [left * t for t in H] + [Q(1)] + [right * t for t in H]


def grow(edges, n):
    return (edges + [(i+n+1, j+n+1, v) for i, j, v in edges]
            + [(n, n-1, 1), (n+1, n, 1), (0, 2*n, -1)])


def check():
    c, u = symbols("c u")
    for start in (2, 3, Q(7, 4)):
        z = x = Q(start)
        n = 1
        H = [Q(1)]
        edges = [(0, 0, -1)]
        polynomial = Poly(1+c, c)
        for k in range(1, 8):
            assert n == len(H)
            assert z * H[0] == x * H[-1]
            assert len({(i, j) for i, j, v in edges}) == len(edges)
            # Diagonal variations of the full objective at this scaling.
            gradient = [Q(0)] * n
            for i, j, v in edges:
                flux = v*v * H[i] / H[j]
                gradient[i] += flux
                gradient[j] -= flux
            gradient[0] += z * H[0] / H[-1]
            gradient[-1] -= z * H[0] / H[-1]
            assert all(t == 0 for t in gradient)
            if start == 2 and n <= 31:
                A = Matrix.zeros(n)
                for i, j, v in edges:
                    A[i, j] = v
                A[0, n-1] += u
                assert A.charpoly(c).as_expr().expand() == (
                    polynomial.as_expr() - u)
            H = extend(H, x)
            edges = grow(edges, n)
            n = 2*n + 1
            x = x - 1 / z**2
            z = x * z**2
            assert x > 0 and z > 0
            polynomial = Poly(1 + c * polynomial.as_expr()**2, c)
        print("input squared", start, "full diagonal equations through size 127 OK")
    print("symbolic terminal determinants through size 31 OK")


if __name__ == "__main__":
    check()
