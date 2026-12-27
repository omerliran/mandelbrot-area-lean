"""Integer certificate and small rational identities for RotatedRoot.md."""
from fractions import Fraction as Q


def certificate(last=190):
    e = [[0]*(last+1) for _ in range(last+2)]
    total = 0
    for j in range(last+1):
        for n in range(1, j+2):
            l = j+1-n
            if n == 1:
                v = -1 if l == 0 else -2*sum(e[k][l-k] for k in range(1, l+1))
            else:
                v = e[n//2][l-n//2] << (2*n-1) if n%2 == 0 and 2*l >= n else 0
                v -= sum(e[k][t]*e[n-k][l-t]
                         for k in range(1, n) for t in range(l+1))
            e[n][l] = v
        total = 16*total + 4*j*sum(e[n][j+1-n]**2 for n in range(1, j+2))
    assert total > 9*16**last
    assert e[1][:3] == [-1, 2, -2]
    return total


def cusp():
    c = Q(1, 4)
    a = c*c+c
    b = a*a+c
    assert (a, b, b-a) == (Q(5, 16), Q(89, 256), Q(9, 256))
    u, v = 1, Q(1, 3)
    assert (u+v)**2/(4*u*v) == Q(4, 3)
    assert Q(1, 144)-Q(4, 1152) == Q(1, 288)


if __name__ == "__main__":
    cusp()
    print("Integer certificate verified through 190. Checksum", certificate() % 1_000_000_007)
