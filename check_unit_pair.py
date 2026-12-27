"""Finite exact checks for UnitPair.md. Requires python-flint."""
from math import gcd
from flint import fmpz_poly

x = fmpz_poly([0, 1])


def exact(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def orbit(n):
    t = [x]
    for _ in range(n):
        t.append(t[-1]**2+x)
    return t


def check_pairs(t):
    for n in range(1, len(t)):
        for k in range(1, n+1):
            m = n-k
            d = t[gcd(m+1, k)-1]
            a = exact(t[n]+t[m], d)
            b = exact(t[n], d)
            assert a.degree() == b.degree()
            assert a[0] == 2 and b[0] == 1
            assert a.gcd(a.derivative()).degree() == b.gcd(b.derivative()).degree() == 0
            assert abs(a.resultant(b)) == 1
            assert a.degree()-(a-b).degree() == 2**n-2**m
            for j in range(k):
                if k % (j+1) == 0:
                    assert not (a-2*b) % t[j]


def check_portraits(t):
    for p in (2, 3, 5, 7):
        for m in range(len(t)-p-1):
            def dyn(j):
                return exact(t[j+p]-t[j], t[j+1]-t[j])
            h = exact(t[m+p]+t[m], t[m+1]+t[m])
            assert dyn(m)*h == dyn(m+1)
            if (m+1) % p == 0:
                assert not h % exact(t[p-1], x)
            else:
                assert h.gcd(t[p-1]).degree() == 0


def check_change(t):
    # p=2. Multiplicity of 2-period centers in X is three.
    # h=6 is a common multiple of all required periods here.
    p, h = 2, 6
    u = fmpz_poly([1])
    for m in range(1, 1+h):
        u *= exact(t[m+2]+t[m], t[m+1]+t[m])
    v = exact(t[2+h], t[2])
    assert u.degree() == v.degree()
    assert u.degree()-(u-v).degree() == 2
    assert v.gcd(v.derivative()).degree() == 0
    assert u[0] == v[0] == 1
    assert not u % ((x+1)**3)
    assert abs(u.resultant(v)) == 1


if __name__ == "__main__":
    marks = orbit(9)
    check_pairs(marks[:8])
    check_portraits(marks)
    check_change(marks)
    print("Exact unit pairs, period factors and telescoping checked.")
