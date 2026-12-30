"""Exact certificates for the displacement of the exterior map. Python 3, assertions enabled."""

from fractions import Fraction as F
from math import factorial, gcd, isqrt

if not __debug__:
    raise RuntimeError("Run this certificate with Python assertions enabled.")

S = 1 << 160
dx = S >> 96
dy = S >> 56


class I:
    def __init__(self, a, b=None):
        self.a = a
        self.b = b if b is not None else a

    def __add__(self, o):
        return I(self.a + o.a, self.b + o.b)

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, o):
        return self + -o

    def __mul__(self, o):
        z = [i * j for i in (self.a, self.b) for j in (o.a, o.b)]
        return I(min(z) // S, -((-max(z)) // S))


def anchor(n, x):
    def test(p):
        q = p
        for j in range(n):
            q = q * q + p
        return q * q + p - q

    a = -(x + 2) * S // 10**12
    b = -(x - 2) * S // 10**12
    s = test(I(a)).a < 0
    while b - a > dx:
        u = (a + b) // 2
        if (test(I(u)).a < 0) == s:
            a = u
        else:
            b = u
    p = (a + b) // 2
    qa, qb = test(I(p - dx)), test(I(p + dx))
    assert qa.b < 0 < qb.a or qb.b < 0 < qa.a
    x = I(p - dx, p + dx)
    q = x
    A = I(S)
    B = I(0)
    y2 = I(0, dy * dy // S)
    for j in range(n + 18):
        if j == n:
            assert -2 * q.b * 100 >= 167 * S and -q.a <= S
        A, B = (
            I(S) + q * A + q * A - y2 * (A * B + A * B),
            q * B + q * B + A * A - y2 * B * B,
        )
        if j < n:
            q = q * q + x
    assert (A * A).a > 10000 * S and 0 < B.a and 100 * B.b < 32 * (A * A).a
    return p


def octant(a, b):
    x, y = abs(a), abs(b)
    h = 0 if 5 * y <= 2 * x else (2 if 5 * x <= 2 * y else 1)
    if a < 0:
        h = 4 - h
    return (h if b >= 0 else -h) % 8


def sector(x, l, h):
    y = (l + h) // 2
    d = h - y + dx
    X = x
    Y = y
    R = d
    prior = prior2 = 0
    for k in range(150):
        U = isqrt(X * X + Y * Y)
        if U - R >= 4 * S:
            if R * 16 <= U and prior2 < 4 * S:
                return k, octant(X, Y)
            return
        if R > S or U + R >= 4 * S and k and prior >= 4 * S:
            return
        prior2 = prior
        X, Y, R, prior = (
            (X * X - Y * Y) // S + x,
            (2 * X * Y) // S + y,
            ((2 * U + 2 + R) * R) // S + d + 3,
            U + R + 1,
        )


def angle(x):
    # recurse through successive vertical intervals, top to bottom
    boxes = [(dy, 4 * S)]
    previous = None
    count = 0
    while boxes:
        l, h = boxes.pop()
        data = sector(x, l, h)
        if data is None:
            if h - l <= dx:
                raise ArithmeticError((l / S, h / S))
            mid = (l + h) // 2
            boxes.extend([(l, mid), (mid, h)])
            continue
        k, p = data
        if previous is None:
            assert k == 0 and 1 <= p <= 3
        else:
            j, a = previous
            u = max(j, k)
            v = a << (u - j)
            step = 1 << (u - k)
            p += 8 * ((v - (p - 4) * step) // (8 * step))
            gap = (1 << (u - j)) + step
            assert abs(v - p * step) <= gap and abs(v - p * step) + gap < 8 * step
        previous = k, p
        count += 1
    return F(p - 1, 8 << k) - F(1, 1 << 26), F(p + 1, 8 << k) + F(1, 1 << 26), count


roots = [
    [2, 1543689012692],
    [8, 1727954141821],
    [8, 1798553464260],
    [7, 1875762032976],
    [6, 1920538736766],
    [10, 1945714205072],
    [6, 1958509587179],
    [8, 1970384897532],
    [7, 1980205587381],
    [9, 1986255836310],
    [7, 1989863772181],
    [9, 1992700939800],
    [8, 1995069132759],
    [10, 1996653424520],
    [8, 1997483031268],
    [10, 1998183192596],
    [9, 1998769155370],
    [11, 1999168374631],
    [9, 1999372005921],
    [11, 1999546393228],
    [10, 1999692452978],
    [12, 1999792418382],
    [10, 1999843091446],
    [12, 1999886641814],
    [11, 1999923126450],
]


def left_cuts():
    data = []
    total = 0
    for n, x in roots:
        p = anchor(n, x)
        a, b, k = angle(p)
        assert F(2, 5) < a < b < F(1, 2)
        data.append((F(p - dx, S), F(p + dx, S), a, b))
        total += k
    assert data[0][3] < F(21, 50)
    assert data[-1][1] + 2 < F(1, 10000)
    for (l, r, a, b), (L, R, A, B) in zip(data, data[1:]):
        assert R < l and b < A
        t = F(3142, 1000) * (1 - 2 * a)
        u = F(3141, 1000) * (1 - 2 * B)
        assert (-r) * (2 - t * t + t**4 / 12 - t**6 / 360 + L) > t * t / 100
        assert 2 * u - u**3 / 3 > 2 + r
    print("verified", len(data), total, data[0][:2])


def box(a, b):
    return I(a.numerator * S // a.denominator, -((-b.numerator * S) // b.denominator))


def cn(n):
    return I(n * S)


def sc(v, z):
    return box(F(v), F(v)) * z


E = I(-(S >> 40), S >> 40)
assert 55 * 4**35 * (1 << 40) < factorial(35)


def trig(t, m):  # m=0 cos, 1 sin
    assert -4 * S <= t.a <= t.b <= 4 * S
    x = (t.a + t.b) // 2
    r = t.b - x
    u = I(0)
    for n in range(34, -1, -1):
        u = u * I(x)
        if n % 2 == m:
            a = F((-1) ** (n // 2), factorial(n))
            u = u + box(a, a)
    return u + E + I(-r, r)


def expi(t):
    assert 0 <= t.a <= t.b <= S
    u = I(0)
    for n in range(34, -1, -1):
        a = F(1, factorial(n))
        u = u * t + box(a, a)
    return u + E


def art(d, sign):
    return sum(F(sign**k, (2 * k + 1) * d ** (2 * k + 1)) for k in range(20))


pi0 = 16 * art(5, -1) - 4 * art(239, -1)
ln0 = 2 * art(3, 1)
for w, n in ((pi0, 3141592653589), (ln0, 693147180559)):
    assert n * 10**4 + 1 < 10**16 * w < (n + 1) * 10**4 - 1
PI = box(F(3141592653589, 10**12), F(3141592653590, 10**12))
LN = box(F(693147180559, 10**12), F(693147180560, 10**12))


def arg(a, b):
    return sc(2, PI) * box(a, b)


def unit(t):
    return trig(t, 0), trig(t, 1)


def polar(r, t):
    x, y = unit(t)
    return r * x, r * y


def cparam(k, x, y):
    if k == 1:
        return sc(F(1, 4), sc(2, x) - x * x + y * y), sc(F(1, 2), y - x * y)
    return sc(F(1, 4), x) - cn(1), sc(F(1, 4), y)


def norm(x, y):
    return x * x + y * y


def test_box(x, y, ends):
    if all(25 * norm(x - a, y - b).b < 24 * S for a, b in ends):
        return True
    if y.b < 0:
        return True
    a, b = x, y
    for _ in range(12):
        if norm(a, b).a > 4 * S:
            return True
        if max(a.b - a.a, b.b - b.a) > S:
            return False
        a, b = a * a - b * b + x, sc(2, a * b) + y
    return False


def split(x):
    t = (x.a + x.b) // 2
    return I(x.a, t), I(t, x.b)


def disk(k, r, a, b):
    q = r.denominator
    h = sc(F(k, q), LN)
    t = arg(r, r)
    ends = [unit(arg(a, a)), unit(arg(b, b))]
    Q = [(I(-S, S), I(-S, S))]
    count = 0
    while Q:
        x, y = Q.pop()
        if norm(x, y).a > S:
            continue
        X, Y = polar(expi((x + cn(1)) * h), t + y * h)
        count += 1
        if test_box(*cparam(k, X, Y), ends):
            continue
        assert x.b - x.a > S >> 15, (k, r, x.a / S, y.a / S, a, b)
        Q.extend((u, v) for u in split(x) for v in split(y))
    return count


def interval(k, r, s, a, b, N):
    h = sc(F(k, N + 1), LN)
    t = arg(r, s) + I(-h.b, h.b)
    X, Y = polar(expi(I(0, 2 * h.b)), t)
    ends = [unit(arg(a, a)), unit(arg(b, b))]
    return test_box(*cparam(k, X, Y), ends)


def check(k, N=32):
    step = 2**k
    points = sorted(
        F(p, q) for q in range(2, N + 1) for p in range(1, q // 2 + 1) if gcd(p, q) == 1
    )
    T = F(1, step - 1)
    E = F(step - 1, step**2 - 1)
    excess = (T - E) / 2 - sum(
        (F(step - 1, step ** (k0.denominator) - 1) for k0 in points[:-1]), F(0)
    )
    assert excess > 0
    s = F(0)
    pos = (1 - T) / 2
    count = 0
    for r in points:
        assert interval(k, s, r, pos, pos + excess, N), (
            k,
            s,
            r,
            float(pos),
            float(excess),
        )
        if r == F(1, 2):
            break
        w = F(step - 1, step**r.denominator - 1)
        n = disk(k, r, pos, pos + w + excess)
        count += n
        pos += w
        s = r
    print(k, count, len(points))


if __name__ == "__main__":
    left_cuts()
    check(1)
    check(2)
