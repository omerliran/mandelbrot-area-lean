"""Sum the lower bounds after checking disjointness in each exact period.

A row consists of p, floor(x*2^80), floor(y*2^80), T, K, bits.
The checker has enclosed the unique center in radius 2^-108 of (x,y)
and proved area/pi >= T/2^120. We keep only centers separated in
one coordinate by at least four cells. Upper-half-plane representatives
are doubled only if they and their conjugates are separate from all
retained centers of the same exact period.
"""

from fractions import Fraction as Q
from collections import Counter
import sys


def atan(q, n):
    return sum(Q((-1) ** i, q ** (2 * i + 1) * (2 * i + 1)) for i in range(n))


# Machin's identity with alternating lower and upper approximants.
PI = 16 * atan(5, 38) - 4 * atan(239, 13)


def dec(t):
    a = t * PI / 2**120
    q, r = divmod(10**26 * a.numerator // a.denominator, 10**26)
    return f"{q}.{r:026d}"


class Aggregate:
    def __init__(self):
        self.bins = {}
        self.count = 0
        self.tiles = 0
        self.t = 0
        self.by_period = Counter()
        self.duplicates = 0

    def check(self, p, x, y):
        i = x // 4
        j = y // 4
        for a in (i - 1, i, i + 1):
            for b in (j - 1, j, j + 1):
                point = self.bins.get((p, a, b))
                if point and abs(point[0] - x) < 4 and abs(point[1] - y) < 4:
                    return False
        return True

    def add(self, p, x, y, t, k, prec):
        if not (p > 0 and y >= 0 and t > 0 and k > 0 and prec >= 192):
            raise ValueError("invalid row")
        if not self.check(p, x, y):
            self.duplicates += 1
            return False
        self.bins[p, x // 4, y // 4] = x, y
        self.tiles += 1
        # Reflection sends the grid interval [y-1,y+2] to [-y-2,-y+1].
        m = 1
        r = -y - 1
        if y >= 2 and self.check(p, x, r):
            self.bins[p, x // 4, r // 4] = x, r
            m += 1
        self.count += m
        self.t += t * m
        self.by_period[p] += t * m
        return True

    def read(self, path):
        old = self.t
        with open(path) as data:
            for s in data:
                self.add(*map(int, s.split()))
        return self.t - old


if __name__ == "__main__":
    z = Aggregate()
    for path in sys.argv[1:]:
        x = z.read(path)
        print(path, z.tiles, z.count, z.duplicates, dec(x), dec(z.t), flush=True)
    print(z.t, "units of pi / 2^120")
    print("periods up to", max(z.by_period))
    for k in range(4):
        print("v2", k, dec(sum(t for p, t in z.by_period.items() if (p & -p) == 2**k)))
