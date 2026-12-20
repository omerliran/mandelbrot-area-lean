"""Independent sample verification by reverting the multiplier series in FLINT."""

from flint import acb, arb, acb_series, ctx
import sys


def advance(c, n):
    z, d = acb(0), acb(0)
    for i in range(n):
        if i and z.contains(0):
            raise ValueError("indeterminate period")
        d = 2 * z * d + 1
        z = z * z + c
    return z, d


def prove(row):
    n, x, y, t, k, _ = map(int, row.split())
    ctx.prec = 512 + 2 * n * (k + 2)
    ctx.cap = k + 1
    scale = arb(2) ** 80
    s = acb(arb(x) / scale, arb(y) / scale)
    c = s
    for j in range(12):
        z, d = advance(c, n)
        c = (c - z / d).mid()
        if abs(z / d) < arb(2) ** -(ctx.prec - n - 48):
            break
    z, d = advance(c, n)
    r = arb(2) ** -(ctx.prec - n - 80)
    C = acb(arb(c.real, r), arb(c.imag, r))
    _, dB = advance(C, n)
    if not abs(z / d) + abs(1 - dB / d) * r < r:
        raise ValueError("unable to isolate")
    if not abs(C - s) < 2 / scale:
        raise ValueError("different center")
    if k == 1:
        w = C
        prod = 2 * dB
        for j in range(n - 1):
            prod = prod * (2 * w)
            w = w * w + C
        b = 1 / (abs(prod) ** 2)
    else:
        # Iterating p steps fixes at least one more Taylor coefficient
        # of the cycle point since the multiplier is zero at the center.
        par = acb_series([C, 1])
        u = acb_series([0])
        for _ in range(k):
            for _ in range(n):
                u = u * u + par
            if not u[0].contains(0):
                raise ValueError("constant")
            u = acb_series([0] + [u[j] for j in range(1, k + 1)])
        lam = acb_series([1])
        for _ in range(n):
            lam = (2 * u) * lam
            u = u * u + par
        inv = lam.reversion()
        b = sum(j * abs(inv[j]) ** 2 for j in range(1, k + 1))
    if not (b * (arb(2) ** 120) >= t):
        raise ValueError("coefficient discrepancy")
    print(n, k, t, flush=True)


if __name__ == "__main__":
    for line in sys.stdin:
        prove(line)
