"""Exact coefficient tests for ReturnProcess. Requires python-flint."""

from collections import defaultdict
from math import comb

from flint import ctx, fmpq, fmpq_series as Series


def choose(a, b):
    return comb(a, b) if a >= 0 else (-1)**b * comb(b-a-1, b)


def excursion_series(order):
    """Dynamic programming in total cost. Do not use the critical orbit."""
    current = {(0, 0): 1}
    ordinary, tilted = [0]*order, [0]*order
    for j in range(1, order):
        if not current:
            break
        following = defaultdict(int)
        for (cost, l), ways in current.items():
            for m in range(order - cost - 1):
                count = ways * choose(m-1, 2*l)
                if not count:
                    continue
                new_cost = cost + m + 1
                if m == 0:
                    assert new_cost >= (1 << j) - 1
                    ordinary[new_cost] += fmpq(count, 1 << new_cost)
                    tilted[new_cost] += fmpq(count, 1 << (new_cost + j))
                else:
                    following[new_cost, m] += count
        current = following
    return Series(ordinary), Series(tilted)


def cyclic_series(n, b, order):
    """Closed paths for the signed local weight in (4)."""
    r, e = divmod(b, 2)
    step = 1 + r + e
    trace = [0]*order
    for start in range(order - n*step):
        current = {(0, start): 1}
        for j in range(n):
            following = defaultdict(int)
            for (cost, l), ways in current.items():
                choices = [start] if j == n-1 else range(order-cost-(n-j)*step)
                for m in choices:
                    new_cost = cost + step + m
                    if new_cost >= order:
                        continue
                    value = ways * choose(m-r-1, 2*l+e)
                    if value:
                        following[new_cost, m] += value
            current = following
        for (cost, end), count in current.items():
            assert end == start
            trace[cost] += fmpq(count, 1 << cost)
    return Series(trace)


def equal(f, g, order):
    assert min(f.prec, g.prec) >= order
    assert all(f[i] == g[i] for i in range(order))


def orbit_series(order):
    x = Series([0, 1])
    p = Series([1])
    d = 1
    while 2*d-1 < order:
        p = p*p - (x/2)**(2*d-1)
        d *= 2
    eta = (p.log()/d).exp()
    return x/(2*eta), 2-2*eta


def signed_test(order=18):
    # c = -1/u^2. Lift every sign configuration by successive square roots.
    ctx.cap = 2*order
    u = Series([0, 1])
    for n in range(1, 6):
        D = 1 << n
        sums = [Series([0]) for b in range(5)]
        for mask in range(D):
            signs = [1-2*((mask >> j) & 1) for j in range(n)]
            z = [Series([s]) for s in signs]
            for _ in range(ctx.cap):
                z = [s * (1 + u*z[(i+1) % n]).sqrt()
                     for i, s in enumerate(signs)]
            product = Series([D])
            for y in z:
                product *= y
            inv = u**n / product
            power = inv
            for b in range(len(sums)):
                sums[b] += power
                power *= inv
        total = Series([0])
        for b, value in enumerate(sums):
            total += value
            closed = cyclic_series(n, b, order)
            equal(-D**(b+1) * total, closed(2*u*u), 2*order)
    print("All signed cyclic sums match through n=5, b=4, x^17")


def series_test(order=100):
    ctx.cap = order + 5
    x = Series([0, 1])
    ordinary, tilted = excursion_series(ctx.cap)
    B, D = orbit_series(ctx.cap)
    equal(x*B.derivative()*(1-ordinary), B*(1-tilted), order+1)
    assert all(D[i] > 0 for i in range(1, order+1))
    L = (1-tilted)/(1-ordinary)
    equal(x*((L-1)/x).integral().exp()/2, B, order+1)
    original = 1/(B.reversion()/x)
    # Use reversion instead of the Laurent coefficient formula.
    for t in [fmpq(1), fmpq(3, 7), fmpq(-2, 5), fmpq(1, 3)]:
        step = 1 + t - t*D
        rev = (x/step).reversion()
        G = 2/(rev/x)
        residue = t + (1-t)*original
        exterior_power = Series([1])
        power = Series([1])
        for n in range(1, order):
            power *= step
            exterior_power *= residue
            assert (1-t)*power[n+1] == -t*exterior_power[n+1]
            assert G[n+1] == -2*power[n+1]/n
    power = Series([1])
    for n in range(1, order):
        power *= D
        assert power[n+1] == fmpq(n, 16 * (1 << (n-1)))
    print(f"Excursions, compound Poisson law and both Laurent residues OK through order {order}")


if __name__ == "__main__":
    series_test()
    signed_test()
