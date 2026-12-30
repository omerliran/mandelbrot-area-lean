"""Exact tests of GreenChannels (4a) and the lap factor in (18).

Use Python 3.10+ and python-flint 0.9.0 from this directory.
Each test works over the quotient by the full exact-period polynomial.
"""

from check_clock_sheets import Jets, X, centers, one, zero

if not __debug__:
    raise RuntimeError("Please enable assertions.")


def check_period(q, modulus, laps, max_shift):
    # Use c-b as the variable. Only the leading coefficient will need
    # conversion to the multiplier coordinate.
    count = laps + 3
    jets = Jets(modulus)
    c = jets.translate(X, count)
    multiplier = jets.cycle(q, 1)[-1][1]
    x = [[zero] * count]
    d = [[one] + [zero] * (count-1)]
    for _ in range((laps+1)*q + max_shift):
        y = jets.product(x[-1], x[-1], count)
        x.append([v+w for v, w in zip(y, c)])
        d.append(jets.product(d[-1], [2*v for v in x[-1]], count))

    spatial = d[q-1][0]
    assert (2*spatial*x[q][1]) % modulus == multiplier
    assert multiplier.gcd(modulus) == 1
    for i in range(q, len(x), q):
        assert not x[i][0] and x[i][1] == x[q][1]

    for m in range(laps+1):
        first = m*q+1
        power = multiplier**m % modulus
        for residue in range(q):
            product = d[m*q + residue]
            assert not any(product[:m])
            assert product[m] == d[residue][0]*power % modulus

        for shift in range(1, max_shift+1):
            diff = [u-v for u, v in zip(x[first+shift], x[first])]
            if shift % q:
                assert diff[0] == x[shift][0]**2 % modulus
                assert diff[0].gcd(modulus) == 1
            else:
                assert not any(diff[:m+2])
                assert (4*spatial**2*diff[m+2] - multiplier**(m+2)) % modulus == 0


if __name__ == "__main__":
    for q, mod in centers(6).items():
        check_period(q, mod, 5, 2*q + 1)
    print("Verified collision and lap formulas at all centers of periods 1 through 6.")
