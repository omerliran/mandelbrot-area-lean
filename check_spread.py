"""Finite checks for Spread, SpreadPattern and SpreadGaps. Python 3.9+.

These test digit windows, rational normalization and positive energy.
No area estimate is used. No limiting or landing statement is assumed
to follow from the finite checks.
"""
from fractions import Fraction as Q
from itertools import product


def rational_sphere():
    for root in (3, 4, 6, 8):
        u = [Q(0), Q(0)] + [Q(j - 4, 2 * j + 1) for j in range(2, root**2)]
        q = sum(j * h * h for j, h in enumerate(u))
        v = [128 * h / (q + 64) for h in u] + [Q(8, root) * (q - 64) / (q + 64)]
        assert v[1] == 0 and sum(j * h * h for j, h in enumerate(v)) == 64


def periodic_pattern():
    for n in range(1, 7):
        d = 2**n
        radii = {k: 1 - Q(1, 2**k) for k in range(1, n + 1)}
        harmonic = sum(Q(1, k) for k in radii)
        assert sum(Q(min(k, l), k * l) for l in radii for k in radii) == 2 * n - harmonic
        positive = Q(0)
        for j in range(2, d + 1):
            weight = sum(t ** (j - 1) / k for k, t in radii.items()) / harmonic
            h = -(0, 1, -1)[j % 3] * weight / j
            positive += j * h * h
        expanded = sum(
            sum((r * s) ** (j - 1) / j for j in range(1, d + 1) if j % 3)
            / (k * l)
            for k, r in radii.items() for l, s in radii.items()
        )
        assert positive == expanded / harmonic**2 - 1


def small_law():
    for pairs in product(("01", "10"), repeat=8):
        bits = "01110" + "".join(pairs)
        lo = Q(int(bits, 2), 2 ** len(bits))
        for shift in range(1, len(bits) - 3):
            s = bits[shift:shift + 4]
            assert Q(int(s, 2) + 1, 16) < lo or Q(int(s, 2), 16) > 1 - lo


def paired_law(r):
    # Enumerate all r+1-letter windows, including transitions between
    # arbitrary words. Only letters inside a window affect the test.
    letters = {"A": (0, 0), "B": (1, 1), "R": (0, 1), "S": (1, 0)}
    length = r**2 + 1
    marker = "A" + "B" * (r - 2)
    start = marker + "R" + "S" * (2 * length + 4)
    middle = marker + "R" + "S" * (r - 1) + ("R" + "*" * (r - 4) + "S") * r
    words = ("RS" + middle, middle + "RS")
    assert all(len(x) == length and x.count("*") + 1 == length - 4 * r for x in words)
    patterns = set()
    for x, y in product(words, repeat=2):
        text = start + x + y
        for i in range(len(start) + length):
            patterns.add(text[i:i + r + 1])
    windows = set()
    for pattern in patterns:
        choices = ["RS" if ch == "*" else ch for ch in pattern]
        windows.update(product(*choices))
    threshold = (1 << (r - 1)) - 1
    for window in windows:
        first, second = zip(*(letters[ch] for ch in window))
        def label(bits):
            tail = sum(bit << (r - i) for i, bit in enumerate(bits) if i)
            return bool(bits[0]) ^ (tail >= threshold)
        assert label(first) == label(second), window
    return len(windows)


if __name__ == "__main__":
    rational_sphere()
    periodic_pattern()
    small_law()
    print("Checked rational first sums and the real digit law")
    print("Paired itinerary windows", {r: paired_law(r) for r in range(6, 13)})
