"""Exact rational bounds on the period-four-modulo-eight correction.

Input is the period summary from merge.cpp. Area bounds are unconditional
given the checked summary. Correction intervals are conditional on the
indicated upper bound for the attracting area.
"""

from fractions import Fraction as Q
from pathlib import Path
import argparse

from accumulate import atan, PI

PI_HI = 16 * atan(5, 39) - 4 * atan(239, 14)


def apery(terms=160):
    """Euler's transform of the alternating zeta series with a geometric remainder."""
    row = [Q(1, n**3) for n in range(1, terms + 1)]
    s = Q(0)
    for n in range(1, terms + 1):
        s += row[0] / (1 << n)
        row = [x - y for x, y in zip(row, row[1:])]
    return 4 * s / 3, 4 * (s + Q(1, 1 << terms)) / 3


def constants():
    a, b = apery()
    v, w = PI**4 / 90, PI_HI**4 / 90
    lower = 3 * PI / 8 + PI * (a - 1) / (2 * (2 * w - a))
    upper = 3 * PI_HI / 8 + PI_HI * (b - 1) / (2 * (2 * v - b))
    g = 14 * a / (15 * w) - 1
    h = 14 * b / (15 * v) - 1
    # Each denominator and each numerator used in multiplication is positive.
    if not (1 < a < b < 2 * v and 0 < g < h < 1 and 14 * a > 15 * w):
        raise ArithmeticError("constant range")
    trials = [
        (lower - Q(2, 1625), upper - Q(2, 1625)),
        (
            lower - PI_HI * (14 * b - 15 * v) / (1575 * (2 * v - b)),
            upper - PI * (14 * a - 15 * w) / (1575 * (2 * w - a)),
        ),
    ]
    return g, h, trials


def read_summary(path):
    counts = [0] * 4
    amounts = [0] * 4
    totals = [0] * 4
    prev = 0
    done = False
    with path.open() as stream:
        for line in stream:
            label, *fields = line.split()
            row = list(map(int, fields))
            if done or len(row) != len(totals) or min(row) < 0:
                raise ValueError("malformed summary")
            if label == "total":
                if row != totals:
                    raise ValueError("mismatched totals")
                done = True
                continue
            p = int(label)
            if p <= prev or not row[0] <= row[1] <= 2 * row[0]:
                raise ValueError("period or multiplicity")
            prev = p
            totals = [a + b for a, b in zip(totals, row)]
            if p == 1:
                if row[1] != 1 or row[-1] * 8 > 3 * 2**120:
                    raise ValueError("cardioid record")
                continue
            k = min(3, (p & -p).bit_length() - 1)
            counts[k] += row[1]
            amounts[k] += row[-1]
    if not done or not prev:
        raise ValueError("missing total or periods")
    return counts, amounts


def decimal(q, upper=False, digits=26):
    scale = 10**digits
    a = -((-q * scale) // 1) if upper else (q * scale) // 1
    b, c = divmod(abs(a), scale)
    return ("-" if a < 0 else "") + f"{b}.{c:0{digits}d}"


def correction(x, g, h, rest):
    # In C2 each unit of omitted area has a coefficient in [-lambda,1-g].
    a, b, c, _ = x
    low = (1 - h) * c - (1 + h) / 16 * (b + a / 8 + PI_HI / 16 + rest)
    high = (1 - g) * (c + rest) - (1 + g) / 16 * (b + a / 8 + PI / 16)
    return low, high


def display(path):
    counts, amounts = read_summary(path)
    g, h, trials = constants()
    x = [t * PI / (1 << 120) for t in amounts]
    lower = 3 * PI / 8 + sum(x)
    for name, n, t, y in zip(("X0", "X1", "X2", "Q"), counts, amounts, x):
        print(name, n, t, decimal(y))
    print("Complement of X2 including cardioid >=", decimal(lower - x[2]))
    print("Area >=", decimal(lower))
    print(
        "Candidate distance",
        decimal(trials[0][0] - trials[1][1]),
        decimal(trials[0][1] - trials[1][0], True),
    )
    for j, (a, b) in enumerate(trials, 1):
        print(f"Candidate {j}", decimal(a), decimal(b, True))
        if b < lower:
            print("Excluded by the lower bound")
            continue
        rest = b - lower
        lo, hi = correction(x, g, h, rest)
        print("Residual budget under ceiling <=", decimal(rest, True))
        print("Under this ceiling C2 lies in", decimal(lo), decimal(hi, True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("summary", type=Path)
    display(parser.parse_args().summary)
