"""Search for failures of Radical.turan and the coefficient inequality.

Run python radical_test.py 18 200 with python-flint installed. All polynomial
and interval arithmetic here is integral. A word passing the order test is
only a candidate. This script makes no claim of realization or completeness
in dynamics. It checks finitely many coefficients, independently of Lean.
"""

import argparse
import itertools
from math import isqrt

import flint
from flint import fmpz_series as Series


def ordered(word):
    """The critical value should be smallest in signed lexicographic order."""
    orbit = word[::-1] + (0,)
    for i in range(1, len(orbit)):
        orientation = 1
        for first, later in zip(orbit, orbit[i:]):
            if first != later:
                if orientation * (first - later) > 0:
                    return False
                break
            orientation *= first
    return True


def catalan(g, size):
    """Newton iteration in Z[[x]] for h = g + h^2 and h(0) = 0."""
    h = Series([0])
    precision = 1
    while precision < size:
        precision = min(2 * precision, size)
        previous = Series(h.coeffs(), prec=precision)
        h = (g - previous**2) / (1 - 2 * previous)
    return h


def entries(word, degree):
    size = degree + 1
    flint.ctx.cap = size
    x = Series([0, 1])
    g = x
    product = 1 - 4 * x
    for sign in word:
        h = catalan(g, size)
        g = x * ((1 - sign) + 2 * sign * h)
        product *= 1 - 4 * g
    inverse = 1 / product
    return [int(inverse[i]) for i in range(size)]


def supported(word, u, v, bits):
    """Enclose each scaled radical at s = 4u/v, rounding outwards."""
    if not 0 < 4 * u <= v:
        return False
    scale = 1 << bits
    lower = upper = 0
    for sign in word + (0,):
        base = scale * (v - 4 * u)
        lo = (base + 4 * u * lower) // v
        hi = -(-(base + 4 * u * upper) // v)
        if lo <= 0:
            return False
        if sign == 0:
            return True
        a = isqrt(lo * scale)
        b = isqrt(hi * scale - 1) + 1
        lower, upper = (a, b) if sign > 0 else (-b, -a)
    raise ArithmeticError("Missing terminal factor")


def verify(word, degree):
    p = entries(word, degree)
    if min(p) <= 0:
        return f"nonpositive entry at {next(i for i, x in enumerate(p) if x <= 0)}"
    least = 0
    for i in range(1, degree):
        if p[i+1] * p[least] < p[i] * p[least+1]:
            least = i
    if not supported(word, p[least], p[least+1], max(192, 4 * degree)):
        return f"uncertified ratio at {least}"
    for i in range(1, degree):
        if p[i]**2 < p[i-1] * p[i+1]:
            return f"log-concavity failure at {i}"
    return None


def run(last, degree):
    if last < 2 or degree < 2:
        raise ValueError("Choose a last period and degree of at least 2")
    total = failures = 0
    for period in range(2, last + 1):
        count = 0
        for prefix in itertools.product((1, -1), repeat=period - 2):
            word = prefix + (-1,)
            if ordered(word):
                count += 1
                reason = verify(word, degree)
                if reason:
                    print(word, reason, flush=True)
                    failures += 1
        total += count
        print(f"period {period}, {count} words, {failures} cumulative failures", flush=True)
    print(f"{total} words through degree {degree}")
    return int(failures > 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("last", type=int, help="last period, inclusive")
    parser.add_argument("degree", type=int, help="last coefficient index, inclusive")
    args = parser.parse_args()
    raise SystemExit(run(args.last, args.degree))
