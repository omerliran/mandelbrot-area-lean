"""Heuristic checks of small formulas for the single value F(1).

Input taken from https://hsing.org/mandelbrot-area/ (October 2025 update).
The reported interval is statistical. This program supplies no rigorous
bounds or equalities, including when a numerical match is found.
"""

from fractions import Fraction
from itertools import combinations, product
from math import exp, gamma, gcd, log, pi, sqrt

from third_moment import moments

AREA = 1.5065918902
ERROR = 0.0000000054


def agm(x: float, y: float) -> float:
    for _ in range(10):
        x, y = (x + y) / 2, sqrt(x * y)
    return x


CONSTANTS = {
    "pi": pi,
    "1/pi": 1 / pi,
    "pi^2": pi**2,
    "1/pi^2": 1 / pi**2,
    "log(2)": log(2),
    "log(2)^2": log(2)**2,
    "log(2)/pi": log(2) / pi,
    "sqrt(2)": sqrt(2),
    "sqrt(3)": sqrt(3),
    "sqrt(5)": sqrt(5),
    "Catalan": 0.915965594177219,
    "zeta(3)": 1.202056903159594,
    "Gamma(1/4)^4/pi^3": gamma(1/4)**4 / pi**3,
    "Gamma(1/3)^3/pi^2": gamma(1/3)**3 / pi**2,
    "K(1/2)/pi": 0.5 / agm(1, sqrt(3) / 2),
    "exp(-pi)": exp(-pi),
}


def linear_forms(target: float):
    """Return (number checked, matches) for primitive linear combinations."""
    # A match is only useful for proposing a candidate. Matching the
    # published estimate is neither necessary nor sufficient for equality.
    tests = hits = 0
    for q in range(1, 65):
        for (u, x), (v, y) in combinations(CONSTANTS.items(), 2):
            for b, d in product(range(-8, 9), repeat=2):
                a = round(q * target - b * x - d * y)
                if abs(a) > 32 or gcd(q, a, b, d) != 1:
                    continue
                tests += 1
                if abs(pi * ((a + b*x + d*y) / q - target)) <= ERROR:
                    hits += 1
                    print("Numerical match only", (a, b, u, d, v, q))
    return tests, hits


def main() -> None:
    period_three = float(moments(48)[1])
    CONSTANTS["period-three area / pi"] = period_three
    targets = [
        ("F(1)", 1 - AREA / pi),
        ("R/pi", AREA / pi - 7 / 16),
        ("R/pi minus period three", AREA / pi - 7 / 16 - period_three),
    ]
    for name, target in targets:
        print(name, target, "+/-", ERROR / pi)
        tests, hits = linear_forms(target)
        print("Linear forms checked, counting duplicates", tests, "matches", hits)
        for exponent in (1, 2, 3, 4):
            # Monotone transforms. Compare a rational candidate after
            # mapping back to the original scale.
            for quantity, scale in [(target, 1.0), (target*pi, pi)]:
                r = Fraction(quantity**exponent).limit_denominator(4096)
                error = pi * abs(float(r)**(1/exponent) / scale - target)
                if error <= ERROR:
                    print("Numerical match only", scale, exponent, r, error)


if __name__ == "__main__":
    main()
