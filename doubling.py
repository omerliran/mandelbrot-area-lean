"""Numerical checks on a real sequence of approximate superattracting centers.

The reported scores only compare successive computed centers. No limiting
parameter or numerical value for the area is assumed. This is independent of
the Lean proofs, and the decimal calculations are not interval certificates.
"""

from decimal import Decimal, localcontext
from typing import NamedTuple


class Center(NamedTuple):
    period: int
    parameter: Decimal
    derivative: Decimal


def orbit(c: Decimal, period: int) -> tuple[Decimal, Decimal, Decimal]:
    """Return the critical return, parameter derivative and dynamical derivative."""
    z, sensitivity, dynamic = c, Decimal(1), Decimal(1)
    for _ in range(period - 1):
        twice = 2 * z
        sensitivity = twice * sensitivity + 1
        dynamic *= twice
        z = z * z + c
    return z, sensitivity, dynamic


def solve(period: int, start: Decimal, tolerance: Decimal) -> Center:
    c = start
    for _ in range(24):
        z, sensitivity, dynamic = orbit(c, period)
        if abs(z) <= tolerance:
            if period > 1 and abs(orbit(c, period // 2)[0]) <= tolerance.sqrt():
                raise ArithmeticError(f"near a lower-period center at period {period}")
            return Center(period, c, abs(2 * sensitivity * dynamic))
        c -= z / sensitivity
    raise ArithmeticError(f"Newton iteration failed at period {period}")


def sequence(depth: int, precision: int) -> list[Center]:
    with localcontext() as context:
        context.prec = precision
        tolerance = Decimal(10) ** (14 - precision)
        result = [solve(1, Decimal(0), tolerance), solve(2, Decimal(-1), tolerance)]
        for j in range(2, depth + 1):
            left, right = result[-2].parameter, result[-1].parameter
            step = right - left
            ratio = (left - result[-3].parameter) / step if j > 2 else Decimal(4)
            center = solve(2**j, right + step / ratio, tolerance)
            if not 0 < right - center.parameter < abs(step):
                raise ArithmeticError("unexpected spacing between roots")
            result.append(center)
        return result


def main() -> None:
    lower, upper = sequence(14, 58), sequence(14, 82)
    for x, y in zip(lower, upper, strict=True):
        if (abs(x.parameter - y.parameter) > Decimal("1e-40") or
                abs(x.derivative - y.derivative) > y.derivative * Decimal("1e-35")):
            raise ArithmeticError(f"precision disagreement at period {y.period}")
    print("period            center            |J(next)/J|      |J| times step")
    for a, b in zip(upper, upper[1:]):
        jump = (a.parameter - b.parameter) * a.derivative
        print(f"{a.period:6d}  {a.parameter: .17f}   "
              f"{b.derivative/a.derivative: .11f}    {jump: .11f}")


if __name__ == "__main__":
    main()
