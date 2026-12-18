"""Search for low-height identities for the period-three integral alone.

Use an integer meet-in-the-middle search after rounding each real entry
to 54 decimal places. This is a diagnostic, separate from the Lean proof.
"""

from decimal import Decimal, localcontext
from itertools import product

from third_moment import moments, root


def partial_sums(values, height):
    for coefficients in product(range(-height, height + 1), repeat=len(values)):
        yield sum(a*b for a, b in zip(values, coefficients, strict=True)), coefficients


def relations(values, height):
    """Keep one sign of each nonzero near-relation."""
    scale = 10**54
    weights = [int(round(x*scale)) for x in values]
    # Rounding distorts any exact relation by at most len(values)*height/2.
    size = len(values)*height
    mid = len(weights) // 2
    table = {}
    for s, vector in partial_sums(weights[:mid], height):
        table.setdefault(s // size, []).append((s, vector))
    for s, vector in partial_sums(weights[mid:], height):
        index = -s // size
        for bucket in (index-1, index, index+1):
            for left, prefix in table.get(bucket, []):
                combined = prefix + vector
                last = next((a for a in reversed(combined) if a), 0)
                if 2*abs(left+s) <= size and last > 0:
                    yield combined


def main():
    with localcontext() as ctx:
        ctx.prec = 83
        x = moments(48)[1]
        a = root()
        pi = Decimal("3.141592653589793238462643383279502884197169399375105820974944592307816406286")
        log2 = Decimal(2).ln()
        # A known identity checks the enumeration, rounding and signs.
        assert (1, 3, 2, 1) in list(relations([1, a, a*a, a**3], 3))
        tests = [
            ("polynomial through degree five", [x**j for j in range(6)], 24),
            ("cubic number field", [1, a, a*a, x], 256),
            ("cubic field with a variable denominator", [1, a, a*a, a*x, a*a*x, x], 24),
            ("pi and log(2)", [1, pi, pi*pi, log2, log2*log2, x], 24),
        ]
        for label, basis, height in tests:
            print(label, "height", height, "matches", list(relations(basis, height)))


if __name__ == "__main__":
    main()
