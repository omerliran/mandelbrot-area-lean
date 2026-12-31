"""Rigorous interval certificate. All arithmetic is in integers."""

from math import isqrt

D = 1 << 32
R = 13 * D // 8
IMAGINARY_UNIT = (0, D, 0)


def over(x, y):
    return 1 + isqrt(x * x + y * y)


def multiply_add(a, b, c):
    x, y, r = a
    u, v, s = b
    X, Y, t = c
    return (
        (x * u - y * v) // D + X,
        (x * v + y * u) // D + Y,
        (r * over(u, v) + s * over(x, y) + r * s) // D + 3 + t,
    )


Q16 = [
    (2537, -1660),
    (855, -994),
    (1645, -435),
    (967, 437),
    (505, 6),
    (764, 362),
    (-489, 664),
    (-691, 123),
    (491, 565),
    (189, -894),
    (180, 666),
    (469, 1721),
    (473, -128),
    (1242, 473),
    (499, -802),
    (-862, -344),
    (1226, 240),
]


def certify(coeffs, bound, steps):
    if not __debug__:
        raise RuntimeError("This check requires Python assertions")
    assert sum(a for a, b in coeffs) == 10000 and sum(b for a, b in coeffs) == 0
    data = [(a * D, b * D, 0) for a, b in coeffs]
    count = [0] * (steps + 2)
    depth = [0] * 33

    def visit(x, y, h, level):
        assert h % 2 == 0
        w = (x, y, 3 * h // 2)
        orbit = []
        for j in range(steps + 1):
            a, b, r = w
            if a * a + b * b > (R + r) ** 2:
                count[j] += 1
                depth[level] += 1
                return
            orbit.append((-b, a, r))
            if j < steps:
                w = multiply_add(w, w, IMAGINARY_UNIT)
        v = data
        for j in range((len(data) - 1).bit_length() - 1, -1, -1):
            t = 1 << j
            v = [
                multiply_add(orbit[j], v[u + t], v[u]) if u + t < len(v) else v[u]
                for u in range(t)
            ]
        a, b, r = v[0]
        if over(a, b) + r <= bound * D:
            count[-1] += 1
            depth[level] += 1
            return
        if h <= 2:
            raise ArithmeticError((x, y, h, level))
        h //= 2
        for i in (-h, h):
            for j in (-h, h):
                visit(x + i, y + j, h, level + 1)

    visit(0, 0, 2 * D, 0)
    assert sum(n * 4 ** (32 - k) for k, n in enumerate(depth)) == 4**32
    print("terminal counts", count, "total", sum(count))
    print("depth", max(k for k, n in enumerate(depth) if n))
    print("terminals by depth", depth[: 1 + max(k for k, n in enumerate(depth) if n)])
    return count


if __name__ == "__main__":
    result = certify(Q16, 6299, 6)
    assert result == [36, 94, 214, 460, 905, 1919, 8508, 46836]
    assert 10000**3 > 4 * 6299**3
