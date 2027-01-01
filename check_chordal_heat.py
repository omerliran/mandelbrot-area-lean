"""Finite symbolic checks for ChordalHeat, CriticalEdge and EdgeAtoms.

Use Python with assertions. All values below are rational. The variable in
the exterior calculation is X=1/z. No integration or area estimate is used.
"""

from fractions import Fraction as Q


def square(a, last):
    out = [Q(0)] * (last + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(min(len(a), last + 1 - i)):
                out[i + j] += x * a[j]
    return out


def ladder(f, n):
    # Compare X^d P_n(F) and X^d L_d for d=2^n, starting at X F.
    last = len(f) - 1
    p, l = f[:], [Q(1)] + [Q(0)] * last
    for j in range(n):
        d = 2 ** (j + 1)
        p, l = square(p, last), square(l, last)
        if d <= last:
            l[d] -= 2
        for i in range(last + 2 - d):
            p[i + d - 1] += f[i]
    return p, l


def solve(depth):
    # Each new coefficient enters the current equation with factor d.
    d = 2**depth
    f = [Q(1)]
    for j in range(1, 2 * d - 1):
        f.append(Q(0))
        p, l = ladder(f, depth)
        f[j] = (l[j] - p[j]) / d
    assert f[:3] == [1, Q(-1, 2), Q(-7, 8)]
    return f


def conv(a, j):
    # Moment j of i times a one-sided convolution of two transforms
    # exp(-iux). Use the beta integral for powers, including the sign.
    return -sum((a[k] * a[j - 1 - k] for k in range(j)), Q(0))


def check_rows(depth):
    f = solve(depth)
    rho = [-v for v in f[2:]]
    beta = None
    for n in range(1, depth):
        d = 2**n
        p, l = ladder(f, n)
        assert l[: d + 1] == p[: d + 1]
        current = [l[k] - p[k] for k in range(d + 1, len(f))]
        assert not any(current[: d - 2])
        assert current[d - 2 : d] == [Q(1, 2), Q(3, 4)]
        for j, value in enumerate(current):
            if n == 1:
                assert value == 2 * rho[j + 1] + conv(rho, j)
                # Logarithmic dilation and Burgers at time zero.
                transport = -(j + 1) * rho[j + 1] + sum(
                    (k + 1) * rho[k] * rho[j - 1 - k] for k in range(j)
                )
                assert 2 * transport == -(j + 1) * value
            else:
                # L_{d/2}(i d/du) on the preceding signed row.
                linear = sum(a * beta[j + k] for k, a in enumerate(prev_l))
                assert value == 2 * linear + conv(beta, j) + rho[j]
        beta, prev_l = current, l[: d + 1][::-1]


def characteristics():
    for dilation in (Q(1), Q(3, 2), Q(2), Q(5)):
        ch = (dilation + 1 / dilation) / 2
        sh = dilation - ch
        t = (dilation**2 - 1) / 2
        for z in range(-3, 5):
            for g in (Q(-4, 7), Q(3, 2), Q(7, 8)):
                v = z - g
                point = (z + t * g) / dilation
                value = point - dilation * g
                assert point == z * ch - v * sh
                assert value == v * ch - z * sh
                assert point**2 - value**2 == z**2 - v**2


def edge_normalization():
    # Keep the factors of log(4) and pi^2 symbolic via rational rescalings.
    for log_four in (Q(1), Q(7, 3), Q(4)):
        kappa = Q(3, 2) ** 2 / (6 * log_four)
        vertex = 1 / (8 * kappa)
        assert vertex == log_four / 3
        assert vertex / 2 - 2 * kappa * vertex**2 == log_four / 12
    for pi_sq in (Q(1), Q(8), Q(17, 2)):
        for j in range(-4, 10):
            for q in range(1, 14, 2):
                u = pi_sq * q**2 / Q(4) ** (j + 1)
                mass = Q(4) ** (-j) / 3
                pulse = Q(9, 2) * u**2 * mass
                for slope in (Q(1, 4), Q(2, 7)):
                    # Cubic integral of a semicircle of squared radius R2
                    # uses 3 pi R2^2 / 8 divided by (4 pi slope)^3.
                    r2 = 4 * slope * pulse
                    cubic = 3 * r2**2 / (8 * (4 * slope) ** 3 * pi_sq)
                    weighted = cubic * 32 * pi_sq * slope / (3 * u**2)
                    assert weighted == (3 * pi_sq / 8) ** 2 * q**4 * Q(4) ** (-4 * j)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks.")
    check_rows(5)
    characteristics()
    edge_normalization()
    print("Checked moment gaps, signed convolution, transport and edge factors.")
