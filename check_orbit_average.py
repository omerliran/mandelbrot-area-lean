"""Exact finite identities for OrbitAverage.md and AngularEntropy.md. Python 3.10+, python-flint 0.9.0."""

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("Please enable assertions.")

v = Poly([0, 1])


def scaled_step(z, y, j, precision):
    """Pass from v^(2^j) P_j(y/v) to the next scaled orbit value."""
    exponent = (2 << j) - 1
    return (z * z + v**exponent * y).truncate(precision)


def exterior(precision):
    """Solve the implicit equation of section 3, by coefficients."""
    s = precision.bit_length()
    degree = 1 << s
    y = Poly([1])
    for i in range(1, precision):
        z = y
        for j in range(s):
            z = scaled_step(z, y, j, i + 1)
        y += (-z[i] / degree) * v**i
    assert y[0] == 1 and y[1] == Q(-1, 2) and y[2] == Q(1, 8)
    z = y
    for j in range(s + 1):
        assert z.truncate(min(precision, (2 << j) - 1)) == 1
        z = scaled_step(z, y, j, precision)
    return y


def homogenize(p, y):
    """Return v^deg(p) p(y/v) through the powers used below."""
    d = p.degree()
    result = Poly([p[d]])
    for i in range(1, d + 1):
        result = (result * y).truncate(d + y.degree() + 1) + p[d - i] * v**i
    return result


def coefficient(p, n):
    return p[n] if 0 <= n <= p.degree() else Q(0)


def check_stokes(y, b):
    """Compare both sides of (5) on the finite Laurent curve X=Y/v.

    The left side uses the signed contour integral of the primitive.
    No univalence assumption on this finite truncation is needed.
    """
    order = y.degree()
    d = b.degree()
    gb = homogenize(b, y)
    primitive = homogenize(b.integral(), y)
    direct = sum((1 - i) * y[i] * primitive[d + i] for i in range(order + 1))

    def h(q):
        return sum(y[i] * y[i + q] for i in range(order - q + 1))

    def w(q):
        return sum((1 - i) * y[i] * y[i + q] for i in range(order - q + 1))

    weighted = w(0) * gb[d]
    weighted += sum(
        w(q) * (coefficient(gb, d - q) + coefficient(gb, d + q))
        for q in range(1, order + 1)
    )
    correction = sum(q * gb[d - q] * h(q) for q in range(1, d + 1))
    assert direct == weighted - correction and correction != 0
    return gb


def check(m, k):
    d = 1 << k
    ell = 1 << m
    y = exterior(4 * d + 2)
    orbit = [v]
    for _ in range(k + 1):
        orbit.append(orbit[-1] ** 2 + v)
    b, rem = divmod(orbit[k + 1] - orbit[k] * orbit[m], v)
    assert rem == 0 and b.degree() == 2 * d - 1 and b[0] == 1
    values = check_stokes(y, b)
    # Positive powers agree with the simpler numerator after multiplying by y.
    z = homogenize(orbit[m], y)
    assert (values * y - 1 + v ** (d - ell) * z).truncate(2 * d - 1) == 0

    tent = v * Poly([1] * (2 * d)) ** 2
    assert all(tent[q] == q for q in range(1, 2 * d))
    tail = Poly([y[i] for i in range(2 * d + 2, y.degree() + 1)])
    for q in range(ell + 1, 2 * d):
        total = sum(y[i] * y[i + q] for i in range(y.degree() + 1 - q))
        head = sum(y[i] * y[i + q] for i in range(2 * d + 2))
        lost = sum(tail[i] * tail[i + q] for i in range(tail.degree() + 1 - q))
        assert total == head + lost


def check_trace(d):
    """Check (8)-(10) of AngularEntropy.md as finite algebraic identities."""
    K = d**2
    r = Q(d + 1, d)
    unscaled = exterior(2 * K + 2)
    y = Poly([unscaled[i] * r ** (1 - i) for i in range(2 * K + 2)])
    indices = range(1, K + 1)
    faber = [Poly([1])]
    # Eliminate nonnegative powers in the scaled monic powers of X_s.
    for i in indices:
        f = (y / r) ** i
        for t in range(1, i + 1):
            f -= f[t] * v**t * faber[i - t]
        assert f.truncate(i + 1) == 1
        faber.append(f.truncate(i + K + 1))

    def entry(i, j):
        return faber[i][i + j]

    assert all(j * entry(i, j) == i * entry(j, i) for i in indices for j in indices)
    diaglog = Poly(
        [0] + [-sum(entry(i, k - i) / i for i in range(1, k)) for k in indices]
    )
    slope = (y - v * y.derivative()) / r
    assert (slope * diaglog.derivative() - slope.derivative()).truncate(K) == 0

    def moment(q, power):
        return sum((1 - i) ** power * y[i] * y[i + q] for i in range(K + 2))

    system = Mat([[entry(i, j) + int(i == j) for j in indices] for i in indices])
    h = Mat([[moment(q, 0)] for q in indices])
    a = system.transpose().solve(h)
    R = Mat([[moment(q, 1)] for q in indices])
    rhs = system * R - Mat([[q * moment(q, 0)] for q in indices])
    moments = system.solve(rhs)
    for q in indices:
        assert moments[q - 1, 0] == R[q - 1, 0] - q * a[q - 1, 0]
    direct = sum(diaglog[q] * (moments[q - 1, 0] - R[q - 1, 0]) for q in indices)
    trace = sum(entry(i, q - i) * a[q - 1, 0] for q in indices for i in range(1, q))
    assert direct == 2 * trace and trace != 0


if __name__ == "__main__":
    for pair in [(1, 3), (2, 4), (2, 5), (3, 6)]:
        check(*pair)
    for d in [2, 4]:
        check_trace(d)
    print(
        "Laurent gaps, Stokes identity, tail splits and the logarithmic trace verified."
    )
