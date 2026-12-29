"""Certified finite checks of the angular labels in DyadicLabels.md.

Run with python-flint (tested with 0.9.0). All branch decisions must be
certified by disjoint real balls. No area or limiting number is estimated.
"""

from flint import acb, ctx, fmpz_poly


def polynomial(m):
    x = fmpz_poly([0, 1])
    p = x
    for _ in range(m - 1):
        p = p**2 + x
    return (p**2 + x + p) // x


def orbit(c, m):
    values = [c]
    for _ in range(m):
        values.append(values[-1] ** 2 + c)
    return values


def lift_segment(c, values, end, steps):
    """The mesh obeys the disk bound even for the closest allowed tip."""
    start = values[-1]
    for step in range(1, steps + 1):
        w = end if step == steps else start + (end - start) * step / steps
        for j in range(len(values) - 2, -1, -1):
            radicand = w - c
            old = values[j]
            values[j + 1] = w
            # Select a coordinate chart away from its square-root cut.
            w = (
                acb(0, 1) * (-radicand).sqrt(analytic=True)
                if radicand.real < 0
                else radicand.sqrt(analytic=True)
            )
            dot = (w * old.conjugate()).real
            assert dot > 0 or dot < 0
            if dot < 0:
                w = -w
        values[0] = w


def label(c, m):
    values = orbit(c, m)
    beta = values[-1]
    assert (beta**2 + c).overlaps(beta)
    assert values[-2].overlaps(-beta)
    assert beta.real > 1 / 2
    values.extend([beta] * m)
    target = 64 + beta
    lift_segment(c, values, target, 1024 * m)
    a = 0
    for k in range(2 * m):
        top = values[-2]
        assert top.real > 0 or top.real < 0
        odd = top.real < 0
        a += int(odd) << k
        if k + 1 == 2 * m:
            break
        values.pop()
        if odd:
            lift_segment(c, values, acb(-8), 1)
            lift_segment(c, values, acb(0, 8), 16)
            lift_segment(c, values, acb(8), 16)
        else:
            lift_segment(c, values, acb(8), 1)
        lift_segment(c, values, acb(64), 80)
        lift_segment(c, values, target, 4)
    assert a % (1 << m) == 0
    return a >> m


def check_outward(c, m, j):
    """Independent label readout with no binary decoding, for small m."""
    values = orbit(c, m)
    beta = values[-1]
    values.extend([beta] * m)
    target = 64 + beta
    lift_segment(c, values, target, 1024 * m)
    lift_segment(c, values, acb(64), 4)
    degree = 1 << (2 * m)
    w = acb(64)
    while w.real < (32 * degree) ** degree:
        w = w * 9 / 8
        lift_segment(c, values, w, 1)
    assert w.real > (16 * degree) ** degree
    z = values[0]
    assert abs(z) > 8 * degree
    scores = [(z * acb.exp_pi_i(acb(-2 * k) / degree)).real for k in range(degree)]
    best = j << m
    assert all(scores[best] > v for k, v in enumerate(scores) if k != best)


def check(m):
    p = polynomial(m)
    assert p.degree() == 2**m - 1
    roots = p.complex_roots()
    assert len(roots) == p.degree()
    labels = {}
    for c, mult in roots:
        assert mult == 1
        last = orbit(c, m - 1)[-1]
        if last.real > -1 / 2:
            continue
        assert last.real < -1 / 2
        j = label(c, m)
        assert j not in labels
        labels[j] = c
        if m <= 3:
            check_outward(c, m, j)
    d = 2**m
    assert set(labels) == set(range(1, d, 2))
    for j, c in labels.items():
        assert labels[d - j].overlaps(c.conjugate())
        if m >= 2:
            assert c.imag > 0 if 2 * j < d else c.imag < 0
    print(f"m={m}, all {len(labels)} odd labels certified")


if __name__ == "__main__":
    ctx.prec = 240
    for m in range(1, 6):
        check(m)
