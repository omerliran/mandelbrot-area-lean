"""Exact checks of LoopCenters and LogJumps in the 32nd cyclotomic field.

Run python check_log_jumps.py in this directory with SymPy installed.
A step is stored divided by i*pi, and jumps in (2) use the same normalization.
The comparison with the Vandermonde distribution does not use interpolation
to compute its probabilities. These are finite tests only.
"""

from check_chords import K, chords, conj, one, root, weights, zero


def inverse_solve(matrix, rhs):
    """Gauss-Jordan over the same exact field, with multiple right sides."""
    size = len(matrix)
    rows = [a + b for a, b in zip(matrix, rhs, strict=True)]
    for j in range(size):
        pivot = next(k for k in range(j, size) if rows[k][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        pivot_value = rows[j][j]
        rows[j] = [v / pivot_value for v in rows[j]]
        for k in range(size):
            if k != j and rows[k][j]:
                mult = rows[k][j]
                rows[k] = [v - mult * b for v, b in zip(rows[k], rows[j], strict=True)]
    return [row[size:] for row in rows]


def jump_polynomial(pairs):
    size = len(pairs)
    mat = [[root(-k * b) - root(-k * a) for k in range(1, size + 1)] for a, b in pairs]
    rhs = [[K.convert(16 - (b - a)) / 16] for a, b in pairs]
    return [zero] + [row[0] for row in inverse_solve(mat, rhs)]


def sign_word(t, n, midpoint):
    # midpoint is twice the angular coordinate in units of 1/32 turn.
    return tuple((midpoint * 2**j - 2 * t) % 64 < 32 for j in range(n + 1))


def step_values(t, n, pairs):
    size = len(pairs) + 1
    endpoints = sorted(v for pair in pairs for v in pair)
    assert len(set(endpoints)) == len(endpoints)
    labels = {}
    gaps = []
    for a, b in zip(endpoints, endpoints[1:] + [endpoints[0] + 32], strict=True):
        word = sign_word(t, n, a + b)
        label = labels.setdefault(word, len(labels))
        gaps.append((a, b, label))
    assert len(labels) == size
    # Fourier transform of the indicator of (a,b) multiplied by i*pi.
    mat = [[zero] * size for _ in range(size)]
    for a, b, label in gaps:
        mat[0][label] += K.convert(b - a) / 32
        for k in range(1, size):
            mat[k][label] += (root(-k * a) - root(-k * b)) / (2 * k)
    assert all(mass == one / size for mass in mat[0])
    rhs = [[K.convert(int(i == k)) for k in range(1, size)] for i in range(size)]
    vals = inverse_solve(mat, rhs)
    return labels, gaps, vals


def check(t, n):
    pairs = chords(t, n)
    d = len(pairs) + 1
    labels, gaps, vals = step_values(t, n, pairs)
    # Check every jump and every pair for all the two-mode curves (3).
    for k in range(1, d):

        def curve(label, angle, k=k):
            companion = -conj(vals[label][d - k - 1]) * k / (d - k)
            return vals[label][k - 1] + root(d * angle) * companion

        values = {}
        for a, b, label in gaps:
            for pos in (a, b):
                y = curve(label, pos)
                assert y == values.setdefault(pos % 32, y)
        assert all(values[a] == values[b] for a, b in pairs)
    mark = 2 * t
    mark_word = labels[sign_word(t, n, 2 * mark)]
    u = vals[mark_word]
    if t % (2 ** (n + 1)) == 0:
        p = jump_polynomial(pairs)
        up = jump_polynomial(chords(t, n + 1))
        assert all(v == zero for v in up[1::2])
        for k in range(1, d):
            assert (up[2 * k] - p[k]) * (2 * k) == u[k - 1]
        assert 2 * up[2] == u[0]

    exponents = {root(k): k for k in range(32)}
    law = list(weights(pairs))
    normalizer = sum((w for _, w in law), K.zero)
    assert normalizer and sum((w * sum(s, zero) for s, w in law), zero) == zero
    for seam in (mark, (mark + 16) % 32, 0):
        assert all(seam not in pair and (seam + 16) % 32 not in pair for pair in pairs)
        word = labels[sign_word(t, n, 2 * seam)]
        target = vals[word][0]
        argument = zero
        count = zero
        for points, weight in law:
            offsets = [(exponents[z] - seam) % 32 for z in points]
            scaled = weight * sum(points, zero)
            argument += scaled * sum(offsets) / 16
            count += scaled * sum(k > 16 for k in offsets)
        assert target * normalizer == count == argument
    print("ok", t, n, "words", d, "choices", len(law), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for t_test in (4, 8, 12):
        for n_test in range(3):
            check(t_test, n_test)
