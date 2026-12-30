"""Exact arithmetic checks of the marked-cycle arrays. Requires python-flint."""

from collections import defaultdict
from functools import cache
from math import comb, prod

from flint import fmpq, fmpq_mat, fmpz_mat


def subsets(s):
    a = s
    while a:
        yield a
        a = (a - 1) & s
    yield 0


def terms(values):
    return tuple((key, val) for key, val in values.items() if val)



def binomial(top, bottom):
    if top >= 0:
        return comb(top, bottom)
    return (-1)**bottom * comb(bottom - top - 1, bottom)


@cache
def compositions(total, length):
    if length == 1:
        return ((total,),)
    return tuple((a,) + rest for a in range(total + 1)
                 for rest in compositions(total - a, length - 1))


@cache
def local_coefficients(k, degrees):
    n = len(degrees)
    j = 2*k + sum(degrees) + 2 - 2*n
    coefficients = []
    for b in range(j // n + 1):
        value = 0
        for counts in compositions(j - b*n, n):
            tops = [d-2-b+a for d, a in zip(degrees, counts)]
            if any(u % 2 for u in tops):
                continue
            value += prod(binomial(u//2, a) for u, a in
                          zip(tops, counts[1:] + counts[:1]))
        coefficients.append((-1)**(n+k+1) * value)
    return coefficients


def local_pairing(n, s, u, k, tau):
    powers = tuple(((s >> j) & 1) + ((u >> j) & 1) for j in range(n))
    return sum(co * tau**i for i, co in enumerate(local_coefficients(k, powers)))


def arrays(n):
    size = int.bit_count
    D = 1 << n
    E = D - 1
    N = n * D // 2
    A = [(s, k) for s in range(D) for k in range(n - size(s))]
    B = [(s, k) for s in range(D) for k in range(1, size(s) + 1)]
    assert len(A) == len(B) == N
    ai = {key: i for i, key in enumerate(A)}
    bi = {key: i for i, key in enumerate(B)}
    top = ai[0, n - 1]
    pole = bi[E, 1]
    one = ai[0, 0]

    @cache
    def binary(powers):
        """Expansion by x_j^2 = x_(j+1) - c, without a multiplier relation."""
        if max(powers) < 2:
            mask = sum(a << i for i, a in enumerate(powers))
            return (((mask, 0), 1),)
        j = powers.index(max(powers))
        lower = list(powers)
        lower[j] -= 2
        total = defaultdict(int)
        for (s, k), coeff in binary(tuple(lower)):
            total[s, k + 1] -= coeff
        lower[(j + 1) % n] += 1
        for key, coeff in binary(tuple(lower)):
            total[key] += coeff
        return terms(total)

    def expand(s, b):
        return binary(tuple(((s >> j) & 1) + ((b >> j) & 1) for j in range(n)))

    J = fmpz_mat(N, N)
    H = fmpz_mat(N, N)
    for i, (s, k) in enumerate(B):
        for (u, b), coeff in expand(E, s):
            assert size(s) <= b + size(u) <= n
            if b >= k:
                j = ai[u, b - k]
                H[i, j] += coeff
            elif b:
                j = bi[u, k - b]
                J[i, j] += coeff
                assert j != pole and B[j][1] < k
            else:
                assert u == s and coeff == 1
    for i, (s, k) in enumerate(B):
        j = ai[E ^ s, size(s) - k]
        assert H[i, j] == (-1)**size(s)
        assert H[i, top] == (-1)**n * (i == pole)
        for l, (u, b) in enumerate(A):
            if l != j and H[i, l]:
                assert size(u) + 2*b < n + size(s) - 2*k

    K = fmpz_mat(N, N)
    for i in range(n):
        left = (1 << i) - 1
        right = E ^ left ^ (1 << i)
        mask = 0
        for length in range(n):
            for chosen in subsets(mask):
                for p, a in expand(left, chosen):
                    for q, b in expand(right, mask ^ chosen):
                        K[ai[p], ai[q]] += (-1)**(n + 1) * a * b
            mask |= 1 << ((i - length - 1) % n)
    assert K == K.transpose()
    for i, (s, k) in enumerate(A):
        j = ai[s, n - 1 - size(s) - k]
        assert K[i, j] == (-1)**size(s) and K[i, top] == (i == one)
        for l, (u, b) in enumerate(A):
            if l != j and K[i, l]:
                assert size(s) + size(u) + 2*(b+k) < 2*n - 2
    if n <= 5:
        assert abs(H.det()) == abs(K.det()) == 1
        assert J**n == fmpz_mat(N, N)
    print(f"n={n}, N={N}: H,J,K and triangularity OK", flush=True)

    def specialize(t):
        tau = t / D

        @cache
        def reduce_monomial(s, k):
            m = n - size(s)
            if k < m:
                return ((ai[s, k], 1),)
            total = defaultdict(int)
            for j, val in reduce_monomial(E ^ s, k - m):
                total[j] += tau * val
            for (u, b), coeff in expand(E, E ^ s):
                if (u, b) == (s, m):
                    assert coeff == (-1)**m
                    continue
                for j, val in reduce_monomial(u, k - m + b):
                    total[j] -= coeff * val
            return tuple((j, (-1)**m * val) for j, val in terms(total))

        def multiply(mask, exponent):
            matrix = fmpq_mat(N, N)
            for i, (s, k) in enumerate(A):
                for (u, b), coeff in expand(s, mask):
                    for j, val in reduce_monomial(u, k + b + exponent):
                        matrix[i, j] += coeff * val
            return matrix

        C = multiply(0, 1)
        I = C**0
        Z = [multiply(1 << i, 0) for i in range(n)]
        assert prod(Z, start=I) == tau * I
        for i, z in enumerate(Z):
            assert z*z + C == Z[(i+1) % n]
            assert z*C == C*z and all(z*w == w*z for w in Z[:i])

        # Compute d(lambda)/dc differentiating the orbit with x_0 first
        # held fixed, then allowed to move along the periodic branch.
        r = I - I
        for z in Z:
            r = 2*z*r + I
        initial = r / (1-t)
        dx, product, derivative = initial, I, I-I
        for z in Z:
            derivative = derivative*z + product*dx
            product *= z
            dx = 2*z*dx + I
        assert dx == initial
        V = (D*derivative).inv()
        alpha = (-1)**n * (t-1) / D

        def trace(matrix):
            return sum(matrix[j, j] for j in range(N))

        masks = [I]
        for s in range(1, D):
            masks.append(masks[s & (s-1)] * Z[(s & -s).bit_length()-1])
        powers = [I] + [C**k for k in range(1, n)]
        reciprocal = [C.inv()**k for k in range(n+1)]
        pairing = fmpq_mat(N, N)
        change = fmpq_mat(N, N)
        for i, (s, k) in enumerate(A):
            M = masks[s] * powers[k]
            assert trace(M * V) == alpha * (i == top)
            for j in range(N):
                pairing[i, j] = M[j, top]
        assert pairing * fmpq_mat(K) == I
        for i, (s, k) in enumerate(B):
            M = masks[s] * reciprocal[k]
            assert trace(M * V) == (1-t) / (D-t) * (i == pole)
            for j in range(N):
                change[i, j] = M[one, j]
        assert ((tau-1)*I - fmpq_mat(J)) * change == fmpq_mat(H)
        assert abs(change.det()) == abs(tau-1)**(-N)
        second = C * pairing
        for i, (s, k) in enumerate(A):
            for j, (u, l) in enumerate(A):
                assert pairing[i, j] == local_pairing(n, s, u, k+l, tau)
                assert second[i, j] == local_pairing(n, s, u, k+l+1, tau)
        for k in range(n, 2*n+2):
            assert (C**k)[one, top] == local_pairing(n, 0, 0, k, tau)

        sparse = fmpq_mat(N, N)
        sparse[one, one] = 2*tau - 1
        for s in range(1, E):
            sparse[ai[s, 0], ai[E ^ s, 0]] = 1
        T = (-1)**n * pairing*sparse / D
        # Check against the ordinary derivative via the full quadratic pencil.
        intercept = fmpq_mat(N, N)
        for i, (s, k) in enumerate(A):
            for j, (u, l) in enumerate(A):
                intercept[i, j] = local_pairing(n, s, u, k+l+1, fmpq(0))
        Q = fmpq_mat(N, N)
        Q[top, one] = (-1)**n * tau**2
        assert C - t*T + Q == intercept*fmpq_mat(K)
        low, high = 2, 2
        for i in range(1, n):
            low, high = high, 2*high + low
        assert trace(T*T.transpose()) == (high-2+(1-2*tau)**2) / D**2
        if n >= 3:
            assert T**3 == I-I
            for k in range(n-1):
                assert trace(T*powers[k]*T*powers[n-2-k]) == fmpq(
                    (-1)**n * comb(n, k+1), D**2)
                if k < n-2:
                    assert trace(T*powers[k]*T*powers[n-3-k]) == 0
        # Restrict to sums over distinct cyclic translates.
        groups = []
        taken = set()
        for i, (s, k) in enumerate(A):
            if i in taken:
                continue
            group = set()
            for shift in range(n):
                mask = ((s << shift) | (s >> (n-shift))) & E
                group.add(ai[mask, k])
            groups.append(sorted(group))
            taken.update(group)
        r = len(groups)
        left = fmpq_mat(r, N)
        right = fmpq_mat(N, r)
        for i, group in enumerate(groups):
            for j in group:
                left[i, j] = 1
            right[group[0], i] = 1
        for matrix in [C, T]:
            assert left * matrix == left * matrix * right * left
        small = left * C * right
        deriv = left * T * right
        poly = small.charpoly()
        assert poly.gcd(poly.derivative()).degree() == 0
        if n == 2 and t == fmpq(-1, 4):
            # Split the spectral projectors into real and imaginary parts.
            assert r == 3
            I3 = small**0
            # The three eigenvalues are 1/16 +/- i/4 and -17/16.
            # The spectral projector for -17/16 has rational entries.
            a, b, d = fmpq(1, 16), fmpq(1, 4), fmpq(-17, 16)
            real = ((small-a*I3)**2 + b*b*I3) / ((d-a)**2+b*b)
            assert real**2 == real and small*real == d*real
            half = (I3-real)/2
            imag = -(small-a*I3)*half/b
            assert imag**2 == -half/2

            def tr(M):
                return sum(M[j, j] for j in range(3))

            eigs = [(a, b), (a, -b), (d, 0)]
            speed = [(tr(deriv*half), tr(deriv*imag)),
                     (tr(deriv*half), -tr(deriv*imag)), (tr(deriv*real), 0)]
            expected = [(fmpq(-1, 4), fmpq(-1, 2)),
                        (fmpq(-1, 4), fmpq(1, 2)), (fmpq(1, 4), 0)]
            assert speed == expected
            eps = fmpq(1, 16)
            result = 0
            for i, (x, y) in enumerate(eigs):
                for j, (u, w) in enumerate(eigs):
                    part = eps**2 - (y-w) - eps*(x-u)
                    assert part != 0
                    result += (1 if part > 0 else -1) * (
                        speed[i][0]*speed[j][0] + speed[i][1]*speed[j][1])
            assert result == fmpq(11, 16)
        print(f"  t={t}: quotient, both traces, pairing, determinant and local moments OK", flush=True)

    if n <= 5:
        for t in [fmpq(1, 3), fmpq(-1, 2)]:
            specialize(t)
        if n == 2:
            specialize(fmpq(-1, 4))


if __name__ == "__main__":
    for n in range(1, 8):
        arrays(n)
