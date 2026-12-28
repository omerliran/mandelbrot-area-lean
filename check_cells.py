"""Exact checks for the four-color inverse. Requires python-flint and sympy."""
from itertools import product
from flint import fmpz_mat as Matrix, fmpz_poly as Polynomial
from flint import fmpq as Rational, fmpq_mat as RationalMatrix


# Bits in F_4 represent coefficients of 1, omega.
def omega(n):
    return (1, 2, 3)[n % 3]


def transition(state, bit):
    j, a, c = state
    parity = j % 2
    c = (0, 1, 3, 2)[c] ^ (0, 1, 3)[j//2]
    if bit:
        return (2*j+1) % 6, a, c ^ (parity*omega(2*j+1))
    return (2*j) % 6, parity, c


def label(state):
    j, a, c = state
    return (0, 2, 3)[j//2] ^ c ^ (omega(j-1)*a)


def check_transitions():
    states = list(product(range(6), range(2), range(4)))
    m = Matrix(48, 48)
    for j, state in enumerate(states):
        for bit in (0, 1):
            m[j, states.index(transition(state, bit))] += 1
    assert all(sum(m[j, k] for j in range(48)) == 2 for k in range(48))
    p = Polynomial([0, 1])
    target = (p**21*(p-2)*(p-1)**7*(p+1)**4*(p*p+1)**3 *
              (p**3-p**2+2*p-4)*(p**6-3*p**4-4*p**2+16))
    assert m.charpoly() == target
    w = m**9
    assert all(w[j,k] > 0 for j in range(48) for k in range(48))


# Doubled coordinates of the 24 unit quaternions.
one = (2, 0, 0, 0)
plus = (1, 1, 1, 1)
minus = (1, 1, -1, -1)


def multiply(x, y):
    a, b, c, d = x
    e, f, g, h = y
    z = (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
         a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
    assert all(t % 2 == 0 for t in z)
    return tuple(t//2 for t in z)


def inverse(x):
    a, b, c, d = x
    return a, -b, -c, -d


def negative(x):
    return tuple(-t for t in x)


def representatives():
    q = multiply(minus, inverse(plus))
    pure = [q]
    for _ in range(2):
        q = multiply(multiply(plus, q), inverse(plus))
        pure.append(q)
    reps = [multiply(t, f) for f in [one, plus, multiply(plus, plus)]
            for t in [one]+pure]
    group = set(reps + [negative(x) for x in reps])
    assert len(group) == 24
    assert all(multiply(x,y) in group for x in group for y in group)
    return reps


def sign(j):
    return 1 if (j//(j & -j)) % 4 == 1 else -1


def edge(j):
    if not j:
        return 1
    k = (j+1)//2
    return (-1)**(k-1)*sign(k)


def colors(n):
    reps = representatives()
    data, phases = [], []
    f = one
    for j in range(n):
        state = (0, 0, 0)
        for bit in bin(j)[2:]:
            state = transition(state, int(bit))
        assert state[:2] == (j % 6, (1-sign(j+1))//2)
        g = reps[4*(j%3)+label(state)]
        assert f in (g, negative(g))
        data.append(g)
        phases.append(1 if f == g else -1)
        f = multiply(f, plus if edge(j+1) == 1 else minus)
    return data, phases


def check_entries(n):
    data, phases = colors(n)
    for j in range(n):
        a, b, r, s = 1, 0, 0, 0
        for l in range(j+1, n):
            # Direct scalar continuant in Z[i sqrt(2)].
            rel = multiply(inverse(data[j]), data[l])
            _, x, y, z = rel
            phase = phases[j]*phases[l]
            assert (a, 2*b) == (phase*x, phase*(z-y))
            assert a*a + 2*b*b <= 4
            assert a % 2 == int((l-j) % 3 != 0)
            v = (edge(l)-edge(l+1))//2
            a, b, r, s = a+2*v*b-r, b-v*a-s, a, b


def check_inverse(n, weight):
    # weight = exp(-h). A diagonal gauge i^j times sqrt(2) on odd
    # zero-based indices makes -i sqrt(2) T_h and Y_h rational.
    data, phases = colors(n)
    v = RationalMatrix(n, n)
    y = RationalMatrix(n, n)
    for j in range(n):
        v[j,j] = edge(j)-edge(j+1)
        hop = 1 if j%2 else 2
        if j:
            v[j,j-1] = -hop/weight
        if j+1 < n:
            v[j,j+1] = hop*weight
        for l in range(j+1,n):
            _, b, c, d = multiply(inverse(data[j]), data[l])
            dist = l-j
            g = (-1)**(dist//2)*phases[j]*phases[l]*weight**dist
            y[j,l] = g*b if not dist%2 else -g*hop*((d-c)//2)
    q = -(v*v)/2
    for j in range(n):
        q[j,j] -= 1
    left = q*y
    right = y*q
    # Exclude only rows or columns affected by truncating the chain.
    for j in range(2,n-2):
        for l in range(n):
            assert left[j,l] == right[l,j] == int(j==l)
    for k in (1,2,3):
        w = y**k
        for j in range(n-2*k):
            assert w[j,j+2*k] == (-1)**k * weight**(2*k)
            assert all(w[j,l] == 0 for l in range(j+2*k))
    check_taylor(n, weight, q, y)


def check_taylor(n, weight, q, y):
    # Independent Taylor recurrence in the equation (Q - x I)L = I.
    # At row j+2 it determines L[j,l] from the entries below it.
    zero = RationalMatrix(n, n)
    previous = zero
    for m in range(5):
        coeff = RationalMatrix(n, n)
        for j in range(n-3, -1, -1):
            for l in range(j+2, n):
                z = previous[j+2,l] + int(m == 0 and j+2 == l)
                for p in range(j+1, min(n,j+5)):
                    z -= q[j+2,p]*coeff[p,l]
                coeff[j,l] = -weight**2*z
        assert coeff == y**(m+1)
        previous = coeff


def check_averages():
    from sympy import Matrix as SymbolicMatrix
    from sympy import symbols, diag, factor, diff, Poly

    # A conjugation in each argument puts W in this form generically.
    def pair(u):
        a = 1/(1-u*u)
        return diag(u, 1/u), SymbolicMatrix([[a,1],[a*(1-a)-1,1-a]])

    def quartic(k, a, b):
        return k**4-(a+1)*k**3+(b+a)*k**2-(2*a+b+2)*k+2+2*a+b

    u, v, k, s, r, h = symbols("u v k s r h")
    left, right = pair(u), pair(v)
    # Traces of powers via words, independently in the two arguments.
    e, f = u+1/u, v+1/v
    a, b = e*f, e**2+f**2-2
    poly = Poly(quartic(k,a,b), k)
    coefficients = [1]
    traces = [0]
    for length in range(1,5):
        z = 0
        for word in product((0,1), repeat=length):
            p, q = diag(1,1), diag(1,1)
            for j in word:
                p = p*left[j]
                q = q*right[j]
            z += factor(p.trace()) * factor(q.trace())
        traces.append(factor(z))
        coefficients.append(factor(-sum(traces[j]*coefficients[length-j]
                                        for j in range(1,length+1))/length))
        assert factor(coefficients[length]-poly.nth(4-length)) == 0
    assert factor(poly.eval(2)-3*(e-f)**2) == 0
    assert factor(quartic(k,2,2)-(k-2)*(k**3-k**2+2*k-4)) == 0

    # Complete the square and check the admissibility inequalities.
    b0 = k*k-k+1
    s0 = (k-1)*(k*k+2)/(2*b0)
    z = k**3*(k-2)*(k*k-1)/(4*b0*b0)
    assert factor(quartic(k,2*s,2*s*s-2*r*r)
                  -2*b0*((s-s0)**2+z-r*r)) == 0
    for rational in (diff(z,k), s0-1, z-(s0-1)**2):
        for p in factor(rational.subs(k,h+2)).as_numer_denom():
            assert all(t >= 0 for t in Poly(p,h).all_coeffs()) and p != 0


def check_low_bits(n, u, p=97):
    from flint import nmod_mat

    imaginary = next(x for x in range(p) if (x*x+1) % p == 0)
    root_two = next(x for x in range(p) if (x*x-2) % p == 0)
    a = pow(root_two, -1, p)
    identity = nmod_mat([[1,0],[0,1]],p)
    rotation = nmod_mat([[a,-a],[a,a]],p)
    letter = nmod_mat([[u,0],[0,pow(u,-1,p)]],p)
    # Suppress a scalar independent of the site.
    g = nmod_mat([[imaginary*u],[-1]],p)
    words = [rotation]
    for _ in range(n):
        words.append(words[-1]*letter*words[-1].inv())
    prefix = identity
    for j in range(1,2**n+1):
        angle = sign(j) if j%2 else 1-sign(j)
        r = rotation**(angle % 8)
        direct = letter**n*prefix*r*g
        q = (j & -j).bit_length()-1
        bits = (j-1) ^ ((j-1)//2)
        check = identity
        for l in range(n,0,-1):
            if (bits >> (l-1)) & 1:
                check *= words[l]
        assert check == prefix
        if q == n:
            folded = letter**q*words[q]*g
        else:
            high = identity
            for l in range(n,q+1,-1):
                high *= letter
                if (bits >> (l-1)) & 1:
                    high *= letter**(l-1)*words[l]*letter.inv()**(l-1)
            folded = high*letter**(q+1)*words[q]*g
            if (bits >> q) & 1:
                folded *= -imaginary
        assert direct == folded or direct == -folded
        prefix = prefix*r*letter*r.inv()


if __name__ == "__main__":
    check_transitions()
    colors(2**14)
    check_entries(512)
    for weight in (Rational(1), Rational(2,3), Rational(3,5)):
        check_inverse(48, weight)
    check_averages()
    for u in (5,7,11):
        check_low_bits(10, u)
    print("48 states, 24 quaternions, 16384 labels, 130816 entries and 3 inverse tests passed.")
    print("Taylor through order 4, 3072 low-bit tests, trace quartic and radius identities passed.")
