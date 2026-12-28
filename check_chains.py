"""Exact arithmetic tests for the two coupled periodic chains. Requires python-flint."""
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mat as Mat

x = Poly([0, 1])
t = -x*x/2
c = -2 + 3*t - t*t


def signs(n, epsilon):
    N = 2**n
    a = [1 if j//(j & -j) % 4 == 1 else -1 for j in range(1, N)]
    a.append(epsilon)
    d = [(-1)**j*a[j]*a[(j+1) % N] for j in range(N)]
    v = [d[j-1]-d[j] for j in range(N)]
    # Put the cut outside the three sites where the words differ.
    return v[-2:] + v[:-2]


def transfer(v):
    # At E=ix, conjugate by diag(i/sqrt(2),1) and extract i/sqrt(2) per step.
    a, b, c1, d = Poly([1]), Poly(), Poly(), Poly([1])
    for h in v:
        a, b, c1, d = (x-h)*a+2*c1, (x-h)*b+2*d, a, b
    scale = 2**(len(v)//2)
    return [p/scale for p in (a,b,c1,d)]


def check_transfers(n):
    m, h = [transfer(signs(n, e)) for e in (1,-1)]
    z = Poly()
    for j in range(n-1):
        z = z*z + c
    for (a,b,d,f), e in zip((m,h), (1,-1)):
        assert a*f-b*d == 1
        assert a+f == z-e*t
    assert m[0]*h[3]+m[3]*h[0]-m[1]*h[2]-m[2]*h[1] == 2-2*t
    assert (z+t-Q(3,2))*(z-t+Q(3,2)) == z*z+c-Q(1,4)


def check_full(n, a):
    # Use a diagonal similarity to make the two-channel coupling rational.
    N = 2**n
    d = 2*a*(a+1)/(2*a+1)
    assert d <= -1
    Z = Mat([[a,1],[-d-a*a,-a]])
    W = Z.inv()
    # Gauge i^j times sqrt(2) at odd j yields rational hopping.
    K = Mat(2*N,2*N)
    for k in (0,1):
        v = signs(n,1-2*k)
        for j in range(N):
            r = k*N+j
            w = 1 if j%2 else 2
            K[r,r] = v[j]
            if j+1 < N:
                K[r,r+1] = w
            else:
                for l in (0,1):
                    K[r,l*N] = w*Z[k,l]
            if j > 0:
                K[r,r-1] = -w
            else:
                for l in (0,1):
                    K[r,l*N+N-1] = -w*W[k,l]
    z = Poly()
    for j in range(n):
        z = z*z+c
    assert K.charpoly() == (z+d+1/d)*4**(N//2)

    if N < 16:
        return
    # Compute p(iK) and undo the diagonal similarity inside each squared
    # entry. Collect by powers of exp(s/N), whose N-th power is -d.
    S = K*K
    B = -(S*S+6*S)/4
    g = []
    for r in range(2*N):
        B[r,r] -= 2
        g.append(Q(2**(r%2)) / ((-d-a*a) if r >= N else 1))
    sums = {q: Q(0) for q in range(-4,5)}
    for i in range(2*N):
        for j in range(2*N):
            if not B[i,j]:
                continue
            winding, q = divmod(j%N - i%N + 4, N)
            sums[q-4] += B[i,j]**2 * g[i]/g[j] * (-d)**winding
    for q in sums:
        assert sums[q] == N*[3,2,2,3,2][abs(q)]


if __name__ == "__main__":
    for n in range(3,12):
        check_transfers(n)
    for n in range(3,7):
        for a in [Q(-1,3),Q(-2,5),Q(-7,15)]:
            check_full(n,a)
    print("9 transfer tests, 12 full characteristic polynomials and 9 norm expansions passed.")
