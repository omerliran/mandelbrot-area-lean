# Can the Mandelbrot area series be summed in closed form?

I found no finite evaluation of the area. This note describes which
summation methods the proofs rule out, and the scope of a separate
finite search for an identity at the endpoint.

Let $b_n$ be the rational Laurent coefficients computed in
[Coefficients.lean](MandelbrotArea/Coefficients.lean). Define

$$
w_n=n b_n^2,\qquad F(x)=\sum_{n\ge 0} w_n x^n,\qquad
A_k=1-\sum_{0\le n<2^k} w_n.
$$

The [area theorem](MandelbrotArea.lean) and
[`area_endpoint`](MandelbrotArea/Obstruction.lean) give the precise target

$$
\mathrm{area}(M)=\pi (1-F(1))=\pi\lim_{k\to\infty}A_k .
$$

Finding a differential equation for $F$ or a recurrence for $A_k$ could
have led to a known function with an evaluable special value. Neither
route works in the classes below. **No claim about the arithmetic nature
of the number $F(1)$ follows.** For example, two very different functions
can agree at $1$ even when only one of them satisfies a linear differential
equation.

## 1. The area generating function is not D-finite

[`no_polynomial_ode`](MandelbrotArea/Obstruction.lean) proves that if

$$
\sum_{j=0}^{m-1}p_j(x)F^{(j)}(x)=q(x)
$$

holds on any interval immediately to the left of $1$, with $p_j,q$ real
polynomials, then every $p_j$ is zero. This includes the homogeneous
case $q=0$. There is no bound on the order or the degrees.

### Why the cusp matters

Set $x=1-e^{-s}$ and $g(s)=F(1)-F(x)$. The nonnegative weights are
summable, so $g$ is nonnegative and decreases to zero.
[Ray's cusp estimate](https://github.com/girving/ray/blob/75d38a904591d9ae222c5ee99952815ef07b60d9/Ray/Multibrot/Tail.lean#L196-L219)
gives, for all sufficiently large $k$,

$$
\sum_{n>2^k}w_n\ \ge\ \frac{1}{2\cdot 10^8 (2k+1)^6}.
$$

At $s=k\log 2$ we have $1-x^n\ge 1/2$ for $n>2^k$. It follows that
$s^6 g(s)$ does not tend to zero. This is `slow_gap`.

### The contact at minus three quarters

Write $B(k)=\sum_{2^k<n\le 2^{2k}}w_n$. Lean proves the following
[finite block estimate](MandelbrotArea/PassageProgression.lean).
Starting from **any** integer $k_0\ge16$, infinitely many of the
exponents $k=2^j k_0$ satisfy
$$
 k^3 B(k)>10^{-6}.
$$
In particular the [third logarithmic moment](MandelbrotArea/PassageThird.lean)
$\sum_n(\log n)^3 w_n$ diverges. For those same indices,
[the endpoint gap](MandelbrotArea/PassageDamped.lean) satisfies
$F(1)-F(1-2^{-k})>1/(2\cdot10^6 k^3)$. These statements concern
subsequences. Ray's sixth power estimate above holds at every sufficiently
large index.

Here is how exterior geometry enters.

1. Let $p=-3/4$. The period-one and period-two components meet there.
   The two [disk constraints](MandelbrotArea/PassageStrip.lean) give
   $|\operatorname{Re}(c-p)^{-1}|\le2$ for $c\notin M$.
   Put $\psi(z)=z^{-1}+\sum b_n z^n$ on the punctured unit disk.
   Applying Schwarz's lemma to exponentials of $i/(\psi-p)$ gives
   [a displacement](MandelbrotArea/PassageRadius.lean) of at least
   $1/(40k)$ between $\psi(z)$ and $\psi((1-4^{-2k})z)$ for some
   $1/2\le |z|<1$.
2. Suppose that every block in a doubling progression falls at or
   below the stated threshold. A [harmonic sum](MandelbrotArea/PassageBands.lean)
   of at most $k$ on one block bounds the sum of $|b_n|$ over the
   block by $1/(1000k)$. [Adding along the progression](MandelbrotArea/PassageSquares.lean)
   bounds the entire tail in absolute value by $2/(1000k)$.
3. The [first terms](MandelbrotArea/PassageLaurent.lean) and the pole
   contribute at most $6/4^k$ to the displacement. This gives
   [a contradiction](MandelbrotArea/PassageExceeds.lean) for $k\ge16$.
   The argument applies again after any finite number of doublings.

With $A(N)=1-\sum_{n<N} w_n$, the same exponents satisfy
$$
 |H|\le |M| < \pi\left(A(2^k+1)-\frac{1}{10^6 k^3}\right).
$$
[This necessary test](MandelbrotArea/PassageTest.lean) applies to
every proposed value $-2|H|$ of the unweighted radial sum. It uses
only $H\subset M$ and leaves both numerical candidates open. The
block theorem does not locate the first successful exponent.

### What an equation would force

1. [Damped.lean](MandelbrotArea/Damped.lean) sets $v_0=g$ and
   $v_j(s)=-e^{-js} F^{(j)}(x)$ for $j>0$. Termwise differentiation on
   compact subintervals of $(0,1)$ gives
   $v_j'=v_{j+1}-jv_j$. The binomial expansion of
   $(x+(1-x))^n-x^n$ bounds $|v_j|\le j!g$.
2. [Decay.lean](MandelbrotArea/Decay.lean) shows that
   $\sum c_j v_j=O(e^{-s})$ with constant coefficients forces all
   $c_j=0$. Back substitution rewrites the sum as $c_0 g+w'$,
   where $w$ is a combination of lower order with $w=O(g)$.
   If $c_0\ne 0$, the mean value theorem on $[s,2s]$ yields
   $s g(2s)\le C(g(s)+s e^{-s})$. Iteration gives
   $s^d g(s)\to 0$ for every natural $d$, contradicting `slow_gap`.
   If $c_0=0$, then $w'=O(e^{-s})$ and $w\to 0$, so $w=O(e^{-s})$.
   Induction on the order finishes the argument.
3. [Endpoint.lean](MandelbrotArea/Endpoint.lean) multiplies the proposed
   differential equation by $(1-x)^m$ and absorbs the constant $F(1)$
   into its polynomial right hand side. In the resulting relation
   $\sum r_j(x)v_j(s)=R(x)$, taking the limit gives $R(1)=0$.
   Replacing the polynomials by their values at $1$ makes an error
   $O(e^{-s})$, so step 2 gives $r_j(1)=0$ for every $j$. All
   polynomials are divisible by $x-1$. Repeated division forces every
   coefficient polynomial to vanish.

The last two steps work for any summable nonnegative weights with such
a slow endpoint gap. Only the gap estimate uses Mandelbrot dynamics.

## 2. Grouping terms at powers of two

The natural grouping suggested by the quadratic iteration is
$B_k=A_k-A_{k+1}$. The first eight reduced denominators of $A_k$ for
$k=1,\ldots,8$ are powers of two with exponents
$6,14,30,62,126,254,510,1022$.

[`Binary.denominator`](MandelbrotArea/Binary.lean) proves the exact pattern

$$
\operatorname{den}(A_k)=2^{4\cdot 2^k-2}\qquad (k\ge 1).
$$

Here `den` is Lean's reduced positive rational denominator. For the
underlying coefficient arithmetic see also
[Shimauchi](https://ir.library.osaka-u.ac.jp/repo/ouka/all/57648/ojm52_03_737.pdf).
The proof here starts from the [cascade recurrence](README.md#proof).
It constructs integers $z_{j,m}$ with
$2\cdot 4^m a_{j,m+1}=4^j z_{j,m}$. In particular
$z_{0,m}=2\cdot 4^m b_m$. Pairing terms of the convolution modulo two
gives $z_{0,2r+1}\equiv z_{0,r}^2\pmod 2$. Since $z_{0,0}=-1$,
$z_{0,2^k-1}$ is odd. Multiplying the prefix through $m=2^k-1$ by
$4\cdot16^m$ makes every earlier contribution even and the last one odd.

[`Binary.no_dyadic_recurrence`](MandelbrotArea/Dyadic.lean) proves that
for arbitrary integer polynomials $P_i,Q$ in two variables, the identity

$$
\sum_{i=0}^{m-1}P_i(k,2^k) A_{k+i}=Q(k,2^k)
$$

can hold for all sufficiently large $k$ only if every $P_i$ and $Q$ is
the zero polynomial. Clearing constant denominators also covers rational
coefficients. In particular, [`Binary.no_block_ratio`](MandelbrotArea/Dyadic.lean)
rules out even an eventual identity
$D(k,2^k) B_{k+1}=N(k,2^k) B_k$ with nonzero denominator polynomial.

To see why, clear denominators in the recurrence. The largest denominator
exponent exceeds all preceding ones by at least $2^k$. Its odd numerator
forces the leading coefficient $P(k,2^k)$ to be divisible by $2^{2^k}$.
This implies divisibility by $2^{rk}$ for every fixed $r$ and all large
$k$. Reduce modulo $2^k$ to infer $2^k\mid P(k,0)$. For any fixed
integer $x$, substitute $k=x+2^{j+1}$ and reduce modulo $2^j$. Then
$2^j\mid P(x,0)$ for all large $j$, hence $P(x,0)=0$. Divide $P$ by its
second variable and repeat. This eliminates every coefficient of $P$.

## 3. Finite searches outside Lean

[search.py](search.py) uses the same coefficient recurrence modulo
$65537$. It tests four families. In the table,
$C(x)=x\psi(1/x)$ and $U=(C(x),C(-x),C(x^2),C(-x^2))$.
The variables in $U$ make it possible to try relations involving real
external rays and the doubling map. Degrees in the displayed functions
are total degrees. The degree in $x$ is listed separately.

| Candidate relation | Maximum degrees | Rank / columns |
| --- | --- | --- |
| Polynomial in $C(x), F(x)$ | 12 in functions, 6 in $x$ | 637 / 637 |
| Polynomial in $U,F(x),F(x^2)$ | 4 in functions, 2 in $x$ | 630 / 630 |
| Linear combination of $1,U'_1,\ldots,U'_4,F'$ with polynomial coefficients in $U,x$ | 3 in $U$, 2 in $x$ | 630 / 630 |
| Endpoint telescoping formula below | 15 consecutive coefficients | 547 / 547 |

The first three matrices use coefficients through degree 768, or 767
after differentiation. The fourth tests an identity that could evaluate
the sum directly, even without a formula for $F(x)$,

$$
w_n=h(n)+T(n+1)-T(n).
$$

Here $T$ is a linear combination of $b_{n+i}$, $b_{n+i}b_{n+j}$,
$n b_{n+i}b_{n+j}$ and their alternating versions, with $0\le i\le j<15$.
Each tends to zero because $n b_n^2\to0$. For $d=1,\ldots,12$, $h$ can
combine the sequences $(-1)^n/(2n+d)$, $1/(2n+d)^2$ and
$(-1)^n/(2n+d)^2$. Their sums reduce to rational numbers, $\pi$,
$\log 2$, $\pi^2$ and Catalan's constant. The test includes every
$n$ from 32 through 752. It rules out this formula holding throughout
that range, including any identity starting by $32$ and valid thereafter.

Each full column rank modulo the prime supplies a nonzero minor in
characteristic zero because all denominators tested are invertible.
These are reproducible calculations with explicit cutoffs. No Lean
theorem depends on the script. Larger families, other transformations,
and separate identities for the single number $F(1)$ remain possible.
