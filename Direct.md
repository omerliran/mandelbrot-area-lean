# A single zeta value for the unweighted radial sum

For $A_q$ the area of the exact-period $q$ attracting locus, put
$B(z)=\sum_{q\ge1}2A_qz^q/(1+z^q)$ and
$R(w)=\lim_{r\uparrow1}(1-r)B(rw)$ for $|w|=1$.
The radial sum is the unordered sum over the circle. For an integer
polynomial $P$ use the ordinary convention

$$Z_P(s)=\sum_{m\in\mathbb N^D} P(m)^{-s},
\qquad \mathbb N=\{0,1,\ldots\}.$$

The following identities hold without dynamical assumptions, with no
continuation needed to define the values at one.

$$\boxed{\displaystyle\sum_{|w|=1}R(w)=-Z_{P_D}(1)}$$
$$
\lim_{x\uparrow1}\big(2L(x)-4L(x^2)\big)
=\sum_{q\ge1}A_q=Z_{P_I}(1),\qquad F(1)=Z_{P_F}(1),
$$
$$|M|=36-Z_{P_O}(1)=\pi(1-Z_{P_F}(1)),\qquad
|E|=0\quad\Longleftrightarrow\quad Z_{P_O}(1)+Z_{P_I}(1)=36.$$

See [DirectValues.lean](MandelbrotArea/DirectValues.lean) for the Lean
theorems `PureZeta.radial`, `lambert`, `interior`, `direct_F`, `area`,
`whole` and `null_iff` in the `MandelbrotArea` namespace.
Every $P$ is given by finite instructions and takes positive integer
values on the full lattice. All four sums converge absolutely.

This is a special-function representation. Allowing arbitrary polynomial
zeta functions is a very broad convention for closed forms. The
construction encodes grid computations and works for a large class
of other limits. It supplies neither an evaluation in familiar constants
nor an effective truncation bound. The [joint Lean proof](swarm/exceptional/ZeroExceptional.lean#L54) now proves
`MandelbrotArea.Periods.Exact.exceptional_null`. Thus the equality in
the last equivalence follows from `null_iff`.

## Finite instructions for all four polynomials

1. Use the [grid counts](MandelbrotArea/Count.lean) $i_n$ and $o_n$
   of certified attracting and escaping squares in the box $[-3,3]^2$
   with side length $2^{-n}$. The [integer bounds](MandelbrotArea/IntegerPi.lean)
   on $\pi$ use paired terms from the Leibniz series. With natural
   subtraction $a\dotminus b=\max(a-b,0)$ define

$$
\ell_n=\sum_{j<n}\left\lfloor\frac{8\cdot4^n}{(4j+1)(4j+3)}\right\rfloor,
\quad
u_n=\ell_n+n+\left\lfloor\frac{4\cdot4^n}{4n+1}\right\rfloor+1,\quad
Q_n(a)=\left\lfloor\frac{4^n a}{u_n}\right\rfloor .
$$

2. The four [programs](MandelbrotArea/DirectPrograms.lean) differ
   only in the numerator $f_n$ they start with. Here $H$ denotes all
   attracting parameters and $S_*$ the target value of $Z_P(1)$.

| Index | $f_n$ | $S_*$ |
|---|---|---|
| $D$ | $2i_n$ | $2\lvert H\rvert$ |
| $I$ | $i_n$ | $\lvert H\rvert$ |
| $O$ | $o_n$ | $36-\lvert M\rvert$ |
| $F$ | $Q_n((\ell_n+o_n)\dotminus(36\cdot4^n))$ | $F(1)$ |

3. Put $g_n=Q_n^{\circ4}(16384 f_n)\dotminus 4^n$.
   [ScaleArithmetic.lean](MandelbrotArea/ScaleArithmetic.lean) proves
   $g_n/4^n\to T=16384 S_*/\pi^4-1$ with each term at most $T$.
   All targets satisfy $S_*\ge1/64$, using $b_1=1/8$ for $F(1)$.
   Put $B_0=0$, $B_n=\max_{j<n}4^{n-j} g_j$ for $n>0$ and
   $d_n=B_{n+1}-4B_n$. Then $d_n\ge0$ and
   $\sum d_n/4^{n+1}=T$ by telescoping.
4. Use `PureZeta.table`, which applies the
   [arithmetic compiler](MandelbrotArea/CompiledSlots.lean) to the
   instructions for $d_n$. The resulting polynomial $p$ is on
   $x=(n,j,b-1,y)$, where $y$ ranges over a fixed number of auxiliary
   natural variables. There is exactly one $y$ with $p(x)=0$ for each
   $j<d_n$ and $b=4^{n+1}$, and none for other triples. The construction
   uses [single-fold representation](MandelbrotArea/SingleFold/SOURCE.md).
5. Use the two five-variable blocks $G$ and constants $A,U$ defined in
   [the derivation of the block sums](Ordinary.md#building-the-polynomial).
   Specifically $A=1458\prod_{j=0}^{161}(161+9j)$ and
   $U=\pi^2/(128 A^2)$. Define

$$
\begin{aligned}
r&=\prod_i(x_i+1)(x_i+2),& J&=A^4,& t&=J(b+r),\\
C&=1+t(t-1)^2,& h&=(b+r)r C,& z&=br C,\\
L&=1+2t^2(t-1),& V&=1+2p^2h(2z-h).
\end{aligned}
$$

With $u,v$ independent five-tuples the
[final polynomial](MandelbrotArea/PurePolynomial.lean) is

$$P(x,u,v)=\big(2z+p^2h(2z-h)^2\big) G_{ph,V}(u)\,G_{t,L}(v).$$

## Why the normalization disappears

[IndependentBlock.lean](MandelbrotArea/IndependentBlock.lean) evaluates
the first reciprocal block including the prefactor as $U/z$ if $p=0$
and $U/h$ otherwise. The other block gives $U t C$. Consequently
[IndependentSelector.lean](MandelbrotArea/IndependentSelector.lean) proves

$$
\sum_{u,v}P(x,u,v)^{-1}
=U^2J\left(\frac1r+\frac{\mathbf1_{\{p(x)=0\}}}{b}\right).
$$

The first term inside the parentheses sums to one by
[telescoping in every coordinate](MandelbrotArea/UnitBackground.lean).
The second gives $T$ by the uniqueness of $y$.
Hence [PureSeries.lean](MandelbrotArea/PureSeries.lean) obtains
$Z_P(1)=\pi^4(1+T)/16384=S_*$.

## A singular endpoint

[DirectBoundary.lean](MandelbrotArea/DirectBoundary.lean) proves that
all four series converge absolutely exactly for $\operatorname{Re}s\ge1$.
For real $s\downarrow1$ their first derivatives have real parts tending
to $-\infty$. None of these functions extends analytically through one.

For $j<n$, a sharper Leibniz bound gives $u_j/4^j\ge\pi+1/(6n)$.
Even the best previous approximation then satisfies
$n(T-B_n/4^n)\ge T/25>0$ by
[NormalizerLoss.lean](MandelbrotArea/NormalizerLoss.lean). Thus
$\sum n d_n/4^{n+1}$ diverges. Each successful site has denominators
at least $4^{n+1}$, and reciprocal mass at least $U^2J/4^{n+1}$.
[PureMoments.lean](MandelbrotArea/PureMoments.lean) transfers divergence
to the logarithmic moment of the zeta function. This obstruction depends
on the particular normalization. It cannot imply that the value at
one has no simpler expression.
