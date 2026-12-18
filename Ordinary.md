# One ordinary polynomial zeta value

The subsequent [direct formulas](Direct.md) remove the correction and
the scalar prefactor. This note derives the blocks used in both proofs.

Let $H$ be the attracting parameters of the quadratic family and $S=|H|$.
Write $R(w)$ for the scaled radial limit at $|w|=1$ as in
[the radial sum investigation](Towers.md). For an integer polynomial in
$D$ variables, put

$$Z_P(s)=\sum_{m\in\mathbb N^D}P(m)^{-s},\qquad \mathbb N=\{0,1,\ldots\}.$$

Each lattice point carries weight one. The polynomial below is positive
on this entire lattice. Positivity away from the lattice is unnecessary.
[OrdinaryAreas.lean](MandelbrotArea/OrdinaryAreas.lean) proves
`OrdinaryZeta.explicit_radial` in the `MandelbrotArea` namespace,

$$\boxed{\displaystyle
\sum_{|w|=1} R(w)=
\frac{2}{3}\left(\frac{\pi^2}{6}\right)^d
-\frac{2^{17} A^4}{3\pi^4}\, Z_P(1),\qquad
A=1458\prod_{i=0}^{161}(161+9i).}$$

Here $D=d+10$. The parameters $d$ and $P$ come from finite arithmetic
instructions given below. The value at one is absolutely convergent.
This formula reduces the radial problem to one special value.
**Evaluating that value in familiar constants remains open here.**
In particular, calling the right side a closed form depends on accepting
arbitrary polynomial zeta values as primitives.

The same theorem file proves the corresponding identities for the
Lambert limit, $F(1)$ and the exceptional area. Use the following map
on the two grid programs $T$,

$$V(T)=\frac{2^{16}A^4}{3\pi^4}Z_{P_T}(1)
-\frac13(\pi^2/6)^{d_T}.$$

* $V(\mathrm{inside})=S=\lim_{x\uparrow1}(2L(x)-4L(x^2))$.
* $|M|=36-V(\mathrm{outside})$ and $F(1)=1-|M|/\pi$.
* $|E|=36-V(\mathrm{outside})-V(\mathrm{inside})$.

The second equality for the area includes the boundary even when $|E|>0$.
These identities use no renormalization conjecture.

## Building the polynomial

Use [CompiledSlots.lean](MandelbrotArea/CompiledSlots.lean) to obtain
`Circuit.inside` or `Circuit.outside`. Both have a finite number of
variables $d=3+T.m$ and a polynomial $p_0=T.p$ over the integers.
For the nonnegative grid increments $a_n/4^{n+1}$, its zeros have visible
coordinates $(n,j,b-1)$ precisely when $j<a_n$ and $b=4^{n+1}$.
There is exactly one auxiliary witness for each such triple.
The [programs](MandelbrotArea/AreaIncrements.lean) use the best certified
area through each stage. The proof of unique witnesses uses
[the single-fold development](MandelbrotArea/SingleFold/SOURCE.md).

Let $i$ denote the third coordinate, $x\in\mathbb N^d$ and
$p(x)=p_0(x_1,x_2,x_i^2+2x_i,x_4,\ldots,x_d)$ using one-based indices.
Every valid denominator is a square. Therefore the change of variable
[retains each valid witness once](MandelbrotArea/SquareSlots.lean).
Set

$$b=(x_i+1)^2,\quad r=\prod_{j\ne i}(x_j+1),\quad e=3r^2,\quad
z=be,\quad h=z(e+1),\quad j_0=z(1-e).$$

For a new five-tuple $u=(a,c,l,m,n)$ of nonnegative integers put

$$
T(a)=\prod_{j=0}^{162}(9a+161+9j),\qquad
G_{t,L}(u)=T(a)T(c)\left[
\big(2(l+m+n+1-L(a-c))+1\big)^2-4t^2\right]^2.
$$

With a second independent five-tuple $v$, the polynomial is

$$\boxed{P(x,u,v)=
(2z+p^2 h j_0^2)
G_{ph,1+2p^2h j_0}(u)\,G_{1,3r}(v).}$$

The bracket in each $G$ is odd. All other factors are strictly positive
on the lattice. [OrdinaryBlocks.lean](MandelbrotArea/OrdinaryBlocks.lean)
and [OrdinaryPolynomial.lean](MandelbrotArea/OrdinaryPolynomial.lean)
verify the evaluation of the actual `MvPolynomial`.

## Why the two factors work

1. [FallingMass.lean](MandelbrotArea/FallingMass.lean) proves
   $\sum_{a\ge0}1/T(a)=1/A$. Under the probability weights $A/T(a)$
   the mean is $1/9$ and the second moment is $89/648$. These are
   telescoping identities. For two independent samples $a,c$ the shift
   $a-c$ is symmetric and $\mathbb E[4(a-c)^2]=1$.
2. For positive odd $y$, put $K_t(y)=1/(y^2-4t^2)$. The identities in
   [OddKernel.lean](MandelbrotArea/OddKernel.lean) give
   $\sum K_0=\pi^2/8$, $\sum K_t=0$ for nonzero integer $t$, and
   $\sum K_t^2=\pi^2/(64t^2)$ for those same nonzero $t$.
3. The number of ordered triples $(l,m,n)$ producing
   $y=2(l+m+n+1)+1$ equals $(y^2-1)/8$, including the empty case $y=1$.
   [TripleMultiplicity.lean](MandelbrotArea/TripleMultiplicity.lean)
   unfolds these triples. [OddTranslation.lean](MandelbrotArea/OddTranslation.lean)
   pairs both halves of the odd lattice before and after translation.
   Averaging over the two independent samples replaces $y^2-1$ by
   $y^2+L^2-1$ in the unshifted sum, with no linear term left.
4. Define $U=\pi^2/(128 A^2)$. As a result
   [FiveVariables.lean](MandelbrotArea/FiveVariables.lean) gives
   $\sum_u G_{0,1}(u)^{-1}=2U$ and
   $\sum_u G_{t,L}(u)^{-1}=U(1+(L^2-1)/(4t^2))$ for $t\ne0$.
   The second five-tuple contributes $3U(e+1)/4$.
5. For $p\ne0$, the first factor after summing is
   $U(2z+p^2h j_0^2)/h$, since $h+j_0=2z$. For $p=0$ use $2U$.
   Thus [OrdinarySelector.lean](MandelbrotArea/OrdinarySelector.lean)
   proves the key equality for every $x$,

$$\sum_{u,v}\frac1{P(x,u,v)}
=\frac{3U^2}{4}\left(\frac1{3\prod_i(x_i+1)^2}
+\frac{\mathbf1_{\{p(x)=0\}}}{b}\right).$$

Summing the first term gives $(\pi^2/6)^d/3$ inside the parentheses.
Summing the second gives the grid limit. The full positive sum converges
by [OrdinarySeries.lean](MandelbrotArea/OrdinarySeries.lean).
This calculation also works for arbitrary grid increments with the stated
integer representation and a finite nonnegative sum.

## Limits of this representation

[OrdinaryBoundary.lean](MandelbrotArea/OrdinaryBoundary.lean) proves that
both series converge absolutely exactly on $\operatorname{Re}s\ge1$.
They are continuous there and holomorphic on the open half-plane.
At real $s\downarrow1$, the real part of the first derivative for the
inside polynomial tends to $-\infty$. For the outside polynomial the
same statement holds for the fifth derivative. Neither function extends
holomorphically through one.

The reason is quantitative. Each successful site for mesh $n$ carries
total mass at least $3U^2/(4\cdot4^{n+1})$. Each denominator on that
site is at least $4^{n+1}$.
[OrdinaryMoments.lean](MandelbrotArea/OrdinaryMoments.lean) therefore
transfers the divergent mesh moments from
[SlowIncrements.lean](MandelbrotArea/SlowIncrements.lean) to the
corresponding logarithmic moments of the Dirichlet series. No upper
bound on the auxiliary witnesses is required.

A singular endpoint can still have a simple value. Results on
[polynomial zeta values at nonpositive integers](https://arxiv.org/abs/2506.20150)
do not supply an evaluation of these particular values at one.
