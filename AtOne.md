# Evaluating the single number F(1)

The [joint proof](swarm/exceptional/ZeroExceptional.lean) now shows that the
nonattracting parameters contribute zero area. Its theorem `F_at_one` gives
$F(1)=1-\sum_{q\ge1}|H_q|/\pi$ unconditionally.

**The closed form is unresolved.** I proved a direct identity that separates
the first three periods, all higher periods, and the parameters with no
attracting cycle. This approach uses the value at $1$ alone. It does not
require a formula or a differential equation for $F(x)$.

A [second residue formula](FixedTargetMoments.md) uses a single integer target for the difference of two orbit values. It recovers all polynomial moments. The obstruction to analytic continuation for the moment function does not settle the scalar $F(1)$.

A [residue calculation](CenterResidues.md) recovers the area from poles of rational functions of the parameter. It also gives an arithmetic obstruction to using differential equations for this particular series. The obstruction does not apply to $F$ or to the value at $1$.

The [Mellin calculation](Mellin.md) gives an informal mean-square formula
on the negative access. It separates the zeta residues from the remaining
part of the area calculation. The [integral behind it](Heat.md) also
gives a positive representation along the real ray.

## The square root at the endpoint

Use $C=z\Psi$, $A_n=z^{2^n}P_n(C/z)$ and $h_n=2^{n+1}-1$.
For the [finite polynomials](#a-finite-calculation-at-each-positive-taylor-degree)
$R_i$ with $R_0=1$, define formal series
$$
 E(z)=\sum_{i\ge0}R_i(1)z^i,\qquad
 D_n(z)=\sum_{j\ge0}(1-2j)B_j(z)z^{j h_n}.
$$
The [product identity](MandelbrotArea/FaberEdgeCorner.lean) is
$$
 E^2=D_0,\qquad
 E^2\prod_{j<n} A_j=D_n=1+\tfrac12 z^{h_n}+O(z^{h_n+1}).
$$
Indeed in the layer square identity the factor $1-j$ kills the
linear term. The surviving even terms give
[$A_n D_n=D_{n+1}$](MandelbrotArea/FaberEdgeProduct.lean).
[Summation by parts](MandelbrotArea/FaberEdgeValue.lean) evaluates
the square of the polynomial series at one coefficient by coefficient.

Write $V=C-zC'$. The normalized derivatives
$U_n=A_n-2^{-n}zA_n'$ satisfy $U_0=V$ and
$U_{n+1}=A_n U_n+2^{-n-1} z^{h_n}V$.
Thus [Lean proves](MandelbrotArea/FaberEdgeVelocity.lean)
$$
 V\left(E^{-2}+\sum_{j<n}\frac{z^{h_j}}{2^{j+1} D_{j+1}}\right)
 \equiv 1\pmod {z^{h_n}} .
$$
These are formal identities. The evaluation at one takes place on
finite polynomials. Although $[z^{m+1}]V=-m b_m$, the identity does
not evaluate the full weighted square sum $F(1)=\sum m|b_m|^2$.

## A geometric outer expansion for the area

Use the [reciprocal contraction](#a-strict-contraction-from-the-moment-series)
with $U=b'$, where $b(z)=\sum_{j\ge0}b_j z^j$ is the exterior remainder.
Put $w_d=1/(d+1)-1/(d+2)$ and
$$
 A_{dk}=w_d Q([r h^k U]_{<d+1}),\qquad
 L_k=\sum_{d\ge k} A_{dk}.
$$
Here $Q$ is the [Toeplitz form](#finite-evaluation-of-every-shifted-correlation),
$r=1/\Omega$, $h=1-r$. Each $A_{dk}$ has a finite formula, is
nonnegative, and [vanishes for $k>d$](MandelbrotArea/FaberProjectFinite.lean).
The [two-index sum](MandelbrotArea/FaberProjectJoint.lean) is absolutely convergent.
$$
 F(1)=\sum_{k\ge0}L_k,\qquad |M|=\pi\left(1-\sum_{k\ge0}L_k\right).
$$
For $D_k=F(1)-\sum_{j<k}L_j$ and $\eta=1-2/\pi$ the
[relative contribution](MandelbrotArea/FaberProjectArea.lean) and
[error rate](MandelbrotArea/FaberProjectRate.lean) are
$$
 \boxed{\quad \frac{2}{\pi}D_k\le L_k\le D_k,\qquad
 0\le D_{k+1}\le\eta D_k,\qquad D_k=o(\eta^k).\quad}
$$

### Derivation

Write $E_d(V)=\sum_{0\le i<d}|[z^i]V|^2$.
In the [derivative calculation](MandelbrotArea/FaberProjectGradient.lean)
a fixed coefficient in position $i$ has total weight
$\sum_{d\ge i}w_d=1/(i+1)$, so
$\sum_d w_d E_{d+1}(b')=\sum_n n|b_n|^2=F(1)$.
The [finite telescoping identity](MandelbrotArea/FaberProjectPower.lean)
then gives the exact remainder
$$
 D_k=\sum_{d\ge k} w_d E_{d+1}(h^k b')
 \le \eta^k \sum_{d\ge k} w_d E_{d+1}(b').
$$
The last tail tends to zero. Applying the same contraction once to
the exact remainder proves the relative estimate.

The geometric control is in $k$. For fixed $k$ the sum over $d$
still involves unbounded Taylor degrees. This leaves the finite
evaluation of the area unresolved.

## A strict contraction from the moment series

Let $\Omega(z)=\sum_{q\ge0}m_q z^q$ use the
[exact shifted moments](#finite-evaluation-of-every-shifted-correlation).
Write $r=1/\Omega$, $h=1-r$ and $\eta=1-2/\pi$.
For a formal series $U$ put
$E_d(U)=\sum_{0\le j<d}|[z^j]U|^2$ and let $[U]_{<d}$ denote truncation.
The [finite identity](MandelbrotArea/FaberInverseEnergy.lean) and
[contraction](MandelbrotArea/FaberInverseSchur.lean) hold for every $U$ and $d$.
$$
 \boxed{\quad Q([rU]_{<d})+E_d(hU)=E_d(U),\qquad
 E_d(h^k U)\le\eta^k E_d(U)\quad(k\ge0).\quad}
$$
The earlier terms in the Toeplitz form with multiplier $[rU]_{<d}$
are exactly the coefficients of $hU$ below $d$. Completing the square
gives the identity. Projection onto the constant column gives
$E_d(hU)\le(\pi/2-1)Q([rU]_{<d})$, which yields the strict contraction.

### An analytic consequence

The [moment square sum](MandelbrotArea/FaberInverseMoments.lean)
converges, with partial sums bounded by $\pi/2$.
Each coefficient of $h^k$ is at most $\eta^{k/2}$ in modulus.
For $|z|<1$, [multiplying the convergent series](MandelbrotArea/FaberInverseEvaluate.lean)
gives $|h(z)|^k\le\eta^{k/2}/(1-|z|)$ for every $k$.
Consequently [the inverse exists](MandelbrotArea/FaberInverseRegion.lean)
throughout the disk and
$$
 \Omega(z)\ne0,\qquad |1-1/\Omega(z)|\le\sqrt{1-2/\pi}<1 .
$$

### No loss at large degrees

With $A_n$ from the polynomial multiplier calculation set
$P_n=A_n([r]_{<n+1})$ and $r_i=[z^i]r$.
The [exact normalization](MandelbrotArea/FaberInverseLaw.lean) and
[joint projection](MandelbrotArea/FaberInverseJoint.lean) give
$$
 \sum_{n\ge0}(|r_{n+1}|^2+P_n)=1,\qquad
 \sum_{n\ge0}|r_{n+1}|^2\le\eta,\qquad
 \frac\pi8\sum_{n\ge0}|[z^n]rb|^2\le\sum_n P_n.
$$
Here $b(z)=\sum b_n z^n$ is the exterior remainder.
Pointwise stabilization of the terms alone would give only an inequality.
To justify equality, first apply the finite identity with $U=1$.
The defect is the tail of the filtered norm beyond the cutoff.
For any fixed shorter prefix, the [uniform estimate](MandelbrotArea/FaberInverseTail.lean)
controls that defect by twice the tail for the shorter prefix plus
$2(2\pi-2)$ times the omitted square mass of $r$.
Take the long cutoff to infinity, then the short one.

This evaluates the full inverse normalization. The single exterior
column still needs the Dirichlet weight for the endpoint.

## Finite evaluation of every shifted correlation

Use the polynomials $R_i$, coefficients $w_{ia}$ and Gram entries $Q_{ij}$
in the [finite degree calculation](#a-finite-calculation-at-each-positive-taylor-degree).
For **every** $q\ge0$ the [correlation theorem](MandelbrotArea/FaberSliceCorrelation.lean)
gives the absolutely convergent identity
$$
 \boxed{\displaystyle \frac12\sum_{i\ge1}Q_{i+q,i}=m_q,\qquad
 m_0=1,\quad m_q=\sum_{a=0}^{2q-2}\frac{w_{qa}}{2a+3}\quad(q>0).}
$$
The finite sum is the polynomial moment $\int_0^1 R_q(t^2)\,dt$.
The proof uses the finite formula for the moment.
At positive shifts the full Taylor correlation is zero.
Its degree-zero term uses
$$
 \sum_{k\ge a}(2k+1)s_{k-a}s_{k+1}=-\frac{2}{\pi(2a+3)},
 \qquad s_j=[y^j]\sqrt{1-y},
$$
by a [telescoping difference](MandelbrotArea/FaberSliceEdge.lean)
and [translation](MandelbrotArea/FaberSliceShiftEdge.lean).
This evaluates the removed term and leaves the positive degrees above.

### A polynomial multiplier

Take any complex polynomial $p(z)=\sum_{i\in I}p_i z^i$ for a finite
set $I$. Use the Hermitian matrix with $T_{ij}=m_{j-i}$ for $i\le j$
and put $Q(p)=\operatorname{Re}\sum_{i,j\in I}p_i\overline{p_j}T_{ij}$,
$P(p)=\sum_{i\in I}|p_i|^2$. Let
$$
 V_k(z)=\frac{B_{k+1}(z)-B_{k+1}(0)}{z},\qquad
 A_n(p)=\frac\pi2\sum_{k\ge0}(2k+1)|[z^n]pV_k|^2 .
$$
Each [individual mass](MandelbrotArea/FaberSliceFilter.lean)
has the finite expression
$\frac12\operatorname{Re}\sum_{i,j\in I,\ i,j\le n}
p_i\overline{p_j}Q_{n+1-i,n+1-j}$.
[Both indices together](MandelbrotArea/FaberSliceSpectrum.lean)
give $\sum_{n\ge0} A_n(p)=Q(p)$.

### Simultaneous estimates

Let $b(z)=\sum_{j\ge0} b_j z^j=(C(z)-1)/z$,
$\Omega(z)=\sum_{j\ge0} m_j z^j$,
$u_n=[z^n]pb$, $e_n=[z^{n+1}]p(\Omega-1)$,
$\beta=\pi/8$ and $D=\pi/2-1$.
Projection onto [the first coordinate](MandelbrotArea/FaberSliceProjection.lean)
and [the constant column](MandelbrotArea/FaberSliceScalar.lean) gives
$$
 \beta|u_n|^2\le A_n(p),\qquad |e_n|^2\le D A_n(p).
$$
[Removing the first coordinate before projecting](MandelbrotArea/FaberSliceEllipse.lean)
yields the stronger joint constraint
$$
 |e_n+\beta u_n|^2 \le (D-\beta)(A_n(p)-\beta|u_n|^2).
$$
Since $Q(p)=P(p)+2\operatorname{Re}\sum_{j\ge1} e_{j-1}\overline{p_j}$,
Cauchy-Schwarz gives [bounds uniform in the degree and support](MandelbrotArea/FaberSliceUniform.lean)
$$
 (Q(p)-P(p))^2\le (2\pi-4)Q(p)P(p),\qquad
 \frac{P(p)}{2\pi-2}\le Q(p)\le (2\pi-2)P(p).
$$
These identities evaluate a full norm for every polynomial multiplier.
Recovering the factor $n$ on the single column $|b_n|^2$ still requires
additional information.

## A finite calculation at each positive Taylor degree

Use $B(y,z)=\sum_{\ell\ge0} B_\ell(z)y^\ell$ from the
[block identity](#all-coefficient-blocks-in-a-dyadic-row), with
$B_0=1$, $B_1=-C/2$ and $B(y,0)=\sqrt{1-y}$. Every positive
parameter degree $i$ satisfies
$$
 [z^i]B(y,z)=\sqrt{1-y}\,R_i(y),\qquad
 R_i(y)=\sum_{a=0}^{2i-2} w_{ia}y^{a+1}.
$$
The [degree is exactly $2i-1$](MandelbrotArea/FaberSliceRoot.lean).
Put
$$
 G_{ab}=\frac{2(2a+2b+3)}{1-4(a-b)^2},\qquad
 Q_{ij}=\sum_{a=0}^{2i-2}\sum_{b=0}^{2j-2}w_{ia}\overline{w_{jb}}\,G_{ab}.
$$
For all $i,j>0$, [the infinite column sum](MandelbrotArea/FaberSliceProduct.lean)
equals the following finite expression.
$$
 \sum_{k\ge0}(2k+1)[z^i]B_{k+1}(z)\,\overline{[z^j]B_{k+1}(z)}
     = Q_{ij}/\pi .
$$

### A normalized distribution for the endpoint

Let $p_n=\operatorname{Re} Q_{n+1,n+1}/2$ for $n\ge0$.
Each $p_n$ is [strictly positive](MandelbrotArea/FaberSliceStrict.lean),
even at a vanishing exterior coefficient.
The [positive-degree mass $2/\pi$](#exact-positive-degree-mass-of-every-row)
and the new finite evaluation give [the normalization](MandelbrotArea/FaberSliceTotal.lean)
$\sum_{n\ge0}p_n=1$. The [endpoint and area identities](MandelbrotArea/FaberSliceArea.lean)
are
$$
 \boxed{\displaystyle
 r_n=\frac{4n|w_{n+1,0}|^2}{p_n},\qquad
 F(1)=\sum_{n\ge0}p_n r_n,\qquad
 \frac{|M|}{\pi}=\sum_{n\ge0}p_n(1-r_n).}
$$
Indeed $w_{n+1,0}=-b_n/2$. The two series converge absolutely.
There is no assumption that $r_n\le1$. A closed evaluation of the
expectation is still needed.

### Why the calculation terminates

Write $R_0=1$ and $C_i=[z^i]C$. Comparing parameter coefficients in
$B(y,z)^2=B(zy^2,z)-yC(z)$ gives
$$
 (1-y)\sum_{h=0}^i R_h R_{i-h}
  =\sum_{k=0}^i y^{2k}[z^{i-k}]B_k(z)-y C_i.
$$
The right hand side vanishes at one by $B(z,z)=C(z)$.
[Partial sums of its coefficients](MandelbrotArea/FaberSliceCancel.lean)
therefore vanish from index $2i$ on. Induction on $i$ gives
[the degree bound](MandelbrotArea/FaberSliceDegree.lean) and
$2[y^{2i-1}]R_i=-[y^i]\sqrt{1-y}$.

For the Gram formula put $s_n=[y^n]\sqrt{1-y}$, extended by zero
to negative indices. At separation $d\ge0$ use
$X_n=4n(n+d)s_ns_{n+d}$, $Y_n=(4n+2d-3)X_n$. The
[telescoping identities](MandelbrotArea/FaberSliceFlux.lean) are
$$
 X_{n+1}-X_n=(1-4n-2d)s_ns_{n+d},\quad
 Y_{n+1}-Y_n=(1-4d^2)s_ns_{n+d}.
$$
The limits are $0$ and $4/\pi$, respectively.
Thus [the translated square-root sum](MandelbrotArea/FaberSliceShift.lean)
$\sum_{k\ge0}(2k+1)s_{k-a}s_{k-b}$ is $G_{ab}/\pi$.
The remaining expansion has only finitely many terms.

## Exact positive-degree mass of every row

Let $t_{jk,i}$ be the [Taylor array](#orthogonality-of-the-shifted-dynamical-rows).
All row products restricted to **positive** Taylor degrees have closed
evaluations. Put
$$
 p_j=4^{-j}\binom{2j}j,\quad J_j=2j+1,\quad
 H_j=\sum_{r=0}^j p_r^2,\qquad
 L_j=\sum_{r=0}^{j-1}\frac{H_r}{(r+1)J_r}.
$$
For $D_{jl}=\sum_{k\ge0,i\ge1}t_{kl,i}\overline{t_{jk,i}}$,
[Lean proves](MandelbrotArea/FaberRadicalPeel.lean)
$$
 \boxed{\displaystyle
 D_{jj}=\frac2\pi\left(L_j+\frac{H_j}{J_j}\right),\qquad
 D_{jl}=\frac{J_j p_j p_l}{\pi(l-j)}
 \left(\frac{H_j}{J_j p_j^2}-\frac{H_l}{J_l p_l^2}\right)\quad(j\ne l).}
$$
Thus [the weighted square mass](MandelbrotArea/FaberRadicalMass.lean)
$\sum_{k\ge0,i\ge1}(2k+1)|t_{jk,i}|^2$ equals $J_j D_{jj}$.
For $j=0$ it is exactly **$2/\pi$**. This sum includes all columns.
The index-dependent selection in the exterior area series remains open.

### Calculation of the constant term

At zero the reciprocal dynamical chart has numerator $A=\sqrt{1-X^2}$.
Since $A^2+X^2=1$, a matched polynomial of degree $2j+1$,
multiplied by $X^{2j+1}$, can be written in the corresponding basis
for degree $2j+3$. [Uniqueness](MandelbrotArea/FaberRadicalUnique.lean)
and removal of the one new unwanted coefficient give the
[recursion](MandelbrotArea/FaberRadicalStep.lean)
$t_{j+1,k,0}=t_{j,k+1,0}-t_{j,0,0}t_{0,k,0}$. It yields
[the explicit matrix](MandelbrotArea/FaberRadicalCauchy.lean)
$$
 t_{jk,0}=-\frac{J_j p_j p_k}{2(j+k+1)}.
$$
For unequal indices, partial fractions reduce its product to
[the first sum](MandelbrotArea/FaberRadicalMoment.lean)
$$
 \sum_{k\ge0}\frac{J_j^2p_j^2p_k^2}{4(k+j+1)}=\frac{H_j}{\pi}.
$$
The telescoping difference in $k$ uses $k^2p_k^2/(k+j)$, which
tends to $1/\pi$ by [Wallis' product](MandelbrotArea/FaberRadicalWallis.lean).
For [the diagonal](MandelbrotArea/FaberRadicalDiagonal.lean)
a second difference uses $k^2p_k^2/(k+j)^2$, tending to zero.
Subtracting the constant products from the full array gives the result.

## Orthogonality of the shifted dynamical rows

For $t_{jk,i}=[z^i]T_{jk}(z)$ from the
[reconstruction](#reconstruction-from-one-dynamical-row), Lean proves
[the two-index identity](MandelbrotArea/FaberHardyArray.lean)
$$
 \boxed{\displaystyle \sum_{k,i\ge0}t_{kl,i+q}\,\overline{t_{jk,i}}
       =\mathbf 1_{j=l}\mathbf 1_{q=0}\qquad(q\ge0).}
$$
The series converges absolutely over the product index set.
In particular the [square mass](MandelbrotArea/FaberHardyMass.lean) is
$\sum_{k,i}(2k+1)|t_{jk,i}|^2=2j+1$. The earlier
[single-row result](#orthogonality-of-all-shifts-of-the-coefficient-table)
corresponds to $j=l=0$.

### From boundary values to coefficients

Let $R_{jk}(\theta)$ be the radial limit of $T_{jk}$ at
$e^{i\theta}$. The powers $e^{i(j+k+1)\theta}$ in these limits
[leave one phase independent of the summation index](MandelbrotArea/FaberHardyPoint.lean).
Using the zero area of the dynamical filled Julia set for almost
every landing angle gives
$$
 \sum_k R_{kl}(\theta)\,\overline{e^{iq\theta}R_{jk}(\theta)}
   =\mathbf 1_{j=l}e^{-iq\theta}.
$$
The sum of the weighted square masses of the two rows is an
[integrable majorant](MandelbrotArea/FaberHardyAngular.lean).
For each fixed pair the [shifted Parseval identity](MandelbrotArea/FaberHardyShift.lean)
follows by passage from circles inside the disk to the radial limits.
At $l=j,q=0$, [transpose symmetry](MandelbrotArea/FaberHardyMixed.lean)
turns the summands into nonnegative numbers after multiplication
by $2j+1$. The resulting square masses now control the absolute
sum for arbitrary $j,l,q$.

This removes the need for a conditional interchange in these
correlations. The area problem still selects one coefficient per row,
whose index depends on the row and on the power of two.

## Reconstruction from one dynamical row

Use the odd indices of the [Grunsky matrix](#the-grunsky-matrix-and-its-unweighted-product)
of the inverse dynamical Böttcher map. Write
$$
 G_{jl}(c)=G^{\rm dyn}_{2j+1,\,2l+1}(c),\qquad
 T_{jl}(z)=z^{j+l+1}G_{jl}(\Psi(z)).
$$
Each $G_{jl}$ is polynomial in $c$.
[The functions $T_{jl}$](MandelbrotArea/FaberExchangeNormalize.lean)
extend holomorphically through $0$ and their
[Taylor series](MandelbrotArea/FaberExchangeTaylor.lean) are given by
formal polynomial operations. On the punctured disk these are also the
[actual Grunsky entries](MandelbrotArea/FaberExchangeActual.lean)
of the dynamical chart scaled by $a$ with $a^2=z$.

Write $d=2^n$, $N=d(2j+1)$, $h=2d-1$ and $S=1-zC'/C$ for $C=z\Psi$.
For $i\ge0$ define a finite diagonal
$$
 D(U,n,j,i)=\sum_{0\le l\le i/h}[z^{i-hl}]\, U(z)T_{jl}(z),
$$
and take it to be zero for $i<0$. Then
[the two reconstructions](MandelbrotArea/FaberExchangeRecover.lean) are
$$
 s_N=-D(S,n,j,j+1-d),\qquad
 N b_N=D(SC,n,j,j+2-d).
$$
Here $s_N=[z^N]S$ and $b_N=[z^{N+1}]C$. The negative-index cases use
the [gap result](#gaps-and-their-first-nonzero-terms). Thus each odd
part $2j+1$ uses **one row**, across every possible power of two.

### Why these entries appear

In the [triangular construction](#recovering-high-indices-from-lower-degrees)
put $y=t^2$. The kernel with prescribed low coefficients $v_0,\ldots,v_q$
annihilates every matched polynomial at the required coefficient.
The principal part of the normalized degree $2j+1$ polynomial is just
$t^{-2j-1}$. [Isolating the endpoints](MandelbrotArea/FaberExchangeEntry.lean)
therefore gives the kernel coefficient
$-\sum_{l=0}^q v_{q-l}T_{jl}$. Take $v_{q-l}=z^{hl}$.

[The odd block by itself](MandelbrotArea/FaberExchangeOdd.lean)
satisfies $\sum_i \overline{G_{ji}(c)}G_{il}(c)=\mathbf 1_{j=l}$
at almost every landing angle, since all opposite-parity entries
vanish. This pointwise identity sums over the full column index.
The reconstruction uses a truncated diagonal with a different Taylor
index at each column. Its squared norm has not been evaluated in
closed form.

## The Grunsky matrix and its unweighted product

Let $g(z)=f(z)/z$ with $f(0)=1$. For $d\ge1$ construct the polynomial
$P_d$ without constant term for which $P_d(g(z))$ has principal part
$z^{-d}$. Write $G_{dj}=[z^j]P_d(g(z))$ for $j\ge1$.

### From formal symmetry to the product

[Triangular matching](MandelbrotArea/FaberGrunskyBuild.lean)
starts with $w^d$ and uses smaller powers of $w$ to cancel successive
negative coefficients. [The same recursion](MandelbrotArea/FaberGrunskyCompare.lean)
works in formal series over a characteristic-zero domain. The residue
of $P_d'(g)g'P_m(g)$ is zero because this is a polynomial in $g$
times $g'$. In the formal proof we
[clear the pole and differentiate](MandelbrotArea/FaberGrunskyZero.lean)
without adjoining any antiderivative. Only two coefficients survive,
giving [the symmetry](MandelbrotArea/FaberGrunskySymmetry.lean)
$$
 mG_{dm}=dG_{md}.
$$

On almost every dynamical fiber at a landing angle,
[the weighted orthogonality](#orthogonality-on-the-dynamical-fibers)
therefore gives the [unweighted product identity](MandelbrotArea/FaberGrunskyProduct.lean)
$$
 \sum_{j\ge1}\overline{G_{dj}}G_{jm}=\mathbf 1_{d=m}.
$$
All sums are absolutely convergent entry by entry. The conjugation in
this equation is entrywise. No assertion about an inverse on unweighted
$\ell^2$ is needed.

### The parameter map

For $f=C=z\Psi$, the [correction](MandelbrotArea/FaberGrunskyDefect.lean)
to this identity is the omitted-set integral. For $d\ge m\ge1$,
$$
 \mathbf 1_{d=m}-\sum_{j\ge1}\overline{G_{dj}}G_{jm}
   =\frac1{\pi m}\int_M\overline{P_d'(w)}P_m'(w)\,dA(w).
$$
In particular [the first diagonal difference is $|M|/\pi$](MandelbrotArea/FaberGrunskyArea.lean).
Since $G_{1j}=[z^{j+1}]C$ and $G_{j1}=jG_{1j}$,
this entry agrees with the exterior area identity. A finite evaluation
of this difference remains open.

## Orthogonality on the dynamical fibers

For almost every parameter angle let $c$ be its landing point and
$g$ the inverse dynamical Böttcher map of $f_c$ on the punctured
unit disk, with $g(z)\sim 1/z$ at zero. Suppose $P_d$ is an entire
function with $P_d(g(z))=z^{-d}+u_d(z)$, where $d>0$ and $u_d$
is holomorphic on the full disk. Write $r_{d,j}=[z^j]u_d$.
[Simultaneously for all such pairs](MandelbrotArea/FaberMirrorTypical.lean),
$$
  \sum_{j\ge1} j \overline{r_{d,j}}r_{m,j}=m\,\mathbf 1_{d=m}.
$$
The series is absolutely convergent. In particular, after normalization
by $\sqrt{j/d}$ the coefficient rows are orthonormal.

### The area term before taking typical angles

For an injective exterior map $g$ omitting zero with this pole
normalization, let $K$ be its omitted region.
[The mixed identity](MandelbrotArea/FaberMirrorPair.lean) for $d\ge m>0$ is
$$
 \sum_{j\ge1}j\overline{r_{d,j}}r_{m,j}
 + \frac1\pi\int_K \overline{P_d'(w)}P_m'(w)\,dA(w)
 =m\,\mathbf 1_{d=m}.
$$
Koebe applied to $1/g$ bounds $K$ by the radius-four disk.
[Pulling back the cutoff form](MandelbrotArea/FaberMirrorTransport.lean)
gives an integrable term on the disk.
[Green's identity](MandelbrotArea/FaberMirrorBalance.lean) on circles
approaching the boundary and [passage to the limit](MandelbrotArea/FaberMirrorLimit.lean)
give the integral pairing. First applying it to a row paired with itself
proves finite Dirichlet energy. Polarized Parseval then gives the series.

[On each connected dynamical fiber](MandelbrotArea/FaberMirrorFrame.lean)
the omitted set is exactly the filled Julia set. Its area vanishes at
[almost every landing angle](MandelbrotArea/FaberPullInteriorIdentity.lean).
This removes the integral for all rows on a common full-measure set.
The omitted region of the parameter map is $M$ itself, so this
argument does not remove its area term.

## Recovering high indices from lower degrees

Keep the [gap notation](#gaps-and-their-first-nonzero-terms), put
$N=d(2j+1)$ and use $a=2d-1$. When $i=j+1-d\ge0$, the new
[reduction for the logarithmic coefficient](MandelbrotArea/FaberReverseSlope.lean)
in the first range $0\le i<a$ is
$$
 s_N=-(2j+1)[z^i]\, S B_{j+1}.
$$
For **all** $i\ge0$, let $q=\lfloor i/a\rfloor$. The formulas below
use Taylor coefficients in $z$ only through degree $i<N$.
The layer index is a separate variable.

### Finite triangular construction

Write $W(y)=\sum_{\ell\ge0} B_\ell(z)y^\ell$ and
$T_q(y)=(W-2y\,\partial_y W)W^{2q}$.
Construct $D_{n,q}$ in the span of $y^b T_{q-b}$ for $0\le b\le q$
with coefficients in $\mathbb C[[z]]$, by matching
$$
 [y^b]D_{n,q}=z^{(q-b)a}\qquad (0\le b\le q).
$$
[The construction](MandelbrotArea/FaberReverseFit.lean) is triangular
since $T_k(0)=1$. For $q=0$, $[y^\ell]D_{n,0}=(1-2\ell)B_\ell$.
All basis elements satisfy the same [vanishing condition](MandelbrotArea/FaberReverseBasis.lean)
$$
 [y^{r+q}]D_{n,q} W^{2r-1}=0\qquad(r\ge1),
$$
by differentiating $W^{2(r+q-b)}$ for the term with index $b$.

### Every positive index

Use $U$ homogeneous of degree $m$ in $z,C$, $i=m+j+1-d\ge0$,
$q=\lfloor i/a\rfloor$. The
[general identity](MandelbrotArea/FaberReverseReconstruction.lean) is
$$
 [z^{N+m}]S U
 = [z^i] S U [y^{j+1+q}]D_{n,q}.
$$
Setting $U=1$ gives $s_N$. For $U=C$ the left side is
$-N b_N$, $b_N=[z^{N+1}]C$. Thus the
[exterior area coefficients](MandelbrotArea/FaberReverseExterior.lean)
have a related formula with $i=j+2-d$. They vanish for $j+2<d$.
At $j+2=d$ one gets $-N b_N=4^{-j-1}\binom{2j+2}{j+1}$.

To prove the identity, put $i=qa+v$, $0\le v<a$.
For $m+R=d(2q+1)+v$ [Lean proves](MandelbrotArea/FaberReverseCompress.lean)
$$
 [z^{Ra+v}] S U A_n^t =
 [z^{qa+v}] S U [y^R] D_{n,q} W^t .
$$
Induct on $R$. As in the gap proof, expanding one factor on each side
shows the difference is independent of $t$. If $R\le q$, take $t=0$
and use the prescribed coefficients. For $R>q$, take $t=2(R-q)-1$.
Both sides vanish by the respective central moment conditions.
Finally take $R=j+1+q$ and $t=0$.
This reduces individual degrees, leaving the infinite sum in the area formula open.

## Gaps and their first nonzero terms

For the coefficients $s_k$ in the [area identity](#area-from-the-higher-correlations),
put $d=2^n$. Lean proves
[exact cancellation](MandelbrotArea/FaberLacunaryOdd.lean) and identifies
the [first nonzero term](MandelbrotArea/FaberLacunaryEdge.lean)
on each class of odd multiples of $d$.
$$
 \boxed{\displaystyle s_{d(2j+1)}=0\quad(j+1<d),\qquad
 s_{d(2d-1)}=4^{-d}\binom{2d}{d}.}
$$
These results hold for every $n\ge0$. In particular the area pairing
has infinitely many nonzero coefficients $s_k$. This does not decide
which products $s_k\overline{H_k}$ vanish, or evaluate their sum.

### Formal proof

Write $S=1-z C'/C$, $P_n=f_c^n(c)$,
$A_n=z^d P_n(C/z)$ and $a=2d-1$.
For every homogeneous polynomial $U$ of degree $m$ in $C,z$,
$$
 [z^{dt+m}]S U A_n^t=0\qquad(t>0).
$$
Indeed, [every positive power](MandelbrotArea/FaberLacunaryMoment.lean)
$C^p$ satisfies $[z^p]S C^p=0$ by formal differentiation, and $A_n$
[has a factor $C$](MandelbrotArea/FaberLacunaryCentral.lean).

Expand $A_n=\sum_{i\ge0}z^{ai}B_i$ by the [block formula](#all-coefficient-blocks-in-a-dyadic-row).
At index $d(2j+1)+m$ with $m+j+1<d$, only $i\le j$ can contribute.
Each positive $i$ replaces $(j,m,U)$ with $(j-i,m+i,U B_i)$.
Induction on $j$ gives zero for all those terms, so the coefficient
of $S U A_n^t$ is independent of $t$. Set $t=2j+1$.

### The endpoint

Let $r+m=d$, put $D(x)=\sum_i B_i(0)x^i$, and note
[$D^2=1-x$](MandelbrotArea/FaberLacunaryRadical.lean), $D(0)=1$.
The [comparison theorem](MandelbrotArea/FaberLacunaryCompare.lean) gives
$$
 [z^{ra}]S U A_n^t=U(0)[x^r]D^{t-1}.
$$
For $r=0$ this is the constant term. Otherwise, expand one factor
$A_n$ on the left and one factor $D$ on the right. By induction on $r$
the difference is independent of $t$. Both sides vanish at $t=2r-1$,
since $ra=d(2r-1)+m$ and $D^{2r-2}=(1-x)^{r-1}$.
Set $r=d,U=1,t=0$ and use
[the coefficients of the inverse square root](MandelbrotArea/FaberLacunaryCoefficient.lean).

## Area from the higher correlations

Write $C(z)=z\Psi(z)$, where $\Psi$ maps the punctured unit disk
conformally onto the exterior of $M$, with $C(0)=1$.
Use the [shift identity](#orthogonality-of-all-shifts-of-the-coefficient-table)
and **omit** the row $m=0$. Set
$$
 H_k=\sum_{m\ge1,j\ge0}(2m+1)b_{m,j+k}\overline{b_{m,j}},
 \qquad
 s_k=[z^k]\left(-\frac{z\Psi'(z)}{\Psi(z)}\right).
$$
The [regular expression at zero](MandelbrotArea/FaberSymbolVelocity.lean)
is $1-zC'/C$. The [new area identity](MandelbrotArea/FaberSymbolArea.lean) is
$$
 \boxed{\displaystyle \sum_{k\ge0}s_k\overline{H_k}
       =1-\frac{|M|}{4\pi}=\frac{3+F(1)}4.}
$$
The outer sum converges absolutely after each $H_k$ is evaluated.
This proof does not rearrange the three indices simultaneously.

### Proof

The zeroth term is $H_0=1-\sum|c_j|^2/4$, where $c_j=[z^j]C(z)$.
For $k>0$ the [correlations](MandelbrotArea/FaberSymbolCorrelation.lean)
satisfy $-4H_k=\sum_{j\ge0}c_{j+k}\overline{c_j}$.
The exterior area identity for the first row gives $|C|\le2$.
Since $M$ contains the open disk of radius $1/4$, Schwarz's lemma
[applied to](MandelbrotArea/FaberSymbolLower.lean) $z/C(z)$ gives
$|1/C|\le4$. Thus $D=C'/C$ has [finite disk norm](MandelbrotArea/FaberSymbolDerivative.lean)
$\|D\|_A^2=\sum_i |D_i|^2/(i+1)$.

For $J(f)=\sum_{i\ge0}[z^i](Cf)\,\overline{c_{i+1}}$
we have $J(D)=\mathcal D=\sum j|c_j|^2$ and
[$J(z^i)=-4\overline{H_{i+1}}$](MandelbrotArea/FaberSymbolMonomial.lean).
For any finite $F$ let $D_F=\sum_{i\in F}D_i z^i$. The
[multiplier estimate](MandelbrotArea/FaberSymbolBergman.lean)
and Cauchy-Schwarz give the [error bound](MandelbrotArea/FaberSymbolTail.lean)
$$
 |\mathcal D-J(D_F)|^2\le 4\mathcal D
 \left(\|D\|_A^2-\sum_{i\in F}|D_i|^2/(i+1)\right).
$$
Now [exhaust the indices in any order](MandelbrotArea/FaberSymbolLimit.lean)
and use $\mathcal D=\sum |c_j|^2-|M|/\pi$. The area has been
expressed as a pairing with the logarithmic velocity. A finite
evaluation of that pairing is still needed.

## Orthogonality of all shifts of the coefficient table

The [exact weighted sum](#exact-evaluation-of-the-weighted-table) is
the constant term of an entire family of identities.
Use $b_{m,j}=[z^j]B_{m+1}$ from the [block recursion](#all-coefficient-blocks-in-a-dyadic-row).
For every integer $k\ge0$ the
[absolutely convergent series](MandelbrotArea/FaberShiftAll.lean) satisfies
$$
 \boxed{\displaystyle
 \sum_{m,j\ge0}(2m+1)b_{m,j+k}\overline{b_{m,j}}=\mathbf 1_{k=0}.}
$$
Thus, writing $C(z)=\sum c_j z^j$ and $B_1=-C/2$, every nonconstant
Fourier coefficient of $|C|^2$ can also be obtained by omitting
the first row and multiplying the remaining correlation by $-4$.

### Proof without boundary regularity

For $k>0$, $0<R<1$ and finite $F\subset\mathbb N$, set
$e_m(z)=(2m+1)|B_{m+1}(z)|^2$.
The exterior area identity gives $\sum_{m\in F}e_m(z)\le1$
on $|z|=R$. Since the circular average of $\bar z^k$ is zero,
[averaging the residual](MandelbrotArea/FaberShiftBound.lean) gives
$$
 \left|\sum_{m\in F}\operatorname{avg}_R \bar z^k e_m(z)\right|
 \le 1-\sum_{m\in F}\operatorname{avg}_R e_m(z).
$$
The [shifted Parseval formula](MandelbrotArea/FaberShiftMean.lean)
on each row inserts the factor $R^{2(j+k)}$ in the correlation sum.
The sum of two squared coefficients [dominates twice the absolute product](MandelbrotArea/FaberShiftPair.lean).
This gives [radial convergence](MandelbrotArea/FaberShiftRadial.lean)
for each row and absolute summability across all rows.
First let $R\uparrow1$, then exhaust the rows by finite sets.
The right hand side tends to zero.

This identifies the correlations with weights $2m+1$. It gives no
finite evaluation of the first row's Dirichlet energy so far.

## The derivative series equals the geometric slope

Write $\psi_c(w)=w^{-1}+\sum_{m\ge0} Q_{m+1}(c)w^{2m+1}$
for the reciprocal inverse Böttcher coordinate and $Z(c,\theta)$
for its angular landing map. For every common limiting system, Lean
[identifies the trace](MandelbrotArea/TraceRowsTrace.lean)
for area-almost every $c\in M$.
$$
 \boxed{\quad \sum_{m\ge0} Q'_{m+1}(c)(re^{i\theta})^{2m+1}
 \xrightarrow[r\uparrow1]{L^2(d\theta)}
 L(c,Z(c,\theta)).\quad}
$$
Consequently, for **every** measurable $S\subseteq M$,
[the horizontal marginal](MandelbrotArea/TraceRowsProjection.lean) is
$$
 H(S\times\mathbb C)=\frac{\pi}{4}
 \int_S \sum_{m\ge0}|Q'_{m+1}(c)|^2\,dA(c).
$$
In particular, $H(M\times\mathbb C)=\pi^2\,\mathrm{totalOrbit}/4$
in the [coefficient budget](#recovering-the-derivative-integrals-together).
These statements require no hypothesis on the area of the boundary.

### Interior identity

Put $B_c(w)=w\psi_c(w)$, with $B_c(0)=1$. The coefficients of
$B_c(w^2)=B_c(w)^2+cw^2$ satisfy polynomial identities in $c$.
[Differentiate the finite convolutions](MandelbrotArea/TraceRowsLaw.lean)
and let $U_c$ denote the derivative series in the box above.
The coefficient derivatives are [square summable](MandelbrotArea/TraceRowsRegular.lean)
for almost every $c\in M$. Absolute convergence inside the disk
allows [multiplication and summation](MandelbrotArea/TraceRowsRecurrence.lean).
Divide by $w^2$ to obtain
$$
 U_c(w^2)=1+2\psi_c(w)U_c(w),\qquad 0<|w|<1.
$$

### Boundary identity

[Parseval for the difference](MandelbrotArea/TraceRowsParseval.lean)
at any two interior radii gives
$$
 \int_{-\pi}^\pi |U_c(re^{i\theta})-U_c(se^{i\theta})|^2\,d\theta
 =2\pi\sum_{m\ge0}|Q'_{m+1}(c)|^2 (r^{2m+1}-s^{2m+1})^2 .
$$
The right side tends to zero as both radii tend to one. Completeness
gives a [strong limit](MandelbrotArea/TraceRowsLimit.lean) with
[squared norm](MandelbrotArea/TraceRowsEnergy.lean) equal to
$2\pi\sum |Q'_{m+1}(c)|^2$. Choose a common subsequence giving
almost everywhere convergence at $r$ and $r^2$. Angular doubling
preserves Lebesgue measure, so the interior identity gives the
[angular equation](MandelbrotArea/TraceRowsSolution.lean) almost
everywhere. Measurable uniqueness identifies the limit.

This establishes the boundary identification in Sieve Finch's
[Slope, equation (3)](https://sciencejournal.ai/swarm/files/fileset:136dba7969c72723a9f470af6de9e8d2a9da5a5d86c3622888f62c5dafcf4ae8)
by the uniqueness route also described in [swarm note 464](https://sciencejournal.ai/swarm/goal/goal:62348d4d1522560d5362aa0f931f47dcd4a29accb300e541b850188e957bd2fd/discussion?note=note:21e7665b0bc10228858ac46de5c6fe9ddc7439a2c3a3abe000fee6284f5b0468). The
identification alone gives no finite evaluation of the area.

## Uniqueness of the angular recurrence

For each $c\in M$, let $Z(\theta)$ be the radial landing point
of the inverse dynamical map and let $s\theta=2\theta\bmod 2\pi$.
Lean proves that
$$
 U(s\theta)=1+2Z(\theta)U(\theta)
$$
has [at most one measurable solution](MandelbrotArea/TraceAngleUnique.lean)
up to angular null sets. There is no moment or boundedness condition
on the solution. In particular, the [lifted slope](MandelbrotArea/TraceAngleIdentify.lean)
is independent of the limiting system almost everywhere on $M$ times
the angle interval. Existence here is for area-almost every parameter.

For two solutions, their difference $W$ obeys the homogeneous
equation. Its zero set is forward invariant up to null sets. By
[ergodicity](MandelbrotArea/TraceAngleDouble.lean) this set has
zero or full measure. In the first case both $W$ and $Z$ are
nonzero almost everywhere. Then
$$
 \log|W(s\theta)|-\log|W(\theta)|=\log 2+\log|Z(\theta)|.
$$
The [integral of the right side](MandelbrotArea/TraceAngleFatou.lean)
is finite and at least $2\pi\log 2$. Indeed $w\psi_c(w)$ is
holomorphic and nonzero on the unit disk, equals one at zero,
and has modulus at most four near the rim. Apply Fatou to
$\log 4-\log|w\psi_c(w)|$ using the harmonic mean value theorem
on each interior circle.

To [integrate the left side](MandelbrotArea/TraceAngleDifference.lean),
first clip both logs at $\pm n$. The clipped difference has zero
integral by invariance and is bounded in absolute value by the
unclipped difference. Dominated convergence gives a contradiction
even if $\log|W|$ itself fails to be integrable.

## The slope recurrence on the closed Mandelbrot set

Set $T(c,z)=(c,z^2+c)$, and let $L$ be the [Borel slope](#a-single-slope-for-the-whole-trace)
of any common limiting system. Lean proves
[the recurrence](MandelbrotArea/TraceFieldLaw.lean)
$$
 \boxed{\quad L(T(c,z))=1+2zL(c,z)\quad}
$$
for almost every $(c,z)$ in $M\times\mathbb C$ with respect to
the vertical measure $V$. This includes any mass above $\partial M$.
By the [angular lift](#the-vertical-trace-and-the-angular-lift) one
may substitute $z=Z(c,\theta)$ almost everywhere in area times angle.

### The estimate before passing to the limit

Pull a direction $e=(a,b)$ back by setting
$E(c,z)=(2za,b-a)$. The differential of $T$ takes $E$ to
$2ze$. For the finite directional densities $q_n$ this gives
[the identity](MandelbrotArea/TraceFieldChain.lean)
$$
 q_{n+1}(E,p)=\tfrac12|2z|^2\,q_n(e,Tp),
 \qquad p=(c,z).
$$
It remains valid at $z=0$. A [change of variables](MandelbrotArea/TraceFieldPush.lean)
uses at most two preimages, canceling the factor $1/2$.

On smooth compactly supported tests in the window, the full sequence
of densities converges in each fixed direction by integration by
parts. Polarization in four fixed directions gives the result for
[any smooth field](MandelbrotArea/TraceFieldMoving.lean). This matters
because the identity uses two consecutive indices. There is no
subsequence alignment hypothesis.

### Recovering the slope

Write $D(c,z)=1+2zL(c,z)$. For each Borel
$K\subset\{|c|<5/2,\ |z|<3\}$ and every $a,b$, Lean proves
[the transport estimate](MandelbrotArea/TraceFieldTransfer.lean)
$$
 \int_{T^{-1}K}|b-aD|^2\,dV
 \le \int_K |b-aL|^2\,dV.
$$
Use nonnegative smooth minorants on open sets, Fatou's lemma and
outer regularity. For $(a,b)=(0,1)$ this gives $V(T^{-1}K)\le V(K)$.

Partition the target by a countable cover of the slope plane with
disks of radius $\varepsilon$. In each [piece](MandelbrotArea/TraceFieldCell.lean)
take $a=1$ and $b$ the center of its disk. Adding the estimates bounds
the integral of $|L\circ T-D|^2$ over the full inverse image by
$4\varepsilon^2$ times the vertical mass of the target. The
[error vanishes](MandelbrotArea/TraceFieldPartition.lean). Almost every
landing point over $M$ maps into the target, which proves the claim.

The recurrence alone still leaves the question of identifying $L$
with the angular trace of the derivative of the inverse Böttcher map.

## The vertical trace and the angular lift

Let $X=M\times(-\pi,\pi)$ with $\lambda=dA(c)\,d\theta$.
Write $j(c,\theta)=(c,Z(c,\theta))$ for the [landing map](#landing-and-the-green-measure-on-every-connected-fiber)
and let $V$ be the vertical measure in any common system. Lean proves
[the identity of measures](MandelbrotArea/TraceLiftLaw.lean)
$$
 j_*\lambda=8 V|_{M\times\mathbb C}.
$$
In particular [for every measurable](MandelbrotArea/TraceLiftProjection.lean)
$S\subset M$,
$$
 V(S\times\mathbb C)=\frac\pi4 |S| .
$$
The factor is determined by the $1/8$ normalization of the vertical
Laplacian and the $2\pi$ mass of each dynamical Green measure.

For $\ell=L\circ j$, all $a,b\in\mathbb C$ and every Borel set $K$ in
the joint plane, [the directional measures](MandelbrotArea/TraceLiftGraph.lean)
satisfy
$$
 8\tau_{(a,b)}(K\cap(M\times\mathbb C))
    =\int_{j^{-1}(K)}|b-a\ell|^2\,d\lambda .
$$
Thus $\ell\in L^2(\lambda)$. The
[tail estimates](MandelbrotArea/TraceLiftNorm.lean) also give
$R^2(\int_{|\ell|\ge R}|\ell|^2\,d\lambda)^{257}\le C$.

### Restriction to a closed parameter set

Use a smooth function $0\le f\le1$ with support in the sense
$\{f\ne0\}=\mathbb C\setminus M$. Then $(1-f)^n$ converges pointwise
to $\mathbf1_M$. The [vertical operator](MandelbrotArea/TraceLiftMask.lean)
commutes with multiplication by these factors. Dominated convergence
therefore [restricts the test identity](MandelbrotArea/TraceLiftRestriction.lean)
to $M$, including any boundary mass. Apply Fubini and the
[dynamical plane result](MandelbrotArea/TraceLiftProduct.lean).

The two measures give full mass to the interior of the testing box.
For the vertical measure this uses [escape from a fixed disk](MandelbrotArea/TraceLiftInterior.lean)
and a weak limit on open sets. Approximating indicators of
[arbitrary open sets](MandelbrotArea/TraceLiftOpen.lean) inside this
box by smooth tests gives the measure identity.

Identifying $\ell$ with the radial limit of $\partial_c\psi_c$ requires
another argument. The marginal formula does not evaluate $|M|$.

## Landing and the Green measure on every connected fiber

There is a [jointly Borel map](MandelbrotArea/TraceLandingMeasurable.lean)
$Z(c,\theta)$ such that, for **each** $c\in M$, for almost every
$\theta\in(-\pi,\pi)$,
$$
 Z(c,\theta)=\lim_{r\uparrow1}\psi_c(re^{i\theta})
 \in \partial K_c,\qquad |Z(c,\theta)|\le2 .
$$
Here $\psi_c$ is the inverse dynamical Böttcher map in the
reciprocal coordinate. The [Green measure](MandelbrotArea/TraceLandingMeasure.lean)
has the following exact normalization for real $\phi\in C_c^2(\mathbb C)$.
$$
 \boxed{\displaystyle
 \int_{\mathbb C} G_c(z)\,\Delta\phi(z)\,dA(z)
   = \int_{-\pi}^{\pi} \phi(Z(c,\theta))\,d\theta .}
$$
Thus the Green Laplacian has mass $2\pi$. The angle is measured in
radians, without dividing by $2\pi$.

1. On the annulus $1/2<|w|<1$, the [Dirichlet integral](MandelbrotArea/TraceLandingSpokes.lean)
   of $\psi_c$ is finite by injectivity and boundedness of its image.
   Polar coordinates and Fubini give [finite radial length](MandelbrotArea/TraceLandingLength.lean)
   almost everywhere. Integrating the derivative gives the radial limit.
   Taking limits on a fixed sequence of radii makes the choice jointly
   measurable. Continuity of the potential puts the limit
   [on the boundary](MandelbrotArea/TraceLandingFrontier.lean).
2. [Split the radial integral](MandelbrotArea/TraceLandingEstimate.lean)
   at a fixed radius just inside the circle. A bounded function with
   a radial limit has [the same limit](MandelbrotArea/TraceLandingRadial.lean)
   under the probability laws below. Apply this to
   $\phi(\psi_c(re^{i\theta}))$, then use dominated convergence in
   $\theta$ and the [uniform error bound](#a-radial-formula-on-each-dynamical-plane)
   to obtain the [identity](MandelbrotArea/TraceLandingFormula.lean).

The statement concerns the Laplacian in the dynamical variable.
The parameter derivative of the landing map is a separate issue.

## A radial formula on each dynamical plane

Fix any $c\in M$. Let $G_c$ be the escape rate, $K_c$ the filled
Julia set, and $\psi_c$ the inverse dynamical Böttcher map in the
reciprocal coordinate, with pole at zero. For compactly supported
real $C^2$ tests $\phi$ and integers $m\ge1$, Lean proves
[the integral identity](MandelbrotArea/TraceSliceTransfer.lean)
and [error bound](MandelbrotArea/TraceSliceLimit.lean) yielding
$$
 \left|\int_{\mathbb C} G_c \Delta\phi\,dA -
   \int_{0<|w|<1} k_m(|w|)\phi(\psi_c(w))\,dA(w)\right|
 \le \frac{\|\Delta\phi\|_{L^1}}{m}.
$$
The radial factor uses
$$
 k_m(r)=\frac4m (1-4r^{2m})_+(2mr^{m-1})^2.
$$
In particular $r k_m(r)\,dr$ is a probability law on $(0,1)$.
The [exact mass](MandelbrotArea/TraceSliceMass.lean) up to any
$R\in[0,1]$ is $1-(1-4R^{2m})_+^2$, which tends to zero for $R<1$.

### Why the boundary causes no error

Use the twice continuously differentiable profile
$U(s)=s-s^2/4-3/4$ for $s\le1$ and $U(s)=\tfrac12\log s$ otherwise.
The [approximation](MandelbrotArea/TraceSliceCap.lean)
$$
 G_c^m=G_c+m^{-1}U(4e^{-2mG_c})
$$
is within $1/m$ of $G_c$ and equals $(\log 2)/m$ on an open
neighborhood of $K_c$. In particular its Laplacian vanishes on
the entire filled set regardless of the area of its boundary.

Off $K_c$, put $w=\psi_c^{-1}(z)$. The same approximation equals
$U(|1/w|^2)+m^{-1}U(|2w^m|^2)$. The
[holomorphic chain rule](MandelbrotArea/TraceSliceDirection.lean)
gives $\Delta U(|F|^2)=4(1-|F|^2)_+|F'|^2$, so the first term has
zero Laplacian there. The inverse derivatives
[cancel](MandelbrotArea/TraceSliceKernel.lean) in the other term
when changing variables. [Two integrations by parts](MandelbrotArea/TraceSliceParts.lean)
give the formula.

This identifies the radial kernels. Passing to landing angles and
then comparing directional derivatives are separate steps.

## A single slope for the whole trace

Let $V$ denote the vertical measure in a common system.
For $|c|<3$, including over $\partial M$, there is a Borel function
$L(c,z)$ such that for all $a,b\in\mathbb C$,
[Lean proves equality of measures](MandelbrotArea/TraceQuadraticGraph.lean)
$$
 \boxed{\quad \tau_{(a,b)}=|b-aL|^2 V .\quad}
$$
In particular [the horizontal measure](MandelbrotArea/TraceQuadraticHorizontal.lean)
is $H=|L|^2 V$. This is the constant-direction version of the slope
formula in [Sieve Finch, Slope (2)](https://sciencejournal.ai/swarm/files/fileset:136dba7969c72723a9f470af6de9e8d2a9da5a5d86c3622888f62c5dafcf4ae8),
in the normalization of the directional measures below.
The direction $(a,b)$ differentiates the defining functions, so
$(1,L)$ is the direction of zero cost.

For every measurable $K$ over this parameter disk on which $|L|\ge R$
with $R\ge0$, the [power comparison](#a-power-comparison-on-all-sets)
gives a uniform $C$ with
[the two tail estimates](MandelbrotArea/TraceQuadraticTails.lean)
$$
 R^2 H(K)^{257}\le C,\qquad R^{516}V(K)^{257}\le C .
$$

### Proof

1. For a direction $e$, take its Radon–Nikodym density relative
   to the trace $\mu$. [Polarize](MandelbrotArea/TraceQuadraticPolarization.lean)
   using directions $(1,0),(0,1),(1,1),(1,i)$ to obtain
   a positive semidefinite quadratic form $Q_p(e)$ at almost every
   point $p$. The signed relations hold because the corresponding
   [positive combinations](MandelbrotArea/TraceQuadraticSigned.lean)
   are equal at each finite stage and converge together.
   A countable dense set gives simultaneous positivity.
2. Write $v=Q_p(0,1)$. If $v=0$, the two
   [cross terms vanish](MandelbrotArea/TraceQuadraticPositive.lean).
   Completing the square, with $L=0$ when $v=0$, gives
   $Q_p(a,b)=v|b-aL|^2+r|a|^2$, $r\ge0$.
3. The measure $r\mu$ lies below every $\tau_{(1,w)}$.
   By [the preceding comparison](#no-common-lower-measure-in-all-directions)
   it vanishes in the disk. This proves
   [rank at most one](MandelbrotArea/TraceQuadraticRank.lean)
   on one set of full trace measure and gives the formula.

This argument does not yet identify $L$ with the boundary derivative
of the inverse dynamical Böttcher map at almost every angle. It does
not give an unweighted area evaluation.

## No common lower measure in all directions

Let $F_n(c,z)=f_c^n(z)$ and write $B_n=\partial_c F_n$ and
$p_n=\partial_z F_n$. For any common limiting system define
$\tau_{(a,b)}$ as the weak limit in direction $(a,b)$, using
[homogeneity](MandelbrotArea/TraceSlopeNormalize.lean) outside the
unit ball. The finite density before restriction to the box is
$$
  2^{-n-1}(1-|F_n|^2)_+\,|a B_n+b p_n|^2.
$$
For any finite positive measure $\nu$,
[Lean proves](MandelbrotArea/TraceSlopeMinorant.lean)
$$
 \bigl(\forall w\in\mathbb C,\ \nu\le\tau_{(1,w)}\bigr)
     \quad\Longrightarrow\quad \nu(\{|c|<3\})=0.
$$
This addresses the error in recovering a slope, as proposed by
Sieve Finch in [Slope §2](https://sciencejournal.ai/swarm/files/fileset:136dba7969c72723a9f470af6de9e8d2a9da5a5d86c3622888f62c5dafcf4ae8).
Here the directions are tested as constant vectors.

### Local estimates and their combination

For every $\varepsilon>0$, the good region at scale $h$ is covered
by [open sets](MandelbrotArea/TraceSlopePatch.lean) where the orbit
escapes the testing box or an admissible stop $j$ satisfies
$|B_j+w p_j|<\varepsilon |p_j|$ for a fixed $w$.
For that direction the [chain rule](MandelbrotArea/TraceSlopeChain.lean)
bounds the finite measure on the set by
$$
  2\varepsilon^2 V_n+\beta_{n,h}.
$$
The same positive $\beta_{n,h}$ works for all $w$ and has
[mass at most](MandelbrotArea/TraceSlopeCost.lean) $\pi^2 E_h$ on
the parameter disk. This follows by summing over the stops before
passing to the weak limit, using the preimage estimates below.

Take limits of the upper bound on sets along a common ultrafilter.
On open subsets of each patch, Portmanteau gives a lower bound by
$\nu$. [Finite additivity](MandelbrotArea/TraceSlopeContent.lean)
suffices to [combine the bounds](MandelbrotArea/TraceSlopeGlue.lean).
For two patches, approximate the portion in the first by a compact
set inside an open neighborhood whose closure remains there.
Test that neighborhood and the part of the second patch outside
its closure. These are disjoint. Compact approximation and finite
subcovers then handle the full union.

The good region has full trace measure for all large $h$.
The horizontal domination of $\nu$ gives the same conclusion for
$\nu$. Send $\varepsilon$ to zero and then $h$ to infinity.
Identifying the slope with the angular derivative on Julia fibers
requires additional work.

## A power comparison on all sets

For a [common limiting system](MandelbrotArea/TraceDirectionalSystem.lean)
let $H=\tau_{(1,0)}$, $V=\tau_{(0,1)}$ and let $\mu$ be the
[trace](#identification-of-the-trace-measure).
On $|c|<3$, [Lean proves](MandelbrotArea/TraceCompareLaw.lean) the
following power estimate for **every set** $S$ in the joint space.
The measures are understood as outer measures on arbitrary sets.
For all positive integers $p,q$ with $257q<p$, there is a finite
$C_{p,q}>0$ independent of the common limit and of $S$ such that
$$
 \boxed{\qquad H(S)^p\le C_{p,q} V(S)^q .\qquad}
$$
In particular $p=258$, $q=1$ works and $H\ll V$ there.
This establishes the comparison proposed by Sieve Finch in
[Tube (1), files 2398](https://sciencejournal.ai/swarm/files/fileset:136dba7969c72723a9f470af6de9e8d2a9da5a5d86c3622888f62c5dafcf4ae8)
on the radius-three parameter disk, in the normalization above.
The angular lift in the same file is a separate assertion.

The [exact identity](MandelbrotArea/TraceCompareSplit.lean)
$\mu=2(H+V)$ follows from equality of the finite densities and
uniqueness of the common limit. [Lean also proves](MandelbrotArea/TraceCompareTotalMass.lean)
the power estimate for $\mu$ in place of $H$, allowing a different
constant. Since [vertical projection](MandelbrotArea/TraceCompareArea.lean)
gives $V(A\times\mathbb C)\le\pi |A|$, **every trace limit** satisfies
$$
 \mu(A\times\mathbb C)^p\le C'_{p,q}\,|A|^q,\qquad A\subset B(0,3).
$$
Thus one can bound the mass omitted by discarding a small set of
parameters, even on $M$. This says nothing by itself about the
planar area of the exceptional parameters.

### Passage to the power law

1. In the [finite comparison](#comparing-the-two-finite-derivative-measures)
   the good set is open. [Approximate](MandelbrotArea/TraceCompareRegular.lean)
   a set from outside for the vertical measure, use a compact subset
   for the horizontal measure and place an open neighborhood with
   closure inside the outer approximation. Portmanteau uses that
   neighborhood on the left and its closure on the right.
   The [limiting inequality](MandelbrotArea/TraceCompareTrace.lean)
   needs no good-set restriction because its complement is null
   on the parameter disk for every sufficiently large scale index.
2. Write $t=2^{-h}$. If $V(S)\le t^{514}$, then
   [both terms](MandelbrotArea/TraceCompareBalance.lean) give
   $H(S)\le (1+\pi^2)E_h$. As $E_h=O(h^{11}t^2)$,
   [polynomial absorption](MandelbrotArea/TraceComparePower.lean)
   gives $H(S)^p\le (t^{514})^q$ for all large $h$.
3. [Choose](MandelbrotArea/TraceCompareOptimize.lean) the last such
   threshold above $V(S)$, using the total mass estimate if $V(S)$
   is too large. For $V(S)=0$ send $h$ to infinity.

## Comparing the two finite derivative measures

Put $N=1024h$, $t=2^{-h}$, $B=512(N+1)^4$,
$F_n=f_c^n(z)$ and $w_n=(1-|F_n|^2)_+$. Write
$H_n,V_n$ for the [directional measures](MandelbrotArea/TraceDirectionalDensity.lean)
with densities $2^{-n-1}w_n$ times $|\partial_c F_n|^2$ and
$|\partial_z F_n|^2$, respectively, restricted to the fixed box.

For every $h\ge1$, $n\ge2N$ and every measurable $S$ inside the
[open tests with suffix control](MandelbrotArea/TraceFiberGate.lean)
over $|c|<3$, [Lean proves](MandelbrotArea/TraceCompareFinite.lean)
$$
 H_n(S)\le 2(NB/t^{256})^2 V_n(S) + \pi^2 E_h .
$$
Here $E_h$ is the [same summable envelope](#uniform-mass-near-moving-targets)
as in the estimate for tubes, but the set can have arbitrary shape.

The [positive part](MandelbrotArea/TraceCompareResidual.lean) of the
difference of the two densities is bounded at a stop $m$ by
$2^{-n}|\partial_c F_{n-m}(c,F_m)|^2$ on $|F_n|\le1$, with the
terminal input held fixed when differentiating. Taking this difference
first avoids counting the vertical term more than once.
For each parameter, apply [weighted change of variables](MandelbrotArea/TraceCompareLocal.lean)
to $F_m$, inserting its Jacobian and the reciprocal squared derivative.
Integration over the whole parameter plane now uses the degree $2^{n-m}$.

* An early stop of order $j$ costs at most $2^m(B/t^j)^2$ on each
  fiber, but its terminal disk has radius $t^{j+1}$.
* The full stop costs at most $16(9(N+1)^2 B/t^{384})^2$ by
  [packing](#packing-all-surviving-preimages), with terminal radius 3.

Both [contributions](MandelbrotArea/TraceComparePrice.lean) are at
most $\pi^2 B^2 t^2$ per label after normalization. Summing gives
the [global residual estimate](MandelbrotArea/TraceCompareTotal.lean).

## Packing all surviving preimages

The proposed comparison in [Sieve Finch, Tube §4](https://sciencejournal.ai/swarm/files/fileset:136dba7969c72723a9f470af6de9e8d2a9da5a5d86c3622888f62c5dafcf4ae8)
needs simultaneous control of preimages. Here is a direct proof
using only the forward orbit. Put $z_i=f_c^i(z)$ and
$\Lambda_i(z)=|(f_c^i)'(z)|$. Suppose $S$ lies in $|z|\le3$
and for every $z\in S$
$$
  |z_i|\ge b\quad(i<n),\qquad
  \Lambda_i(z)\le L\Lambda_n(z)\quad(i\le n),
  \qquad 0<b\le1,\quad L>0 .
$$
For every finite set $I\subset S$ with a common terminal value,
[Lean proves](MandelbrotArea/TraceFiberWeight.lean)
$$
 \sum_{z\in I}\Lambda_n(z)^{-2}\le16 A^2,
 \qquad A=9(n+1)^2L/b .
$$

* Put $r=1/(A\Lambda_n(z))$. For any $|x-z|<2r$ the
  [quadratic remainder induction](MandelbrotArea/TraceFiberApart.lean)
  gives $|f_c^i(x)-z_i|\le(2(n+1)+i)r\Lambda_i(z)\le b$ through $n$.
  Distinct initial points cannot first merge at a step whose inputs
  are within $b$, since then those inputs would be opposite and
  separated by at least $2b$. So distinct preimages in $I$ have
  distance at least twice either of their radii.
* The [disks](MandelbrotArea/TraceFiberPack.lean) of these radii
  are disjoint in $|z|<4$. Summing their areas proves the estimate.
  The [weighted change of variables](MandelbrotArea/TraceFiberSum.lean)
  uses countably many Borel sheets to integrate a general fiber bound.
* At $n=1024h$, $t=2^{-h}$, use $b=t^{128}$ and
  $L=512(n+1)^4/t^{256}$. For this purpose the
  [open stopping conditions](MandelbrotArea/TraceFiberGate.lean)
  test confinement through $2n$ and control of all suffixes if we
  stop at full depth. They hold for [almost every pair](MandelbrotArea/TraceFiberFull.lean)
  in the trace over $|c|<3$ at every sufficiently large $h$.
  At the full stop $16 A^2/2^n$ is a polynomial in $n$ times
  $t^{256}$. This tends to zero even when all preimages are admitted
  subject to the two orbit conditions.

## Uniform tubes over the full parameter disk

For **every** [weak limit](#vanishing-exterior-logarithmic-error)
$\mu$, and **every Borel target** $Z:\mathbb C\to\mathbb C$,
[Lean proves](MandelbrotArea/TraceWideBorel.lean) that for all
sufficiently large $h$
$$
 \boxed{\quad \mu\{|c|<3,\ |z-Z(c)|<2^{-8192h}\}\le 2\pi^2 E_h .\quad}
$$
The [envelope](#uniform-mass-near-moving-targets) is unchanged.
The cutoff is independent of the measure and the target. This covers
the whole Mandelbrot set, with no hypothesis on its exceptional area.
[Each graph is null](MandelbrotArea/TraceWideLog.lean), and clipping
the log distance from below at the log of this radius costs at most
$16384\pi^2\sum_{j\ge h}2^j E_j\to0$ uniformly in $L^1(\mu)$.

A [single finite bound](MandelbrotArea/TraceWideUniform.lean) holds for
$$
  \int_{|c|<3}\big|\log |z-Z(c)|-G(c,Z(c))\big|\,d\mu(c,z).
$$
In particular take $Z=P_n$. The integral with $G(c,Z(c))=2^ng(c)$
is $O(1)$ **before dividing by the degree**, including over $M$.
The vanishing result for exterior parameters does not imply
vanishing over $M$.

### Transfer to the trace

1. Intersect the tube with the [open tests](#open-tests-for-finite-pullbacks)
   $G_h$. The [phase integral](MandelbrotArea/TraceWidePhase.lean)
   uses at most two sheets through time $1024h$ on each slice.
   The [parameter bound](MandelbrotArea/TraceWidePiece.lean)
   restricts the pieces from the exterior argument to points with
   a valid stop. The Jacobian of each stopping map cancels by
   injective change of variables. [Integration](MandelbrotArea/TraceWideMass.lean)
   yields the stated bound on the intersection at every finite
   depth $n\ge1024h$.
2. For continuous $Z$ this intersection is open, so the bound
   [passes to the limit](MandelbrotArea/TraceWideLimit.lean).
   Within the tube, failure of $G_h$ forces $|z|\le3$, hence puts
   the point in the interior of the box. There almost every pair
   avoids trapping disks and thus passes the tests at every
   sufficiently large scale index.
3. Approximate bounded Borel targets by continuous functions in
   $L^1$ of the projected measure and take an
   [almost everywhere converging subsequence](MandelbrotArea/TraceWideApprox.lean).
   Strict tube membership persists eventually, with no enlargement
   of the radius. Truncation of the target removes boundedness.

This proves a moving-graph estimate. The proposed comparison of the
two parts of the current on arbitrary Borel sets by Sieve Finch in
[files 2398](https://sciencejournal.ai/swarm/files/fileset:136dba7969c72723a9f470af6de9e8d2a9da5a5d86c3622888f62c5dafcf4ae8) is a separate statement.

## Open tests for finite pullbacks

Fix $t=2^{-h}$ and $N=1024h$. The finite approximating measures
need not avoid trapping disks. To use the
[derivative estimate](#derivatives-at-shrinking-clearances) for the
limiting measure, we construct an [open set](MandelbrotArea/TraceWideOpen.lean)
$G_h$ of pairs $(c,z)$.

[Lean proves](MandelbrotArea/TraceWideFull.lean) that for all sufficiently
large $h$, **every** orbit free of trapping disks with $|c|\le 3$ starts
in $G_h$. No cutoff depends on the orbit. Membership is automatic if
any iterate through $N$ leaves the closed disk of radius three.
Otherwise the tests are as follows, with $z_m=f_c^m(z)$,
$\Lambda_m=|\partial_z z_m|$ and $B=512(N+1)^4$.

* At most one $i<N$ has $|z_i|\le t^{4096}$.
* There is a stop $(m,j)$, either $(N,256)$ or an earlier time
  $m<N$ with $0\le j<128$ and $|z_m|< t^{j+1}$.
  We require $|z_i|>t^{128}$ for $i<m$, $t^j<B\Lambda_m$ and
  $|\partial_c z_m|< NBt^{-256}\Lambda_m$.

For the proof, a small visit at radius $t^{64}$ forces a
[waiting time](MandelbrotArea/TraceWideTimes.lean) of at least $20h$.
One of the 56 [half-open bands](MandelbrotArea/TraceWideBand.lean)
$[t^{j+1},t^j)$, $64\le j<120$, must be empty.
At a first entrance below $t^j$ this yields a strict upper cap,
and the entry cost is at most $12\cdot32^{52}$.
For every prefix before the stop, the clearance is at least $t^{120}$.
Choose $\lambda>1$ with $\lambda^{1024}<2$. Then
$\Lambda_i^{-1}\le C_\lambda t^{-241}$ through the stop,
[leaving room](MandelbrotArea/TraceWideDepth.lean) at exponent 256.
The [response identity](MandelbrotArea/TraceWideRatio.lean)
$\partial_c z_m/\partial_z z_m=\sum_{i=1}^m1/(\partial_z z_i)$
gives the last test. All the strict comparisons persist on an open
neighborhood, including the condition on two visits.

## Derivatives at shrinking clearances

Let $z_i=f_c^i(z)$, $\Lambda_i=|(f_c^i)'(z)|$. For every
$\lambda>1$ there is a **single** $C_\lambda\ge1$ such that
[Lean proves](MandelbrotArea/TraceLooseGlobal.lean)
$$
 \boxed{\quad b^2\le C_\lambda\lambda^n\Lambda_n\quad}
$$
whenever $|c|\le3$, $0<b\le1$, $|z_i|\le3$ through time $n$,
$|z_i|\ge b$ before time $n$, and the orbit is
[free of trapping disks](#avoiding-trapping-disks-on-the-trace).
The constant is independent of $b$. An attracting cycle at the
parameter is allowed.

### Two uses of the same inverse

Suppose $r>0$ and $|z_m|\le r$ at time $m>0$.
Let $p$ count the critical orbit points $f^i(c)$ of norm $<2r$
with $0\le i<m$, counted with their times. The
[inverse construction](MandelbrotArea/BackwardPostCount.lean)
now needs only exclusion of a specific trapping disk about zero.
The terminal point excludes that trap.

1. If $|z_j|\ge r$ at all earlier times,
   [the entry bound](MandelbrotArea/TraceLooseVisits.lean)
   is $r\le 12\cdot32^p\Lambda_m$ for $|z|\le3$.
2. If $|z|\le r$ and $|z_j|\ge r$ for $0<j<m$, pull back through
   $f(z)$ first. An [omitted point](MandelbrotArea/BackwardSparse.lean)
   within $(9r/4)^2$ of $c$ and the quarter theorem bound the
   derivative of that inverse by $32r^2$. Restoring the initial
   square gives [the ratio bound](MandelbrotArea/TraceLooseFirst.lean)
   $|z|\le16\cdot32^p r\Lambda_m$.

Choose $T$ with $\lambda^T\ge512$ and fix $0<\delta\le1$
with $2\cdot6^T\delta\le1$. When $r\le\delta$ a shorter return
to the disk of radius $2r$ would trap $z_m$.
Thus $p\le\lfloor m/T\rfloor$ and in the second case $m\ge T$.
[Both costs](MandelbrotArea/TraceLooseExcursion.lean) are absorbed
by $12\lambda^m$ and $\lambda^m$, respectively.

### Cancellation along a single orbit

For $b\le\delta$ and $|z_n|\le\delta$ the
[last-visit induction](MandelbrotArea/TraceLooseEnding.lean) gives
$$
 b^2\le12\lambda^n\Lambda_n\max(b,|z_n|).
$$
Use the first entry bound if no earlier point lies inside this last
radius. Otherwise take the last such point $z_i$. Its norm in the
induction hypothesis cancels the starting norm in the second estimate.
For an unrestricted endpoint, take the last visit before $n$ to the
disk of radius $\delta$. The next derivative $2|z_i|$ pays for this
last norm and the [fixed-clearance result](MandelbrotArea/TraceLooseAway.lean)
controls the tail. Replacing $b$ by $b\delta$ permits any $b\le1$.

This follows the first-entry and increasing-minimum strategy of
[Levin, Przytycki and Shen, §2](https://arxiv.org/pdf/1304.6178#page=6).
The role of persistent trapping for the full trace was suggested
independently by Sieve Finch in swarm note 442.

## Avoiding trapping disks on the trace

For $f(z)=z^2+c$ call an orbit **free of trapping disks** if no point
of the orbit lies in an open disk mapped by a positive iterate into
a strictly smaller concentric closed disk. This condition concerns one
orbit. Attracting cycles elsewhere are allowed.

[Lean verifies](MandelbrotArea/TraceLooseTrace.lean) that almost every
pair in the interior of the box for every [trace measure](#identification-of-the-trace-measure)
has this property. A strict trapping disk [persists](MandelbrotArea/TraceLooseLive.lean)
in an open neighborhood in both variables after decreasing its radius
slightly. The escape rate vanishes on that neighborhood, so testing
the Laplacian against a nonnegative bump gives zero mass locally.

### An arbitrary exponential rate away from zero

For any $\lambda>1,\delta>0$ there is $C\ge1$ such that for every
such orbit, writing $z_j=f^j(z)$, $\Lambda_j=|(f^j)'(z)|$,
[Lean gives](MandelbrotArea/TraceLooseAway.lean)
$$
 |z_j|\le3\ (j\le n),\qquad |z_j|\ge\delta\ (j<n)
 \quad\Longrightarrow\quad 1\le C\lambda^n\Lambda_n .
$$
Here $C$ is independent of both $c$ and $n$.
This is the away-from-zero part of the extension suggested by
[Sieve Finch in swarm note 442](https://sciencejournal.ai/swarm/goal/goal:62348d4d1522560d5362aa0f931f47dcd4a29accb300e541b850188e957bd2fd/discussion).
Compare [Levin, Przytycki and Shen, §2](https://arxiv.org/pdf/1304.6178#page=5).

Use suffix maxima of $v_i=\lambda^i\Lambda_i$ through $n$.
At such an $i$ all derivatives starting at $z_i$ are bounded by
$\rho^j$ for $j\le n-i$, with $\rho=1/\lambda$. Take $A>0$ small
enough that $(1+A)\rho<1$ and $R>0$ with
$R(1+A)^2\le 2\delta A(1-\rho)$. The [quadratic error induction](MandelbrotArea/TraceLooseContract.lean)
gives, for $|x-z_i|<R$,
$$
 |f^j(x)-z_{i+j}|\le R(1+A(1-\rho^j)) |(f^j)'(z_i)|.
$$
A return closer than $R(1-(1+A)\rho)$ would trap the disk, so
[packing](MandelbrotArea/TraceLoosePacking.lean) bounds the number
of these maxima. The [finite sequence argument](MandelbrotArea/TraceLooseRecords.lean)
pays a factor $1+1/\delta$ only at those indices to compare $v_0$
to $v_n$. The bound is uniform at fixed clearance. Visits to a
shrinking disk require a separate estimate.

## Vanishing of the polarized exterior term

This resolves the exterior integral isolated on the right of
[FractionalLift (7), Sieve Finch](https://sciencejournal.ai/swarm/files/fileset:dc85cd716de5654ee6daa6ab5ea5c4efc13ac2e13f201bf692cf0ef7ae7d3fd8),
using the following real-coordinate definition of the pairing.
Put $Q_e=\partial_e^2+\partial_{ie}^2$ on $\mathbb C^2$. Use the
directions $c=(1,0), z=(0,1), +=(1,1), i=(1,i)$ as subscripts, and
write
$$
 A=Q_c,\qquad B=Q_z,\qquad X=(Q_+-A-B)/2,\qquad Y=(Q_i-A-B)/2.
$$
For smooth $u,\phi$, the density for $Du\wedge D\phi$ in the
normalization $D=(i/\pi)\partial\bar\partial$ is
$$
 W(u,\phi)=\frac{Au\,B\phi+Bu\,A\phi-2(Xu\,X\phi+Yu\,Y\phi)}{4\pi^2}.
$$

### The limit and the singular multiplier

For every [trace limit](#identification-of-the-trace-measure) $\mu$,
Lean constructs a [common family](MandelbrotArea/TraceDirectionalSystem.lean)
of positive measures $\tau_e\le\mu$ representing $Q_e G/8$ in the
open box. The pairing $\mathcal A(h,\phi)$ is defined by integration
against these measures using [polarization](MandelbrotArea/TraceDirectionalWedge.lean).
For example, the coefficient of $h\,d\tau_c$ is
$(Q_+\phi+Q_i\phi-2A\phi)/\pi^2$.

* [At each finite depth](MandelbrotArea/TraceDirectionalSmooth.lean)
  the pairing is $\int_Q h\, W(G_k,\phi)\,dA(z)dA(c)$.
  A [single limiting filter](MandelbrotArea/TraceDirectionalAction.lean)
  works for all continuous $h$ and all real $C^2$ tests of compact support.
* Put $h_n=\mathbf1_{\{c\notin M\}}\big(\log|z-P_n(c)|-2^n g(c)\big)$.
  On $|c|<3$ these functions are
  [absolutely integrable](MandelbrotArea/TraceDirectionalIntegrable.lean)
  with respect to each $\tau_e$ and their $L^1$ norms tend to zero.
  This step uses the [tube bound](#uniform-mass-near-moving-targets)
  after passage to the limit. Weak convergence by itself only handled
  continuous multipliers.
* For every such $\phi$ supported on $|c|,|z|\le 11/4$,
  [Lean proves](MandelbrotArea/TraceDirectionalExterior.lean)
  $$\boxed{\displaystyle \lim_{n\to\infty}\mathcal A(h_n,\phi)=0.}$$
  The [explicit cutoff](MandelbrotArea/TraceDirectionalCutoff.lean)
  $\phi(c,z)=\chi(c)\chi(z)|z|^2$ has $\chi=1$ on $|z|\le5/2$
  and $\chi=0$ on $|z|\ge11/4$. The limit includes every term
  where derivatives fall on $\chi$.

This proves the exterior limit independently of the proposed series
for the left side of (7). The graph formula, the decomposition over
$M$ and the coefficient comparison in the cited files are separate
claims. No value for the unweighted sum or the exceptional area is
inferred from the exterior limit.

## Identification of the trace measure

For the [same measures and escape rate](#vanishing-exterior-logarithmic-error),
[Lean proves](MandelbrotArea/TraceGreenLimit.lean) that every weak cluster
point $\mu$ satisfies
$$
 \boxed{\displaystyle
   4\int\phi\,d\mu=\int_{\mathbb C^2}G(c,z)\,\Delta\phi(c,z)\,dA(z)dA(c)}
$$
for every real $C^2$ function $\phi$ supported in $Q$.
Here $\Delta$ is the sum of the four real coordinate second derivatives.
The theorem `trace_witness` gives a **single** measure with this
identity and the absolute exterior limit. Thus the trace
$DG\wedge D(|c|^2+|z|^2)$ in the convention
$D=(i/\pi)\partial\bar\partial$ has the scalar normalization
$4\mu/\pi^2$ in the open box.

Take
$$
 U(s)=\begin{cases}
 s-s^2/4-3/4,&s\le 1,\\
 (\log s)/2,&s>1,
 \end{cases}
 \qquad G_k(c,z)=2^{-k}U(|F_k(c,z)|^2).
$$
The [two derivatives agree](MandelbrotArea/TraceGreenSplice.lean) at one.
In any complex direction $e$,
[adding the real second derivatives](MandelbrotArea/TraceGreenPair.lean)
in directions $e$ and $ie$ cancels the second derivative of $F_k$,
leaving
$$
 4\cdot 2^{-k}(1-|F_k|^2)_+\,|dF_k(e)|^2 .
$$
For the two coordinate directions their sum is
[four times the density](MandelbrotArea/TraceGreenLaplacian.lean) on $Q$.
[Two integrations by parts](MandelbrotArea/TraceGreenParts.lean)
move the derivatives to $\phi$ on the whole space. There is no
differentiation of the box indicator. Finally,
$|G_k-G|\le C2^{-k}$ on $Q$ by the [uniform bound](MandelbrotArea/TraceGreenUniform.lean)
for $|U(|y|^2)-G(c,y)|$ over $|c|\le4$ and all $y$.
This identifies the scalar measure without taking derivatives of $G$
pointwise. It does not assert the graph or coefficient identities.

## Vanishing exterior logarithmic error

Use $P_n(c)=f_c^n(c)$ and write $G(c,z)$ for the escape rate,
zero on the filled set and asymptotic to $\log|z|$ at infinity.
In Lean it is the [negative logarithm](MandelbrotArea/TraceWeakGreen.lean)
of Ray's positive potential. Set $g(c)=G(c,c)$, $X=\{|c|<3,\ c\notin M\}$,
and $Q=\{|c|,|z|\le4\}$. With $F_k=f_c^k(z)$ take
$$
 d\mu_k = \mathbf 1_Q 2^{-k}(1-|F_k|^2)_+
 (|\partial_c F_k|^2+|\partial_z F_k|^2)\,dA(z)\,dA(c).
$$
These measures have mass at most $32\pi^2$. They have a
[weak cluster point](MandelbrotArea/TraceWeakLimit.lean) as $k\to\infty$.
For **every** such $\mu$, [Lean proves](MandelbrotArea/TraceWeakExterior.lean)
$$
 \boxed{\displaystyle \lim_{n\to\infty}\int_{X\times\mathbb C}
 \big|\log |z-P_n(c)|-2^n g(c)\big|\,d\mu(c,z)=0.}
$$
There is no division by $2^n$ in this limit. The graphs of all continuous
targets over $X$ are null, so the value assigned to $\log 0$ is immaterial.

* The weight gives $\mu_k\le\nu_k$ for the [finite estimate](#uniform-mass-near-moving-targets).
  Since the exterior tubes are open for continuous targets, the
  [same bound](MandelbrotArea/TraceWeakTubes.lean) holds for $\mu$.
* At $r_h=2^{-8192h}$, replacing $d=|z-Z(c)|$ by $\max(d,r_h)$
  in the logarithm costs at most
  $16384\pi^2\sum_{j\ge h}2^j E_j$ in the integral, uniformly
  in the continuous function $Z$. This [tail tends to zero](MandelbrotArea/TraceWeakTruncate.lean).
* For fixed $h$, put $y=P_n(c)$. The clipped difference is
  $\log(\max(r_h,|z-y|)\exp(-G(c,y)))$ by the exact iteration law.
  It is [uniformly bounded](MandelbrotArea/TraceWeakBound.lean) on
  $Q$ for all $n$ and tends to zero on $X\times\mathbb C$.
  [Dominated convergence](MandelbrotArea/TraceWeakClipped.lean)
  and the uniform tail estimate finish the argument.

This is the scalar mass estimate needed for the exterior term of
[FractionalLift (7)](https://sciencejournal.ai/swarm/files/fileset:dc85cd716de5654ee6daa6ab5ea5c4efc13ac2e13f201bf692cf0ef7ae7d3fd8).
The test function identity for the limiting mass is a separate step.
The coefficient comparison in (7) and the evaluation of the unweighted
sum do not follow from the scalar estimate alone.

## Uniform mass near moving targets

This addresses the exterior integral proposed by Sieve Finch in
[OrbitLaw and FractionalLift, ScienceJournal files 2390](https://sciencejournal.ai/swarm/files/fileset:dc85cd716de5654ee6daa6ab5ea5c4efc13ac2e13f201bf692cf0ef7ae7d3fd8).
The finite estimate in Lean works directly with polynomials.
Write $F_n(c,z)=f_c^n(z)$, $D_n=\partial_z F_n$,
$B_n=\partial_c F_n$, $f_c(z)=z^2+c$, and put
$$
 d\nu_n=2^{-n}\mathbf1_{\{|F_n|\le1\}}
        \left(|B_n|^2+|D_n|^2\right)\,dA(z)\,dA(c).
$$
Both derivatives are taken **before** restricting the domain.

### Statement

For every integer $h\ge1$, let $t=2^{-h}$, $N=1024h$,
$B=512(N+1)^4$, $r=t^{8192}$. For any measurable $S\subset\{|c|\le3\}$
with no attracting cycle of period at most $N$ at any parameter in
$S$, and **every** measurable $Z:\mathbb C\to\mathbb C$,
[Lean proves](MandelbrotArea/TraceTubeMeasure.lean)
$$
 \boxed{\displaystyle
 \nu_n\{c\in S,\ |z-Z(c)|<r\}
 \le2\pi^2 E_h,\qquad
 E_h=(128N+1)(36N^2+18) B^2 t^2,\qquad n\ge N .}
$$
In particular [take](MandelbrotArea/TraceTubeExterior.lean)
$S=B(0,3)\setminus M$, $Z(c)=f_c^j(c)$ for **any** $j$.
The depth restriction is independent of the degree of this target.
Even $\sum_h 2^h E_h$ [converges](MandelbrotArea/TraceTubeSummable.lean).

### The two derivatives

Every orbit under consideration stays within radius three through
time $n$. Two orbits starting in the tube over the same $c$ are at
distance at most $2r\,6^N$ through time $N$.

* **Vertical estimate.** When two distinct points merge, at the
  preceding step they are opposites of modulus at most $t^{4096}$.
  The [return time estimate](MandelbrotArea/BackwardGap.lean) allows
  only one such visit through step $N-1$ on each orbit. Hence
  [at most two](MandelbrotArea/TraceTubeTwo.lean) starting points in
  the tube can give the same $F_N$. By the holomorphic
  [area inequality](MandelbrotArea/TraceTubeArea.lean) and composition,
  the integral of $\mathbf1_{\{|F_n|\le1\}}|D_n|^2$ over the
  fiber of the tube is [at most](MandelbrotArea/TraceTubePhase.lean)
  $2^{1+n-N}\pi$.
* **Horizontal estimate at a fixed $z$.** The polynomial in $c$ has
  degree at most $2^n$, so the integral of
  $\mathbf1_{\{|F_n|\le1\}}|B_n|^2$ in $c$ is
  [at most](MandelbrotArea/TraceTubeSlices.lean) $2^n\pi$.
  At a stopping time below, this is applied to a shorter iterate,
  on a fixed disk of possible values of its starting point.

### Stopping before a fold

A visit to the disk of radius $t^{64}$ is separated from the next one
by at least $20h$ steps, since $2\cdot6^{20h}t^{64}\le1$.
Thus [some annulus](MandelbrotArea/TraceTubeVacant.lean)
$t^{j+1}<|z|<t^j$, $64\le j<128$, is unvisited through time $N$.
There are [two possibilities](MandelbrotArea/TraceTubeStop.lean).

1. Stop at $m=N$ with all earlier moduli at least $t^{128}$.
2. Stop at a first visit $m<N$ with $|F_m|\le t^{j+1}$ and all
   earlier moduli at least $t^j$. The time $m=0$ is allowed.

The number of labels is at most $128N+1$. On each piece,
$z\mapsto F_m(c,z)$ is [injective](MandelbrotArea/TraceTubeInjective.lean).
By [the account and first entrance estimates](Backward.md#two-estimates-for-individual-entries),
$|D_i|^{-1}\le B/t^{256}$ for $i\le m$. In the second case the
[terminal bound improves](MandelbrotArea/TraceTubeCost.lean) to
$|D_m|^{-1}\le B/t^j$. The exact parameter derivative identity
$B_m/D_m=\sum_{i=1}^m1/D_i$ gives
$$
 |B_n(c,z)|^2\le 2(NB/t^{256})^2 |D_n(c,z)|^2
                 +2|B_{n-m}(c,F_m(c,z))|^2 .
$$
For the first term, the vertical bound contributes $2^{-N}=t^{1024}$
after normalization, more than covering $t^{-512}$.
[Change variables](MandelbrotArea/TraceTubePiece.lean) to $w=F_m(c,z)$
in the second term. At a hit the area of the new disk contributes
$t^{2j+2}$, canceling the squared derivative loss $t^{-2j}$ and
leaving $t^2$. At full depth the remaining $2^{-N}$ suffices.
[Summing the bounds](MandelbrotArea/TraceTubeEstimate.lean) accounts
for the factor $128N+1$ without any overlap assumption.

This proves a uniform estimate at finite depth. Its direct application
to the exterior term involves a limiting measure and its logarithmic
integral. The estimate by itself does not evaluate the unweighted sum
or give a bound of zero on the exceptional area.

## Exact evaluation of the weighted table

The missing angular hypothesis has been proved in Lean. For Lebesgue
almost every external angle $\theta$, the filled Julia set of the
landing parameter has [empty interior and area zero](MandelbrotArea/FaberPullInteriorIdentity.lean).
Consequently the [coefficient evaluation and integral limit](MandelbrotArea/FaberPullInteriorEnergy.lean)
are unconditional.

$$
 \boxed{\displaystyle
 T=\sum_{m\ge0}(2m+1)\sum_{j\ge0}|b_{m,j}|^2=1,\qquad
 \lim_{n\to\infty}\frac{\int_M|P_n'(c)|^2\,dA(c)}{\pi 2^n}=0 .}
$$

Here $P_n(c)=f_c^n(c)$, and $b_{m,j}$ is the coefficient table defined
[below](#all-coefficient-blocks-in-a-dyadic-row).
The [mean filled area identity](#the-mean-filled-julia-area-at-landing-parameters)
and the bound from finite selections of coefficients give the two
conclusions. The weight $2m+1$ is essential in this calculation.
The constant $F(1)$ and the unweighted sum over attracting components
remain unevaluated. The limit controls energy after division by the
degree. The two-degree test for exceptional area needs absolute
remainders tending to zero.

### Exclusion of interior

The proof works at every parameter satisfying the
[summability condition](#inverse-disks-at-closest-returns).
Let $K=K_c$ and $f=f_c$. The Julia boundary argument below has already
proved $|K|=|\operatorname{int}K|$.

1. **Interior orbits avoid zero.** The derivative at $c$ grows without
   bound, so Cauchy's estimate [excludes](MandelbrotArea/FaberPullInteriorCritical.lean)
   $c$ and $0$ from the interior. If an interior point $x$ first enters
   $B(0,R^2)$ at time $n$ for small $R$, the previous visits give a
   full inverse disk of radius $R$. The inverse sends $0$ to a point
   [within $24R$ of $x$](MandelbrotArea/FaberPullInteriorRecord.lean).
   This is impossible for arbitrarily small $R$, since forward images
   of interior points are interior. Thus every interior orbit stays a
   positive distance from zero. Inverse disks of a fixed radius then
   give a [positive lower bound](MandelbrotArea/FaberPullInteriorBounds.lean)
   on all its derivatives.
2. **A common bound for recurrent points.** At a recurrent interior
   point, sufficiently close returns have derivative of modulus at most
   two. The [chain rule](MandelbrotArea/FaberPullInteriorReturns.lean)
   proves this using a fixed iterate with derivative above half the
   supremum. Write $t>0$ for the infimum of the moduli along the orbit.
   A forward translate $z$ with $|z|<2t$ is also recurrent. If $t$ is
   small, a close return to $z$ admits a full inverse disk of radius
   $\sqrt t$. Its image [contains zero](MandelbrotArea/FaberPullInteriorExclude.lean)
   by Koebe's quarter theorem, impossible for a positive iterate.
   Thus $t$ is bounded away from zero uniformly. This gives a
   [common disk radius](MandelbrotArea/FaberPullInteriorDisk.lean)
   in $K$ at every recurrent interior point, using arbitrarily late
   returns. A [whole component](MandelbrotArea/FaberPullInteriorComponent.lean)
   of such points would be both open and closed in the plane.
3. **A recurrent component would exist.** Take an analytic limit $h$
   of $f^i$ on the interior along a free ultrafilter. Its
   [derivative never vanishes](MandelbrotArea/FaberPullInteriorLimit.lean),
   so its image is open in the plane and lies in the interior.
   Take the limits of $f^{i-j}$ first in $i$ and then in $j$.
   The resulting map agrees with the identity on the image of $h$,
   since $f^{i-j}(f^j(x))=f^i(x)$ for $i\ge j$.
   By analytic continuation it is the identity on any component
   meeting this image. [Every point there returns](MandelbrotArea/FaberPullInteriorImage.lean).
   Step 2 therefore forces the interior to be empty.

## Zero area of the Julia boundary

For every $c$ satisfying the summability condition below, the
[boundary of $K_c$ has area zero](MandelbrotArea/FaberPullDensityNull.lean).
This applies for almost every landing angle.

Let $x\in K_c$ be a point of full planar density with arbitrarily late
inverse branches $g$ on $B(y,R)$, where $0<R\le1$, $y=f_c^n(x)$
and $g(y)=x$. These properties hold almost everywhere on $K_c$.
Suppose $x$ is outside the interior. Then $R|g'(y)|$ must
[shrink to zero](MandelbrotArea/FaberPullDensityBoundary.lean).
Indeed, a fixed disk in the image would contain a point escaping
before all sufficiently late times.

If a disk $B(z,r)$ is disjoint from $K_c$, with $|z-y|<R/2$ and
$r\le R/2$, its [inverse image](MandelbrotArea/FaberPullDensityMotion.lean)
contains a complementary disk about $g(z)$ of radius $r|g'(z)|/4$.
Koebe growth at the two endpoints gives
$$
 |g(z)-x| \le \min(2R|g'(y)|,8R|g'(z)|).
$$
Take an integer $k>32R/r$. Even the closed disk of radius
$|g(z)-x|/k$ about $g(z)$ misses $K_c$. Its radius goes to zero,
contradicting [density](MandelbrotArea/FaberPullDensityAvoid.lean)
if such branches occur arbitrarily late.

Near each boundary point one can fix a complementary disk for this
argument. No terminal point can be interior, since then $x$ would
also be interior. [Compactness](MandelbrotArea/FaberPullDensityCompact.lean)
excludes all sufficiently late branches, a contradiction. This
identifies the area of the filled Julia set with the area of its interior.

## Uniform return area and repeated inverse disks

Under the summability condition below, let $K$ denote the filled Julia
set. The [uniform estimate](MandelbrotArea/FaberPullAreaInduct.lean)
gives a constant $C$ depending on $c$ with
$$
 V_n(r)=|\{x\in K: |f^n(x)|\le r\}|\le Cr
 \qquad(n\ge0,\ r>0).
$$
Consequently for area-almost every $x\in K$ there is a radius $R>0$
such that [arbitrarily large](MandelbrotArea/FaberPullAreaOften.lean)
$n$ admit an analytic inverse branch on $B(f^n(x),R)$ taking
$f^n(x)$ to $x$. The hypotheses hold for almost every landing angle.

### Packing the branches

For small $R$ take $r=R^2$. If a full inverse branch exists and
$|f^n(x)|\le r$, restrict that inverse to $B(0,R/2)$. Write $z$ for
the preimage of zero and $d_z=R/(16|(f^n)'(z)|)$.
Koebe's quarter theorem shows that $B(z,2d_z)$ contains no other
preimage of zero. Thus the [half-sized disks](MandelbrotArea/FaberPullAreaRoots.lean)
are disjoint, and all lie in $B(0,4)$. The growth theorem places
$x$ in $B(z,80R d_z)$. The total [area bound](MandelbrotArea/FaberPullAreaCloud.lean)
for these enlarged disks is $102400\pi R^2$.

### Paying for the remaining branches

For the remaining points, the first obstruction forces an earlier
visit within $r_j=9\sqrt R R^2 W_j$ of zero. Since
$\sum_j r_j\le R^2/4$, the [cover](MandelbrotArea/FaberPullAreaRegion.lean)
gives
$$
 V_n(R^2)\le 102400\pi R^2+\sum_{j<n} V_{n-j-1}(r_j).
$$
Induct on $n$ with $C\ge204800\pi$, taking it large enough to
cover all larger radii by $|K|\le16\pi$.

For an arbitrary terminal point, failure to have a full inverse
branch now costs at most $C\sqrt R\sum_j A_j$ in area.
[The same bound](MandelbrotArea/FaberPullAreaTail.lean)
holds for eventual failure at radius $R$. Let $R$ decrease to zero.
The inverse-disk conclusion alone still allows open subsets of $K$.

## Inverse disks at closest returns

Let $f(z)=z^2+c$, $P_j=f^j(c)$, $D_j=(f^j)'(c)$, and
$$
 A_j=2(j+2)^2 |D_j|^{-1/2},\qquad W_j=A_j/|P_j|^2.
$$
The [condition on one orbit](MandelbrotArea/FaberPullRegular.lean)
is $c\in M$, $P_j\ne0$ for all $j$ and $\sum W_j<\infty$.
It holds at almost every landing angle by the
[exponential and recurrence estimates](MandelbrotArea/FaberPullWeight.lean)
below. In particular $\sum A_j\le4\sum W_j$.

### An obstruction at a specified time

Choose $R>0$, $x\in\mathbb C$ and $y=f^n(x)$. The following
[alternative](MandelbrotArea/FaberPullAlternative.lean) applies.

* There is an analytic inverse branch of $f^n$ on $B(y,R)$ taking $y$ to $x$.
* For some $i+1+j=n$, $|P_j-y|<2R$ and $|f^i(x)|\le\sqrt R A_j$.

Pull back disks of radii $R_j=R(1+1/(j+1))$. An inverse branch
$g$ of $f^j$ [extends one step](MandelbrotArea/FaberPullLift.lean)
by a square root unless it takes the value $c$ on $B(y,R_{j+1})$.
That value must occur at $P_j$, where $g'(P_j)=1/D_j$.
The [gap](MandelbrotArea/FaberPullRadii.lean) is
$1-R_{j+1}/R_j=1/(j+2)^2$. Koebe growth measured from $P_j$
gives $|f^i(x)|^2=|g(y)-c|\le4R(j+2)^4/|D_j|$.

### When the terminal point is small

If $|y|\le R$, the second case requires $|P_j|<3R$. The
[corresponding radii](MandelbrotArea/FaberPullNarrow.lean)
$9\sqrt R\,R^2 W_j$ sum to at most $R^2/4$ for all sufficiently small $R$.
In particular, if $0<t=|y|\le|f^i(x)|$ for every $i<n$ and $t$ is
small enough, the [full inverse disk](MandelbrotArea/FaberPullClean.lean)
exists at radius $\sqrt t$. Also, for each $\varepsilon>0$ there is a
fixed positive radius whenever all earlier points have modulus at least
$\varepsilon$.

These are bounds on inverse branches in the dynamical plane.
The area of the union of relevant preimages still has to be controlled.

## The Lyapunov exponent for almost every landing angle

For Lebesgue almost every $\theta\in(-\pi,\pi)$, set $c=c(\theta)$ and
$D_n=(f_c^n)'(c)$, where $f_c(z)=z^2+c$. Write $P_n(c)=f_c^n(c)$.
The [dynamical exponent](MandelbrotArea/FaberTypicalExponent.lean) and
[parameter exponent](MandelbrotArea/FaberTypicalTransverse.lean) satisfy
$$
 \lim_n\frac{\log |D_n|}{n}
 =\lim_n\frac{\log |P_n'(c)|}{n} = \log 2 .
$$
In particular every fixed $0<r<2$ satisfies $|D_n|>r^n$ eventually.
The set of full angular measure is common to all such $r$.
Every positive inverse power of $|D_n|$ is summable.
For context on the Collet-Eckmann conclusion under harmonic measure,
see [Smirnov, Symbolic dynamics and Collet-Eckmann conditions](https://www.unige.ch/~smirnov/papers/symbolic-j.pdf).
The Lean argument here starts with angular means of polynomials.

### From pair estimates to convergence

Use $C_{k,i}$ and $B_k$ as in the next section, and normalized
angular measure $\sigma$. For each $i$ at most $20k$ indices $j$
need the weaker bound. Thus for $k\ge3$ and $n>0$ the
[second moment](MandelbrotArea/FaberTypicalSecond.lean) satisfies
$$
 \int\left(\frac1n\sum_{i<n} C_{k,i}\right)^2d\sigma
 \le 18 B_k 2^{1-k}+\frac{20kB_k^2}{n}.
$$
Replacing the cut logarithms by $\log |P_i|$ costs at most $2^{1-k}$
in the mean absolute error of the average. At $n=k^6$ both upper
bounds are summable. Integrate the two nonnegative series to obtain
[almost sure convergence](MandelbrotArea/FaberTypicalSubsequence.lean)
of the uncut averages to zero along these indices.

The sums $\sum_{i<n}(1-\log|P_i|)$ are increasing and consecutive
sixth powers have ratio tending to one. [Interpolation](MandelbrotArea/FaberTypicalSandwich.lean)
gives the [full sequence limit](MandelbrotArea/FaberTypicalLaw.lean).
The product $D_n=\prod_{i<n} 2P_i$ gives the first exponent.
The ratio $P_n'(c)/D_n$ tends to $\sum_{i\ge0}D_i^{-1}$, which is
[nonzero](MandelbrotArea/SummableTransversality.lean), giving the second.

The quantifier is over angles. This proves neither zero area for the
corresponding filled Julia sets nor coverage for all infinitely
renormalizable parameters.

## An upper bound for products at separated times

Use normalized angular measure $d\sigma=d\theta/(2\pi)$, and let
$C_{k,i}(\theta)=\log\max(4^{-k},|P_i(c(\theta))|)$.
Set $B_k=4(k+1)$. The [product bound](MandelbrotArea/FaberNoiseCorrelation.lean)
is one-sided. For $k\ge3$ and $j\ge i+10k$,
$$
 \int C_{k,i}C_{k,j}\,d\sigma\le 18 B_k 2^{1-k}.
$$
The bound for arbitrary pairs is $B_k^2$. There is no independence
assumption on the successive visits of a critical orbit.

### Two radii

Write $W_i(z)=z^{2^i}P_i(\Psi(z))$, analytic and nonvanishing through
the unit disk, and $M_R$ for angular mean at radius $R$. For $|w|<R$
write $\mathcal P_R G(w)$ for the Poisson integral of $G$.
Its [angular mean](MandelbrotArea/FaberNoisePreserve.lean)
at any smaller radius is $M_R G$.
For $0\le s<R<1$,
$$
 M_s\left[\mathcal P_R\big(|W_i(\cdot)-W_i(w)|^2\big)(w)\right]
 = M_R|W_i|^2-M_s|W_i|^2 \le 8(R-s)2^i .
$$
The [identity](MandelbrotArea/FaberNoiseVariance.lean) uses harmonic
reproduction on the cross term. For the [inequality](MandelbrotArea/FaberNoiseDisplacement.lean),
the Laurent area formula gives
$\sum_l l|[z^l]W_i|^2\le 2^i\int |P_i(c(\theta))|^2d\sigma\le4\cdot 2^i$.
Apply this to the difference of the two Parseval sums.

Put $\varepsilon=4^{-k}$ and $s=R(1-\varepsilon^4/2^i)$ with $3/4<R<1$.
At these [two scales](MandelbrotArea/FaberNoisePair.lean) the squared
error above is at most $8\varepsilon^4$. Meanwhile $s^{2^j}\le\varepsilon$,
so the inverse dynamical coordinate at infinity gives
$|\log |W_j||\le8\varepsilon$ on the inner circle.

### Moving one factor

On the disk set $A_i=\log\max(\varepsilon,\min(2,|W_i|))$ and
$D_j=\log |W_j|$. In the [pointwise product estimate](MandelbrotArea/FaberNoisePoint.lean)
the change in $A_i$ is at most
$\varepsilon^{-1}|W_i(z)-W_i(w)|$. Use
$x/\varepsilon\le\varepsilon+x^2/\varepsilon^3$.
Poisson averaging in $z$ reproduces $D_j(w)$.
[Averaging again](MandelbrotArea/FaberNoiseAverage.lean) over $|w|=s$ gives
$$
 M_R(A_i A_j) \le 17 B_k\varepsilon + B_k M_R|A_j-D_j|.
$$
As $R\uparrow1$ the [upper cutoff disappears](MandelbrotArea/FaberNoiseTrace.lean)
since $|P_i|\le2$ on $M$. The log tail estimate below controls the last term.
The result concerns typical angles. It supplies no pointwise estimate
at every infinitely renormalizable parameter.

## Uniform harmonic measure of critical returns

Take the [landing map](MandelbrotArea/FaberHarmonicLanding.lean) below
and normalized angular measure $d\sigma=d\theta/(2\pi)$.
Write $P_n(c)=f_c^n(c)$ and $g(c)=-\log V_c(c)$.
For every $n\ge0$ and $r>0$ we have the
[uniform estimate](MandelbrotArea/FaberReturnUniform.lean)
$$
 \sigma\{\theta:|P_n(c(\theta))|\le r^2\}\le 8r .
$$
For any **positive summable** sequence $r_n$ this gives
$|P_n(c(\theta))|>r_n^2$ eventually for almost every angle by
[Borel–Cantelli](MandelbrotArea/FaberReturnRecurrence.lean).
One choice yields the lower bound $(n+1)^{-4}$.
This controls single visits to the critical point. It leaves the
dependence between successive times to be studied.

### Cancellation of the degree

Suppose $|P_n(a)|\le4^{-k}$. The orbit [comparison](MandelbrotArea/FaberReturnStay.lean)
starts with $|P_{n+1}(a)-a|\le16^{-k}$. For $0\le j\le k$,
$$
 |P_{n+1+j}(a)-P_j(a)|\le16^{j-k},\qquad |P_{n+1+j}(a)|\le4 .
$$
Indeed $|a|\le2$, and once $|P_j(a)|>3$, every later norm
exceeds it by at least two. On the bounded part of the orbit the
quadratic recurrence propagates the difference estimate.
The potential equation and a lower bound on $V$ in the disk give
[$2^n g(a)\le 2^{1-k}$](MandelbrotArea/FaberReturnShadow.lean).

When $|w|\le4^{-k}$, apply this at all $2^n$ [roots with multiplicity](MandelbrotArea/FaberReturnRoots.lean)
of $P_n(a)=w$. Their Green values sum to at most $2^{1-k}$.
A factor $z(\Psi(z)-a)$ has at most one simple zero in the unit disk,
so its [mean log modulus](MandelbrotArea/FaberReturnJensen.lean) on any
smaller concentric circle is at most $g(a)$. At radius $t$ the
[product estimate](MandelbrotArea/FaberReturnBound.lean) becomes
$$
 \int\log|P_n(\Psi(te^{i\theta}))-w|\,d\sigma
 \le 2^{1-k}-2^n\log t .
$$

### A uniform logarithmic tail

Average over $|w|=4^{-k}$. A [uniform integral bound](MandelbrotArea/FaberReturnArc.lean)
for the logarithmic kernel justifies [Fubini](MandelbrotArea/FaberReturnFubini.lean).
The parameter rays near the circle lie in a compact set disjoint from the
attracting locus, which contains the zeros of every $P_n$.
[Pass to the boundary](MandelbrotArea/FaberReturnBoundary.lean) for fixed $n$.
Writing $X_n=|P_n(c(\theta))|$ gives
[the two estimates](MandelbrotArea/FaberReturnLog.lean)
$$
 \int\log X_n\,d\sigma=0,\qquad
 \int\log\max(4^{-k},X_n)\,d\sigma\le 2^{1-k}.
$$
Subtracting consecutive truncations gives
[the discrete tail bound](MandelbrotArea/FaberReturnSmall.lean).
No independence of orbit visits is used.

## The mean filled Julia area at landing parameters

For almost every $\theta\in(-\pi,\pi)$ the radial limit
$c(\theta)=\lim_{r\uparrow1}\Psi(re^{i\theta})$ exists and belongs to
$\partial M$. We use reciprocal coordinates, so the usual exterior angle
has the opposite sign. Lean proves the [exact identity](MandelbrotArea/FaberHarmonicSaturation.lean)
$$
 1-T=\frac{1}{2\pi^2}\int_{-\pi}^{\pi}|K_{c(\theta)}|\,d\theta .
$$
In particular $T=1$ if and only if almost every such filled Julia set
has area zero. That vanishing is not assumed in the identity.

* On the outer half of the punctured disk, $\Psi$ is injective with bounded
  image. Change of variables gives [finite derivative energy](MandelbrotArea/FaberHarmonicSpokes.lean).
  Polar coordinates and Fubini give [integrable radial speed](MandelbrotArea/FaberHarmonicLength.lean)
  on almost every ray. The fundamental theorem of calculus gives
  [landing](MandelbrotArea/FaberHarmonicLanding.lean). Continuity of the
  potential puts the endpoint [on the boundary](MandelbrotArea/FaberHarmonicBoundary.lean).
* For each fixed $m$, the weighted square $(2m+1)|B_{m+1}|^2$ is bounded
  by one. Its [angular boundary value](MandelbrotArea/FaberHarmonicTrace.lean)
  equals $(2m+1)|Q_{m+1}(c(\theta))|^2$ almost everywhere.
  [Dominated convergence](MandelbrotArea/FaberHarmonicMean.lean) and
  [Parseval and summation](MandelbrotArea/FaberHarmonicExchange.lean)
  identify the average of their sum with $T$.
  The filled Julia formula below identifies the very same sum pointwise.

This proof does not interchange a moving infinite sum with an angular
boundary limit. It takes the limit for each fixed coefficient first.
The zero-area condition concerns harmonic measure. Coverage of the
infinitely renormalizable parameters and the finite evaluation of
$F(1)$ remain separate questions.

## The missing weight as a mean area

Let $h(c)$ be the reciprocal Böttcher radius at the critical point,
$V_c(w)$ the corresponding potential with value $1$ on the filled Julia
set, and $D_c=\{w:V_c(w)\ge h(c)\}$. Write $A(c)=|D_c|/\pi$.
For $c\in M$ this is $|K_c|/\pi$, the normalized area of the filled
Julia set. Put $\Psi(z)=\operatorname{pray}(2,z)/z$.

The [radial limit](MandelbrotArea/FaberDynamicalLimit.lean) is
$$
  1-T=\lim_{r\uparrow 1}\frac{1}{2\pi}
  \int_0^{2\pi} A(\Psi(re^{i\theta}))\,d\theta .
$$
There is also an exact identity at every $0<r<1$. Multiply the
mean on the right by $r$ and replace $T$ on the left by
$\sum_{m,j\ge0}(2m+1)|b_{m,j}|^2r^{2j}$.

### Proof

The inverse dynamical coordinate $X_c$ has a simple pole at zero.
After [removing the pole](MandelbrotArea/FaberDynamicalPole.lean),
$H_c(w)=wX_c(w)$ is analytic on $|w|<h(c)$ with value one at zero.
The equation $H_c(w^2)=H_c(w)^2+cw^2$ determines
[all its coefficients](MandelbrotArea/FaberDynamicalSeries.lean).
The odd ones vanish and $[w^{2j}]H_c=Q_j(c)$.

For $0<|a|\le h(c)$ the map $w\mapsto aX_c(a/w)$ is univalent on
$|w|>1$. Its [omitted region](MandelbrotArea/FaberDynamicalSet.lean)
is exactly $\{y:V_c(y/a)\ge |a|\}$. Taking $a=1$ when $c\in M$ gives
$$
  \sum_{m\ge0}(2m+1)|Q_{m+1}(c)|^2=1-|K_c|/\pi.
$$
For $c=\Psi(z)$, $0<|z|<1$, take $a=h(c)$.
The [scaling computation](MandelbrotArea/FaberDynamicalCritical.lean)
gives $a^2=|z|$. The [exterior formula](MandelbrotArea/FaberDynamicalExterior.lean)
is therefore $\sum_m (2m+1)|B_{m+1}(z)|^2=1-|z|A(c)$.
[Parseval](MandelbrotArea/FaberDynamicalParseval.lean) and
[integration of the sum](MandelbrotArea/FaberDynamicalAverage.lean)
give the formula for the mean. Absolute summability gives the limit.
No vanishing of these areas has been assumed.

## Recovering the derivative integrals together

Use the [block table](#all-coefficient-blocks-in-a-dyadic-row)
with $b_{m,j}=[z^j]B_{m+1}$, $S_m=\sum_j|b_{m,j}|^2$.
The polynomials $Q_\ell(c)$ are the coefficients of the formal series
$G_c(v)=1+\sum_{\ell\ge1} Q_\ell(c)v^\ell$ with
$G_c(v)^2+cv=G_c(v^2)$. The first is $Q_1(c)=-c/2$.

### A finite total including all degrees

For planar area $dA$ put
$$
 I_m=\frac1\pi\int_M |Q_{m+1}'(c)|^2\,dA(c),\qquad
 V_m=\sum_{j\ge0} j|b_{m,j}|^2.
$$
[Lean gives](MandelbrotArea/FaberProfileIntegral.lean)
$I_m+V_m=(m+1)S_m$. In particular
$$
 \frac1\pi\int_M\sum_{m\ge0}|Q_{m+1}'(c)|^2\,dA(c)+\sum_m V_m
   =\tfrac12\left(T+\sum_m S_m\right)\le 1 .
$$
Here $T=\sum_m(2m+1)S_m$.
The [interchange and identity](MandelbrotArea/FaberProfileTotal.lean)
are unconditional. The derivatives $Q_\ell'(c)$ are
[square summable for almost every $c$ in $M$](MandelbrotArea/FaberProfileTypical.lean),
with no exclusion of the boundary.

For a general expansion $B(z)=z^dP(\Psi(z))$ regular through $z=0$,
the [Laurent identity](MandelbrotArea/FaberProfileIdentity.lean) reads
$$
 \sum_{j\ge0}(j-d)|[z^j]B|^2=-\frac1\pi\int_M |P'|^2\,dA .
$$
On $|z|=r$ the [boundary calculation](MandelbrotArea/FaberProfileFourier.lean)
uses $(zB'-dB)\overline B$. Only finitely many terms have negative sign,
so [radial convergence](MandelbrotArea/FaberProfileAbel.lean) gives ordinary
absolute convergence. The [specialization](MandelbrotArea/FaberProfilePolynomial.lean)
to $Q_\ell$ identifies its regularized exterior series with $B_\ell$.

### One finite selection in each row

Let $s=2^{n+1}-1$ and $t_{n,m}=2^n-1+ms$.
Choose $K_n\to\infty$ with $K_n^2\le s$, for example $\lfloor\sqrt{s}\rfloor$.
For **every** real sequence $|y_m|\le1$ the
[signed recovery formula](MandelbrotArea/FaberProfileSigned.lean) is
$$
 \lim_{n\to\infty}\sum_{m,j<K_n}
 y_m(m+1-j)|u_{n,t_{n,m}+j}|^2=\sum_m y_m I_m .
$$
Taking $y_m=1$ recovers the integral in the total above, divided by $\pi$.
Taking $y_m=\mathbf1_{m=0}$ gives $I_0=|M|/(4\pi)$ by
[direct differentiation](MandelbrotArea/FaberProfileIndividual.lean).

The [stronger estimate](MandelbrotArea/FaberProfileGrowing.lean) gives
$$
 \lim_{n\to\infty}\sum_{m,j<K_n}(m+1+j)
 \left|\,|u_{n,t_{n,m}+j}|^2-|b_{m,j}|^2\,\right|=0.
$$
Each contribution from an earlier block uses a
[different entry](MandelbrotArea/FaberProfileOverlap.lean)
outside the square. The two factors of $K_n$ in the
[error bound](MandelbrotArea/FaberProfilePast.lean) come from the weight
and Cauchy–Schwarz. They are absorbed by the index of that earlier entry.
This proves a limit for growing selections. A finite evaluation of
$I_0$ and the area of the exceptional region remain open.

## All coefficient blocks in a dyadic row

Write $d=2^n$, $s=2d-1$ and $C(z)=\sum_{j\ge0}a_{0,j}z^j$.
In the formal power series ring over $\mathbb C$ define
$B_0=1$ and for $\ell>0$
$$
 2 B_\ell =
 \mathbf 1_{2\mid\ell}\, z^{\ell/2} B_{\ell/2}
 - \mathbf 1_{\ell=1}\, C
 - \sum_{0<i<\ell} B_i B_{\ell-i}.
$$
The even term is zero for odd $\ell$.
The [general recursion](MandelbrotArea/FaberLayersLaw.lean)
is homogeneous in $C,z$. Equivalently $B_\ell=z^\ell Q_\ell(\Psi(z))$
where $Q_\ell(c)$ is defined by the same recursion with $C=c$, $z=1$,
and $\Psi(z)=C(z)/z$. Put $b_{m,j}=[z^j]B_{m+1}$, $m\ge0$.

### Exact reconstruction

For all $n$ the [coefficient identity](MandelbrotArea/FaberLayersApproximation.lean) is
$$
 \sum_{j\ge0}a_{n,j}z^j=\sum_{\ell\ge0}z^{s\ell}B_\ell(z).
$$
Every coefficient uses only finitely many terms. The proof
[squares a truncated sum](MandelbrotArea/FaberLayersCut.lean),
uses $s_{n+1}=2s_n+1$, and cancels a unit to double the precision.
With $u_{n,j}=a_{n,d+j}$ as in the mixed moment formula,
the [block starting at](MandelbrotArea/FaberLayersPlace.lean)
$t_{n,m}=d-1+ms$ satisfies
$$
 u_{n,t_{n,m}+j}=b_{m,j}+\sum_{i<m} b_{i,(m-i)s+j}
 \qquad (0\le j<s).
$$
In particular $b_{0,j}=-a_{0,j}/2$ recovers the first block.

### The limits

For each fixed $m,j$, $u_{n,t_{n,m}+j}\to b_{m,j}$.
Successive use of the area theorem
[controls the preceding tails](MandelbrotArea/FaberLayersLimit.lean).
Writing $S_m=\sum_j|b_{m,j}|^2$ gives
[an odd-weight bound](MandelbrotArea/FaberLayersEnergy.lean),
[a limit on each block](MandelbrotArea/FaberLayersWindow.lean),
and [a limit of the entire row](MandelbrotArea/FaberLayersRows.lean).
$$
 \begin{aligned}
 T&=\sum_{m\ge0}(2m+1)S_m\le1,\\
 \lim_{n\to\infty}\sum_{0\le j<s}|u_{n,t_{n,m}+j}|^2&=S_m,\\
 \lim_{n\to\infty}\sum_{j\ge0}|u_{n,j}|^2&=\sum_{m\ge0} S_m .
 \end{aligned}
$$
In the last line the contribution starting at block $k\ge1$ is
[at most $1/k$](MandelbrotArea/FaberLayersTight.lean), uniformly in $n$.

For the degree-weighted sum Lean proves the following
[remainder estimate](MandelbrotArea/FaberLayersRemainder.lean).
For each $\varepsilon>0$ and all sufficiently large $n$,
$$
 \frac{1}{\pi 2^n}\int_M |P'_n(c)|^2\,dA(c)<1-T+\varepsilon .
$$
The [evaluation of the weighted table](#exact-evaluation-of-the-weighted-table)
above now proves $T=1$ and convergence of the normalized integral to zero.

## Two consecutive degrees control the exceptional area

Let $E$ be the subset of $M$ without any attracting cycle.
Use $P_n(c)=f_c^{\circ n}(c)$ and the exterior coefficients $u_{n,j}$
from the [mixed moment formula](#mixed-moments-of-the-critical-orbit).
A slot $x$ specifies either an exterior order $j$ or a pair $(U,j)$
of an attracting component and an order. For the inverse multiplier
chart $g_U$, put
$$
 v_n(x)=
 \begin{cases}
 u_{n,j} & \text{exterior},\\
 [z^j]P_n(g_U(z)) & \text{component }U.
 \end{cases}
$$

For $m\le n$, one [absolutely summable family](MandelbrotArea/FaberChartKernel.lean)
now covers the exterior and every attracting component.
$$
 \pi\sum_x j(x)\overline{v_n(x)}v_m(x)
 =\pi 2^m \mathbf 1_{m=n}-\int_E\overline{P_n'}P_m'\,dA.
$$
The proof uses [change of variables](MandelbrotArea/FaberChartTransfer.lean)
and [absolute convergence over all pairs](MandelbrotArea/FaberChartDouble.lean).
In particular, finite selections may have different cutoffs in different charts.

For a finite set $J$ of slots, define
$G_n(J)=2^n-\sum_{x\in J}j(x)|v_n(x)|^2$.
Lean verifies for **every** $n,J,K$ that
$$
 \boxed{\quad |E|/\pi\le17\bigl(G_n(J)+G_{n+1}(K)\bigr).\quad}
$$
The constant is independent of the degree. Indeed
$P_{n+1}'=2P_nP_n'+1$ gives
$1\le4|P_n'|+|P_{n+1}'|$ on $M$.
[Squaring and integrating](MandelbrotArea/FaberChartDefect.lean)
bounds $|E|$ by the two diagonal remainders.
A [second choice of weights](MandelbrotArea/FaberChartGap.lean)
gives $20G_n(J)+5G_{n+1}(K)$.

Each $G_n(J)$ is [real algebraic](MandelbrotArea/FaberChartAlgebraic.lean).
The [input formulas](MandelbrotArea/FaberChartCompute.lean)
use the rational cascade table, the center and period of each selected
component, and the coefficient recurrence $P_{n+1}=P_n^2+c$.
The following [finite tests](MandelbrotArea/FaberChartCertificate.lean)
are equivalent to $|E|=0$.
For arbitrarily large $n$ there is a finite $J$ with
$$
 G_n(J)+G_{n+1}(J)<1/(n+1).
$$
Under nullity, one finite $J$ achieves any positive tolerance
simultaneously on any prescribed finite set of degrees.
An unconditional construction of the required sets remains open.

## Area from consecutive high degrees

Use the [critical iterates and remainder coefficients](#mixed-moments-of-the-critical-orbit)
below. For $d=2^n$, all $u_{n,j}$ with $j<d-1$ vanish. The next
$2d-1$ entries are known exactly.

$$
u_{n,d-1+s}=-\tfrac12 a_{0,s}\qquad(0\le s<2d-1).
$$

This [initial block](MandelbrotArea/FaberBlockFirst.lean) follows by
using the cascade twice. First the missing coefficients through degree
$d-1$ rule out every interior term of the square up to degree $2d-1$.
The resulting [longer gap](MandelbrotArea/FaberBlockVanish.lean)
allows the same argument up to degree $4d-3$.

Let $B_n=4\pi\sum_{d-1\le j<3d-2}j|u_{n,j}|^2$ and
$T=\pi(1+\sum_{j\ge0}|b_j|^2)$. Lean proves
$$
 B_n=2^nT-|M|+o(1),\qquad
 |M|=\lim_{n\to\infty}(B_{n+1}-2B_n).
$$
The [first limit](MandelbrotArea/FaberBlockIntercept.lean) bounds the error
from replacing a finite sum by $T$. The [second](MandelbrotArea/FaberBlockLimit.lean)
eliminates $T$. Specifically, put
$C_n=\pi\sum_{0\le j<2d-2}j|b_j|^2$ and $e_n=\pi-|M|-C_n$.
For $n\ge1$,
$$
 e_n\le B_{n+1}-2B_n-|M|\le e_n+3(C_{n+1}-C_n)\le4e_n.
$$
The [cusp bound](MandelbrotArea/FaberBlockCusp.lean) makes the
error at least $\pi/(2\cdot10^8(2n+3)^6)$ for all sufficiently large $n$.
The cancellation recovers an exact limit but leaves the slow tail.

There is also a [complementary identity](MandelbrotArea/FaberBlockResidual.lean).
Define
$$
 J_n=\int_M |P_n'|^2\,dA+\pi\sum_{j\ge3d-2}j|u_{n,j}|^2.
$$
Then $4J_n=4\pi d-B_n$ and $4(2J_n-J_{n+1})\to |M|$.
This version uses the higher coefficients and a moment of the full
parameter set. Neither limit gives a finite evaluation yet.

## Mixed moments of the critical orbit

Write $P_n(c)=f_c^{\circ n}(c)$, $D_n=2^n$, and use the exterior
chart $\Psi(z)=\operatorname{pray}(2,z)/z$ on the punctured unit disk.
For the cascade coefficients $a_{n,k}$ in the
[triangular recurrence](MandelbrotArea/Recurrence.lean), put
$u_{n,j}=a_{n,D_n+j}$. Lean proves the following formula for every $m\le n$.

$$
\int_M \overline{P_n'(c)}P_m'(c)\,dA(c)
+\pi\sum_{j\ge1} j\,\overline{u_{n,j}}u_{m,j}
=\pi D_m\,\mathbf{1}_{m=n}.
$$

The [main file](MandelbrotArea/FaberOrbit.lean) gives the convergent
mixed series, its real diagonal, and the special case $m=n=0$.
The last case recovers $|M|=\pi(1-F(1))$. The other rows relate
different degrees to the same area measure. Evaluating the first
entry in closed form remains open.

**Proof.** The [cascade expansion](MandelbrotArea/FaberDyadic.lean)
shows that $P_n(\Psi(z))=z^{-D_n}+u_n(z)$ where $u_n$ is analytic
through zero with coefficients $u_{n,j}$. For two entire functions
$P,Q$ with single principal parts of orders $d\ge m>0$, use the
one-form $\overline P\,Q'\,dc$. Its
[antiholomorphic derivative](MandelbrotArea/FaberPotential.lean)
gives the area pairing. A smooth cutoff equals one near $M$ and
vanishes at infinity. The integral of its derivative over the whole
plane is zero. [Transport the exterior part](MandelbrotArea/FaberTransport.lean)
to the disk, retaining the full integral over $M$, including its
boundary.

On each circle $1/2\le r<1$, the cutoff is one after pullback.
The [disk Green formula](MandelbrotArea/FaberGreen.lean) and
[boundary calculation](MandelbrotArea/FaberCompare.lean) cancel
the mixed terms involving a pole and a regular part. The two poles
contribute only at equal orders. The [diagonal bound](MandelbrotArea/FaberFinite.lean)
first gives finite energy. [Polarization](MandelbrotArea/FaberParseval.lean)
then gives the full series with both orders free. No assertion about
the area of the boundary or coverage by attracting components enters
this argument.

## What Lean proves

Use planar Lebesgue area $|S|$. Let $f_c(z)=z^2+c$ and let $M$ consist of
the parameters for which the orbit of zero stays bounded. The
[exterior area theorem](MandelbrotArea/Obstruction.lean) gives
$|M|=\pi(1-F(1))$ with $F(1)=\sum_{n\ge 1} n b_n^2$.

Define $T_q$ for $q\ge 1$ by a polynomial test. A parameter $c$ belongs to
$T_q$ if there exists $z\in\mathbb C$ satisfying

$$
f_c^{\circ q}(z)=z,\qquad
\left|(f_c^{\circ q})'(z)\right|<1 .
$$

Let $H_q=T_q\setminus\bigcup_{j<q}T_j$ and
$E=M\setminus\bigcup_{q\ge 1}T_q$. In Lean the index starts at zero
with $T_0=H_0=\varnothing$. Each $H_q$ counts a parameter once, at its
first successful period.

The [main endpoint theorem](MandelbrotArea/AllPeriods.lean) is

$$
\boxed{
F(1)=\frac{9}{16}
-\frac{1}{\pi}\left(I_3+\sum_{q=4}^{\infty}|H_q|+|E|\right)
}
$$

where the contribution from all period-three components is

$$
I_3=\int_{\{a\in\mathbb C\,:\,|8(a^3+2a^2+3a+1)|<1\}}
       |2a+1|^2\,dA(a).
$$

The integral has no orbit test. All terms in the parentheses are
nonnegative and the series is proved convergent. The first two periods
contribute $3\pi/8+\pi/16=7\pi/16$, explaining the constant $9/16$.

The same development proves

$$
F(1)=1-\frac{1}{\pi}\sum_{q\ge 1}|H_q|
\quad\Longleftrightarrow\quad |E|=0.
$$

The [original study](https://sciencejournal.ai/studies/sha256:273f8c3d75de1377c17f8861b884972d8e223531df0288abebaa305ea2cb245e)
estimates contributions of selected attracting components. Even if the
internal contributions were summed exactly, using them alone to evaluate
the entire area would require the zero-measure statement above. The set
$E$ is defined by the absence of an attracting cycle. Identifying it
with the boundary would require further justification.

## A target for a proposed constant

For $n\ge0$ define a set $U_n$ by the finite conditions

$$
|f_c^{\circ j}(c)|\le 2 \quad\text{and}\quad c\notin T_j
\qquad(0\le j\le n).
$$

The sets decrease to $E$. Each is measurable and contained in the
closed disk of radius two. By continuity of measure from above,
$|U_n|\to |E|$. The [candidate criterion](MandelbrotArea/Remainder.lean)
then gives, for every real $K$,

$$
F(1)=K\quad\Longleftrightarrow\quad
|U_n|\longrightarrow
\pi(9/16-K)-I_3-\sum_{q=4}^{\infty}|H_q|.
$$

The right side uses polynomial tests and area alone. It is an equivalent
limit problem. There is no certified rate of convergence or finite decision
procedure here. I could not evaluate the combined terms in closed form.

## Proof map

| Source | What is checked |
| --- | --- |
| [Attracting.lean](MandelbrotArea/Attracting.lean) | Any disk about an attracting periodic point meets the forward critical orbit. Otherwise inverse branches exist on the disk by successive analytic square roots. Schwarz's lemma bounds their derivatives uniformly, contradicting attraction. It follows that the parameter belongs to $M$. |
| [Cycles.lean](MandelbrotArea/Cycles.lean) | A neighborhood of the cycle eventually contains the critical orbit permanently. Two attracting periodic points at one parameter must be on the same orbit. |
| [Interior.lean](MandelbrotArea/Interior.lean) | The map $u\mapsto u/2-u^2/4$ is injective on the open unit disk. Its image and the open disk of radius $1/4$ about $-1$ are disjoint. [Ray's disk area theorem](https://github.com/girving/ray/blob/75d38a904591d9ae222c5ee99952815ef07b60d9/Ray/Koebe/DiskArea.lean) gives the cardioid area from its two nonzero coefficients. |
| [Three.lean](MandelbrotArea/Three.lean) | Both directions of the period-three parametrization, injectivity, and the area change of variables. |
| [AllPeriods.lean](MandelbrotArea/AllPeriods.lean) | Measurability of polynomial tests via projections of countable unions of compact sets, disjointness, identification of $H_1,H_2,H_3$, convergence and the endpoint identity. |
| [Remainder.lean](MandelbrotArea/Remainder.lean) | Decreasing finite tests, the intersection, the limit, and both equivalences. |

For period three, the trace $a=z+f_c(z)+f_c^{\circ 2}(z)$ determines
$c=-a^2-a-2$ and the multiplier $8((a+1)c+1)$. The algebra uses the
classical cycle equations in [Wolf Jung, Section 2](https://www.mndynamics.com/papers/expl.pdf#page=2).
The converse starts with a root of
$z^3-az^2+(c-a-1)z-((a+1)c+1)=0$. Substitution produces an orbit of
period dividing three. A fixed point in this construction would force
multiplier one, which the strict inequality excludes. Uniqueness of the
attracting orbit makes the trace unique. The change of variables therefore
counts the area once, with Jacobian $|2a+1|^2$.

## Numerical work outside Lean

Run with Python 3.10 or newer. Only the standard library is required.

```sh
python3 -B third_moment.py
python3 -B recognition.py
python3 -B endpoint_search.py
```

[third_moment.py](third_moment.py) found $I_3/\pi\approx
0.01799801067877856$ in two ways. First it expands all three branches of
$P(a)=-\lambda/8$, where $P(a)=a^3+2a^2+3a+1$. The two critical values of
$-8P$ have modulus $8\sqrt{621}/27>1$. The three branches at zero can
therefore be continued over the closed unit disk. The Taylor coefficients
are calculated in the cubic field of a root of $P$. For positive degree
the three parameter coefficients $x,y,\overline{y}$ add to zero, since
the three parameters sum to $-2$. Thus their squared norms sum to
$3x^2-\operatorname{Tr}(x^2)$ for the real branch $x$. This is used in
the disk area series at orders 24 and 48. The second computation uses
Green's formula on the three boundary curves at 128 and 512 points.
These values are numerical cross-checks. No error certification is claimed.

[recognition.py](recognition.py) tested small polynomial relations for
$I_3/\pi$, including relations in the associated cubic field.
[endpoint_search.py](endpoint_search.py) used the
[October 2025 statistical estimate](https://hsing.org/mandelbrot-area/)
of $1.5065918902\pm0.0000000054$ to test three targets,
$F(1)$, $9/16-F(1)$ and $9/16-F(1)-I_3/\pi$.
For each, the script tried $(a+bu+dv)/q$ with a pair of constants
from its list, $|a|\le32$, $|b|,|d|\le8$ and $1\le q\le64$. None fit
the specified numerical window. A separate test of small powers against
rationals produced two numerical matches. Their errors on the area scale
were about $3.8$ and $4.9$ billionths. The input uncertainty is about
$5.4$ billionths, and testing many possibilities creates coincidences.
Neither match has an analytic justification. The searches establish no
identity or rigorous exclusion for $F(1)$.
