# The unweighted sum as a spectral value

All theorems here are in `MandelbrotArea.Periods.Resolvent`. Let $A_q$
be the area of the period-$q$ attracting locus, $H$ the union of these
loci, $S=|H|$ and $E=M\setminus H$. Put
$$
 B(z)=\sum_{q\ge1} A_q\,\frac{2z^q}{1+z^q},\qquad
 R(w)=\lim_{r\uparrow1}(1-r) B(rw),\quad |w|=1.
$$
Use only **strictly positive** frequencies in the recursion
$$
 m_k=2\sum_{q\mid k}(-1)^{k/q-1} A_q,\quad
 f_0=1,\qquad
 \pi f_n=\sum_{i=0}^{n-1}m_{n-i} f_i\quad(n\ge1).
$$
Here $m_k=\sum_{|w|=1} w^k R(w)$ for $k>0$. The table uses
[finite families of rational diagonals](MandelbrotArea/DiagonalMoments.lean)
for the entries $A_q/\pi$. No total area or zeroth moment enters the table.
The first three $f_i$ are $1,3/4,-1/16$. Let $K_{ij}=f_{i+j+1}$ for
$i,j\ge0$ and let $\lambda$ be the least common Euclidean operator norm
bound for its finite principal sections. Then
$$
 \boxed{\displaystyle
 \sum_{|w|=1}R(w)=\pi(\lambda^{-1}-2),\qquad
 S=\pi\left(1-\frac1{2\lambda}\right),\qquad
 |E|=\pi\left(\frac1{2\lambda}-F(1)\right).}
$$
Moreover
$$
 K^3=\lambda^2 K,\qquad
 2\lambda=\sum_{n\ge0} f_n^2=\frac{\pi}{\pi-S},\qquad
 \sum_{n\ge0} f_n f_{n+k}=\lambda f_k\quad(k>0).
$$
Both $+\lambda$ and $-\lambda$ are eigenvalues with square summable
eigenvectors. All finite compressions are strict on nonzero vectors.
A finite evaluation of $\lambda$ remains open. The gap vanishes exactly
when $2\lambda F(1)=1$. Only the inequality $2\lambda F(1)\le1$ has been
proved here.

| Result | Lean sources |
| --- | --- |
| The Taylor series of $B$ and $\pi/(\pi-B)$ | [RadialTaylor](MandelbrotArea/RadialTaylor.lean), [RadialGenerating](MandelbrotArea/RadialGenerating.lean) |
| Reconstruction from positive moments | [RadialResolvent](MandelbrotArea/RadialResolvent.lean) |
| Matrix identity and convergence of its entries | [HankelSquare](MandelbrotArea/HankelSquare.lean), [HankelCube](MandelbrotArea/HankelCube.lean) |
| The largest and smallest eigenvalues, and the sharp common bound | [HankelExtremes](MandelbrotArea/HankelExtremes.lean) |
| Strictness on every finite section | [HankelRank](MandelbrotArea/HankelRank.lean) |
| Lambert limit, grid gap and equivalence to saturation | [HankelEndpoint](MandelbrotArea/HankelEndpoint.lean) |

## Why the energy is exact

The square sum uses a general theorem for a finite positive atomic
distribution $\mu$ on the circle, allowing infinitely many atoms.
Write $s=\sum_w \mu_w$, take $C>s$ and define the states and input by
$$
 p_0(w)=0,\qquad p_{n+1}(w)=w(p_n(w)+f_n),\qquad
 X_n=C f_n + 2\sum_w\mu_w p_n(w).
$$
The response to $X_0=C$, $X_n=0$ for $n>0$ has $f_0=1$.
[CircleRecursion](MandelbrotArea/CircleRecursion.lean) gives the displayed
recursion above when $C=\pi$ and $\mu_w=-R(w)/2$.
[CircleState](MandelbrotArea/CircleState.lean) proves the exact balance
for $D_n=\sum_w\mu_w|p_n(w)|^2$,
$$
 D_{n+1}+(C-s)|f_n|^2=D_n+\operatorname{Re}(X_n\overline{f_n}).
$$
Thus $D_n$ has a limit, is at most $C$ and $\sum |f_n|^2$ is finite.
The key step is to prove the limit is zero.

1. [CirclePeak](MandelbrotArea/CirclePeak.lean) uses the polynomial
   $h_a(w)=(a+w)/(2a)$ for $|a|=1$. For every fixed $k$,
   $\sum \mu_w h_a(w)^k p_n(w)\to0$ by induction from the state
   recurrence, the input equation and $f_n\to0$.
2. [CircleLocalization](MandelbrotArea/CircleLocalization.lean) proves
   $\mu_a p_n(a)\to0$. Indeed $|h_a|<1$ off $a$ and
   $\sum_{w\ne a}\mu_w |h_a(w)|^{2k}\to0$. The bound on $D_n$ makes the
   error of isolating $a$ uniform in $n$.
3. For **every** phase $a$, [CircleMeans](MandelbrotArea/CircleMeans.lean)
   proves
   $$
      \sum_{n<N}|p_n(a)|^2\le N\left(\frac C{C-s}\right)^2 .
   $$
   As a sequence in time, $p_n(a)$ itself solves the same linear system
   with an input of modulus at most $C$. Apply the balance again.
4. [CircleDissipation](MandelbrotArea/CircleDissipation.lean) now applies
   dominated convergence to the Cesàro averages of $D_n$. These tend to
   zero, so the ordinary limit also vanishes. Summing the balance yields
   $\sum|f_n|^2=C/(C-s)$.
5. For real $f_n$, apply the identity to the sum of the response and its
   translate by $k>0$. Subtract the two individual identities and let
   the observation time go to infinity. The result is
   [CircleCorrelation](MandelbrotArea/CircleCorrelation.lean).

## Computing the extremal eigenvectors

Let $Q=K^2$, $a_0=1-\lambda$, $a_i=f_i$ for $i>0$. Autocorrelation
gives $Q_{00}=2\lambda-1$ and $Q_{0i}=(\lambda-1)f_i$ for $i>0$.
The identity $Q_{i+1,j+1}=Q_{ij}-f_{i+1}f_{j+1}$ yields
$$
 \lambda^2\delta_{ij}-Q_{ij}
    =\sum_{\ell=0}^{\min(i,j)} a_{i-\ell}a_{j-\ell}.
$$
[HankelDefect](MandelbrotArea/HankelDefect.lean) eliminates the first
coordinate inductively. [HankelSections](MandelbrotArea/HankelSections.lean)
deduces the upper bound $\lambda$. For the cube, the shift identity and
the first row give $(QK)_{i+1,j}=(QK)_{i,j+1}$ and
$(QK)_{0j}=\lambda^2 K_{0j}$. Consequently the two vectors
$Q_{0i}\pm\lambda K_{0i}$ are eigenvectors. The first two entries certify
that neither vector vanishes.

For strictness, suppose $\sum_{i<N} x_i f_{i+j+1}=0$ for every sufficiently
large $j$. Form the polynomial $P_j(w)=\sum_{i<N}x_i p_{i+j+1}(w)$.
Then $P_{j+1}=wP_j$ for all such $j$. At each resonant phase $w^q=-1$
the states go to zero, so $P_j(w)=0$ at every such point. Hence $P_j$
vanishes identically. Since the state polynomials of positive indices
are monic with distinct degrees, all $x_i$ vanish. This proves the
strict compression result even after an arbitrary finite number of
output coordinates have been retained.
