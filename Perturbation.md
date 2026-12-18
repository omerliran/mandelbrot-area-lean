# Interchanging the limit and the unweighted sum

Use the [scaled coordinates](ScaledArea.md) at a period $p$ center $a$ of a component $U$.
Thus $J$ is its multiplier derivative, $x=a+2s/J$, and $D=(f_x^{p-1})'(x)$.
In the $s$ plane restrict to
$$
 K_U=\{s: |s|\le4,\quad |D f_x^{pj}(0)|\le4\quad(j\ge0)\}.
$$
Let $S_{U,k}$ be the subset where $x$ has an attracting cycle of **exact** period $pk$,
and let $T_U$ denote all $s\in K_U$ with $x$ attracting. Write $H$ for the original
attracting locus, $A_k$ for its period $k$ area, and
$$
 R_U(w)=-2\sum_{k\ge1:\ w^k=-1}|S_{U,k}|/k,\qquad
 R(w)=-2\sum_{k\ge1:\ w^k=-1}A_k/k .
$$
Here $R(w)$ is the scaled radial limit on the unit circle. The sums over the
circle use counting measure. Only a countable set can contribute.

## Theorems

For windows of radius $\rho$ with $\rho |J|\to\infty$, Lean proves
$$
 \sum_k\big| |S_{U,k}|-A_k\big|\to0,\qquad
 \sum_{|w|=1}|R_U(w)-R(w)|\to0,\qquad
 \boxed{\sum_{|w|=1}R(w)=\lim_U -2|T_U|}.
$$
[Exact_limit, unweighted and realize](MandelbrotArea/PerturbLimit.lean)
give the limits and a family with every period $p\ge3$. [One_limit and
finite_window](MandelbrotArea/PerturbBound.lean) give the last identity and
finite estimates. [From_branch](MandelbrotArea/PerturbLimit.lean) allows the
weaker hypothesis of [one continuing preimage](Marked.md).
For sequences, [symmetric and on_exceptional](MandelbrotArea/PerturbExcess.lean)
give $|T_U\triangle H|\to0$ and $|T_U\cap (M\setminus H)|\to0$.
The namespace is `MandelbrotArea.Periods.Perturbation`.

In particular, allowing the attracting period to grow arbitrarily quickly
cannot leave a positive excess of attracting area. This argument gives
no conclusion that $|M\setminus H|=0$. The sum still requires a limit.

## Why the bound is uniform in the period

Write $q_s(z)=F(s,z^2)$ with $F$ holomorphic near the closed bidisk of
radius 128 and $|F(s,b)-s-b|\le1/8$ there. Consider attracting cycles
whose parameter and orbit stay within radius five.

1. [Inverse branches](MandelbrotArea/PerturbBackward.lean) and the
   Schwarz lemma force the critical orbit to enter the attracting basin.
   [Capture](MandelbrotArea/PerturbCapture.lean) controls its phases,
   including the case of a nonzero multiplier.
2. The multiplier is a local coordinate for every exact period.
   The proof of [regularity](MandelbrotArea/PerturbRegular.lean) uses
   holomorphic motions of the critical orbit, as detailed below.
3. Allow $F$ to vary analytically over a disk $|e|\le1$, starting
   at the quadratic family. For period $k$, projection of a marked
   cycle to $(e,\mu)$, with $\mu$ the multiplier, is locally invertible.
   [Compactness](MandelbrotArea/PerturbCompact.lean) and
   [separation of shorter periods](MandelbrotArea/PerturbSeparate.lean)
   give a [covering](MandelbrotArea/PerturbCover.lean). Its analytic inverse
   branches on the bidisk yield [maps](MandelbrotArea/PerturbSheet.lean)
   $s=g_V(e,\mu)$, labelled by the original components $V$.
   At fixed $e$, their [images are disjoint](MandelbrotArea/PerturbRegions.lean).
4. Expand $g_V(e,\mu)=\sum_n c_{V,n}(e)\mu^n$. The area formula gives
   $|g_V(e,\mathbb D)|=\pi\sum_n n|c_{V,n}(e)|^2$. The total over all
   components is bounded by $B=16\pi$ since all images lie in the radius
   four disk. For fixed $e$, take a finite set of indices $i=(V,n)$,
   choosing signs $\sigma_i$ according to the change in the squared moduli.
   The holomorphic function
   $$
     h(t)=\pi\sum_i \sigma_i n_i c_i(t)\overline{c_i(e)+c_i(0)}
   $$
   has $|h|\le 2B$ by the energy bound. The real part of $h(e)-h(0)$ is
   the sum of the absolute changes weighted by $\pi n_i$. Schwarz bounds it
   by $4B|e|$, independently of the finite set. Sum first by component
   and then by period. See [variation](MandelbrotArea/PerturbVariation.lean),
   [area](MandelbrotArea/PerturbArea.lean) and
   [period_error](MandelbrotArea/PerturbPeriodError.lean).

For a scaled window the kernel is $K(s,b)=D f_x^{p-1}(x+b/D^2)$.
Given $0<r<1$, the hypothesis `Shape.Step U 128 (r/8)` ensures
$|K-s-b|\le r/8$. Use $F_e=s+b+(e/r)(K-s-b)$. At $e=r$,
[forward](MandelbrotArea/PerturbForward.lean) and
[reverse](MandelbrotArea/PerturbReverse.lean) transfer identify the
exact period $k$ locus with $S_{U,k}$. Intermediate iterates avoid the
working disk, which rules out an earlier return at a time indivisible by $p$.
Thus [all_periods](MandelbrotArea/PerturbScaled.lean) bounds the first
error by $64\pi r$. Each period has exactly $k$ roots of minus one.
[Summing over the circle](MandelbrotArea/PerturbRadial.lean) therefore
bounds the second error by $128\pi r$.

## Why the multiplier derivative cannot vanish

Write $q=q_a$ and $v(s)=q_s(0)$. Moving the marked critical orbit,
fixing zero and matching its critical value, permits a
[holomorphic lift](MandelbrotArea/PerturbMarks.lean).
The corresponding linear operator on velocities for $x\ne0$ is
$$
 (LV)(x)=\frac{V(q(x))-\partial_s q_s(x)|_{s=a}\,V(v(a))/v'(a)}{q'(x)} .
$$
Set $(LV)(0)=0$. Repeated lifting bounds the powers on small Lipschitz
velocities. For a polynomial $P$ vanishing at zero, insert a small
postcomposition at each step. Schwarz then bounds
$\sum_{j<N}L^j P$ uniformly in $N$ for this $P$.
[Averaging](MandelbrotArea/PerturbObstruction.lean) excludes a fixed
velocity with nonzero critical-value velocity that can be approximated
in Lipschitz seminorm by such polynomials. At a center, finite
[interpolation](MandelbrotArea/PerturbCenter.lean) suffices.

If the multiplier is nonzero and stationary, differentiating the critical
orbit gives precisely such a fixed velocity. The difficult part is the
approximation near the limiting cycle. Write $p(s)$ for a moving cycle
point and $G(s,z)=q_s^k(p(s)+z)-p(s)$. For $P(z)=G(a,z)$ and
$Q(z)=\partial_s G(a,z)$, we have $P'(0)=\mu\ne0$ and
$Q(0)=Q'(0)=0$ by [mixed derivatives](MandelbrotArea/PerturbMixed.lean).
The velocity relative to $p(s)$ divided by the displacement $z$ therefore
satisfies
$$
 Y_{j+1}-Y_j=\left(zP'(z)/P(z)-1\right)Y_j+Q(z)/P(z) .
$$
Both coefficients vanish analytically at zero, so
[the increments](MandelbrotArea/PerturbIncrement.lean) are controlled
along a geometrically converging orbit. This gives one limiting slope
per phase. Interpolate the values and slopes at the limit points,
and the value at zero. The residual divided by the polynomial with
simple roots at these points tends to zero. Correct the remaining
isolated errors by [polynomial interpolation](MandelbrotArea/PerturbSpikes.lean).
The [gap bounds](MandelbrotArea/PerturbGaps.lean) convert the weighted
error into a Lipschitz bound. [Spirals](MandelbrotArea/PerturbSpirals.lean)
and [nonzero](MandelbrotArea/PerturbNonzero.lean) finish the contradiction.
