# Exact cancellations among rotated quadratic maps

Informal proof, 31 December 2026. Write $dm=dA/\pi$, $a=m(M)$ and $a_p$ for the corresponding mass of attracting components of period $p$. Fix $n,m\ge1$ and a word $\eta=(\eta_0,\ldots,\eta_{n-1})$ of nonzero complex numbers. Use
$$
 F_j(z)=\eta_j z^2+c,\qquad
 P=F_{n-1}\circ\cdots\circ F_0,\qquad
 Q_{n,m}(\eta;c)=\sum_{P(z)=z}\sum_{r=1}^m\frac1{P'(z)^r}.
$$
Use generic fixed points and rational continuation in $c$. There is no factor $1/n$ in these traces. A cyclic permutation of the word does not change $Q_{n,m}$, since advancing the phase is a multiplier-preserving bijection of the marked orbits. All maps share **one** parameter $c$.

Here are three results.

* For independent choices of each letter between $1$ and $i$, summing over all words gives
$$
 \boxed{\displaystyle
              \sum_{\eta\in\{1,i\}^n}Q_{n,2}(\eta;c)=0 .}           \tag{1}
$$
For each $n$ this gives every constant-coefficient linear identity at this order, up to the repetitions from cyclic permutation. Even allowing identities between different lengths and including the traces with $m=1$ supplies no additional way to cancel a coefficient at order two. We give a general criterion for fixed $m$ below.
* Put $J_{n,m}(\eta)=\operatorname{PV}\int_{|c|<3}Q_{n,m}(\eta;c)\,dm(c)$, deleting circular disks at all the poles before taking the limit. Then
$$
 \boxed{\displaystyle
 \lim_{N\to\infty}\frac1N\sum_{n\le N}
       \sup_{m\ge2}\left|J_{n,m}(\mathbf1)-\sum_{p\mid n}p\,a_p\right|=0.}    \tag{2}
$$
In particular the two inverse powers in (1) suffice. At every $n$ one can take as many more as desired with the same bound. This sharpens the order-by-order logarithmic comparison in [OrbitOrders](OrbitOrders.md) for the cumulative inverse powers, using [PowerPacking](PowerPacking.md).
* Let a mixed word contain both $1$ and $i$. By (1)–(2),
$$
          \boxed{\displaystyle
            a=-\frac12\lim_{N\to\infty}\frac1N\sum_{n\le N}
                                \sum_{\eta\ \mathrm{mixed}}J_{n,2}(\eta).}      \tag{3}
$$
Indeed the two constant words give the same integral, by conjugating the map $\eta z^2+c$ with multiplication by $\eta$ and rotating the parameter disk. By [exceptional nullity](swarm/exceptional/ZeroExceptional.lean), $\sum_p a_p=a$. The average of $p\,\mathbf1_{p\mid n}$ is bounded by one and tends to one for each $p$.

This calculation tests a possible global cancellation across words. Section 5 shows exactly why (1) does not evaluate (3). Terms from the original critical orbits survive with opposite signs in the mixed words. The classification concerns rational functions before integration. For a classification after integration with independent angle variables see [AngleDegree](AngleDegree.md). Neither classification excludes additional relations at individual specializations of the integrated numbers.

## 1. A local residue in one letter

For a monic or nonmonic polynomial $P$ of degree at least two with simple fixed points, none critical, one has $\sum_{P(z)=z}1/(P'(z)-1)=0$ by residues. The fixed point residues of
$$
                          \frac{dz}{P'(z)^m(P(z)-z)}
$$
therefore sum to $-Q_{n,m}$, using $1/(v^m(v-1))=1/(v-1)-\sum_{r=1}^m v^{-r}$. There is no residue at infinity. Thus $Q_{n,m}$ is the sum of the critical point residues. The hypotheses hold for generic $c$, as is seen at large $|c|$. Indeed periodic moduli are bounded above and below by positive multiples of $\sqrt{|c|}$ for each fixed word, by the largest modulus bound and applying the recursion backwards. In particular $Q_{n,m}$ is proper rational.

Each critical point $y$ is sent to zero at a unique phase $j$ before the last output, at generic $c$. In fact a second such visit forces the vanishing of a nonzero critical orbit polynomial of a segment of the word. Set $H=F_{j-1}\circ\cdots\circ F_0$ with $H=\mathrm{id}$ if $j=0$, and
$$
       G(u)=F_{n-1}\circ\cdots\circ F_{j+1}(u+c)
$$
with the empty composition understood. Thus $H(y)=0$ and $P(z)=G(\eta_j H(z)^2)$. We have $H'(y)G'(0)\ne0$. Use $v=H(z)$ and $z=h(v)$ for the inverse at $y$. The critical residue is
$$
 (2\eta_j)^{-m}\,[v^{m-1}]\,
  \frac{h'(v)^{m+1}}{G'(\eta_j v^2)^m(G(\eta_j v^2)-h(v))}.           \tag{4}
$$
Neither $h$ nor $G$ depends on $\eta_j$. Consequently this term only uses powers $\eta_j^{-\ell}$ with
$$
 \ell\in E_m=\{\lfloor m/2\rfloor+1,\ldots,m\}.                      \tag{5}
$$
This conclusion is exact for any fixed other letters. The coefficient functions can be summed over the roots $y$ of $H$ to obtain rational functions by symmetry. The argument still works if each step uses its own additive parameter, with generic values.

Let $S$ be a finite alphabet of nonzero coefficients and $w(\eta)$ complex weights on $S^n$. For each coordinate $j$ and each assignment to all the other coordinates impose
$$
                 \sum_{\eta_j\in S} w(\eta)\eta_j^{-\ell}=0
                      \quad(\ell\in E_m).                            \tag{6}
$$
By (4), this implies $\sum_\eta w(\eta) Q_{n,m}(\eta;c)=0$. For $m=2$ the only exponent is two, which proves (1). For $m=1$ use the first power instead, for instance equal weights on $1,-1$. On circles (4) has the analogous consequence whenever Fourier projections are defined. For example take letters of modulus one and $|c|$ large. A Fourier mode of this function of the $n$ angles must have at least one coordinate in $-E_m$.

Conversely, replace any weights by their cyclic averages. This keeps the sum unchanged. For each of the alphabets $\{1,-1\}$ and $\{1,i\}$, (6) is also **necessary** for these averaged weights. It is necessary on certain arbitrarily large alphabets of rotations as well.

## 2. Separating the critical returns

We work with algebraic letters integral and congruent to one at a fixed prime above two. Use the associated valuation $\nu$, normalized by $\nu(2)=1$, and a bar for reduction in this section. All computations can take place in a common number field containing the roots under consideration, enlarging it as needed.

For an itinerary starting at zero write
$$
             x_0=0,\quad x_{j+1}=\eta_j x_j^2+c .
$$
The polynomial $x_n$ does not involve $\eta_0$. Its reduction is $Z_n(X)=\sum_{j=0}^{n-1}X^{2^j}$ with derivative one. Its leading coefficient is a unit, so all roots are integral at our prime, simple, and reduce bijectively to the roots of $Z_n$. Choose a root $\alpha$ of $Z_n$ whose first return to zero under $z\mapsto z^2+\alpha$ is at time $n$. Such a root exists, since the earlier return times would have to be proper divisors and $\sum_{j=1}^{\lfloor n/2\rfloor}2^{j-1}<2^{n-1}$. Let $b$ be the unique lift of $\alpha$ among roots of $x_n$.

At every parameter reducing to $\alpha$ there can be no zero-to-zero orbit segment of length between $1$ and $n-1$, for **any** letters in the alphabet. We claim more for the two stated alphabets. The lifts $b$ for different lists $(\eta_1,\ldots,\eta_{n-1})$ are distinct. For $n=1$ this is vacuous. Otherwise $\alpha\ne0$ and the marks $\bar x_l=Z_l(\alpha)$ for $1\le l<n$ are nonzero.

Suppose two lists give a common lift and let $j$ be the last index where the letters differ, with the second orbit denoted by $x'_l$. For $\{1,-1\}$, every difference of corresponding marks has valuation at least one by induction. The input at $j$ is a unit, so
$$
       \nu(x_{j+1}-x'_{j+1})=1,\qquad
       \nu(x_{j+1}+x'_{j+1})=1 .
$$
Indeed the two outputs are $b\pm x_j^2$ and $b\mp(x'_j)^2$, and the two input squares agree modulo four. The next common letter, if any, raises the difference valuation to two. Once it exceeds one each further common letter increases it by exactly one, since the sum has valuation one at every proper mark. Thus the final difference is nonzero.

For $\{1,i\}$ all corresponding marks differ by valuation at least $1/2$. At the last change
$$
 \nu(x_{j+1}-x'_{j+1})=1/2,\qquad
 \overline{(x_{j+1}-x'_{j+1})/(1-i)}=\bar x_j^2 ,
$$
since the input squares differ by valuation at least one. At a following common letter the difference has valuation one and
$$
        \overline{(x_{j+2}-x'_{j+2})/2}=\bar x_j^4.
$$
This uses $(1-i)^2/2=-i$, and the sum and difference at $j+1$ agree modulo valuation one. If one more step is needed, then
$$
    \overline{(x_{j+2}+x'_{j+2})/2}
       =\bar x_j^4+\bar x_{j+2}=\alpha^2+\alpha\ne0
$$
because $\alpha=1$ has first return at two. Now the difference has valuation two after this step and the preceding argument applies. This proves the claim.

Here is also a family of arbitrarily large finite alphabets. It suffices that all pairwise difference valuations between distinct letters equal a number strictly between $1/2$ and $1$. For that number $\delta$, all corresponding marks differ by valuation at least $\delta$. The final differing letter gives difference valuation exactly $\delta$, the next common one gives $2\delta>1$, and we are done as above. To realize $\delta=2/3$ on the unit circle, let $\xi$ be a primitive root of unity of odd order $L\ge3$. For $1\le h\le(L-1)/2$ take
$$
 t_h=\xi^h+\xi^{-h},\quad r_h=1+\sqrt[3]2\, t_h,\qquad
                          \eta_h=\frac{1+i r_h}{1-i r_h}.
$$
Add the letter $1$. Reduction preserves the order of $\xi$ since $X^L-1$ has distinct roots modulo two. Thus the $t_h$ are units with distinct reductions, by factoring the equality of two reciprocal sums. The denominators $1-i r_h$ have valuation $1/3$. Subtraction between two letters, or from one, gives exactly $2/3$ as required.

## 3. Necessity and the size of an identity

Fix any of the alphabets just proved to separate the lifts. At the selected $b$ a pole can come only from an orbit with one zero. Indeed any zero multiplier requires a visit to zero, and two visits would give a shorter return. Rotating the word to place that zero first, the letters after the initial one have to be the prescribed list of §2. Conversely all choices for the first letter give a return there.

In this rotation take $j=0$ in (4), so $h(v)=v$ and $G(0)=x_n$. All critical points of $P$ are simple there because no shorter segment returns to zero. Several phases can be compatible, and we will use (4) for each such phase. At a phase with a critical fixed point, the principal part of that residue equals the principal part of the contribution of this fixed point to $Q_{n,m}$. For a proof integrate the differential of §1 on a small circle about the point containing just the indicated critical point and fixed point, which coalesce at $b$. The contour integral is holomorphic in $c$. The fixed point residue differs from minus its contribution to $Q_{n,m}$ by $1/(P'-1)$, regular here. This also proves that the principal part can be computed after any cyclic rotation carrying the mark to the initial position.

In the initial position the residue is
$$
 \frac1{2^m}
   \sum_{r=0}^{\lfloor(m-1)/2\rfloor}\eta_0^{r-m}
        [u^r]\frac{G'(u)^{-m}}{G(u)^{m-2r}},                        \tag{7}
$$
by expanding $1/(G(\eta_0 v^2)-v)$ in powers of $v$ with $G(\eta_0 v^2)$ in the denominators. In (7) the term with $\ell=m-r$ has pole order exactly $\ell$ at $b$. Its coefficient of $(c-b)^{-\ell}$, before multiplication by $\eta_0^{-\ell}$, is
$$
   2^{-m}(-1)^r\binom{m-r-1}{r}\,
              \left(G'(0)\,\partial_c G(0)\right)^{-\ell}\Big|_{c=b}
                   \ne0.                                           \tag{8}
$$
Here the $u$ derivative is nonzero because all proper marks are nonzero, and the parameter derivative is nonzero by simplicity. The highest pole comes only from using $r$ copies of the linear term of $G(u)-G(0)$.

For cyclically invariant weights, sum the principal parts by **marked phase**. Every phase contributes the same weighted list as the initial phase by cyclic change of variables. If a word has multiple compatible phases, these give distinct critical fixed points in the original return, since one such point cannot visit zero twice. They are all counted, as required in $Q_{n,m}$. Thus the principal part at $b$ of the full sum is $n$ times the weighted principal part of (7) summed over the first letter. By (8) the orders are distinct. Starting at the highest order forces all the moments (6) on this fiber to vanish. Every prescribed list has such a lift, and cyclic permutation handles every coordinate.

For a finite linear identity involving multiple lengths, choose the largest length first and the corresponding $\alpha$ in §2. No shorter length has a pole at these lifts, so for a common fixed $m$ the largest length already gives an identity by itself. Subtract and continue. For $m=1,2$ taken together, (7) at $m=2$ has just its order-two term with exponent two. The highest poles therefore force the order-two identities separately. After removing them, order one is handled in the same manner.

For completeness, set $h=|E_m|=\lceil m/2\rceil$, $d=|S|$. The space $U$ of single-letter weights solving the $h$ equations in (6) has dimension $\max(d-h,0)$ by the Vandermonde determinant. On arrays of weights the simultaneous condition is membership in $U^{\otimes n}$, as seen by extending a basis of $U$ to the whole letter space. Then take cyclic invariants. For two letters there is no nonzero averaged identity for $m\ge3$, and for $m=1,2$ just the tensor power of the one-dimensional solution up to a scalar. On the alphabet $\{1,i\}$ at $m=2$ this is the constant array. More generally a nonzero array satisfying (6) needs at least $(h+1)^n$ nonzero entries. Each nonzero fiber needs at least $h+1$ by the same determinant. Induct on the dimension using $h+1$ nonzero slices, each satisfying the remaining conditions.

## 4. Why the second order already recovers area

For the constant word of ones use $v=(f_c^n)'(z)$ at a fixed point. At generic $c$ we have
$$
 Q_{n,m}(\mathbf1;c)=\sum_{f_c^n(z)=z}\frac{v^{-m}}{1-v}.           \tag{9}
$$
This follows from $\sum (1-v)^{-1}=0$. On a cycle of least period $p\mid n$ with multiplier $\lambda$ write $q=n/p$. There are $p$ copies and $v=\lambda^q$.

First take an attracting component with center $b$ and chart $g(\lambda)=b+\sum_{l\ge1}u_l\lambda^l$. Let $s=|u_1|$. On this component the principal value of the single marked term in (9) is
$$
 \operatorname{PV}\int_{|\lambda|<1}
    \left(\sum_{j=1}^m\lambda^{-qj}
                       +\frac1{1-\lambda^q}\right)|g'(\lambda)|^2 dm(\lambda)
                =m_{\!b}+O(s^2\tau^{-q}) ,                         \tag{10}
$$
where $m_{\!b}=\int_{g(\mathbb D)}dm$ denotes the normalized area and $\tau>1$ is absolute. In (10) and below $m$ in an exponent or a summation index denotes the integer order. Circular deletion in either coordinate gives the same value. Indeed on a small parameter circle the boundary term formed with $\bar c$ and a meromorphic function retains only $\bar b$ times the residue, with the orientation sign. On the image of $|\lambda|=\epsilon$, expand $\overline{g(\lambda)}$ there. Each nonconstant term paired with the remaining Laurent series contributes a multiple of $\epsilon^{2l}$ for $l\ge1$, giving the same limit by convergence on a fixed small annulus.

For $d\ge1$ the negative power has integral
$$
 \operatorname{PV}\int_{\mathbb D}
         \lambda^{-d}|g'(\lambda)|^2 dm(\lambda)
                  =\sum_{l\ge1}(l+d)u_{l+d}\bar u_l .
$$
This is $O(s^2\tau^{-d})$ by the [common chart bound](PeriodTrace.md#2-all-the-weak-multipliers-together), shrinking $\tau$ if necessary. The positive powers have conjugate integrals. Expand the last fraction of (10) first with $r\lambda^q$ in place of $\lambda^q$ for $0<r<1$. Passage to the limit is justified by the locally integrable majorant $2/|1-\lambda^q|$ for $r\ge1/2$ and boundedness of $g'$ for the fixed component. Summing the geometric estimates proves (10) uniformly in $m$.

For the repelling terms take $1<\rho$ strictly inside the common chart radius, sufficiently close to one for the multiplier sheet theorem. If $1<|\lambda|<\rho$, the absolute value in (9) for one phase is at most $1/|1-\lambda^q|$. By [PeriodTrace §2](PeriodTrace.md#2-all-the-weak-multipliers-together), the area integral of the sum over cycles of least period $p$, counting each cycle once, is at most
$$
       C\sum_{b:\,p_b=p}s_b^2
                   \int_{1<|\lambda|<\rho}\frac{dm(\lambda)}{|1-\lambda^q|}
                            \ \le\ C'a_p .
$$
Indeed $|g_b'|\le C s_b$, and the annular integral is uniformly bounded in $q$. In polar coordinates use the uniform angular law of $q\theta$ and
$|1-r^q e^{i\theta}|\ge |1-r e^{i\theta}|$ for $r\ge1$. Here $s_b=|g_b'(0)|$, and $\sum_{b:\,p_b=p}s_b^2\le a_p$ by area.

If $|\lambda|\ge\rho$ and $m\ge2$ the bound is $C_\rho \rho^{-3(q-1)}|\lambda|^{-3}$. Define
$$
   L_p=\int_{|c|<3}\sum_{C:\ p_C=p,\ |\lambda_C|\ge\rho}
                        |\lambda_C|^{-3}\,dm(c)
$$
using the least multiplier of each repelling cycle once. By [PowerPacking (19)](PowerPacking.md#8-result-and-remaining-loss), $\sum_{X/2<p\le X}L_p\to0$, and these dyadic sums are bounded. This estimate is the reason we start at order two. The power of the multiplier in (9) at infinity has then reached three.

Combining these estimates, with a fixed $\sigma>1$ small enough,
$$
  \sup_{m\ge2}\left|J_{n,m}(\mathbf1)-\sum_{p\mid n}p a_p\right|
               \le C\sum_{pq=n}p\left(a_p\,e_{p,q}+\sigma^{-q}L_p\right),        \tag{11}
$$
where we can take $e_{p,q}$ uniformly bounded and tending to zero for fixed $p$ as $q\to\infty$. For the weak repellers this last assertion uses dominated convergence in the annular integral, since $1/|1-r^q e^{i\theta}|$ tends to zero at $r>1$. For the attracting terms use $\tau^{-q}$ from (10). All decompositions are valid off the parameter null set by exceptional nullity, and after deleting disks at the poles the omitted repeller integrals vanish in the deletion limit by the absolute estimates.

Average (11) over $n\le N$. The first part tends to zero by dominated convergence of the sum over $p$, since $(p/N)\sum_{q\le N/p} e_{p,q}$ is bounded and tends to zero for each $p$. The second costs at most $(C/N)\sum_{p\le N}p L_p$, which tends to zero by summing the dyadic estimates with geometric weights. This proves (2).

## 5. The surviving primitive terms

Equation (1) is exact even at finite length and does not depend on the parameter disk. Its principal-part cancellation can be checked locally. For example, when $n\ge2$, at a lift from §2 for the constant list of ones of length $n-1$, the only possible rotations start with a letter $1$ or $i$ followed by this list. At order two the contributions of the marked zero in (7) have equal magnitude and opposite sign. Thus even the full array of mixed words in (3) contains exactly the opposite principal part at this location. Integrating a rational principal part against area still uses the conjugate location of its simple residue, as in [RotatingWave](RotatingWave.md).

On each of the separating alphabets of §2 the classification says more. No choice of fixed scalar coefficients can omit all the single-letter replacements of a constant word and retain that word in a rational identity. Indeed this would violate (6) on that fiber after cyclic averaging. Even with only two choices the whole collection of cyclic classes is needed for (1). Consequently a calculation using (3) would have to evaluate the mixed words by an additional argument. Simply reversing the critical-point cancellation returns the original area.

## 6. Cutting the orbit at the chosen letters

Here is a direct form of (4) at $m=1,2$. We allow $F_j(z)=\eta_j z^2+c_j$. For every nonempty subset $S$ of the $n$ positions define the cyclic list $y_i(S)$ by the rules
$$
     y_{i+1}(S)=
        \begin{cases}
           c_i & i\in S,\\
           F_i(y_i(S))& i\notin S .
        \end{cases}
$$
The rule is unambiguous because at least one value has been prescribed. We get
$$
     Q_{n,m}=\sum_{\emptyset\ne S\subseteq\{0,\ldots,n-1\}}
          (-1)^{|S|-1}\left(\prod_{i=0}^{n-1}2\eta_i y_i(S)\right)^{-m},
                    \qquad m=1,2.                                   \tag{12}
$$
This also proves the two elementary cancellations in (6) directly, by choosing one cut and summing over its letter.

Indeed fix the phase $j$ of §1 and set $a=G(0)$. Define $K_a(z)=1/(a-z)$ and
$$
    (T_i h)(z)=\sum_{F_i(y)=z}\frac{h(y)}{F_i'(y)^{m+1}}.
$$
For $m=1,2$, summing (4) at this phase gives
$$
        (2\eta_j G'(0))^{-m}\,[v^{m-1}](T_{j-1}\cdots T_0 K_a)(v).
$$
Only the constant terms of $G(\eta_j v^2)$ and its indicated derivative are needed in (4). The branches of $H^{-1}$ contribute exactly their derivative to the power $m+1$. Summing the two roots of a quadratic directly gives
$$
          T_i K_a=(2\eta_i a)^{-m}(K_{F_i(a)}-K_{c_i}).
$$
Expand this product from phase zero to phase $j-1$, choosing the second term at each additional cut. The transitions after phase $j$ already occur in $G'(0)$, and $[v^{m-1}]K_u(v)=u^{-m}$. This gives the terms of (12) with largest cut $j$. Summing over $j$ proves the identity at generic inputs and hence rationally.

The [finite check](check_cyclic_cuts.py) uses the field of $65521$ elements. The command `python3 check_cyclic_cuts.py 6` tests the ranks on all cyclic classes through length six for both two-letter alphabets. The ranks at orders one through four are $31,31,37,37$, and the joint rank at orders one and two is $62$. It also compares (12) against interpolation using the full fixed-point polynomial, including with the additive forcing and leading factor of [RotatingWave](RotatingWave.md). These tests concern the finite identities, leaving the limiting area to be evaluated.
