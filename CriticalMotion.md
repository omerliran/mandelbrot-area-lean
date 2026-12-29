# Decreasing algebraic root sums from critical values

Informal proofs for review, 29 December 2026. Use $P_0(c)=c$, $P_{m+1}(c)=P_m(c)^2+c$, $dm=dA/\pi$ and $a=m(M)$. For a nonzero polynomial $B$ put
$$
                    J(B)=\sum_{B(y)=0}|y|^2 ,
$$
using all complex roots with multiplicity. We give two constructions using the orbit polynomials alone. Both work without assuming anything about the area of the boundary or about density of hyperbolicity.

* In §1 two rational polynomials of degree $4\cdot 2^m$ give a difference of root sums that **decreases strictly** to $a$ from $m=12$ onward. The proof uses a nonnegative integral bounded pointwise by a prescribed constant.
* In §§3–5 only critical **values** are needed, with four fixed shifts. The same two-list operation also works with the [single-period inputs](ShiftMaximum.md) of degree $D$, giving lists of degree $4D$ without a choice of optimizer or sampling grid. That application uses the joint exceptional-nullity theorem.

The limits still need a finite evaluation. Monotonicity gives a sign for successive corrections, with no effective estimate here for the part of a sublevel outside $M$.

## 1. A decreasing difference

Fix $m\ge12$ and form
$$
 \begin{gathered}
 d=2^m,\quad P=P_m,\quad R=d^{32},\quad A=P+R,\quad u=i d R,\\
 f(c)=d R c/A(c),\qquad V(c)=c+i f(c),\\
 H=A^2+u(A-cP'),\qquad V'=H/A^2,\qquad s=(1+1/d)/4 .
 \end{gathered}
$$
Define two monic degree-$2d$ polynomials over $\mathbb Q(i)$ by
$$
 B_\pm(Y)=\prod_{H(\xi)=0}
      \left[Y-s\left(V(\xi)\ \pm\ \frac{A(\xi)^2}{H'(\xi)}\right)\right].
$$
Let $U_\pm=B_\pm\overline{B_\pm}$, conjugating the **coefficients**. These have rational coefficients. Then
$$
 \boxed{\displaystyle
       T_m=J(U_+)-J(U_-),\qquad T_m>T_{m+1}>a,\qquad
                      \lim_{m\to\infty}T_m=a .}                       \tag{1}
$$
No root matching is needed to use $J$. Coefficient construction can use resultants after clearing the denominators in the displayed factors and dividing by the leading coefficient.

### The denominators

Here $P'\equiv1\bmod 2$. In particular $A$ is squarefree by monicity and reduction modulo two. Since $P(0)=0$, all zeros of $A$ are nonzero, and $H$ has no common root with $A$. The monic polynomial $H$ also has only simple zeros. Indeed $H(0)=R(R+u)\ne0$. Put $S=P''/2$, an integer polynomial. At a common root of $H,H'$ we would have
$$
          AP'=u c S,\qquad A(A+u)=ucP' .
$$
Multiply the second equality by $(P')^2$ and cancel $u c$ to obtain
$$
                       (P')^3=u S(P'+cS).
$$
The root is an algebraic integer. Reducing in its number field with $i$ adjoined at any prime above two gives $1=0$.

### The integral

At each critical point of $V$ the residue of $1/V'$ is $e_\xi=A(\xi)^2/H'(\xi)$. We claim
$$
 \begin{aligned}
 \frac12\Re\sum_{H(\xi)=0}\overline{V(\xi)}\,e_\xi
     &=\int_{\mathbb C} \frac{(\Im V')^2}{|V'|^2}\,dm,\\
 T_m&=(1+1/d)^2\int_{\mathbb C} \frac{(\Im V')^2}{|V'|^2}\,dm .
 \end{aligned}                                                       \tag{2}
$$
Values on finite exceptional sets of the integration variable are immaterial. The second line follows from the first since each pair of opposite signs gives $4s^2\Re(\overline{V(\xi)} e_\xi)$ before adding the conjugate list.

For the first apply Cauchy–Green to $\overline V/V'$ on a large disk of radius $L$, punctured at the poles and critical points. Its $\bar\partial$ derivative is $\overline{V'}/V'$. A pole gives no contribution since the quotient is $O(|c-\xi|)$ there. At a critical point
$$
                 \overline V/V'=\overline{V(\xi)}/V'+O(|c-\xi|).
$$
The small inner circles therefore subtract exactly the residues weighted by the conjugated values. On the outer boundary $V=c+O_m(c^{1-d})$, $V'=1+O_m(c^{-d})$. Thus
$$
  \int_{|c|<L}\frac{\overline{V'}}{V'}\,dm
      =L^2+o_m(1)-\sum_\xi \overline{V(\xi)}\, e_\xi
                         \qquad (L\to\infty).
$$
Take the real part, using $1-\Re(\bar z/z)=2(\Im z)^2/|z|^2$.

## 2. Comparing consecutive levels

Set
$$
      E_m=\{|P_m|\le d^{24}\},\qquad B_m=\{|P_m|\le d^{40}\}.
$$
Both lie in $|c|<8$, since for $|c|\ge8$ we have $|P_m|\ge 2(|c|/2)^d$ by induction. Furthermore
$$
                 M\subset E_{m+1}\subset B_{m+1}\subset E_m.
$$
Indeed on $B_{m+1}$, $|P_m|^2\le(2d)^{40}+8<d^{48}$. Both decreasing sequences have intersection $M$ since an escaping orbit eventually grows at least by squaring and dividing by two at every step. Write $b(E)=\int_E dm$ here to avoid confusing the depth index with a measure.

For $|c|\le8$, put $r_j=\max(5,|P_j|)$. Then $r_j^2\le5r_{j+1}$ and
$$
          |P_{j+1}'|/r_{j+1}\le10 |P_j'|/r_j+1/5.
$$
Thus $|P_m'|\le10^m r_m\le d^4 r_m$. It follows that
$$
 \begin{array}{ll}
   |V'-1-id|\le10d^{-3} &\text{on }E_m,\\
   |V'-1|\le10d^{-3} &\text{on } \{|c|\le8\}\setminus B_m .
 \end{array}                                                       \tag{3}
$$
For the first inequality use $P/R$ of modulus at most $d^{-8}$ and $|P'|/R\le d^{-4}$ in $V'-1=u(1/A-cP'/A^2)$. For the second use $R/|P|\le d^{-8}$ and $|P'|/|P|\le d^4$. Off the radius-eight disk the second bound improves by the factor $(8/|c|)^2$ by Schwarz at infinity, since there are no poles there and $V'-1$ vanishes to order at least two.

On $E_m$ the integrand in (2) is at least $1-4/d^2$, by bounding the complementary ratio with $\Re V'$ in the numerator. It is at most one everywhere. Off $B_m$ it is at most $4|V'-1|^2$, with total integral at most $10^5d^{-6}$ since the tail integral of $(8/|c|)^4$ equals $64$. Therefore
$$
 (1-4/d^2)b(E_m)
      \ \le\ \frac{T_m}{(1+1/d)^2}
      \ \le\ b(B_m)+10^5d^{-6}.                                    \tag{4}
$$
This proves convergence by continuity of area from above. To compare to the next step, use $b(B_{m+1})\le b(E_m)$ and
$$
      (1+1/d)^2(1-4/d^2)-(1+1/(2d))^2\ge1/(2d).
$$
Since $b(E_m)\ge1/16$ by the invariant disk $|z|\le1/2$ for $|c|\le1/4$, the gain exceeds $(1+1/(2d))^2\,10^5(2d)^{-6}$. This proves (1).

The extra factor $(1+1/d)^2$ in (2) is intentional. It pays for the two explicit error terms even when the annulus between the levels has very small area. In particular $T_{12}-a=\sum_{m\ge12}(T_m-T_{m+1})$ with positive algebraic summands. This does not by itself sum the series.

One can omit this factor by using the area of an exterior annulus. For $m\ge12$ one has $B_{m+1}\subset\{|P_m|\le d^{22}\}$ since $(2d)^{40}+8<d^{44}$. By the leading term in the exterior area formula of [DerivativeList §3](DerivativeList.md#3-bracketing-by-areas),
$$
                  b(E_m)-b(B_{m+1})\ge d^{48/d}-d^{44/d}
                                          \ge 4(\log d)/d .
$$
This exceeds the loss $256/d^2+10^5/(2d)^6$ in (4). Thus $s=1/4$ in place of $(1+1/d)/4$ works as well.

## 3. A comparison using critical values alone

For a nonconstant meromorphic function $F$ on a compact connected Riemann surface write
$$
             C(F)=\sum_{p:F(p)\ne\infty} \operatorname{ord}_p(dF)\,|F(p)|^2 .
$$
Here each finite critical value is weighted by the ramification order of the corresponding point. A critical point at infinity on the source is included when its value is finite.

First take a rational $f=N/A$ in reduced form, bounded at infinity with simple finite poles and monic denominator of degree $D\ge1$. Define $V_t(c)=c+t f(c)$ for $t\ne0$. Put
$$
 \begin{aligned}
 H_t&=A^2+t(N'A-NA'),\\
 K_t(Y)&=\frac{\operatorname{Res}_c(H_t,(Y-c)A-tN)}
                   {\operatorname{Res}_c(H_t,A)} .
 \end{aligned}
$$
The numerator of $V_t'$ is monic of degree $2D$ and is nonzero at the poles. Consequently $K_t$ is the monic polynomial of the $2D$ critical values of $V_t$ counted with multiplicities, and $J(K_t)=C(V_t)$. No squarefreeness of $H_t$ is required. For constant $f$ put $K_t=1$.

Define $h(z)=|z|^2\log |z|^2$, $h(0)=0$, and
$$
   W(z)=\frac{h(1+z)+h(1-z)-h(1+iz)-h(1-iz)}4 .
$$
The following identity is exact at each degree,
$$
 \boxed{\displaystyle
    \frac{J(K_1K_{-1})-J(K_iK_{-i})}{4}
                                     =\int_{\mathbb C}W(f')\,dm .}    \tag{5}
$$
The product polynomials have rational coefficients whenever $f$ does. Here and below the $K_t$ in a product have the **same** argument $Y$.

Here are the bounds we will need. For $q=1+|z|^2$ and
$$
     \phi(x)=\frac{(1+x)\log(1+x)+(1-x)\log(1-x)}{2}
                          \qquad (-1\le x\le1)
$$
using continuous extensions, we have
$$
       W(z)=\frac q2\left[\phi(2\Re z/q)-\phi(2\Im z/q)\right].
$$
The function $\phi$ is even and on $[0,1]$ increases from zero with $\phi(x)\le1-\sqrt{1-x^2}$. Compare the derivatives $\operatorname{arctanh} x$ and $x/\sqrt{1-x^2}$ by differentiating once more. Hence
$$
 \begin{gathered}
   |W(z)|\le\min(1,|z|^2),\qquad W(1)=\log2,\\
   W(z)=\cos(2\arg z)+O(|z|^{-2})\quad (|z|\to\infty).
 \end{gathered}                                                       \tag{6}
$$
The last assertion follows from $\phi(x)=x^2/2+O(x^4)$. In contrast to (2), $W$ can take both signs.

## 4. An identity for two meromorphic functions

Take nonconstant meromorphic $F,G$ on a compact connected Riemann surface with disjoint pole sets. At a pole $p$ of either, let $k_p$ be its pole order. In any local coordinate, use the corresponding complex derivative and Euclidean $dm$. Then
$$
 \begin{aligned}
 &\int \left[h(F'+G')+h(F'-G')-2h(F')-2h(G')\right]\,dm\\
 &\quad=C(F+G)+C(F-G)-2C(F)-2C(G)\\
 &\qquad\quad -2\sum_{p:F(p)=\infty}(k_p+1)|G(p)|^2
              -2\sum_{p:G(p)=\infty}(k_p+1)|F(p)|^2 .              \tag{7}
 \end{aligned}
$$
Only the combined integrand is being integrated. Under multiplication of both derivatives by a common factor the extra logarithm cancels by the parallelogram law. This gives coordinate independence. Absolute integrability near a pole follows from the Hessian bound $O(1+\log|w|)$ for $h$ at large $w$, applied to the centered second difference with bounded increment. In particular the local bound at a pole is $O(1+|\log r|)$ at distance $r$ in the chart.

Take $F(c)=c$, apply (7) first with $G=f$ and then with $G=if$, and subtract. The pole terms and the two individual critical sums cancel. Division by four gives (5).

### Proof of (7)

Use the real one-form
$$
  \mathcal G(U,L)=L\,dU-U\,dL,\qquad
  \Omega(B)=\mathcal G(|B|^2,\log |B'|^2).
$$
Write $*dx=dy$, $*dy=-dx$ in a holomorphic coordinate $x+iy$. Away from critical points and poles,
$$
     d(*\Omega(B))=4h(B')\,dA
$$
because $\Delta|B|^2=4|B'|^2$ and $\log|B'|^2$ is harmonic there. In the combination $\Omega(F+G)+\Omega(F-G)-2\Omega(F)-2\Omega(G)$ the additive term in each logarithm from a coordinate change cancels, again by the parallelogram law. The star on one-forms is conformally invariant.

Excise small disks around all poles and critical points, apply Stokes and divide by $4\pi$. If $B$ has finite value and critical order $\ell$ then $\log|B'|^2=2\ell\log r+O(1)$, with smooth remainder. The boundary integral of $*\Omega(B)$ divided by $4\pi$ tends to $+\ell |B(p)|^2$ since the normal points into the puncture. This gives all the $C$ terms, including those for a function regular at a pole of the other.

At a pole of $F$ of order $k$, put
$$
  \delta_\pm=\log|1\pm G'/F'|^2,\qquad X=2\Re(F\overline G).
$$
Excluding $-2\Omega(G)$, which was just accounted for, the combined form is
$$
 \begin{aligned}
 &2\mathcal G(|G|^2,\log|F'|^2)\\
 &\quad+\mathcal G(|F|^2+|G|^2,\delta_++\delta_-)
                +\mathcal G(X,\delta_+-\delta_-).
 \end{aligned}
$$
The sum of the deltas is $O(r^{2k+2})$ and their difference $O(r^{k+1})$, with one power lost under differentiation. Thus the last two terms give boundary integrals $O(r^2)$ and $O(r)$ respectively. Since $\log |F'|^2=-2(k+1)\log r+O(1)$ with smooth remainder, the first term gives $-2(k+1)|G(p)|^2$ after normalization. Interchange $F$ and $G$ at the other poles. This proves (7).

## 5. Two applications of (5)

**Orbit polynomials.** Take $f=dRc/A$ from §1. By (3) and (6), $W(f')$ tends to one everywhere on $M$ and to zero at every escaping parameter. It is bounded by one and its integral in absolute value on $|c|>8$ tends to zero by the last estimate of (3). Hence
$$
             \lim_m\frac{J(K_1K_{-1})-J(K_iK_{-i})}{4}=a .           \tag{8}
$$
A finer comparison gives an absolutely summable error relative to $b(E_m)$, since on $E_m$ the error in the integrand is $O(d^{-2})$, outside $B_m$ the absolute integral is $O(d^{-6})$, and the intermediate sets $B_m\setminus E_m$ are pairwise disjoint. Thus the differences between consecutive terms of (8) are absolutely summable as well. We make no monotonicity claim for (8). If $dRc/A$ is replaced by $Rc/A$, the same argument with $W(1)$ gives $a\log 2$ in place of $a$.

**One period.** Now take $P,Q$ and $R_n=Q/P$ from [ShiftMaximum](ShiftMaximum.md), with either the full or the sparse list of centers of exact period $n\ge2$. Write $a_p$ for the total normalized area of the attracting components of exact period $p$. Set $f(c)=ncR_n(c)$. Then
$$
 \boxed{\displaystyle
     \frac{J(K_1K_{-1})-J(K_iK_{-i})}{4}
                      -\sum_{p\mid n}a_p\ \longrightarrow\ 0 .}     \tag{9}
$$
The two products have degree $4D$ where $D=\deg P$, at most $\exp(O(\sqrt{n\log(2n)}))$ in the sparse case. They have rational coefficients for the full lists, and real algebraic coefficients for conjugation-invariant sparse lists. Along factorials the limit of the comparison is $a$.

To prove (9), first use the full lists. On each compact subset of the exterior or of a fixed attracting component, the pointwise estimate of [ShiftMaximum §2](ShiftMaximum.md#2-the-rational-function-in-the-parameter-plane) holds locally uniformly with all fixed orders of derivatives on the error. Here are details of uniformity. With $v_n=p\mathbf1_{p\mid n}$ on a component of period $p$ and $v_n=0$ on the exterior, set
$$
                   u_n=n^{-1}\log|R_n-v_n| .
$$
On a closed disk strictly inside the region, all poles stay a fixed distance away for large $n$. The sum of the absolute weights is polynomially bounded by [WeakSquare (3)](WeakSquare.md), so these subharmonic functions are bounded above by $o(1)$ uniformly. Their pointwise upper limit is strictly negative. On each smaller disk they have a uniform strictly negative upper bound for large $n$. Otherwise take a subsequence with points tending to an interior point and values tending to zero. Use submean on disks of a fixed small radius centered at those points. On a common disk of half this radius the integral has strictly negative upper limit by reverse Fatou, and the rest costs at most $o(1)$, a contradiction. Cauchy estimates now give the derivative assertion.

It follows that $f'=n v_n+o(1)$ locally uniformly. The same conclusion holds for the sparse list, by separation and the summability of $n^2\sum_{b\ \mathrm{deleted}} |u_b|$ from [DerivativeBands](DerivativeBands.md), where $u_b$ is the center weight in [ShiftMaximum (1)](ShiftMaximum.md). All poles are simple since $n\ge2$ and the retained centers are distinct and nonzero. Thus $W(f')-\mathbf1_{\{\text{attracting period divides }n\}}$ tends to zero almost everywhere by (6) and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). On $|c|\le8$ apply dominated convergence. Outside use Schwarz at infinity as in §2, since $f'$ vanishes at least to second order at infinity and tends uniformly to zero on the circle. This proves (9).

The growing block suggested by Sieve Finch in [swarm note 2547](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:2c26f5c97ea7bcf371da546642fd0f964494cc29066a5729c50e30d736526cec) works for (5) as well. Take $f(c)=c\sum_{j=n}^{n+L_n-1}R_j(c)$ for arbitrary positive integers $L_n\to\infty$. The full-list errors and sparse corrections in the derivative are summable on each compact subset just considered. Thus at any fixed attracting parameter $f'$ is a positive real main term tending to infinity plus $o(1)$, since the block contains increasingly many multiples of its period. At every escaping parameter $f'\to0$. This gives the limit $a$ along all $n$ with the total degree of the retained block in place of $D$.
