# Recovering the area from one prime period or one exterior frequency

Informal proof, December 29, 2026. Use $dm=dA/\pi$, $x_j(c)=f_c^j(0)$, $f_c(z)=z^2+c$ and the exterior maps
$$
 \Phi=\Psi^{-1},\qquad
 \Psi(u)=\sum_{j\ge-1} b_j u^{-j},\qquad b_{-1}=1,\quad b_0=-1/2 .
$$
Let $F_i$ be the monic Faber polynomial, the polynomial part of $\Phi^i$ at infinity. The area theorem gives $\sum_{j\ge1}j b_j^2\le1$. We use no rate in this inequality.

We construct a rational function $R$ from Taylor expansions at the centers of periods at most $n$. Its poles are at those centers only. Write
$$
 s=n!,\qquad D=2^{s-1},\qquad L=\left\lfloor D/\sqrt s\right\rfloor,
 \qquad R(\Psi(u))=\sum_{\ell\ge1}r_\ell u^{-\ell}.
$$
Then, writing $\mathcal H_d$ for the union of attracting components of exact period $d$,
$$
 \boxed{\displaystyle
    \frac{D}{s}\sum_{j=-1}^L b_j r_{D+j}
         =\sum_{d=1}^n m(\mathcal H_d)+O(s^{-1/4+o(1)}).}           \tag{1}
$$
The input is rational at each finite step. All $r$ in the sum use just one block starting at $D-1$. Its length divided by $D$ tends to zero. There is no need for a Laurent series beyond that block. The estimate controls the included components. It does not estimate the area at omitted periods.

By the [exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean) the limit in (1) is $a=m(M)$. We do not know the finite closed form of this limit. One high frequency with polynomially many center data in the orbit length suffices for the recovery. The high frequency still has to be paired with a reflected exterior value. In §7 we test the central coefficient and the effect of removing the reflection. Sections 8 and 9 eliminate the exterior coefficients altogether, using a mixed sum over centers of one prime period.

## 1. Data at a center

For a single component $V$ of period $d\le n$ write $a_V$ for its center and $c=g(w)$ for its inverse multiplier. We use the [multiplier collar](PeriodTrace.md#2-all-the-weak-multipliers-together). There are absolute $R_0>1,C$ such that $g$ is analytic through $|w|\le R_0$ and
$$
 |g'(w)|\le C |g'(0)|,\qquad |g'(0)|^2\le m(V).
$$
Only univalence in the open unit disk is needed. Let $\beta(w)$ be the marked attracting point approached by $x_{\ell d}(g(w))$. Put
$$
 \kappa(w)=\lim_{\ell\to\infty}
       \frac{x_{\ell d}(g(w))-\beta(w)}{w^\ell},
 \qquad Q(w)=\frac{w g'(w)}{\kappa(w)},\qquad
 J=n^2,\qquad P=[Q]_{\le J}.
$$
Brackets truncate the Taylor series through the indicated degree. With $m=s/d$ an integer, set
$$
 R_V(c)=\operatorname{Res}_{w=0}
       \frac{w^{-m} P(w)g'(w)}{c-g(w)}\,dw,
 \qquad R(c)=\sum_{d\le n}\sum_{V:\operatorname{per} V=d} d\,R_V(c).
                                                                    \tag{2}
$$
Thus $R_V$ is proper with only one pole, of order at most $m$ at $a_V$. None of the defining coefficients require measuring a component. Near a center solve $f_c^d(\beta)=\beta$ with $\beta(a_V)=0$ and invert the multiplier. The coefficients are in $\mathbb Q(a_V)$. The multiplier has a simple zero since $\partial_c\beta|_{a_V}=x_d'(a_V)\ne0$ in the parameter coordinate and the other orbit points are nonzero. Here $x_d'\equiv1\bmod 2$ and the center is integral.

Indeed put $e_\ell=x_{\ell d}-\beta$ in the multiplier coordinate. We have $e_{\ell+1}=w e_\ell+O(e_\ell^2)$ and $e_\ell=O(w^{\ell+1})$. Thus the difference of the normalized errors at consecutive indices is $O(w^{\ell+1})$. At zero write the first return as $x_d+A z^2+O(z^4)$ with $A\ne0$ there, so $e_1=-w\beta/2+O(w^4)$ and $\kappa$ has a simple zero. Taking $\ell=J+2$ suffices to compute $P$. The analytic justification of the limit follows below. Full sets of exact-period centers are stable under field automorphisms, as are these prescriptions starting from each center. Hence $R$ has rational coefficients.

The rational entries in (1) can also be computed as
$$
 r_i=\frac1i \sum_{d\le n}\sum_{V:\operatorname{per} V=d}
           d\,[w^{m-1}]\,P(w)(F_i(g(w)))'.                          \tag{3}
$$
Indeed change variables from $u$ to $c=\Psi(u)$ in the coefficient integral of $R(\Psi(u))$. The polynomial part of $\Phi^{i-1}\Phi'$ is $F_i'/i$. Apply (2) and the large-circle Cauchy formula. For $-1\le j\le L$ the block uses
$$
                 F_{D+j}=[x_s\Phi^j]_+
$$
since $x_s=\Phi^D+O(c^{1-D})$ by the quadratic escape product. All these computations use finite Laurent expansions.

## 2. A uniform bound on the normalization

We claim that throughout $0<|w|<1$,
$$
           C^{-d}|w|(1-|w|)\le|\kappa(w)|\le 4.                   \tag{4}
$$
We include the argument to keep track of the period dependence.

For $w\ne0$ the return $f_c^d$ acts on the immediate basin of $\beta$ as a proper holomorphic map of degree two with unique critical point zero. Indeed the immediate basins in this cycle are simply connected (by the maximum principle applied to the returned iterates on a Jordan curve), and the maps to the next ones are proper by complete invariance of the basin union. Some basin contains a critical point, since otherwise the return would be a disk automorphism with an attracting interior fixed point. The only critical point of $f_c$ is zero, so it lies in this marked basin and all other steps are unbranched.

Let $\psi(0)=\beta,\ \psi'(0)=1$ be the inverse Koenigs germ satisfying $f_c^d(\psi(t))=\psi(wt)$. Extend it univalently in the basin to its largest centered disk. This disk has radius at most four by boundedness and Cauchy. Continuation works by lifting $\psi(wt)$ under the proper degree-two map on a larger disk as long as the critical value has not been reached. The lift agrees with the old one by uniqueness and is injective by composition. There is no earlier hit of the critical value, since its only preimage is the critical point, which is excluded by the differentiated equation. Thus at a point $\kappa$ on the limiting circle $\psi(w\kappa)=f_c^d(0)$. It follows that $x_{\ell d}=\psi(w^\ell\kappa)$ for $\ell\ge1$. This identifies $\kappa$ with the limit in §1. Uniform Taylor bounds at the origin of the rescaled disk give
$$
               x_{\ell d}=\beta+\kappa w^\ell+O(|w|^{2\ell})
                         \qquad (|w|^\ell\le1/2),                  \tag{5}
$$
with absolute constant. Convergence is locally uniform even through $w=0$, using the removable quotients from §1, so $\kappa$ is holomorphic.

For the lower bound write $B(z)=f_c^d(\beta+z)-\beta$. On $|z|\le C^{-d}$ one has $|B(z)-wz|\le C^d |z|^2$ after increasing $C$. Indeed on $|z|\le6^{-d}$ the first $d$ images stay within one of the cycle by the quadratic difference formula. Apply Cauchy on a smaller disk. For $|z|\le \epsilon C^{-d}|w|(1-|w|)$ and small absolute $\epsilon$, iteration yields
$$
 |B^j(z)|\le 2|w|^j|z|,\qquad
 \left|\lim_j w^{-j}B^j(z)-z\right|\le 4\epsilon |z|.
$$
For the induction sum the successive differences after division by $w^j$, bounded by $4C^d|w|^{j-1}|z|^2$ at step $j$ to $j+1$. The limit is the normalized direct Koenigs map there. By Rouché it has an analytic univalent inverse on the disk of half this radius, lying in the marked basin. This proves (4).

Consequently, uniformly in the component,
$$
 |[w^j]Q|\le C^d(j+1),\qquad
 \sup_{|w|\le1}|P|\le C^d(J+1)^2.                                  \tag{6}
$$
Use the circle $1-1/(j+2)$ in (4) and the derivative bound of the chart. In what follows $s^{o(1)}$ allows powers of $\log s$ and factors $C^n$ or fixed powers of $n$, since $\log(n!)\sim n\log n$.

## 3. Bounds for the rational functions

Set $r_m=1-1/m$ and $V_m=g(\{|w|<r_m\})$. We have
$$
 \sup_{\mathbb C\setminus V_m}|R_V|\le s^{o(1)},\qquad
 \int_{\mathbb C\setminus V_m}|R_V'|^2\,dm\le m\,s^{o(1)}.          \tag{7}
$$
To prove the first bound, integrate (2) on $|w|=1-2/m$. No other pole is enclosed. The factor $w^{-m}$ is bounded, so by (6) it suffices to integrate $|g'/(g-c)|$ on this circle.

Normalize the charts by subtracting the center and dividing by $g'(0)$, doing the same to $c$. The resulting family has compact closure on slightly enlarged unit disks and derivative one at zero. For unbounded normalized targets the logarithmic derivative is uniformly bounded. For bounded targets it is the sum of a uniformly bounded function on the unit disk and a uniformly bounded number of terms $1/(w-\xi)$, where the $\xi$ are zeros of the chart minus target, counted with multiplicity in a slightly larger disk. Indeed if no such uniform constants existed, pass to a convergent subsequence of normalized charts and targets. The limit difference is nonconstant. Choose an enlarged circle without zeros of the limit. On its interior the number of zeros stabilizes, and subtracting those simple fractions gives holomorphic functions bounded on the enlarged circle and hence inside it. All these $\xi$ have $|\xi|\ge r_m$. Each fraction therefore costs $O(\log m)$ by integration on $|w|=1-2/m$. This proves the first bound. The second follows by change of variables since a rational function with a single pole of order at most $m$ has valence at most $m$.

Also $R_V(g(w))-w^{-m}P(w)$ is holomorphic throughout the multiplier disk. Indeed (2) is exactly the principal part of $w^{-m}P(w)$ in the parameter coordinate. The difference is bounded by $s^{o(1)}$ on $|w|\le r_m$ by (6), (7) and the maximum principle.

We will also use, on any fixed bounded parameter disk $K$,
$$
            \int_{K\setminus V_m}|R_V'|\,dm\le s^{o(1)} .
$$
Indeed differentiate the same contour integral. For $|w|=1-2/m$, Koebe quarter on the disk of radius $1/m$ around $w$ and the lower distortion estimate give
$$
 \operatorname{dist}(g(w),\mathbb C\setminus V_m)
          \ge |g'(w)|/(4m)\ge c_0 |g'(0)|/m^2
$$
with absolute $c_0>0$. The inner integral of $|c-g(w)|^{-2}$ over $K\setminus V_m$ is therefore at most $C_K\log(C_K m^2/|g'(0)|)$. This is multiplied by $|g'(w)|\le C|g'(0)|$. Since $0<|g'(0)|\le2$, the product is $O_K(\log m)$ even for very small components. The remaining factors are bounded by (6) and our contour choice.

## 4. A bounded function producing one exterior wave

Let $\omega_D$ be the complex measure defined on continuous tests by
$$
 \int h(c)\,d\omega_D(c)=
    \frac1{2\pi}\int_0^{2\pi}h(\Psi(e^{i\theta}))e^{iD\theta}\,d\theta,
$$
using radial limits almost everywhere. With $X=x_s$, $W=\Phi^D$, put
$$
 B(c)=\begin{cases}
      W-1/\overline W-X,& c\notin M,\\
      -X,& c\in M .
 \end{cases}
$$
We have the exact identity
$$
             |B|\le4,\qquad \bar\partial\partial B\,dm=D\,d\omega_D
                                                                    \tag{8}
$$
in distributions with $\partial=\partial_c,\ \bar\partial=\partial_{\bar c}$. Indeed $W-X$ vanishes at infinity and has boundary limsup of its modulus at most three since $|X|\le2$ on $M$ and $|\Phi|\to1$. Apply the maximum principle. To verify the derivative identity, work first over $|\Phi|>r>1$, replacing $1/\overline W$ by $r^{2D}/\overline W$ and setting the function to $-X$ elsewhere. Its values agree across the level. Its $\partial$ derivative is therefore $-X'$ plus $W'$ on the exterior of the level, the reflected term contributing zero. A second derivative by $\bar\partial$ gives the positively oriented measure $dW/(2\pi i)$ on that level by Green's formula. Let $r\downarrow1$ at fixed $D$. The functions converge locally in $L^1$ and the measures converge on continuous compactly supported tests by bounded convergence. This proves (8).

For any fixed smooth compactly supported $h$, (8) and §3 imply
$$
 D\int h R_V\,d\omega_D
     =\frac1{2\pi i}\oint_{\partial V_m} h(c)R_V(c)X'(c)\,dc
          +O_h(s^{o(1)}).                                        \tag{9}
$$
The contour in this formula is positive. Apply Green's formula outside $V_m$. The inner orientation and the sign of $-X'$ cancel. The remaining area integral is $-\int\partial B\, R_V\bar\partial h\,dm$. Integrate by parts again. The new boundary term is $O_h(s^{o(1)})$ by boundedness of $B$, (7) and the uniform length bound from the chart derivative. The new area terms cost at most a constant times the supremum in (7) plus the integral of $|R_V'|$ estimated at the end of §3. One may use the regular levels in the proof of (8) throughout and then pass to the limit, since they do not meet $\overline V_m$.

## 5. The selected component

Take $h(c)=\bar c$ on a neighborhood of $M$ and cut it off smoothly farther out. We now prove
$$
         \frac Dm\int \bar c R_V\,d\omega_D=m(V)+O(s^{-1+o(1)}).
                                                                    \tag{10}
$$
On $|w|=r_m$ replace $\bar c$ by $g^\sharp(r_m^2/w)$ where $g^\sharp(t)=\overline{g(\bar t)}$. Choose a fixed $r_0$ with $1/R_0<r_0<1$. The difference $R_V(g(w))-w^{-m}P(w)$ from §3 contributes $O(s^{o(1)})$ in (9). Indeed move its contour to $r_0$ and use Cauchy for $X\circ g$ bounded by two on the unit disk. Thus we need the integral
$$
 \frac{1}{2\pi i m}\oint_{|w|=r_m}
       w^{-m}P(w)g^\sharp(r_m^2/w)(X\circ g)'(w)\,dw.               \tag{11}
$$

The part with $\beta'$ in place of $(X\circ g)'$ costs $O(s^{-1+o(1)})$ by (6) and the following length bound
$$
          \int_{|w|=r}|\beta'(w)|\,|dw|\le C^d,\quad 0<r<1 .
$$
Indeed eliminating $c$ in $f_c^d(z)=z$, $(f_c^d)'(z)=w$ gives a nonzero polynomial relation $A(w,\beta(w))=0$ of bidegrees at most $H=C_1^d$. The first equation has finitely many $c$ for fixed $z$, and the degree bound follows from the size and entry degrees of the resultant. Let $A^\sharp$ conjugate the coefficients. Then
$$
              \operatorname{Res}_z
          \big(A(w,z),w^H A^\sharp(r^2/w,2u-z)\big)
$$
is a nonzero polynomial in $w,u$ of degree at most $2H^2$ in $w$. For generic $w$ only finitely many sums of roots are possible. On $|w|=r$ this resultant vanishes at $u=\Re\beta(w)$. Thus apart from finitely many levels $u$ the real part attains each level at most $2H^2$ times. Integrating the crossing counts over $[-2,2]$ bounds its total variation. Apply the same argument to $-i\beta$ for the imaginary part, proving the length bound.

For the difference move the contour to $r_0$ and use (5). There uniformly
$$
 \frac{w^{-m}}m (X\circ g-\beta)'(w)
        =\frac{\kappa(w)}{w}+O(1/m).
$$
For example differentiate the bounded holomorphic quotient of the error in (5) on a slightly larger fixed disk and apply Cauchy. Replace $P$ by $Q$ at $r_0$, at a cost $O(C^d(J+1)r_0^J)$ by (6). Since $J=n^2$ this is smaller than any inverse power of $s$. Also $g^\sharp(r_m^2/w)=g^\sharp(1/w)+O(1/m)$ there. The remaining integral is
$$
 \frac1{2\pi i}\oint_{|w|=r_0}g^\sharp(1/w)g'(w)\,dw
   =\frac1{2\pi i}\oint_{|w|=1}\overline{g(w)}\,g'(w)\,dw=m(V).
$$
The last equality follows by disk orthogonality and change of variables in the univalent chart. This proves (10).

## 6. Keeping a shrinking fraction of the degree

There are at most $2^n$ selected components by counting centers. Using $1/m=d/s$ and summing (10) gives
$$
       \frac Ds \int\bar c R\,d\omega_D
           =\sum_{d\le n}m(\mathcal H_d)+O(s^{-1+o(1)}).
$$
The integral is exactly $\sum_{j\ge-1}b_j r_{D+j}$ by Parseval. Indeed the boundary function $\overline\Psi$ has frequencies $j\ge-1$ with these real coefficients, and $R\circ\Psi$ has strictly negative frequencies. Both functions have bounded boundary values at fixed $n$. By conformal invariance of the Dirichlet integral and (7),
$$
             \sum_{\ell\ge1}\ell|r_\ell|^2
              =\int_{\mathbb C\setminus M}|R'(c)|^2\,dm(c)
              \le s^{1+o(1)}.
$$
For the last inequality use the triangle inequality for the square root and $n2^n=s^{o(1)}$. Hence
$$
 \frac Ds\sum_{j>L}|b_j r_{D+j}|
       \le\frac Ds \left(\frac{s^{1+o(1)}}{L(D+L)}\right)^{1/2}.
$$
This gives (1). One could equally use $\lfloor D/s^\gamma\rfloor$ for any fixed $0<\gamma<1$, with error $O(s^{-(1-\gamma)/2+o(1)})$.

## 7. Two tests

For every fixed polynomial $p$ the same computation gives
$$
               \frac Ds\int p(c) R(c)\,d\omega_D(c)=O_p(s^{-1+o(1)}).
$$
In (11) the factor $g^\sharp(r_m^2/w)$ becomes $p(g(w))$ and the limiting contour vanishes by analyticity. Thus $(D/s)r_D$ tends to zero, and replacing $\bar c$ by $c$ also gives zero. In the latter test the coefficients use $r_{D-j}$, so the high-index estimate of §6 does not apply to its low end.

This cancellation is specific in its construction. For a disk of radius $b$ the inverse exterior map is $bu$. No normalized quadratic return data are then given. If one merely matched an angular cutoff against a disk of that radius, the reflected coordinate would supply just the first negative mode scaled by $b$. Here the agreement of $x_s$ with the monic Faber polynomial at $D$ gives the bounded primitive (8), and the same $x_s$ has the interior expansion (5) on every selected component. Using these two properties together is what supplies the normalization. Neither the vanishing central term nor the contour integral of a holomorphic test would pin down the area of a disk.

A finite expression for the limit of the mixed sum in (1) remains open. In particular we have not shown that the terms with a fixed finite collection of nonzero offsets give the limit.


## 8. One equation in the parameter, with no exterior coefficients

There is another version in which the exterior data disappear. Keep the same $s,X,m,g,\beta$ and put
$$
       T=x_{s+1}=X^2+c,\qquad \gamma=\beta^2+g,\qquad
       Q_0=Q\,\gamma/g .
$$
Use $Q_0$ instead of $Q$ in §1, writing $P_0,R_{0,V},R_*=\sum dR_{0,V}$ for the resulting objects. The ratio at $g=0$ is removable. All coefficients of $R_*$ are again rational. Then
$$
 \boxed{\displaystyle
 \frac{1}{2s}\sum_{\substack{T(c)=0\\c\ne0}}
            X(c)\,\bar c\, R_*(c)
       =\sum_{d\le n}m(\mathcal H_d)+O(s^{-1+o(1)}).}             \tag{12}
$$
A root in this sum is a center of a period dividing $s+1$ and greater than $n$. Indeed every $d\le n$ divides $s$. There are no common roots with the denominators in (12). Replacing $\bar c$ by any fixed polynomial gives only $O(s^{-1+o(1)})$.

The proof uses the [critical orbit minimum bound](OrbitMinimum.md), inequality (1) there, in addition to the earlier inputs. We give the details because both the factor $1/2$ and the changed input are necessary.

### 8.1. A rational differential

Consider
$$
  L_0(c)=\frac{X}2\frac{T'}T-X'=\frac{X/2-cX'}{T}.
$$
All roots of $T$ are simple by reduction modulo two. At zero $L_0$ is regular, and at every other root it has residue $X/2$. For either local branch $u^2=-c$ put
$$
        b=\frac12\log\left|\frac{X-u}{X+u}\right|^2,\qquad
        B_0=u b,\qquad L_0=\partial B_0-u'b .
$$
The two products are single valued, and the last equality follows by differentiating the log ratio. It holds in distributions as well. The logarithmic singularities give locally integrable first derivatives with vanishing small-circle boundary terms. Near zero $X/u=O(\sqrt{|c|})$, so $b=O(\sqrt{|c|})$. These estimates are uniform there, since all $x_j$ are bounded by $2|c|$ when $|c|\le1/4$.

For the circle of integration in §3, the bounds on $P$ carry over to $P_0$. For $d>1$, $|g|\ge 1/4$ throughout the disk since smaller parameters belong to the main component. In period one $g=w(2-w)/4$ and $\gamma=\beta=w/2$. In both cases $\gamma/g$ is bounded. We also have
$$
      |\gamma(w)|\ge 4^{-d}|w|,\qquad
      \left|\log\frac{T(g(w))}{\gamma(w)}\right|\le Cd
                         \quad (|w|\le r_m).                      \tag{13}
$$
The first assertion follows from the product for the multiplier with one of the cycle points equal to $\gamma$. For the second, $T(g)$ and $\gamma$ are nonzero in the unit disk apart from a common simple zero at zero in period one. This follows for $T(g)$ by the period argument in (12). The ratio is one to order at least $m+1$ since $X(g)-\beta=O(w^{m+1})$.
Normalize its logarithm $\ell$ to vanish at zero. Its real part is at most $Cd$ by the lower bound on $|\gamma|$, first on $1/2\le |w|<1$ and hence in the disk. Apply Schwarz to $\ell/(2Cd-\ell)$, which has a zero of order at least $m$. Its modulus is at most $r_m^m\le e^{-1}$ on $|w|\le r_m$. This proves (13).

On any fixed bounded test disk $K$,
$$
           |B_0|+|u'b|\le C_K(1+\log^+(1/|T|)).
$$
Use the estimate at zero and the identity $(X-u)(X+u)=T$ away from zero, noting that $b$ is bounded for $|X|\ge 2|u|$. In particular $|B_0|\le C d$ on $\partial V_m$ by (13). If we discard the part of $\log^+(1/|T|)$ above $C'\log s$ for sufficiently large $C'$, the discarded part has $L^2(K)$ norm $O(s^{-2})$ by the exponential tail in [OrbitMinimum](OrbitMinimum.md). Outside $|c|\le2$ the orbit grows and this logarithm vanishes.

Thus for the same $h$ as in (9), Green's formula with $L_0$ gives
$$
 \frac12\sum_{T(c)=0,\ c\ne0} X(c)h(c)R_{0,V}(c)
      =-\frac{1}{2\pi i}\oint_{\partial V_m} h R_{0,V}L_0\,dc
              + O_h(s^{o(1)}).                                   \tag{14}
$$
Indeed apply the formula outside $V_m$, then integrate by parts in the term containing $\partial B_0\,R_{0,V}\bar\partial h$ as in §4. For the remaining products of $|B_0|$ and $|R_{0,V}'|$ use the $L^1$ estimate of §3 for the bounded truncation and (7) with Cauchy–Schwarz for the discarded part. The new boundary term and the undifferentiated terms have the same error bound.

### 8.2. The active coefficient

Set $Z=X\circ g$ and for any marked function $y$ write
$$
         U(y)=\frac{g y'-y g'/2}{y^2+g}.
$$
Thus $-L_0(g)g'=U(Z)$. Both $U(Z)$ and $U(\beta)$ are analytic in the open unit disk, with the common center singularity removable in period one. On the fixed circle $r_0$ both are bounded by $C^d$, by (13) and Cauchy. For $h=\bar c$ near $M$, replace $R_{0,V}(g)$ in (14) by $w^{-m}P_0$ as in §5, moving the regular error to $r_0$. The part of the remaining contour involving $U(\beta)$ is $O(s^{o(1)})$ already on $r_m$, by (13) and the length bound on $\beta$ in §5.

On $r_0$, (5) and (13) give
$$
    \frac{w^{-m}}m\big(U(Z)-U(\beta)\big)
        =\frac{g}{\gamma}\frac{\kappa}w+O(C^d/m).
$$
Indeed the only term of order $m w^m$ comes from differentiating $w^m$ in the numerator. The changes in the other factors cost $O(C^d r_0^m)$ before scaling. Multiplication by $Q_0$ now gives the same leading integrand $g'$ as in (11). Replacing $P_0$ by $Q_0$ and reflecting $g$ at the unit circle have exactly the previous error bounds. Summing with $d/s=1/m$ proves (12). Using a polynomial in place of the conjugate gives zero in the leading contour as before.

### 8.3. A finite identity for checking the signs and powers

For every polynomial $p$ of degree less than $D$, one has exactly
$$
 \frac12\sum_{T(c)=0,\ c\ne0} X(c)p(c)R_{0,V}(c)
   =[w^{m-1}]P_0(w)p(g(w)) U(\beta)(w).                            \tag{15}
$$
Indeed $L_0=O(c^{-D})$ at infinity. By the residue theorem the left side is minus the residue of $p R_{0,V} L_0$ at the selected center. In the chart this gives (15) with $U(Z)$, since $U(Z)$ is regular there. But $U(Z)-U(\beta)=O(w^m)$ at zero by $Z-\beta=O(w^{m+1})$. In period one the numerator difference is $O(w^{m+1})$ and the denominator difference is $O(w^{m+2})$, so this holds even after the division.

The [exact check](check_one_frequency.py) works over the algebras of the centers of periods one, two and three with $s=6$. It compares both ways to compute (3) at all indices from 31 through 45, checks the principal parts for two cutoffs, then uses Newton sums at the nonzero roots of $x_7$ to check (15) for $p(c)=1,c,\ldots,c^5$. These are checks of finite algebra. They do not test any limiting argument.

## 9. Every sufficiently large prime works

In fact no divisibility rule is needed for (1) or (12). Let $s$ tend to infinity through arbitrary positive integers. Choose $n\to\infty$ with $n=o(\log s)$, for example the integer square root of the number of binary digits of $s$. Let $J$ be the square of that number of digits. In each component set
$$
 m=\lceil s/d\rceil,\qquad \ell=md-s,\qquad
 \xi=f_{g(w)}^{d-\ell}(\beta),\quad \mu=(f_{g(w)}^\ell)'(\xi),
 \quad \gamma=f_{g(w)}(\xi).
$$
The prime on the iterate is a spatial derivative. Use the original $Q=w g'/\kappa$, where $\kappa$ still comes from full returns to $\beta$. In (2) replace the input to the Taylor truncation by
$$
             Q\,\mu \quad\text{for (1)},\qquad
             Q\,\mu\,\gamma/g\quad\text{for (12)} .
$$
Retain the factors $d$ in $R,R_*$. In (12) take all roots of $x_{s+1}$ **except centers of periods at most $n$**. With these changes both statements hold with the displayed errors. In particular if $p=s+1$ is prime, we get
$$
 \boxed{\displaystyle
       a=\lim_{\substack{p\to\infty\\p\ {\rm prime}}}
       \frac{1}{2(p-1)}
          \sum_{\operatorname{per}_c(0)=p} \bar c\,x_{p-1}(c) R_*(c).}  \tag{16}
$$
Here the limit uses a single prime period at each step, while the rational weights use data at much smaller periods.

Here are the modifications to the proof. We have $|\mu|\le4^d$ and
$$
       (f_{g(w)}^{d-\ell})'(\beta)=w/\mu,\qquad
       |1/\mu|\le4^d .
$$
Indeed the left side is bounded by $4^d$, vanishes at zero, and equals the full multiplier divided by the complementary product off zero. Apply Schwarz. Thus the new data satisfy the same bounds as in §§2–3. They are computed by the same field operations. For $\ell=0$ we have $\xi=\beta$, $\mu=1$. For $\ell>0$, apply $f_{g(w)}^{d-\ell}$ to (5) at return $m-1$. This gives
$$
       Z=\xi+(\kappa/\mu)w^m+O(C^d |w|^{2m})
$$
uniformly on each fixed smaller disk for large $s$, with a removable quotient in the remainder.
Indeed the error in (5) can be taken to be $O(|\kappa|\,|w|^{2m-2})$ here. This follows from the quadratic remainder bound at the origin for the normalized univalent function $(\psi(\kappa z)-\beta)/\kappa$, by Koebe distortion. Since $|\kappa|\le4|w|$, the linear term multiplies this error by $O(4^d|w|)$. The nonlinear remainder costs $O(C^d|w|^{2m})$ by the orbit disk estimate of §2, valid because the input displacement is $O(|w|^m)$ and $d\le n=o(\log s)$. In particular $Z-\xi=O(w^{m+1})$ at zero for large $m$. The length bound for $\xi$ follows from exactly the same polynomial relation as for $\beta$.

When $d\mid s+1$, both $T(g)$ and $\gamma$ have a simple zero at the selected center. Otherwise neither vanishes on the disk. In the first case simplicity follows by $T'\equiv1\bmod 2$ at algebraic integers and the product for the multiplier. Thus $\log(T(g)/\gamma)$ is still regular with a zero of order at least $m$, since $T(g)-\gamma=O(w^{m+1})$. The proof of (13) applies. The two functions $U(Z),U(\xi)$ can now have a pole at zero, which does not affect the contour moves between $r_0$ and $r_m$. In (14) for a given $V$ omit its center when it is a root. Its residue lies inside the excised disk. At the cost of $s^{o(1)}$ before scaling one can omit every other selected center that is a root as well, using (7) and $2^n=s^{o(1)}$.

Finally in both leading integrands we acquire the factor $1/\mu$, canceled by the new input. The difference between weighting a component by $1/m$ and by $d/s$ contributes a relative change of at most $d/s$ to the main term since $md=s+\ell$. All other estimates used only $m=s^{1+o(1)}$, $n=o(\log s)$ and the faster than polynomial decay of $C^n(J+1)r_0^J$. This proves the stated extensions.

## 10. Polynomials of growing degree

Consider now $p=s+1$ prime. For every polynomial $H$ of degree below $D=2^{p-2}$,
$$
 \left|\frac1{2s}\sum_{\operatorname{per}_c(0)=p}
      X(c)H(c)R_*(c)\right|
     \le s^{-1+o(1)}\sup_{c\in\bigcup_{d\le n}\mathcal H_d}|H(c)| .  \tag{17}
$$
This estimate is uniform even in the coefficients of the polynomial. Indeed no selected $d>1$ divides $s+1$. Hence (15) applies with $U(\xi)$ and the new $P_0$. The bound in (17) follows by estimating the coefficient on $|w|=r_m$ with (13) and the length bound for $\xi$, and summing. In particular matching the conjugate values on the prime centers by such polynomials, even just in this single weighted sum up to an $o(1)$ error after scaling, requires supremum at least $s^{1-o(1)}$ on the selected components, since $a>0$.

For completeness, if $d>1$ divides a composite $s+1$ the single-component version of (15) must take account of a shared center. Omit just that center and zero from the root sum. Its value before division by $s$ and with factor $1/2$ is
$$
       [w^m]\big(w^m R_{0,V}(g)\big) H(g)\, w U(\xi) .
$$
Indeed $P_0(0)=0$ because $\gamma=\beta$ for this choice of $d,s$. Thus $R_{0,V}(g)=O(w^{1-m})$, while $U(Z)-U(\xi)=O(w^{m-1})$ since both denominators have a simple zero.
So the difference contributes no residue even though $U(\xi)$ can have a pole. This explains why the constant term of $R_{0,V}(g)$ matters here. The checker includes this case, with partial returns at $s=7,8$.

The two recoveries (1) and (16) come from the same interior coefficient. Neither gives a second equation for $a$ in known constants. Evaluating the mixed sum in (16) without already knowing the component areas is the outstanding step.
