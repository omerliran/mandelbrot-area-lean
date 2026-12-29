# Summing a growing number of changes in the pairing

Informal mathematics. We use [Chords](Chords.md), [CuspProfile](CuspProfile.md) and [CuspPeaks](CuspPeaks.md). There is a joint limit in which a growing range of changes in the endpoint pairing affects the answer. The limiting equation has a positive operator on the circle. Its first signed Fourier coefficient reduces to two levels of a scalar recursion.

Use $d=2^{n+1}$, $\ell=\log2$, $L=\log\log d$, $s=2\pi X$ and $t=s/d$. Grid points $w$ are in turns with probability measure, and $b(w)=e^{-2\pi i w}$. All size indices $m,q$ below are powers of two. For each $m$ take $m$ cells $e$ on the circle with endpoints $l,r$ and midpoint $v$. Use right-closed intervals $I_e=(l,v]$. Define
$$
          A f=\sum_m\sum_e\mathbf1_{I_e}\int_{I_e} f,\qquad
          \mathcal P_0 f=f-\int f .                                   \tag{1}
$$
This series converges in operator norm both in $L^2$ and in the supremum norm. The norm for one size is at most $1/(2m)$. In $L^2$ it is positive self-adjoint and compact.

## 1. Result

Assume $X\to\infty$ and
$$
 \rho_d=\frac{8\ell X\log X}{L}\longrightarrow\rho\in[0,\infty),\qquad
 D(X)=\sum_{m\le2X}\frac{(1+\log m)^4}{\operatorname{dist}(X,m\mathbb Z)}
                                      =o(\log X).                     \tag{2}
$$
Then with the inverse taken on the space of mean-zero functions,
$$
 \boxed{\displaystyle
       \frac{L}{8\ell X} C_n(2\pi X/d)
          \longrightarrow
            \overline{\Gamma(\rho)},\qquad
       \Gamma(\rho)=\int b (I+\rho\mathcal P_0 A)^{-1} b .}             \tag{3}
$$
The integral is bilinear. Both factors involve $b$, without conjugation inside. The limiting function obeys
$$
      \boxed{\displaystyle
       \lim_{\rho\downarrow0}\frac{\Gamma(\rho)}{\rho}
                   =\frac{1+i}{\pi^2},\qquad
       \lim_{\rho\to\infty}\rho\Gamma(\rho)=4(1-i).}                    \tag{4}
$$
The large-$\rho$ assertion is made **after** (3). The estimate (3) does not evaluate the area. In fact for $\rho>0$ it describes the limit of $(\log X) C_n(2\pi X/d)$ by $\rho\overline{\Gamma(\rho)}$ while the landing values at the same angles approach the cusp $1/4$ by [continuity](Connectivity.md). This comparison uses the continuous extension of the normalized exterior map. The interpolation calculation itself needs no such extension.

The second assumption of (2) holds on $X=2^j/3$ since $X/m$ is at distance $1/3$ from integers for $m\le 2X$. It also holds in probability on $[T,2T]$ as $T\to\infty$. Indeed for any $0<p<1$ the mean $p$th power of $\operatorname{dist}(X,m\mathbb Z)^{-1}$ on this interval is $O_p(m^{-p})$ for $m\le4T$ by integration over full periods and at most two end pieces. Subadditivity of the $p$th power gives a uniform bound on the $p$th moment of $D(X)$. In particular for sequences with $8\ell T\log T/L$ bounded, the difference between the normalized observation in (3) and $\overline{\Gamma(\rho_d)}$ tends to zero in probability on those intervals. This follows by compactness of the range of $\rho_d$, (3) on $D(X)\le\sqrt{\log X}$ and continuity of the resolvent.

## 2. Estimates uniform in the number of changes

Use the tree and the notation of CuspPeaks §§2–3. Here $y=X\log d$ and $y^6\le M<2y^6$ is dyadic. We have $\log y\sim L$, $X=O(L)$, $D(X)=O(\log X)$ and $\operatorname{dist}(X,\mathbb Z)\gg1/\log X$. Take the dyadic $Q$ between $8X$ and $16X$. The permutation (3) there still applies. In the threshold test one needs $2^i a\le X$ and $m\ge d/(2a)$, so the displacement of the threshold is at most $2X^2/d$, less than the distance to an integer. The other operations use only $QX\ll d$ and $Q\ll M$. We retain
$$
 \begin{gathered}
   Y=u+P+u_>\circ\Pi,\quad H=(I+y\Lambda')^{-1} f,\quad
   \xi=RH,\quad u=U\xi,\quad f(0)=b(0),\quad B=\|f\|_\infty,\\
   \delta_e=f(v)-f(r)-b(v)+b(r),\qquad
   \mathcal L(f)=b^{\mathsf T}\Lambda'(I+y\Lambda')^{-1} f.
 \end{gathered}
$$
Here $B$ refers to grid values. Extend $f$ to the circle by $b+\sum_{m<M}\sum_e\delta_e\mathbf1_{I_e}$. Its supremum norm differs from $B$ by at most $2\pi/M$.

As before $\|u_>\|_\infty\le CBy/M$ since $s/m$ is small for $m\ge M$. By CuspProfile (2), (9), (12),
$$
 \begin{aligned}
       L|\xi_e|+L|\mathcal L(\mathbf1_{I_e})| B
             &\le C B (1+\log m)/m,\\
       L\,\operatorname{osc}_{J}u
             &\le CB\left(|J|(1+|\log |J||)+L/y\right)
                       \quad(1/M\le |J|\le1/2).
 \end{aligned}                                                       \tag{5}
$$
For any array of cell errors $g_e$, measure its effect by the sum
$$
 \left\|\sum_{m<M}\sum_e g_e\mathbf1_{I_e}\right\|_\infty+
                 L\sum_{m<M}\sum_e |g_e\mathcal L(\mathbf1_{I_e})| .  \tag{6}
$$
This is bounded by $C\sum_{m<M}(1+\log m)\max_{e}|g_e|$ by (5). Terms costing $o(B)$ in (6) can be discarded in the compactness argument below.

Write $h=s/m$ and $\Delta_e H=H(v)-H(r)$. The equation for the retained cells is
$$
 \boxed{\displaystyle
       \delta_e=-X \sum_{1\le a<X}
         \frac{\Delta_e(u\circ\pi_a-u)}{X/m-a}+g_e,}                  \tag{7}
$$
where $g_e$ has cost $o(B)$ in (6). We justify the uniformity as follows.

Put $E_m=1/\operatorname{dist}(X/m,\mathbb Z)$ for $m\le2X$ and zero otherwise. In (14) of CuspProfile the coefficient $m|a(h)^{-1}-1|$ is at most $C X(1+E_m)$, using $a(h)=(e^{ih}-1)/(ih)$. Thus its contribution by (5) costs
$$
                     O(B X (1+D(X))/L)=o(B).
$$
For the translation term there the bound is
$$
   |\Delta_e W_h u|
        \le CB\left(\frac{(1+\log m)^2}{mL}
                     +\frac{\log M+E_m}{y}\right).                  \tag{8}
$$
Indeed for the kernel indices $|j|\ge d/M$ use exactly the oscillation argument in CuspProfile §2, since $h=O(X)\ll d/M$. For the other nonzero indices the differences at a grid point are zero or minus a single jump of size $\le2B/y$.
The right-side coefficient sum differs from the unshifted harmonic sum by $O(\log(2+X)+E_m)$, by isolating the nearest index and summing up to $2+2X$ absolutely, then using the $O(X/j^2+1/d)$ differences farther out. This proves (8) after the prescribed jump subtraction. Since $\max E_m\le 2X D(X)$, (8) multiplied by $s$ costs $o(B)$ in (6).

The tail $u_>\circ\Pi$ costs at most $C X(\log d+2X D(X))By/M$ per cell by the same absolute kernel bound. The phase correction in the forcing costs at most $C X/d$ per cell. The extra term (7) of CuspPeaks gives the main term in (7) here. To see the error uniformly, at most $Q X$ points of $P$ are nonzero. Those not shifted from the evaluation point have coefficients $O(M/d)$ in the quotient kernel. At the evaluation point itself replace each coefficient by $1/(i(h-2\pi a))$ with error $O(1/d)$ and use (6) of CuspPeaks for its numerator with error $O(B/y)$. These errors, multiplied by $s$, cost at most
$$
             CB X^3(M/d+(1+D(X))/y)
$$
per cell, using the bound on $E_m$. Even after multiplication by $O((\log M)^2)$ all the last errors are $o(B)$. This proves (7).

## 3. Only two grid sizes for each range of offsets

Group $a$ in (7) according to $q=q_a$. For each $2\le q\le 2X$ these are the integers
$$
                  X/q<a<2X/q .
$$
The upper endpoint is excluded since $X$ is not an integer. Write $P_q u$ for the difference $u(w-1/q)-u(w)$ at $w\in\mathcal D_q$, zero elsewhere. Its supremum is at most $CB(1+\log q)/(qL)$ by (5). Thus $\Delta_e(u\circ\pi_a-u)=\Delta_e P_q u$ in this group.

For $m\le q/4$ the absolute sum of $(X/m-a)^{-1}$ over the group is at most $C m/q$, since $q\le 2X$. For $m\ge2q$ it is at most $C$. In this latter case only the right endpoint of a cell can lie in $\mathcal D_q$. For all $m\ge2q$ together the affected $I_e$ are disjoint for a fixed right endpoint and stay in its preceding $q$-grid cell. Their indicator sum is thus bounded by one. For the functional part of (6) there are at most $q$ affected cells per size and
$$
              \sum_{m\ge2q} q(1+\log m)/m\le C(1+\log q).
$$
Together with the estimate for $m\le q/4$, these bounds show that all sizes other than $q/2,q$ cost at most $CB X(1+\log q)^2/(qL)$ in (6). Summing over $q$ gives $o(B)$.

For the remaining sizes, ordinary harmonic sums give
$$
 \sum_{X/q<a<2X/q} \frac1{X/m-a}
   =\begin{cases}
         \log X+O(1+\log q+E_m),&m=q/2,\\
        -\log X+O(1+\log q+E_m),&m=q .
     \end{cases}                                                     \tag{9}
$$
This follows by isolating the term nearest the indicated endpoint and using $\log(X/q)$ for the rest, with bounded error. This estimate includes a possible empty interval near $q=2X$. The errors cost in total $O(B X(1+D(X))/L)=o(B)$, since $q$ and $m$ are comparable.

We may include the leading terms in (9) also for $q>2X$ up to $2M$ when $m<M$. By (5) their cost is at most
$$
      CB\frac{X\log X}{L}\sum_{m>X}\frac{(1+\log m)^2}m=o(B).
$$
For $m=1$ use $P_1 u=0$. The two remaining differences now combine exactly:
$$
    \Delta_e(P_{2m}u-P_m u)=2(u(l)-u(v)).
$$
Thus we have proved
$$
     \boxed{\displaystyle
      \delta_e=-2X\log X\,(u(l)-u(v))+\epsilon_e,\qquad
      \text{cost of }\epsilon\text{ in (6)}=o(B).}                    \tag{10}
$$
This step uses the actual dyadic permutation. Replacing the modified pairs by the original tree throughout would omit the entire displayed main term.

## 4. Convergence of the source and the first coefficient

The cost in (6) of the main term of (10) restricted to $m>P$ is at most
$$
         CB\sum_{m>P}\frac{(1+\log m)^2}m+o(B).
$$
Indeed use (5), including the jump term $O(B/y)$ whose contribution is at most $CB X\log X(\log M)^2/y=o(B)$. Consequently the functions $f/B$ are precompact in uniform norm along the sequence, as they are uniformly approximable by bounded data on finitely many cells together with $b/B$. Take a subsequence with $f/B\to g$, $1/B\to c\ge0$. Then $\|g\|_\infty=1$.

As in CuspPeaks (10), at fixed dyadic points we obtain
$$
          (L/B)(u(l)-u(v))\longrightarrow
                               4\ell\int_{I_e}\mathcal P_0 g.
$$
The proof applies first to step data on a fixed grid and continuous functions, then to their uniform limits, since the normalized effective sources and the resolvents are contractions. It follows from (10) with its tail estimate that
$$
                  g=c b-\rho A\mathcal P_0 g .
$$
If $c=0$, take the inner product of this equation with $\mathcal P_0 g$. Positivity forces $\mathcal P_0 g=0$ in $L^2$ and the displayed equation gives $g=0$ everywhere. This is impossible. Hence $B$ stays bounded. By uniqueness the centered source converges uniformly to the representative $F=(I+\rho\mathcal P_0 A)^{-1}b$ obtained from this equation.

Now $L\mathcal L(f)\to 4\ell\int b F$. Indeed the $b$ contribution vanishes by CuspProfile (7), each fixed-cell coefficient $L\mathcal L(\mathbf1_{I_e})$ tends to $4\ell\int_{I_e} b$ by (9) there, and (6), (10) justify the sum. In (4) of CuspPeaks, $P$ contributes to the first grid Fourier coefficient by at most $CBQX/(Ld)$ and the tail by at most $CBy/M$. From the final Fourier conversion in CuspProfile we conclude
$$
               \frac{L}{s} C_n(s/d)\longrightarrow
                        \frac{4\ell}{\pi}\overline{\int b F}.
$$
This is (3).

## 5. Two levels of the scalar calculation

Let $R_u=(I+u A)^{-1}$ for $u\ge0$ on all of $L^2$. For this calculation write $\langle f,g\rangle=\int f g$ without conjugation. Define
$$
 \begin{aligned}
     g(u)&=\langle 1,R_u1\rangle,\qquad h(u)=u g(u),\\
     M_u(f)&=\langle 1,R_u f\rangle/g(u),\\
     V_u(f)&=\langle f,R_u f\rangle-g(u)M_u(f)^2 .
 \end{aligned}
$$
Then $\Gamma(\rho)=V_\rho(b)$, by subtracting the unique constant multiple of $R_\rho1$ from $R_\rho b$ to obtain a function of mean zero.

Use $f_0(w)=f(w/2)$, $f_1(w)=f((1+w)/2)$. On the two halves, $I+2uA$ is the direct sum of $I+uA+u\langle1,\cdot\rangle1$ on the left and $I+uA$ on the right. Applying the rank-one inverse formula to the first block gives
$$
 \begin{aligned}
     h(2u)&=h(u)+\frac{h(u)}{1+h(u)},\\
     M_{2u}(f)&=\frac{M_u(f_0)+(1+h(u))M_u(f_1)}{2+h(u)},\\
     V_{2u}(f)&=\tfrac12(V_u(f_0)+V_u(f_1))
          +\frac{g(u)}{2(2+h(u))}\big(M_u(f_0)-M_u(f_1)\big)^2 .
 \end{aligned}                                                       \tag{11}
$$
For example the two weights before normalization in the second line are $g(u)/(2(1+h(u)))$ and $g(u)/2$. The rank-one change has no effect on the centered quadratic form within its own half. The product of the two weights divided by their sum multiplies the squared difference in the last line.

Write $e_\omega(w)=e^{-i\omega w}$. Since $(e_\omega)_1=e^{-i\omega/2}(e_\omega)_0$, the coefficient on the lower $V$ after one step is $(1+e^{-i\omega})/2$. Starting at $\omega=2\pi$ this is one, and at the next step it is zero. For $u=\rho/4$ we find
$$
 \begin{aligned}
   V_{4u}(b)
        &=\frac{i g(u)}{2+h(u)} M_u(e_{\pi/2})^2+
                       \frac{2g(2u)}{2+h(2u)} M_{2u}(e_\pi)^2 .
 \end{aligned}
$$
Using the first two equations of (11) and simplifying gives
$$
        \boxed{\displaystyle
            \Gamma(\rho)=
           (i-1)\frac{g(u)h(u)}{2+4h(u)+h(u)^2}M_u(e_{\pi/2})^2 .}     \tag{12}
$$
Thus only two levels of the centered calculation remain. For finite positive $\rho$ the two scalar inputs on the right still have an infinite recursion.

At zero, $g(u)\to1$ and $M_u(e_{\pi/2})\to 2(1-i)/\pi$. At infinity, $h(u)\to\infty$ by the first equation of (11), since $h$ is positive for $u>0$ and bounded below on $[1,2]$. Also $M_u(e_{\pi/2})\to-i$. Indeed iteration of the second line gives a probability law with binary digits having probability $1/(2+h(u/2^j))$ of zero at the $j$th place, $j\ge1$. This identity for continuous $f$ follows by iterating until the subcell oscillation is small and the remaining parameter $u/2^j$ is near zero, where the normalized means are bounded functionals. For any fixed number of digits the probability all are one tends to one. Thus the means tend to evaluation at the right endpoint. Substitution in (12) proves (4).

The limiting process is local to a cusp. The large-$\rho$ limit in (4) is a closed coefficient in this calculation and does not give the normalized area of the Mandelbrot set.

The [exact checks](check_cusp.py) test the permutation and both scalar eliminations on finite grids. They do not test the asymptotic estimates.
