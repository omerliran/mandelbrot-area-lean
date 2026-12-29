# A closed profile on the first chamber

Informal proof. Use the notation of [the center and the cusp](CuspWindow.md). This note determines a coefficient in the angular behavior of the finite interpolation. In particular the fine-scale result of that note changes by an explicit trigonometric factor when the scaling parameter is held fixed.

For every compact subinterval of $0<s<2\pi$, as $d=2^{n+1}\to\infty$ we have uniformly
$$
 \boxed{\displaystyle
       (\log\log d)^2\, \frac{C_n(s/d)}s
          \longrightarrow
          \frac{16(\log 2)^2}{\pi^3}\frac{s}{2\sin(s/2)} .}            \tag{1}
$$
The first seam after zero has $s\to2\pi$. Formula (1) is not asserted at that seam. It is local in the angle and does not sum the global area.

Recall $m$ runs over powers of two, and at each size we take the $m$ cells $e$ of the $m$-grid in turns, with left, middle and right points $l,v,r$ and $I_e=(l,v]$. Write
$$
 b(v)=e^{-2\pi i v},\qquad \Delta_e H=H(v)-H(r),\quad
 U\xi=\sum_e \xi_e(\mathbf1_{I_e}-1/(2m)),\quad
 J\xi(w)=U\xi(w-)-U\xi(w+).
$$
The first-chamber pairing (3) of CuspWindow holds up to every $s<2\pi$, since $(2^j-1)t<\pi$ at $j\le n$. Thus (9) there holds. We use
$$
          y=\frac{s\log d}{2\pi},\qquad L=\log y,\qquad
          y^6\le M<2y^6
$$
with $M$ dyadic and $d$ sufficiently large. In particular $M$ divides $d$ and $L\sim\log\log d$. Constants may depend on the compact subinterval for $s$.

## 1. An estimate for arbitrary right sides

On the $M$-grid use $(RH)_e=\Delta_e H/m$ for $m<M$ and zero above. By finite telescoping
$$
    \Lambda'=JR=\sum_{2\le k\le M}G_k/k+G_M/M,\qquad
    G_k H(u)=
      \begin{cases} H(u)-H(u+1/k),&u\in\mathcal D_k,\\
                     0,&u\notin\mathcal D_k.
      \end{cases}
$$
The extra term comes from stopping at the last rank. For grid data $f$ let
$$
      H=(I+y\Lambda')^{-1} f,\quad \xi=RH,\quad B=\|f\|_\infty .
$$
As in CuspWindow §4 the inverse is a contraction. In particular
$\|J\xi\|_\infty\le 2B/y$. We have the stronger estimate
$$
      |\xi_e|\le\frac{CB}{m(1+\log^+(y/m))}.                          \tag{2}
$$
Here $\log^+ u=\max(0,\log u)$.

Indeed the elimination in CuspWindow §7 starts this time with $c_M=1+2y/M,\ \alpha_M=2y/M$. At size $k$ we have $c_k=1+2y/k$, $p_k=\alpha_k/c_k$, $D_k=c_k(1-p_k)$ and the same recursion (11) there. The effective source is $D_k f_k$. At each $u$ of the $k$-grid, the value of $f_k$ is a convex combination of data in $[u,u+1/k)$. One step replaces $f_k(u)$ by $(f_k(u)+p_k f_k(u+1/k))/(1+p_k)$ at the retained point. Thus the equation at an odd vertex of the $2m$-grid is
$$
       c_{2m}(H(v)-H(r))=D_{2m}(f_{2m}(v)-H(r)).                      \tag{3}
$$
The ratio $D_k/c_k$ is at most $C/(1+\log^+(y/k))$, and for each fixed $k$,
$$
                     L D_k/c_k\longrightarrow 2\log 2 .              \tag{4}
$$
To see this, use the last recurrence of CuspWindow §7 for $Z_k=c_k/D_k$ with $u=y/k$, $Z(u/2)$ replaced by $Z_{2k}$. The starting value when $1\le u<2$ lies in $[1,5]$, and the proof there is uniform for all starting values in this interval. For $u\le1$ just use $D_k/c_k\le1$. This proves (2) and (4).

Suppose $\|f-b\|_\infty\to0$. For fixed $k$, $f_k(u)$ tends to the average of $b$ on $[u,u+1/k)$. For a proof cut the convex combinations off at a fixed finer grid. The first finitely many factors have $p_j\to1$ by (4), and all further displacements stay within a cell of that finer grid. Use uniform continuity of $b$ and then let the finer grid increase. Also $H(r)\to0$ at each fixed dyadic point by the argument in CuspWindow §6 applied first to $b$, since the finite rows converge in the sum of absolute differences and the shift by $1/2$ is preserved. The contraction handles $f-b$.

Consequently (3) gives
$$
         L\xi_e\longrightarrow K(b(v)-b(r)),\qquad
                     K=\frac{2\log2}{\pi i}.                         \tag{5}
$$
It follows that $L U\xi\to K b$ uniformly. In fact the coefficients in (5) are the exact tree differences of $K b$. Summed through any fixed grid they give its right-closed step approximation by (7) of CuspWindow, with mean zero. Uniform summability follows from (2) and
$$
                 \frac{L}{1+\log^+(y/m)}\le 1+\log m .
$$

For use with a second source define the linear functional
$$
  \mathcal L(f)=b^{\mathsf T}\Lambda'(I+y\Lambda')^{-1} f
                =\sum_{m<M}\sum_e(b(v)-b(l))\xi_e ,                  \tag{6}
$$
where the inner sum is over cells at that $m$. For $f=b$,
$$
                      L^2\mathcal L(b)\longrightarrow 4|K|^2.         \tag{7}
$$
Indeed (12) and (14) of CuspWindow hold with the changed initial conditions, $p_m$ taken from the finite recursion and the product stopped at $M$. Now (4) gives (7) with the same uniform product bound.

For a step $\mathbf1_{I_e}$ the transpose equation gives
$$
 \mathcal L(\mathbf1_{I_e})=\frac{T(v)-T(l)}{m},\qquad
          T=(I+y(\Lambda')^{\mathsf T})^{-1}b.                         \tag{8}
$$
Indeed in the sum of $(\Lambda')^{\mathsf T}T$ on $(l,v]$, sizes below $2m$ contribute nothing. Each size from $2m$ on telescopes to $T(v)-T(l)$ times its weight. These weights including the final extra weight sum to $1/m$. Since $T(u)=\overline{H_b(-u)}$ with $H_b=(I+y\Lambda')^{-1}b$, reflection in (2) and (5) shows
$$
   L|\mathcal L(\mathbf1_{I_e})|\le C(1+\log m)/m,\qquad
   L\mathcal L(\mathbf1_{I_e})\longrightarrow\bar K(b(v)-b(l)).        \tag{9}
$$

## 2. A translation estimate on the grid

Write $u=U\xi$ with $\xi$ from §1 and arbitrary $f$. On the $d$-grid define
$$
     W_h u=\frac{(T_{d,h}-I)u}{e^{ih}-1}
                      -\frac{\log d}{2\pi i}J\xi,\qquad h=s/m,
$$
where we only need values on the $M$-grid, and $T_{d,h}$ denotes the frequency $0,\ldots,d-1$ translation of CuspWindow. For $m<M$ we claim
$$
 L|\Delta_e W_h u|
    \le CB\left(\frac{(1+\log m)^2}{m}+
                                \frac{L\log M}{y}\right).             \tag{10}
$$
If $f\to b$ uniformly, at each fixed cell we also have
$$
              L\Delta_e W_h u= K\Delta_e b+o(1).                     \tag{11}
$$

First observe that the oscillation of $Lu$ on an arc of length $\rho$, $1/M\le\rho\le1/2$, is at most
$$
              CB\big(\rho(1+|\log\rho|)+L/y\big).                    \tag{12}
$$
Indeed keep only the cells of sizes $m'<P$ in $U$ with $1/\rho\le P<2/\rho$, $P$ dyadic, $P\le M$. This leaves a function with at most three jumps in the arc. By (2) the omitted tail in $Lu$ is at most $CB(1+\log P)/P$ in supremum norm, since the half-cells at each size are disjoint. At each possible jump of the retained function, the jump of the original function has size at most $2BL/y$. This proves (12).

At an $M$-grid point $w$ the translation quotient acts by summing
$$
     \frac{u(w-a/d)-u(w)}{d(e^{i(h+2\pi a)/d}-1)}
       \quad (-d/2<a\le d/2,\ a\ne0).
$$
For $|a|<d/M$ the numerator is zero on the left of $w$ and $-J\xi(w)$ on the right. The sum over these indices, after subtracting the jump term of $W_h$, is bounded by $C(1+\log M)|J\xi(w)|$. Indeed the coefficient is $1/(2\pi i a)+O(1/a^2+1/d)$ uniformly since $s$ stays away from $2\pi$. The remaining coefficients have size at most $C/|a|$. In the difference between $w=v$ and $w=r$ apply (12) twice, with the smaller of $|a|/d$ and $1/(2m)$. Summing over dyadic ranges of $|a|/d$ gives (10). For (11) the part $|a|/d\le\epsilon$ after multiplying by $L$ costs at most $C(\epsilon(1+|\log\epsilon|)+ L\log M/y)$. Outside that range use $Lu\to K b$ uniformly. On $b$ the translation quotient acts by the multiplier $(e^{ih(1-1/d)}-1)/(e^{ih}-1)$, tending to one. The discarded part for $b$ costs $O(\epsilon)$ by smoothness. Send $\epsilon$ to zero.

## 3. Inserting the actual interpolation equations

Use $\xi$ from now on for the part $m<M$ of the actual solution (9) of CuspWindow, with $u=U\xi$. Let $u_>$ denote the contribution from $M\le m<d$. There is some $f$ as in §1 producing precisely this $\xi$, since the differences $m\xi_e$ specify $H$ up to a constant on the tree. Choose the constant so $f(0)=b(0)$, hence $B\ge1$.

The unretained part satisfies
$$
              \|u_>\|_\infty\le CB\, y/M .                            \tag{13}
$$
Indeed $(T_{d,h}-I)$ is bounded by $C|h|\log d$ in supremum norm for these small $h$. Thus (9) there bounds the largest tree difference at size $m\ge M$ by $C(1+y(\|u\|_\infty+\|u_>\|_\infty))/m$. Sum over dyadic $m\ge M$, use $\|u\|_\infty\le CB$ and absorb the term in $\|u_>\|_\infty$.

For a retained cell write $a(h)=(e^{ih}-1)/(ih)$. Multiply (9) of CuspWindow by $m/a(h)$ and use the definition of $W_h$. Since $\Delta_e f=m\xi_e+y\Delta_e J\xi$, this gives exactly
$$
 \begin{aligned}
  \delta_e:=\Delta_e(f-b)
      &=(e^{-ih/d}-1)\Delta_e b-m(a(h)^{-1}-1)\xi_e\\
      &\quad-is\Delta_e W_h u-
                     is\Delta_e\frac{(T_{d,h}-I)u_>}{e^{ih}-1}.       \tag{14}
 \end{aligned}
$$
The coefficient $m(a(h)^{-1}-1)$ is uniformly bounded here. The last term is $O(B y^2/M)$ by (13) and the quotient kernel bound. By (2) and (10),
$$
        L|\delta_e|\le CB\left(\frac{(1+\log m)^2}{m}+
                                  \frac{L\log M}{y}\right).           \tag{15}
$$
The sum of the maxima over the dyadic sizes is $O(B)$ on this scale. Hence $\|f-b\|_\infty\le CB/L$ by following the tree from zero. This proves $B\le2$ for large $d$, so all the fixed-cell limits of §§1–2 apply.

## 4. The signed coefficient

Put $F(h)=ih e^{ih}/(e^{ih}-1)-1$. By (5), (11) and (14), at every fixed cell,
$$
   L\delta_e=-m F(s/m)\,K(b(v)-b(r))+o(1).
$$
On the $M$-grid $f-b=\sum_e\delta_e\mathbf1_{I_e}$, since the value at zero is zero. Thus (9), (15) give
$$
 \begin{aligned}
 L^2\mathcal L(f)
    &=4|K|^2-|K|^2\sum_m m F(s/m)
              \sum_e (b(v)-b(r))(b(v)-b(l))+o(1).
 \end{aligned}                                                       \tag{16}
$$
Indeed after the $m$ cells are summed, the majorant from those two bounds has summable part $C(1+\log m)^3/m$ and the remaining part sums to $O(L(\log M)^3/y)$. All errors are uniform on the specified range. By rotation, the inner sum vanishes for $m>2$. It equals $4$ for $m=1$ and $-4$ for $m=2$. Hence
$$
      L^2\mathcal L(f)=4|K|^2\left(1-F(s)+2F(s/2)\right)+o(1)
                       =4|K|^2\frac{s}{2\sin(s/2)}+o(1).
$$
The imaginary terms cancel since $F(h)=(h/2)\cot(h/2)-1+ih/2$.

Finally the first discrete Fourier coefficient of $u$ on the $d$-grid equals
$$
             -\frac{\mathcal L(f)}{d(e^{2\pi i/d}-1)}
$$
by summing the geometric series on $(l,v]$. The contribution of $u_>$ is $o(1/L^2)$ by (13). Multiplying by $is$ gives the coefficient $x_1$ up to this negligible error, since $q_0$ has no first power for $d>2$. Now $C_n=-2\bar x_1$ gives (1).
