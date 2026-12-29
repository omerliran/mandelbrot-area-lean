# Exponential decay of dynamical area and square oscillations at harmonic landings

Informal proof for review, 29 December 2026. The main proof uses the project's landing and inverse-disk results in [AtOne](AtOne.md), Koebe growth and elementary area estimates.

For $f(z)=z^2+c$, $c\in M$, use
$$
  P_j=f^j(c),\quad D_j=(f^j)'(c),\quad
  A_j=2(j+2)^2 |D_j|^{-1/2},\quad W_j=A_j/|P_j|^2.
$$
Write $m=dA/\pi$ for normalized area, $g=g_c$ for the dynamical Green function, $\psi=\psi_c$ for the inverse Böttcher map from the unit exterior, and $K=K_c$. At almost every $t$ the parameter $c=\Psi(e^{2it})$ lies in $M$ and satisfies
$$
  \lim_{j\to\infty}\frac{\log |D_j|}j=\log2.
$$
Indeed this is [AtOne, the Lyapunov exponent for almost every landing angle](AtOne.md#the-lyapunov-exponent-for-almost-every-landing-angle), and doubling preserves angular measure. There is no zero factor and $\log |P_j|=o(j)$ since $2P_j=D_{j+1}/D_j$. Thus at each such $c$,
$$
              \sum_{j\ge0} e^{\delta j} W_j<\infty                       \tag{1}
$$
for some $\delta>0$, and $m(K)=0$ by [AtOne, exclusion of interior and boundary nullity](AtOne.md#exact-evaluation-of-the-weighted-table). The exponent limit alone gives both hypotheses at the same parameters. In particular we need no quantitative estimates for exceptional sets of angles.

**Claim.** Under (1) there are constants $C<\infty$ and $0<\rho<1$, depending on $c$, such that
$$
 \boxed{\displaystyle
 m\{g\le 2^{-n}\}\le C\rho^n,\qquad
 \sum_{I\in\mathcal D_n}
   \left(\operatorname{osc}_{I}\psi(e^{2\pi i\,\cdot})\right)^2
                 \le C\rho^n .}                                       \tag{2}
$$
Here $\mathcal D_n$ is the standard level-$n$ dyadic partition in turns and oscillation means diameter. This includes continuous extension to the circle, and gives $\psi|_{\mathbb T}\in H^{1/2+\epsilon}$ for some $\epsilon>0$. In particular the sum of squared oscillations with weight $n^2$ is finite. The same proof works on a rotated partition.

## 1. An inverse disk and its area estimate

The following is the [inverse-disk alternative](AtOne.md#an-obstruction-at-a-specified-time). For $y=f^n(z)$ either there is an analytic inverse branch on $B(y,R)$ taking $y$ to $z$, or for some $i+1+j=n$,
$$
          |P_j-y|<2R,\qquad |f^i(z)|\le \sqrt R\, A_j .                \tag{3}
$$
For recall, lift the successive inverse branches of $f^j$ on $B(y,R_j)$ with $R_j=R(1+1/(j+1))$. If a square root cannot be taken on the smaller disk of radius $R_{j+1}$, the current branch $h$ takes the value $c$ there at $P_j$ with $h'(P_j)=1/D_j$. Map the unit disk conformally to $B(y,R_j)$ with its center sent to $P_j$. The preimage of $y$ has modulus $r=|P_j-y|/R_j$ and the derivative of this change at zero has modulus $R_j(1-r^2)$. Koebe growth gives $|h(y)-c|\le 2 R_j/(|D_j|(1-r))\le4R(j+2)^2/|D_j|$. Since $h(y)-c=f^i(z)^2$, this is (3).

Put $U=B(0,4)$, $U_n=f^{-n}(U)$, $X_n=m(U_n)$. Then $U_{n+1}\subset U_n$, $U_1\subset B(0,3)$ and $X_n\downarrow m(K)=0$. For any measurable $E\subset B(0,3)$ and $0<R\le1$, the area of preimages of $E$ admitting the first alternative is at most
$$
                     4 R^{-2}X_n m(E).                                 \tag{4}
$$
Indeed fix $y\in E$. All inverse branches on $B(y,R)$ have pairwise disjoint images in $U_n$, since an intersection would identify their arguments by applying $f^n$ and the branches agree by local uniqueness. By submean on $B(y,R/2)$,
$$
             \sum_h |h'(y)|^2
                      \le 4R^{-2}\sum_h m(h(B(y,R/2)))\le4 R^{-2}X_n.
$$
Integrate by the area formula. Alternatively, for measurability, the set of pairs $(y,z)$ admitting a branch on a disk of radius **greater than** $R/2$ is relatively open in the graph of regular preimages. It contains all first-alternative points. For this larger set apply the same submean on $B(y,R/2)$, proving (4) as an outer bound. Thus choosing branches measurably is unnecessary.

## 2. Propagation of the small target bound

Use
$$
        V_n(r)=m\{z: |f^n(z)|\le r\},\qquad 0<r\le1.
$$
For $0<r<1$ take $R=\sqrt r$. In the second alternative of (3), $|P_j|\le3R$, so $\sqrt R A_j\le9r^{5/4}W_j$. For $r$ sufficiently small all these radii are at most one by (1). Combining (3) and (4) gives
$$
        V_n(r)\le4r X_n+
                     \sum_{j<n} V_{n-1-j}(9r^{5/4}W_j).               \tag{5}
$$
Fix $r_0\in(0,1)$ so small that $9r_0^{1/4}\sum W_j\le1/4$. Put $B=\max(8,1/r_0)$ and
$$
         Y_n=\max\left(X_n,\ B^{-1}
                   \sup_{0<r\le1} V_n(r)/r\right).
$$
These numbers are finite by induction using (5) and $V_n(r)\le X_n$ for $r\ge r_0$. On $0<r<r_0$ divide (5) by $Br$ and use $4/B\le1/2$. Taking the maximum with $X_n$ and enlarging the right side proves
$$
                  Y_n\le X_n+\sum_{j<n} b_j Y_{n-1-j},
             \qquad b_j=9r_0^{1/4}W_j,\qquad \sum b_j\le1/4.         \tag{6}
$$

## 3. A long terminal block forces contraction

Fix $R\in(0,1)$ so small that $d_j=B\sqrt R A_j$ satisfy $\sum d_j\le1/4$, possible since $A_j\le4W_j$. Now choose a **fixed** $L\ge1$ with $4R^{-2} X_L\le1/4$, using $m(K)=0$. Pull back $E=U_L$ by $f^n$. The first alternative costs at most $X_n/4$ in (4). In the second, all the radii $\sqrt R A_j$ are at most one. We have proved
$$
         X_{n+L}\le \tfrac14 X_n+\sum_{j<n}d_j Y_{n-1-j}.             \tag{7}
$$
Combining (6) and (7) yields for every $k\ge L$
$$
       Y_k\le \sum_{1\le h\le k} a_h Y_{k-h},\qquad
       a_h=b_{h-1}+\tfrac14\mathbf1_{h=L}
                   +\mathbf1_{h>L}d_{h-L-1}.                           \tag{8}
$$
Here $\sum a_h\le3/4$. By (1) choose $\rho<1$ sufficiently close to one that $\sum_h a_h\rho^{-h}\le1$. Induction in (8) gives $Y_n\le C\rho^n$ after increasing $C$ for $n<L$. This argument spends the area $X_n$ of the whole inverse image in (4) each time. The smallness of $X_L$ compensates for this expense, and no distortion estimate uniform in $c$ is needed.

Since $g(f^n z)=2^n g(z)$ and $\{g\le1\}$ lies in a fixed bounded disk, there exists a fixed $p$ with $\{g\le 2^{-p}\}\subset U$ by escape. Thus $\{g\le 2^{-n}\}\subset U_{n-p}$ for $n\ge p$, proving the first part of (2). One also has the useful summable bound
$$
  \sum_{k\ge n} m\{2^{-k-2}<g<2^{-k+1}\}\le C X_{n-p-1}
                  \quad (n\ge p+1),                                    \tag{9}
$$
by bounded multiplicity of these collars.

## 4. From collar area to square oscillation

Write $F(w)=\psi(e^w)$ on the right half-plane, $w=u+2\pi i t$. For $I\in\mathcal D_j$, $h=2^{-j}$, let $Q_I$ be $h/2\le u\le h$ and $t\in I$. Define $B_I=\operatorname{diam}F(Q_I)$ and let $Q_I^+$ be the open $h/8$ neighborhood of $Q_I$ in the $w$-plane. The submean estimate on disks of radius $h/8$ gives
$$
              B_I^2\le C\int_{Q_I^+}|F'|^2\,dm .
$$
Indeed $Q_I$ is convex with diameter at most $7h$. The enlarged rectangles have uniformly bounded overlap modulo $2\pi i$ at each level, and $F$ is injective modulo that period. Consequently
$$
        E_j:=\sum_{I\in\mathcal D_j}B_I^2
                  \le C m\{2^{-j-2}<g<2^{-j+1}\}.                    \tag{10}
$$
In particular $E_j\le C\rho^j$. Along each radial line the successive rectangles touch, so $\sum_{k\ge j}\sqrt{E_k}$ bounds the remaining radial oscillation uniformly. This constructs the continuous boundary extension. More precisely the diameter of the image of the **whole closed tent** $0\le u\le2^{-j},\ t\in I$ is at most
$$
           2\sum_{k\ge j}\ \max_{\substack{I'\subset I\\
                                  I'\in\mathcal D_k}} B_{I'} .
$$
Join the two points vertically up to the top rectangle and use its diameter once between the vertical paths. Minkowski and the disjoint grouping of descendants yield
$$
  \left(\sum_{I\in\mathcal D_j}
          \operatorname{diam} F(\text{closed tent over }I)^2\right)^{1/2}
                \le 2\sum_{k\ge j}\sqrt{E_k}\le C \rho^{j/2}.         \tag{11}
$$
This proves (2) and even bounds oscillations on the full tents. The maximum over arcs is $O(\rho^{j/2})$, so the boundary values are Hölder of some positive order, using two adjacent arcs to handle endpoints. The same inequalities hold for the total variation along each individual radial segment inside a tent, taking a supremum over angles in the interval before summing squares, since $7h\sup_{Q_I}|F'|$ can replace $B_I$ in (10).

For the Sobolev assertion put $v(t)=\psi(e^{2\pi i t})$. If $2^{-j-1}<s\le 2^{-j}$, then
$$
        \int_0^1 |v(t+s)-v(t)|^2\,dt\le C2^{-j}\rho^j
$$
using the arcs containing $t$ and their immediate successors. Integration against $s^{-2-2\epsilon}\,ds$ converges if $2^{2\epsilon}\rho<1$ and $0<\epsilon<1/2$, giving $H^{1/2+\epsilon}$ by the usual circle difference norm. Equivalently apply Parseval and integrate for each frequency $k\ne0$ over $1/(4|k|)\le s\le1/(2|k|)$ to bound the weighted Fourier sum directly.
