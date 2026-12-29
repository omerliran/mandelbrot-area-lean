# All fixed changes in the angular pairing near zero

Informal proof using [the first chamber](CuspProfile.md) and [the transition at zero](CuspWindow.md). Let $d=2^{n+1}$ and $C_n(t)$ be the interpolant of [Chords](Chords.md). Use
$$
 t=\frac{s}{d},\qquad X=\frac{s}{2\pi},\qquad
 L=\log\log d,\qquad \ell=\log 2,\quad b(w)=e^{-2\pi i w}.
$$
We use turns for $w$, with probability Lebesgue measure on the circle. For each dyadic size $m$ subdivide into $m$ cells $e$ with left, middle and right points $l,v,r$. Put $I_e=(l,v]$. Unless otherwise specified, all cell counts $m$ are powers of two.

## 1. Peaks given by finite matrices

Fix any positive integer $N$, and write $k=\nu_2(N)$. On the subspace of functions of mean zero define
$$
   P_k F=\mathcal P_0\sum_{m=1,2,\ldots,2^k}
             \sum_{e}\mathbf1_{I_e}\frac{1}{|I_e|}\int_{I_e} F ,
   \qquad \mathcal P_0 f=f-\int f ,
$$
summing over the dyadic sizes only. This is a positive self-adjoint operator of finite rank.

Uniformly for $\sigma$ in compact real intervals, at $X=N+\sigma/L$ we have
$$
 \boxed{\displaystyle
         L\frac{C_n(s/d)}s
          =\frac{4\ell}{\pi}\overline{\int b F_\sigma}+o(1),\qquad
   F_\sigma=\left(I+\frac{2\ell N}{|\sigma|}P_k\right)^{-1} b .}          \tag{1}
$$
At zero use the orthogonal projection of $b$ onto the null space of $P_k$. The limiting profile is continuous in $\sigma$ and even. All the entries are elementary. In particular, for odd $N$ the right side without the error is
$$
                    \frac{16\ell^2/\pi^3}{\ell+|\sigma|/N}.            \tag{2}
$$
Thus the poles suggested by the first-chamber formula are resolved on a different scale. Each fixed peak goes through the same values in opposite orders on its two sides. Formula (1) is a statement about the interpolant in shrinking angular intervals. No area evaluation is implied by the symmetry of a limiting curve alone.

## 2. A permutation on the fine grid

Let $X$ range over a fixed compact subinterval of $(0,\infty)$, and first assume
$$
                      \operatorname{dist}(X,\mathbb Z)>d^{-1/2}.
$$
Write $\mathcal D_m$ for the $m$-grid. Fix a dyadic $Q>4(1+\sup X)$. For each integer $1\le a<X$ let $q_a$ be the smallest dyadic integer strictly greater than $X/a$. Put
$$
  \pi_a(w)=
  \begin{cases}
      w-1/q_a,& w\in\mathcal D_{q_a},\\
      w,&\text{otherwise}.
  \end{cases}
$$
Define a permutation $\Pi$ of the $d$-grid by
$$
        \Pi(w+a/d)=\pi_a(w)+a/d,\qquad w\in\mathcal D_Q,\quad 1\le a<X,
                                                                        \tag{3}
$$
fixing the other points. For large $d$ the listed offsets are distinct modulo $1/Q$.

At size $m=2^j<d$, use base points $z\in\mathcal D_{2m}$ in turns. Their actual angles are $2\pi z+t/m$. The permutation preserves every such grid. The actual endpoint pairing becomes the original tree pairing $v\leftrightarrow r$ **after applying $\Pi$ to the base points**.

Indeed for $i<j$ the earlier sign is given by the parity of
$$
              \left\lfloor 2^{i+1}z-(2-2^{i+1}/m)X/d\right\rfloor.
$$
At $X=0+$ these are the binary digits of the index of the right-closed cell of size $m$ containing $z$, taken with the convention that an endpoint belongs to the cell on its left. At a point of $\mathcal D_{2^{i+1}}$ the bit itself remains unchanged. At a positive offset $a/d$ from such a point it switches precisely if
$$
                     2^i a < (1-2^i/m) X.
$$
Only bounded $2^i,a$ need be considered. If such an offset occurs in $\mathcal D_{2m}$ then $m\ge d/(2a)$. The distance assumption thus makes the inequality equivalent to $2^i a<X$. All modified points have $m>Q$ and stay in their base grids under (3).

For a fixed offset $a$, the eligible tests are $i=0,\ldots,\log_2(q_a)-1$. A switch in any one of them requires the anchor $w$ to be in $\mathcal D_{q_a}$. If $w=h/q_a$, the actual switches are exactly the tests for which $2^{\log_2 q_a-i-1}$ divides $h$. In the first $\log_2 q_a$ digits this flips the trailing zeros and their preceding one, or all digits for $h=0$. It subtracts one modulo $q_a$. Later digits stay unchanged. This proves the assertion by the sign pairing rule.

## 3. Separating finitely many displaced samples

Use the notation $y=X\log d$, $y^6\le M<2y^6$ and $U,J,R,\Lambda',\Delta_e H=H(v)-H(r)$ of [CuspProfile](CuspProfile.md). Replacing $\log y$ by $L$ in asymptotic estimates is harmless here. Let $Y$ be the $d$-grid samples of $(q-q_0)/(is)$ as in CuspWindow, of mean zero. Expand $Y\circ\Pi^{-1}$ by the old tree differences. Denote its part at sizes $m<M$ by $u=U\xi$ and its remaining part by $u_>$. Thus
$$
          Y=u+P+u_>\circ\Pi,\qquad P=u\circ\Pi-u.                       \tag{4}
$$
As in CuspProfile §3 write
$$
    H=(I+y\Lambda')^{-1} f,\qquad \xi=RH,\qquad f(0)=b(0),
           \qquad B=\|f\|_\infty\ge1.
$$
Here $H$ is specified up to a constant by the tree differences $m\xi_e$, and the last normalization fixes it.

By CuspProfile (2), $\|u\|_\infty\le CB/L$, $\|J\xi\|_\infty\le 2B/y$. Also
$$
               \|u_>\|_\infty\le CB y/M.                              \tag{5}
$$
In fact for $m\ge M$ the difference of the permuted values at $v,r$ is determined by the match of $q$ at the translated preimages under $\Pi$, translating in radians by $s/(dm)$. The $q_0/(is)$ difference there costs $O(1/m)$ since its factor $1-z^d$ is $1-e^{is/m}$. Translating $Y$ by the grid operator $T_{d,s/m}$ changes values by at most $Cy\|Y\|_\infty/m$ as in CuspProfile. Summing the resulting bounds on tree differences and using $\|Y\|_\infty\le\|u\|_\infty+\|u_>\|_\infty$ gives (5).

Since the shifted points of (3) are all within the first $M$-cell to the right of their anchor, the only possible nonzero values of $P$ are
$$
          P(w+a/d)=u(\pi_a(w))-u(w)+O(B/y)\qquad
                  (w\in\mathcal D_Q,\ 1\le a<X).                      \tag{6}
$$
This uses the bound on $J\xi$ and the right-closed convention. In particular $P$ vanishes on $\mathcal D_M$.

For $m<M$ set $h=s/m$, $a(h)=(e^{ih}-1)/(ih)$ and $\delta_e=\Delta_e(f-b)$. In the range $X=N+\sigma/L$ call sizes $m\mid N$ resonant. For $X$ restricted to a compact set avoiding all integers, take no resonant sizes. At all other sizes we have the equation (14) of CuspProfile with $u_>$ replaced by $u_>\circ\Pi$ and the extra term
$$
                    -is\Delta_e Q_h P,\qquad
                    Q_h=(T_{d,h}-I)/(e^{ih}-1).                       \tag{7}
$$
For nonresonant $m$, at $w\in\mathcal D_M$ we have
$$
    Q_h P(w)=\mathbf1_{\mathcal D_Q}(w)
             \sum_{1\le a<X}\frac{P(w+a/d)}{i(h-2\pi a)}
                 +O(BM/(dL)).                                        \tag{8}
$$
Indeed $Q_h$ has coefficients $1/[d(e^{i(h+2\pi j)/d}-1)]$ on the difference from the point $j$ steps to the left. Distinct anchors and evaluation points on the $M$-grid have at least $d/M$ steps between them. Formula (8) follows by expanding the remaining coefficients. The translation estimates of CuspProfile remain valid uniformly at these nonresonant sizes. For bounded $h$ separated from the nonzero multiples of $2\pi$ the same bound $C/|j|$ holds for $j\ne0$ and the large-$|j|$ expansion is unchanged.

Set
$$
              f_* = b+\sum_{m\text{ resonant}}\sum_e
                                     \delta_e\mathbf1_{I_e}.
$$
We obtain
$$
       \|f-f_*\|_\infty\le CB/L,\qquad
       |\mathcal L(f-f_*)|\le CB/L^2,                                \tag{9}
$$
where $\mathcal L$ is (6) of CuspProfile. For the terms other than (7) use CuspProfile (15) and the sum estimate in (16) there. For (7), apart from the negligible error in (8) there are at most $2Q$ affected cells per size, and their coefficients are at most $CB/L$. At sizes $m\ge Q$ only the right endpoint can be affected. For each fixed right endpoint the intervals $I_e$ of these cells are disjoint as the size varies. Thus their sup norm contribution is $O(B/L)$ as well. In the functional use $|\mathcal L(\mathbf1_{I_e})|\le C(1+\log m)/(mL)$, whose sum over these cells is $O(1/L)$. The accumulated errors from (8) satisfy both bounds.

## 4. Passing through the resonant cells

Assume $X=N+\sigma/L$. Extend $f_*$ to the circle by its step formula and put $F=\mathcal P_0 f_*$. For fixed dyadic endpoints $z_1,z_2$ the leading formula for $u$ is
$$
         L(u(z_2)-u(z_1))=-4\ell\int_{z_1}^{z_2} F+o(B).             \tag{10}
$$
To check the formula, apply (3)–(4) of CuspProfile. At any fixed grid size the effective right side divided by its amplifying factor converges to the forward cell average of $f_*$ up to $o(B)$. Indeed the data divided by $B$ lie within $O(1/L)$ of a bounded set in a fixed finite-dimensional space. The dyadic step functions there agree with their forward-cell convention except at finitely many points, whose weights tend to zero. More explicitly, the first finitely many successive left and right weights in the elimination tend to $1/2$ each. Thus the mass of any one finer subcell tends to its length relative to the cell, and a single point has vanishing weight.

The value of $H$ at every fixed dyadic point equals $\int f_*+o(B)$. For a proof divide by $B$ and take a pointwise subsequential limit. The equation gives $\Lambda H_{\rm lim}=0$ on the full dyadic set, so the limit is constant by CuspWindow §6. At the last two-point grid in the elimination the average of $H$ equals the average of the normalized effective source, since $c_2-\alpha_2=D_2$. This identifies the constant. It follows from (3) of CuspProfile that
$$
 L(u(v)-u(r))=4\ell\int_v^r F+o(B)
$$
on fixed cells. Differences along the finite tree give (10).

For a resonant $m$ write $p=N/m$, an integer. In (3) interpret $\pi_p$ as the identity if $p\ge X$. The following form of (14) of CuspProfile stays regular:
$$
              a(h)\delta_e=-m\Delta_e(u\circ\pi_p)+o(B/L).            \tag{11}
$$
Indeed multiply that equation, including (7), by $a(h)$. Its first forcing error is negligible. The coefficient of $\xi_e$ is $-m+O(1/L)$. In $W_h$ omit just the kernel index $-p$ when applying CuspProfile (10). The omitted numerator at $w$ equals $-J\xi(w)$ since the next $p$ steps stay in one cell. Its singular coefficient multiplied by $a(h)$ is bounded. Thus the full contribution of $a(h)W_h$ here is $O(B/L^2+B/y)$. The tail costs at most $CB y^2/M$ by (5). Finally the multiplier on $P$ is $-m(T_{d,h}-I)$, with $P$ zero at the base points. The single resonant coefficient in $T_{d,h}$ is $1+O(1/L)$, while the other finitely many relevant coefficients are $O(1/L)$. Using (6) gives (11).

Below $N$ the permutation has $q_p=m$ (including the identity if $m=1$), so $(v,r)$ becomes $(v,l)$. Above $N$ it has $q_p=2m$, so $(v,r)$ becomes $(l,v)$. Use (10), $La(h)=\sigma/N+o(1)$ and the side sign in (11) to conclude
$$
             \frac{|\sigma|}{N}\,\delta_e+
                     2\ell\,\frac{1}{|I_e|}\int_{I_e} F=o(B).         \tag{12}
$$
The indicators of the resonant left halves are independent modulo constants. Their tree differences recover their coefficients on the $2^{k+1}$-grid. In particular their centered Gram matrix is positive definite. The system (12) in the unknown $\delta_e$ has a uniformly bounded inverse on compact $\sigma$-intervals including zero, by multiplying the equations by $|I_e|$ and using this Gram matrix. By (9), $B\le1+\sum|\delta_e|+CB/L$, so the $o(B)$ errors are absorbed and $B=O(1)$. Equation (12) now gives $F=F_\sigma+o(1)$, also at zero by the positive definite system.

By CuspProfile (7), (9) and the present (9), the only leading term is
$$
     L\mathcal L(f)=\bar K\sum_{m\mid N}\sum_e
                 \delta_e (b(v)-b(l))+o(1)=4\ell\int b F_\sigma+o(1),
      \qquad K=\frac{2\ell}{\pi i}.
$$
Here the outer sum uses only dyadic divisors. We used $\int b^2=0$. In the first Fourier coefficient on the $d$-grid the finitely many terms of $P$ cost $O(1/(Ld))$ and the tail in (5) is negligible. Thus the conversion at the end of CuspProfile gives (1). When $N$ is odd, the one centered indicator has squared norm $1/4$ and $\int_0^{1/2}b=1/(\pi i)$. This gives (2).

### Closing the small omitted intervals

For completeness the $s$-derivative of $x_1$ on any open chamber is $O((1+\log d)^{3/2})$. To prove this, let $V$ be the paired difference matrix of Chords and $r_i=(V^{-1})_{1i}$. Then $|r_i|\le1/2$. Indeed with $\epsilon_i=\pm1$ denoting the choice of first or second endpoint, insert the weights $1+\tau\epsilon_i$ in the determinant and differentiate the identity for the weighted expectation of $U(z)=\prod(1-z/u_i)$ at $\tau=0$. Here $U(z)$ denotes the random polynomial just in this paragraph. The coefficient of $z$ in the expectation is the first component of $-V(\tau)^{-1}V_0(\tau)$, by the determinant expansion with columns $V_j(\tau)-zV_{j-1}(\tau)$. Its derivative is $-2r_i$ since $V_0(0)=0$. This is also $\mathbb E[\epsilon_i [z]U]$ because $\mathbb E U=1$. The second moment of $[z]U$ is one by [ChordMoments](ChordMoments.md), which proves the bound.

By the weighted norm of Chords we have $\sup |zq'(z)|/d\le C\sqrt{1+\log d}$ on the circle by Cauchy–Schwarz. In the differentiated matching system each row of size $m$ has angular speed $1/(dm)$, and there are $m$ rows. Multiplying by the first row of $V^{-1}$ and summing gives the asserted derivative estimate. Since $x_1$ is continuous at every change by Chords §5 this is a global Lipschitz bound. The gap of width $O(d^{-1/2})$ in $X$ thus changes (1) by $o(1)$, since $L$ times this width tends to zero even after the Lipschitz factor. This also uses the continuity of the limiting finite system.

## 5. Between peaks

There is a formula for every fixed nonintegral $X>0$. For $a<X$ a positive integer let $D_a=b\circ\pi_a-b$. Define
$$
    E_{m,a}=\frac14\sum_e
                   (b(v)-b(l))(D_a(v)-D_a(r)).
$$
Then uniformly on compact sets avoiding integers,
$$
 \boxed{\displaystyle
       L^2\frac{C_n(s/d)}s=\frac{16\ell^2}{\pi^3}
       \left(
        \frac{\pi X}{\sin(\pi X)}
        -\sum_{1\le a<X}\sum_m
                 \frac{X\,\overline{E_{m,a}}}{X/m-a}
                         \right)+o(1).}                              \tag{13}
$$
The finite and infinite coefficients have the following explicit form with $\omega_j=e^{2\pi i/j}$:
$$
 E_{m,a}=
 \begin{cases}
  (\omega_{q_a}-1)(\mathbf1_{m=1}-\mathbf1_{m=2}),& m<q_a,\\
  \omega_{2m}-\omega_m,&q_a=2,\ m\ge2,\\
  0,&q_a\ge4,\ m\ge q_a .
 \end{cases}                                                         \tag{14}
$$
Indeed away from the integers $f_*=b$ and (9) gives $B=O(1)$ and $f\to b$. For fixed $e$ the additional term (7) after multiplication by $L$ tends, up to $o(1)$, to
$$
             -K \sum_{a<X}\frac{X}{X/m-a}
                                      (D_a(v)-D_a(r))
$$
by (6), (8) and CuspProfile (5). Multiply by the limiting $L\mathcal L(\mathbf1_{I_e})=\bar K(b(v)-b(l))+o(1)$ from CuspProfile (9). The sums pass to the limit by the summability used for (9) above. The other terms give the unchanged trigonometric coefficient by CuspProfile §4. This proves (13). To check (14), $D_a=(\omega_{q_a}-1)b$ on the $q_a$-grid and is zero elsewhere. If $m<q_a$ all the endpoints are in this grid. For $m\ge q_a$ only right endpoints can contribute, and $b(v)-b(l)=(\omega_{2m}-\omega_m)b(r)$. Now sum $b(r)^2$ over the $q_a$-grid.

There is still an infinite, absolutely convergent dyadic sum in (13) when $q_a=2$. In contrast each of the peak values in (1) has a finite formula. Both results concern fixed indices as the depth grows.
