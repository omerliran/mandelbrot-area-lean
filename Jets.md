# A fixed scalar kernel and a rational inertia sequence

Informal proof, 28 December 2026. Use $P_0(z)=z$, $P_{j+1}=P_j^2+z$ and $a=|M|/\pi$. Define
$$
  l_j=2^{2^j},\quad d_j=2^j l_j,\qquad
  q_j(z)=\left(\frac{P_j(z)}{2^{3+2^{\lfloor7j/8\rfloor}}}\right)^{l_j}.
$$
Then $\deg q_j=d_j$, $\operatorname{ord}_0 q_j=l_j$ and $q_0(z)=z^2/256$. For integers $t\to\infty$ take $m=t^2$. Form the real symmetric matrix of coefficients
$$
 C_{rs}(t)=[z^r w^s]\,
    e^{t z w}\left(1-\sum_{j\ge0}q_j(z)q_j(w)\right),\qquad
               0\le r,s\le m .
$$
Although there are infinitely many polynomials in the displayed kernel, only $l_j\le m$ enter the matrix. All entries are rational, using only the displayed exponent series through order $m$. The limit is
$$
             \boxed{\displaystyle a=\lim_{t\to\infty}\frac{n_+(C(t))}{t}}            \tag{1}
$$
with $n_+$ the number of strictly positive eigenvalues, including multiplicity. One may equally take any fixed power $m=\lceil t^{1+\epsilon}\rceil$, $\epsilon>0$, or $m=\lceil t\exp((\log t)^{3/4})\rceil$. The same fixed series of polynomials is used throughout, with only the Gaussian parameter and the order of the section changing.

The argument uses a growth estimate for the exterior Green function of a connected full compact set and no boundary nullity. The large powers in $q_j$ ensure that the matrix entries are exactly finite, with polynomially bounded bit lengths in $m$. The damping keeps all components visible when testing by Taylor coefficients at a single point.

## 1. A polynomial graph

Use Gaussian analytic space with orthonormal basis $(t^k/k!)^{1/2}z^k$, or equivalently entire functions square integrable with respect to $t e^{-t|z|^2}dm(z)$, $dm=dA/\pi$. Put $L=t^{-1}\partial_z$ and $k_c(z)=e^{t c z-t|c|^2/2}$. Then $\|k_c\|=1$, $Lk_c=ck_c$, and
$$
        t\int |k_c\rangle\langle k_c|\,dm(c)=I
$$
weakly, by the Gaussian monomial integral. We use inner products conjugate linear on the left.

Take the graph in an orthogonal direct sum of copies of this space,
$$
  \mathcal G=\{(f,(q_j(L)f)_{j\ge0}):\deg f\le m\}.
$$
Let $Q$ be the upper-left block of the orthogonal projection onto $\mathcal G$. It is zero off the degree-$m$ space and on that space equals $(I+\sum q_j(L)^*q_j(L))^{-1}$, taking the adjoints in the finite section. The positive index of $C$ is exactly the number of eigenvalues of $Q$ above $1/2$. Indeed, for
$f(z)=\sum_{k=0}^m x_k t^k z^k/k!$, the form of $C$ on $x$ is
$$
           \|f\|^2-\sum_j\|q_j(L) f\|^2 .
$$
To check it, $L$ shifts the $x$ coordinates to the left. The contribution at each $k$ to the form is
$t^k/k!$ times $|x_k|^2-\sum_j|\sum_r [z^r]q_j\, x_{k+r}|^2$.

We will prove
$$
 \|Q k_c-\mu(c)k_c\|\to0,\qquad
 \mu(c)=\frac1{1+\sum_j|q_j(c)|^2},                                \tag{2}
$$
using the value zero when the series diverges. On $M$ we have
$|q_j(c)|\le8^{-l_j}$, hence $\mu(c)>2/3$. For every exterior $c$ we have $\mu(c)=0$ by $\log|P_j(c)|=2^jG_M(c)+o(1)$ and $2^{-j}\cdot 2^{\lfloor7j/8\rfloor}\to0$.

## 2. Reaching every point of the filled set

Let $c\in M$. The key step is
$$
       \operatorname{dist}\big((k_c,(q_j(c) k_c)_j),\mathcal G\big)
                              \longrightarrow0.                    \tag{3}
$$
To prove it take any unit vector $(g,(g_j)_j)$ perpendicular to the graph. Write $u(z)=e^{t|z|^2/2} k_z$, an analytic vector, and use the scalar functions
$$
 F(z)=\langle g,u(z)\rangle+\sum_j q_j(z)\langle g_j,u(z)\rangle,\qquad
 F_m(z)=\langle g,u(z)\rangle+\sum_{d_j\le m} q_j(z)\langle g_j,u(z)\rangle .
$$
On the closed disk $|z|\le1/4$ every orbit is bounded by $1/2$ from the first step. The series converges uniformly there. Its Taylor coefficients through degree $m$ are zero. Indeed the coefficient of $z^k$ in the vector $(u(z),(q_j(z)u(z))_j)$ is exactly the graph vector for the monomial $t^k w^k/k!$ in the space variable $w$. Hence $|F(z)|\le C e^{Ct} 2^{-m}$ on $|z|\le1/8$.

Put $h=\gamma(\log m)^{-1/8}$ for a sufficiently small constant $\gamma>0$. By the escape estimates,
$$
  |P_j(z)|\le C_0 e^{2^j G_M(z)}\qquad (|z|\le3).
$$
This follows directly by telescoping the escape rate. Thus for large $j$, with absolute $b>0$,
$$
 |q_j(z)|\le
     \exp\left(d_j G_M(z)-b\,d_j(\log d_j)^{-1/8}\right).
$$
In particular uniformly on $M$ the omitted terms in $F-F_m$ are bounded in total by $C e^{Ct-b' m(\log m)^{-1/8}}$ for some $b'>0$. On $G_M(z)\le h$ the retained sum is bounded by $C e^{Ct}$, by taking $\gamma<b/2$. The small sublevel is contained in $|z|\le3$ for large $m$. In the disk $|z|\le1/8$ it follows that
$$
     |F_m(z)|\le C e^{Ct-b''m(\log m)^{-1/8}} .
$$


We propagate the last estimate to $M$. Near $M$ we have
$G_M(z)\le C\sqrt{\operatorname{dist}(z,M)}$. For clarity, write $z=\Psi(w)$ in the exterior, where $\Psi(w)=w+O(1)$ maps the exterior disk conformally onto the exterior of $M$, and $G_M(z)=\log|w|$. For a point $1<|w|\le2$, take $b_0=0$ or $-2$ in $M$ so $|z-b_0|\ge1$. The normalized univalent function
$$
             \xi\mapsto1/(\Psi(1/\xi)-b_0)
$$
on the unit disk has derivative of modulus at least $(1-|\xi|)/(1+|\xi|)^3$ by the distortion theorem. Evaluating at $1/w$ gives $|\Psi'(w)|\ge c_0(|w|-1)$. The quarter theorem on the disk of radius $|w|-1$ about $w$ gives the required distance estimate. Points with $|w|\ge2$ stay away from $M$.

Take $r=c_1 h^2$ small enough that every disk of radius $6r$ centered on $M$ lies in $G_M\le h$. A maximal $r$-separated net in $M$ containing $0$ has size $O(r^{-2})$ by area packing. Its graph joining centers at distance at most $2r$ is connected since $M$ is connected and the radius-$r$ disks cover $M$. Hadamard's three-circles theorem at radii $r,3r,6r$ carries a bound $C e^{Ct-A}$ on the first disk to $C e^{Ct-\theta A}$ on the second, with $\theta=\log 2/\log 6$, using the global bound on the third. The second contains the next disk of radius $r$. Beginning at $0$ and using simple paths gives throughout $M$
$$
    |F_m|\le C\exp\big(Ct-b''m(\log m)^{-1/8}
                        \exp(-C'\sqrt{\log m})\big).
$$
Indeed $r^{-2}=O(\sqrt{\log m})$. For each indicated choice of $m$ this tends to zero, as does the tail estimate for $F-F_m$. These are uniform in the unit vector perpendicular to the graph. Taking the supremum of $e^{-t|c|^2/2}|F(c)|$ proves (3).

## 3. The count

For any fixed $j,c$, the full-space adjoint of $q_j(L)$ sends $k_c$ to $q_j(w)k_c(w)$ since all coefficients are real. This differs in norm from $\overline{q_j(c)}k_c$ by $O_{j,c}(t^{-1/2})$ as $t\to\infty$. Indeed the squared norm of the difference is the Gaussian expectation of $|q_j(w)-q_j(\bar c)|^2$ around $\bar c$, of variance $1/t$. Consequently, against every graph vector of norm at most one,
$$
    \langle k_c,q_j(L)f\rangle=q_j(c)\langle k_c,f\rangle+o(1).
$$
For $c\in M$ this implies
$$
   (k_c,0)-\mu(c)(k_c,(q_j(c)k_c)_j)
$$
has projection onto the graph tending to zero in norm. Use the relation for any fixed finite set of indices, then bound the omitted pairing by $(\sum_{j>J}|q_j(c)|^2)^{1/2}$ by Cauchy-Schwarz and send $J\to\infty$. With (3), this gives (2). For $c\notin M$, the same finite relations applied to a graph vector of norm at most one give
$$
       |\langle k_c,f\rangle|\le
       (1+\sum_{j\le J}|q_j(c)|^2)^{-1/2}+o(1)
$$
by Bessel's inequality on the individual coordinates. Let $t$ and then $J$ tend to infinity. Thus the projection of $(k_c,0)$ tends to zero, also giving (2).

Let $H$ denote the spectral projection of $Q$ for $(1/2,1]$. From (2), $\langle k_c,H k_c\rangle\to\mathbf1_M(c)$, since the spectral measure of $k_c$ for $Q$ concentrates at $\mu(c)$ a positive distance away from $1/2$. For domination, drop every term except the first polynomial in the positive graph form. This gives
$$
  0\le H\le2Q\le 2(I+(L^*)^2 L^2/256^2)^{-1}
$$
since the last inverse is diagonal and the finite section is a compression. Its diagonal entries including the factor $2$ are bounded by $Ct^2/((k+1)(k+2))$ for $t\ge1$. The squared coordinates of $k_c$ have the Poisson law of mean $t|c|^2$. Hence
$$
    \langle k_c,H k_c\rangle\le \min(1,C/|c|^4)
$$
by shifting the Poisson series by two. The resolution of the identity and dominated convergence give (1).

## 4. Linear sections and partial areas

There is a shorter argument along a sequence of linear sections, with an extra conclusion. Take
$$
  m_j=\lfloor l_j^{3/2}\rfloor,\qquad m_j/t_j\to b,\qquad 0<b<\infty.
$$
Use precisely the same coefficient kernel, through degree $m_j$ and with parameter $t_j$. Then
$$
 \boxed{\displaystyle
    \lim_{j\to\infty} n_+(C(t_j))/t_j
       =m\big(M\cap\{z:|z|^2<b\}\big) ,}                              \tag{4}
$$
where $m(S)=\int_S dm$. In particular $t_j=\lfloor m_j/4\rfloor$ suffices for the full area. Only $q_0,\dots,q_j$ act on this section since $l_{j+1}=l_j^2>m_j$. Their maximum degree $d_j=o(m_j)$.

For $c\in M$ with $|c|^2<b$, use $f$ equal to the truncation of $k_c$ through order $m_j$. If $T_m$ denotes this truncation, then
$$
       L^r T_{m_j} k_c=c^r T_{m_j-r} k_c
             \quad(0\le r\le d_j).
$$
The discarded tail has norm bounded by $e^{-\delta m_j}$ for a fixed $\delta>0$ uniformly in these $r$ by Poisson concentration. Also $\sum_r |[z^r]q_i|\,|c|^r\le \exp(C d_j)$ for $i\le j$ by nonnegativity of the coefficients and iteration at $2$. Thus the graph vector for $f$ differs from the target in (3) in norm by at most
$$
   (j+2)\exp(Cd_j-\delta m_j)+\Big(\sum_{i>j}|q_i(c)|^2\Big)^{1/2},
$$
which tends to zero. This replaces all of §2. For $|c|^2>b$ the degree-$m_j$ projection of $k_c$ tends to zero directly. The cutoff circle has area zero, so §3 proves (4).

If the kernel itself is truncated explicitly to $q_i$ with $d_i\le t/\log t$, the proof of (4) works at all increasing integer $t$ and $m=\lfloor bt\rfloor$. The gap in the orders was used only to allow one fixed series without that truncation.

These formulas allow one to test signs using the same scalar kernel on increasing polynomial spaces. There is no evaluation here of the asymptotic index as a finite expression. In particular (4) alone does not supply a summation across the parts of $M$ meeting the cutoff circles.
