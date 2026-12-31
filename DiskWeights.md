# Which weights make the center derivatives summable?

Informal proof for review, 31 December 2026. All centers of $f_b(z)=z^2+b$ are counted once each. Use the charts $\phi_i$ of the bounded basin components at $b$ from [BasinWelding §1](BasinWelding.md#1-the-two-operators), and $g_b$ for the inverse multiplier with $g_b(0)=b$. Thus
$$
           f_b\phi_i=\phi_{\sigma i}\quad(i\ne0),\qquad
           f_b\phi_0(z)=\phi_{\sigma0}(z^2),
$$
where $\phi_0(0)=0$. Put $dm=dA/\pi$, and set
$$
 P_b(z)=\sum_i\phi_i'(z)^2,\qquad
 \ell_j(h)=2^{-j}[z^{2^j-2}]h,\qquad d_j(b)=\ell_j(P_b),\quad j\ge1 .
$$
The squares in $P_b$ are complex squares. It is holomorphic on the disk since the squared derivative norms sum to $m(K_b)$ for the dynamical filled set $K_b$.

[The derivative formula](BasinWelding.md#5-the-first-derivative-at-any-center) gives
$$
        \sum_j d_j(b)=g_b'(0),\qquad
        \sum_j |d_j(b)|\le\sqrt{8/3}\,m(K_b).                       \tag{1}
$$
Indeed these are the antidiagonals of the matrix there. For the absolute estimate replace all Taylor coefficients by their absolute values in the bilinear form and use the same operator bound.

For **any** bounded complex sequence $w_1,w_2,\ldots$ write $D_w(b)=\sum_j w_j d_j(b)$. Then
$$
 \boxed{\begin{aligned}
       \sum_b |D_w(b)|^2<\infty
       &\quad\Longleftrightarrow\quad D_w(b)\longrightarrow0
             \ \text{as the period tends to infinity}\\
       &\quad\Longleftrightarrow\quad w_j\ \text{is constant}.
 \end{aligned}}                                                     \tag{2}
$$
The middle test can even be restricted to centers tending to $1/4$. In particular **every nonzero finite truncation** fails, as does damping by $t^j$ for $0<t<1$. This distinguishes changing the individual terms from damping the whole derivative after the cancellations in (1).

We give an exact rational differential which evaluates all the partial sums and show how the near-cusp families detect the first difference of any proposed weights. The goal for the [full attracting area](swarm/exceptional/ZeroExceptional.lean) is
$$
         m(M)=\sum_b \int_{\mathbb D}|g_b'(\lambda)|^2\,dm(\lambda).
$$
Its Taylor contribution of order one is $\sum_b |g_b'(0)|^2$. Equation (2) specifies exactly which filters retain summability at that order. It does not give the finite value of this contribution or of the full integral.

## 1. A rational differential that sums every initial segment

Let $p$ be the exact period at $b$ and put
$$
 x_j=f_b^j(0),\qquad D_j=(f_b^j)'(b),\qquad
 J=D_{p-1},\qquad T=\sum_{j=1}^p\frac1{D_{j-1}} .
$$
Thus $r=\partial_b f_b^p(0)=JT$ by the chain rule, $g_b'(0)=1/(2rJ)$, and $\phi_0'(0)=1/J$. These follow from the quadratic term of the first return and the differentiated multiplier as in [BasinWelding §5](BasinWelding.md#5-the-first-derivative-at-any-center). Define
$$
 q_b(x)=1+\frac1{2T}\sum_{j=1}^p\frac1{D_{j-1}(x-x_j)},\qquad
 h_b(z)=q_b(\phi_0(z))\phi_0'(z)^2.
$$
In particular $h_b$ has just a simple pole at zero in the disk. We claim
$$
 \boxed{\displaystyle
     \sum_{j=1}^k d_j(b)=g_b'(0)-\ell_{k+1}(h_b).}                  \tag{3}
$$

For a finite branched covering $F$ write $F_*q(x)=\sum_{F(y)=x}q(y)/F'(y)^2$ away from its critical values. With $e_a(x)=1/(x-a)$ one has
$$
   (f_b)_*1=e_b/2,\qquad (f_b)_*e_0=0,\qquad
   (f_b)_*e_a=(e_{f_b(a)}-e_b)/(2a)\quad(a\ne0)
$$
by adding the two fractions. Hence $(I-(f_b)_*)q_b=1$, including at $p=1$. For a differential $q$ integrable in the filled set use
$$
             \mathcal P q=\sum_i (q\circ\phi_i)(\phi_i')^2 .
$$
The sum converges in $L^1(\mathbb D)$ by change of variables. All maps between the disks use the identity in these coordinates except the critical map, which uses $s(z)=z^2$. Summing over inverse components gives
$$
                 P_b=\mathcal P (I-(f_b)_*)q_b=(I-s_*)h_b .        \tag{4}
$$
All poles of $q_b$ are integrable. Thus this computation holds almost everywhere, then by meromorphic continuation everywhere as a Laurent identity.

For a Laurent expansion beginning at $-1$, $[z^n]s_*h=[z^{2n+2}]h/2$ for $n\ge-1$. In (4) the pole cancels, so $[z^0]h_b=2\operatorname{Res}_0 h_b$. The residue is $1/(2TJ^2)=g_b'(0)$. Finally $\ell_j(s_*h_b)=\ell_{j+1}(h_b)$, proving (3). These formulas only use the return germ at zero and the critical orbit. For example, the coefficients of $\phi_0$ are determined degree by degree by $f_b^p\circ\phi_0(z)=\phi_0(z^2)$ and its nonzero initial derivative.

## 2. A limit for the differential at the cusp

Put $f=f_{1/4}$. Take a point $y$ in the repelling petal of $1/2$ with $f^k(y)=0$, $(f^k)'(y)\ne0$, using the coordinates $A_-,B_+$ and [local passage](RationalTurns.md#6-local-passage-and-normalization) as in [BasinWelding §8](BasinWelding.md#8-testing-the-area-calculation). First fix the exit $y,k$. The centers $b_N$ there have exact period $p=N+k+1$ and
$$
 \begin{gathered}
 b_N=1/4+\rho_N^2,\qquad
 \rho_N=\pi/(N-\tau_N),\qquad \tau_N\to \tau_*=B_+(y)-A_-(1/4),\\
 F_N(w):= f_{b_N}^{N+k}(b_N+w)\ \longrightarrow\
 F(w):= f^k\big(B_+^{-1}(A_-(1/4+w)+\tau_*)\big)
 \end{gathered}                                                      \tag{5}
$$
locally uniformly near zero, $F_N(0)=F(0)=0$, $J_N=F_N'(0)\to F'(0)\ne0$ and $|T_N|\asymp N^3$.

For this exit there is a disk about zero where
$$
           q_{b_N}(x)-\frac{1}{2T_N J_N x}
             \ \longrightarrow\ 1+\frac1{2(x-1/2)}
             =\frac{x}{x-1/2}                                      \tag{6}
$$
locally uniformly. To prove it write $u_j=x_j-1/2$, $R_j=u_j^2+\rho_N^2$. Then
$$
      u_{j+1}=u_j+R_j,\qquad R_{j+1}=R_j(1+2u_j+R_j).
$$
In the two halves of the passage, at distance $l$ steps from the nearer end, the cotangent estimates of [RationalTurns §6](RationalTurns.md#6-local-passage-and-normalization) give $|u_j|\lesssim1/l$ and $|R_j|\asymp 1/l^2$ for $l$ greater than a fixed constant. Indeed $R_j=\rho_N^2/\sin^2(\rho_N Q)$ with $Q=l+O(\log l)$. The incoming end is the critical value, and the outgoing end tends to $y$, with just $k$ final steps left to zero. All fixed end segments converge to noncritical orbits through the last step, so $x_j$, $1\le j<p$, stay away from zero, and $R_j$, $1\le j\le p$, are bounded away from zero on those segments.

It follows that $|D_{j-1}|\asymp |R_j|$ for $1\le j\le p$. In comparing the products the ratio of successive factors is $1+R_l/(2x_l)$, with summably small errors in the middle and nonzero limits in each fixed end segment. Therefore $\sum_{j=1}^p |1/D_{j-1}|=O(N^3)$. After dividing by $T_N$ the weights have sum one and bounded total variation, with the variation outside any neighborhood of $1/2$ tending to zero. Separating the pole at $x_p=0$ proves (6).

## 3. Taking exits with small inverse derivative

We require exits indexed by $m$, for which the inverse germ $T^*(w)=F^{-1}(w)$ has the form
$$
          T^*(w)=\epsilon w C(w),\qquad
          C(0)=1,\qquad \epsilon\to0,\qquad C'(0)\to a\ne0 .       \tag{7}
$$
The functions $C$ must be uniformly bounded on a fixed disk and, in (6), the disks and bounds must be uniform in $m$ for all sufficiently large $N$ depending on $m$.

Start with $z_0=0,z_1=i/2$. For $l\ge2$ choose the square root $z_l$ of $z_{l-1}-1/4$ in the left half-plane. The imaginary parts alternate signs. The sequence approaches the two-cycle $-1/2\pm i$ with corresponding signs. Indeed at each step $l\ge2$ the distance to the corresponding point of the cycle is the preceding distance divided by the modulus of the sum of the new point and its cycle point. This modulus is at least $\sqrt5/2$ by the signs of their coordinates. Stop after $m$ steps with $m$ odd and large. At the limit point $-1/2+i$ the inverse on the upper right goes to $1/2+i$, and the next inverse has real part strictly greater than $1/2$. From then on the repeated upper right inverse enters the repelling petal, by the calculation in [BasinWelding §8](BasinWelding.md#8-testing-the-area-calculation). Thus a fixed further number of steps $h$ works for all sufficiently large odd $m$. Use $k=m+h$ and the resulting $y$ in (5).

Let $Z_l$ be the inverse germ of $f^l$ taking 0 to $z_l$. These germs are univalent on $|w|<1/4$, since every finite critical value of $f^l$ belongs to $[1/4,1/2]$. Their derivatives at zero tend to zero by the two-cycle limit. For $Z_m$ the ratio of the quadratic to the linear coefficient is
$$
            \sum_{l=1}^m -\frac{Z_{l-1}'(0)}{4z_l^2}.               \tag{8}
$$
Here $Z_0$ is the identity. This follows by the chain rule for that ratio. The first term is 1 and the absolute sum of all later terms is strictly less than 1. Indeed $|z_2|^2=\sqrt5/4$ and $|z_l|^2\ge7/8$ for $l\ge3$. For $l=3$ use $|\Re z_2|=\sqrt{(\sqrt5-1)/8}$ and $|z_2-1/4|^2=|z_2|^2+1/16+|\Re z_2|/2$. The estimate propagates since $|z_l-1/4|\ge |z_l|$ in the left half-plane. Thus the second term costs $1/\sqrt5$, and the rest at most
$$
        \frac{2}{7\sqrt[4]5}\frac{1}{1-\sqrt{2/7}} .
$$
This proves convergence to a nonzero limit.

By (5), $T^*$ is obtained from $Z_m$ by the last $h$ inverses, the repelling coordinate, translation and the local inverse of the attracting coordinate, then subtraction of $1/4$. These outer maps are univalent on fixed neighborhoods along this convergent list of marked points, with derivatives bounded above and away from zero. In particular the change in (8) is $O(|Z_m'(0)|)$. On any sufficiently small fixed disk $Z_m(w)=Z_m(0)+O(|Z_m'(0)||w|)$ by univalent distortion. This proves (7) with a common bound. Also all the chosen preimages of zero stay uniformly away from zero, including the finite list of last inverses as $m$ grows. In §2 the incoming limit orbit starts at $1/4$, the middle is near $1/2$, and the outgoing limits are these preimages, with the additional inverse iterates in the repelling petal. Thus for each such $m$ all sufficiently large $N$ have $|x_j|$ uniformly bounded below for $1\le j<p$. By (6) this supplies the common disk and bound for the regular part, increasing the threshold for $N$ if necessary.

## 4. Estimates on the full disk in the chart coordinate

Invert $F_N$ near zero and write $T_N^*(w)=\epsilon_N w C_N(w)$ with $\epsilon_N=1/J_N$ and $C_N(0)=1$. At each exit $C_N\to C$ uniformly on a sufficiently small fixed disk as $N\to\infty$. Here the disk radius can be independent of the exit. We justify this detail because convergence of germs alone in (5) might involve shrinking disks. The critical values of $F_N$ are among the points $x_j$ for $1\le j\le p-1$, so by §3 the inverse branches exist on a common disk. Normality after derivative normalization, or direct univalent distortion and uniqueness, proves the assertion.

Suppress the index $N$ temporarily. Let $C$ be any of these normalized functions on this disk, and vary $\epsilon$ independently in a small fixed disk. The equation for the critical chart is
$$
 \phi(z)^2=T^*(\phi(z^2)),\qquad
 \phi(z)=\epsilon z\,v(z^2),\qquad
 v(t)^2=v(t^2)C(\epsilon t v(t^2)).                                \tag{9}
$$
It has a solution on $|t|<1$ with $v(0)=1$, uniformly bounded there and holomorphic in $\epsilon$. Indeed for $\log v$ iterate
$$
      L(t)\longmapsto\tfrac12 L(t^2)
                    +\tfrac12\log C(\epsilon t\exp L(t^2))
$$
on the unit ball of bounded holomorphic functions vanishing at zero. The logarithm is the branch near 1. From the common bounds on $C$ and $C(0)=1$ the map preserves the ball and has Lipschitz constant $1/2+O(|\epsilon|)$ there. The unique Taylor series at zero agrees with the actual chart for the actual data, by (9) and $f_{b_N}^p(z)=F_N(z^2)$ as germs. In particular the size of the chart is $O(|\epsilon_N|)$ on the entire disk for this family.

Write $\nu(n)$ for the number of ones in the binary expansion of $n$. For every fixed $d>0$,
$$
       [t^n]v(t)^d
        =c_{n,d}\,C'(0)^{\nu(n)}\epsilon^{\nu(n)}
                       +O_{n,d}(|\epsilon|^{\nu(n)+1}),
                  \qquad c_{n,d}>0.                               \tag{10}
$$
Indeed with powers defined by the logarithm, (9) gives
$$
 [t^n]v^d=\sum_{\substack{0\le j\le n\\j\equiv n\bmod 2}}
      [w^j]C(w)^{d/2}\ \epsilon^j
      [t^{(n-j)/2}]v^{d/2+j}.
$$
For $n>0$ use induction. Since $\nu(n)\le\nu(j)+\nu((n-j)/2)$ and $j>\nu(j)$ for $j\ge2$, only $j=0,1$ can give order $\nu(n)$, and parity fixes which. The factor is 1 for $j=0$ and $d C'(0)/2$ for $j=1$. This proves (10), starting from $c_{0,d}=1$.

In the differential of §1 the odd part of $q$ makes no contribution to $\ell_j(h)$, since $\phi$ is odd. Write $Q(w^2)$ for the even part of $q(w)$, holomorphic at zero. We have
$$
    \ell_j(h)=
      \frac{\epsilon^2}{2^j}[t^{n_j}]
            \big(v+2t v'\big)^2 Q\big(\epsilon^2 t v^2\big),
              \qquad n_j=2^{j-1}-1,\quad j\ge1 .                  \tag{11}
$$
For the actual data, $Q$ is uniformly bounded on a fixed disk by §§2–3. For the limiting data, (6) gives $Q(s)=-4s/(1-4s)$.

In (11) with $C,Q$ fixed as $\epsilon$ varies, the $l$th Taylor term of $Q$ has order at least
$$
                   2+2l+\nu(n_j-l)
$$
in $\epsilon$, omitting $l>n_j$. This follows from (10), the weights $1+2n$ for $v+2t v'$, and subadditivity of $\nu$. Hence the order is at least $2+\nu(n_j)=j+1$ in all cases. On a sufficiently small fixed circle $|\epsilon|=\delta$ the expression (11) is bounded by $C_*2^j$, uniformly over the data and $j$. Indeed take $|t|=1-1/(n_j+2)$ in Cauchy's estimate. Then $|v'|=O(n_j+2)$ and the cost of coefficient extraction is bounded by an absolute constant. Schwarz's lemma now gives
$$
              |\ell_j(h)|\le C_*2^j (|\epsilon|/\delta)^{j+1}.     \tag{12}
$$
In particular for our exits with $m$ sufficiently large and then $N$ sufficiently large, we have uniform summability, including for the limit as $N\to\infty$.

## 5. Distinguishing the weights

At the limiting data of one exit write $H_j$ for the right hand side of (11). Then $H_1=0$, and for $j\ge2$,
$$
       H_j=-\beta_j\, C'(0)^{j-2}\epsilon^{j+2}
                       +O_j(|\epsilon|^{j+3}),\qquad \beta_j>0 .    \tag{13}
$$
To verify the leading order, $Q(0)=0$ and $Q'(0)=-4$. Since $n_j$ has all bits one through its highest bit, $\nu(n_j-l)=j-1-\nu(l)$ for $0\le l\le n_j$. Thus $l=1$ is the only term that can have order $j+2$. At that order (10) for the product $v^2(v+2t v')^2$ gives positive coefficients after factoring out $C'(0)^{j-2}$. At least one term contributes, by taking degree $n_j-1$ in the first factor $v^2$ alone. The constants in the errors are uniform in the exits by the holomorphic bounds above. The same order argument gives (12) with $j+2$ in place of $j+1$ for these limiting data and $j\ge2$.

If $D_w$ tends to zero on the families of §3, then by (3), (11), (12) and passage to the limit first in $N$,
$$
                   0=\sum_{j\ge2}(w_j-w_{j-1})H_j
$$
for every sufficiently large odd $m$. Suppose the first nonzero difference is at $j_0$. Divide by $\epsilon^{j_0+2}$ and let $m$ tend to infinity. By the improved bound (12) the entire tail is $O_{j_0,w}(|\epsilon|)$. The leading term tends to
$$
                    -(w_{j_0}-w_{j_0-1})\beta_{j_0}\,a^{j_0-2},
$$
which is nonzero by (7). This is a contradiction. Conversely if the weights are constant then $D_w=w_1 g_b'(0)$ by (1), and $\sum_b |g_b'(0)|^2\le m(M)$ by disjointness and the disk area formula. Square summability implies the required vanishing, proving (2).

For example $H_2=-\epsilon^4$ exactly, so $d_1(b_N)$ tends to $\epsilon^4$ at a fixed sufficiently late exit. The full sum tends to zero there like $N^{-3}$ in modulus. Thus even the phase information in the first term of the bilinear formula cannot support a sum of squared moduli over the centers by itself.

## 6. Positive quadratic weights

The same conclusion applies when terms are paired before summation. Let $B=(B_{jk})_{j,k\ge1}$ be a Hermitian positive semidefinite kernel with uniformly bounded entries. Use $d(b)=(d_j(b))_{j\ge1}$. By (1) the following quadratic forms converge absolutely. Then
$$
       \sum_b d(b)^* B d(b)<\infty
           \quad\Longleftrightarrow\quad
              B_{jk}=\gamma\quad\text{for all }j,k,\quad \gamma\ge0 .
$$
Indeed $|\sum_k B_{jk}d_k(b)|^2\le B_{jj}\,d(b)^*B d(b)$ by Cauchy–Schwarz on finite sections and passage to the limit. Thus (2) makes every row constant and Hermitian symmetry gives one common value. The converse is (2). In particular even a positive mixture of different dampings cannot make a summable test unless only constant weights occur.

This result uses the same kernel at every center. It leaves open identities with period-dependent cutoffs, signed terms or extra contributions from different components. The [transfer calculation](TransferMean.md) treats nonzero multipliers as well.
