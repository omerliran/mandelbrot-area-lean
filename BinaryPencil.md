# A sparse pencil for all dynamical multipliers

Informal proof, 28 December 2026. The normalized area $a=|M|/\pi$ comes from two individual evaluations of one sparse matrix, at any phases. We prove this by splitting a binary product across a cut. The resulting upper estimate on the logarithmic potential has error $O(p^{-1/2})$ on every compact parameter disk, uniformly in the phase. This route to the [root-sum target](CollisionRoots.md) needs neither exceptional nullity nor any central limit theorem. A [second binary matrix](Reflect.md) for the original shifted roots admits an exact change of basis and an explicit sparse source for the remaining scalar.

## 1. Elimination

Put $f(z)=z^2+c$, $D=2^p$, $d=D/2$, $p\ge1$. The following matrix has size $d$. Write $S e_i=e_{i+1}$ (zero at the right end), $0\le i<d$.
$$
 R e_k=\sum_{\substack{j\ge1\\2^j\mid k+1}} e_{k+1-2^j},
 \qquad R^2=0,\qquad B=I+R.
$$
For $0\le l<d$, let $Q_l$ be the largest power of two with $Q_l(2l+1)\le D$, $q_l=\log_2 Q_l$. The map $\sigma(l)=Q_l(2l+1)-d-1$ permutes $0,\ldots,d-1$ by unique odd part. Put
$$
 (W(t)y)_l=t^{q_l+1} y_{\sigma(l)},\qquad
 C_p(t)=(I-R)(S-W(t)+t e_0 e_{d-1}^*).
$$
For a generic parameter $c$, let $\mu_C$ be the multiplier of a cycle $C$ on its exact period $p_C$. Then
$$
 \boxed{\displaystyle
 \det(cI_d-C_p(t))=\epsilon_p
       \prod_{\substack{C \text{ exact cycle}\\ m=p_C\mid p}}
                  \left(t^m-\frac{\mu_C}{2^m}\right)} .           \tag{1}
$$
The sign is negative at $p=2$ and positive otherwise. Indeed use the quotient algebra of $f^p(z)-z$ in the basis $V_k=\prod_{i<p}f^i(z)^{b_i(k)}$, with $b_i(k)$ binary digits, $0\le k<D$. It is a basis by monicity in degrees $k$. Use $LQ=z Q(f(z))$. In point evaluation coordinates for a generic parameter $L$ acts by weighted cyclic shift. Thus $\det(tI-L)$ equals the product. On the binary basis it acts as
$$
 L V_k=V_{2k+1},\qquad
 L V_{d+k}=V_{2k+2}-c\sum_{i=0}^{v_2(k+1)} V_{2(k+1-2^i)}
                       \qquad(0\le k<d),
$$
where $V_D$ in this formula means $V_1$. This follows by cyclic digit shift then multiplying by $z$, propagating the carry by $f^i(z)^2=f^{i+1}(z)-c$.

Solve $(L-tI)x=0$ with $y_k=x_{d+k}$. The odd rows give $x_k=t x_{2k+1}-\mathbf1_{k=0}x_{D-1}$ for $k<d$. Eliminating in reverse order with unit pivots gives
$$
                t x_{2l}=(W(t)y)_l-t\mathbf1_{l=0}y_{d-1}.
$$
The even rows therefore give $cBy=(S-W(t)+t e_0e_{d-1}^*)y$. Since $R$ maps odd indices into even indices and kills the even indices, inversion and (1) follow. At $t=0$ the product is $f_c^p(0)$ times the sign of the cyclic bit permutation. The latter is $(-1)^{(p-1)2^{p-2}}$ for $p\ge2$ by splitting into adjacent bit swaps. This proves the sign assertion. At exceptional parameters use polynomial continuation of the determinant. The [exact check](check_pencil.py) compares with the monomial quotient through period seven by interpolation, using the bounds $D$ in $t$ and $d$ in $c$. The latter bound for the quotient follows already from its binary basis, since the parameter occurs in only $d$ columns.

## 2. A square-root bound for the logarithms

Use $Z_j=f^j(0)$ and $G=G_M$, normalized by $G(c)-\log|c|\to0$ at infinity and extended by zero on $M$. Set $g=G(c)/2$. We use $s_i(X)$ for the singular values of $X$, with uniform counting probability on each list and $\log0=-\infty$. The following holds uniformly on every $|c|\le R$.
$$
   \boxed{\quad\left\| \big(\log s_i(L^p)-pg\big)_+\right\|_2
                                \le C_R\sqrt p .\quad}              \tag{2}
$$
It also holds with moduli of eigenvalues in place of singular values.

Use $S_N,R_N$ for the matrices of §1 at dimension $N$. In the quotient of §1 multiplication by $z$ is
$$
      M_p=S_D-cR_D+e_1e_{D-1}^*.
$$
Write $\Pi$ for cyclic permutation of the digits corresponding to composition with $f$. Then $L=M_p\Pi$. Since $\Pi^jM_p\Pi^{-j}$ is multiplication by $f^j(z)$, these factors commute and
$$
                 L^p=\prod_{j<p}\Pi^j M_p\Pi^{-j}
                     =\prod_{j<p}f^j(M_p).
$$

### Open boundary

Choose a positive $b$ from two fixed large values $b_1,b_2=b_1+4$ so that $|b-Z_j|\ge1$ for every $j$. This is possible uniformly on the parameter disk since once the orbit visits either unit disk the next modulus and all later ones exceed $b_2+1$ for large enough $b_1$. The elementary estimate $|\log^+|f(z)|-2\log^+|z||\le C_R$ gives
$$
   \log^+|Z_j|=2^jg+O_R(1),\qquad
   \log|Z_j-b|=2^jg+O_R(1).
$$
Take the same $b$ at all lengths for this parameter. On $f^k(z)=b$, multiplication by $z$ in the binary basis has matrix
$$
 A_k=S_{2^k}-cR_{2^k}+b e_0 e_{2^k-1}^*,\qquad
                   \det A_k=Z_k-b\quad(k\ge1).
$$
It has operator norm $O_R(1+k)$ by summing the partial shifts in $R_{2^k}$. Since $f^j(A_k)$ acts as $A_{k-j}$ on the upper $k-j$ bits, the identity
$$
       f^k(z)-Z_k=z\prod_{j<k}(f^j(z)+Z_j)
$$
gives
$$
 \|A_k^{-1}\|\le\frac{\prod_{j<k}(C_R(1+k)+|Z_j|)}{|Z_k-b|}
                       \le \exp(C_R k\log(2k)).
$$
The main terms in the logarithms cancel up to $-g$ by the geometric sum.

For a matrix $X$ write $\ell(X)$ for its list of log singular values. Then $\|\ell(A_k)\|_2\le C_R$ at every length. For the upper tail, the normalized squared Frobenius norm is bounded, since the $j$th partial shift in the carry sum has rank fraction $2^{-j}$ and norm at most one. This argument also bounds $\|\ell(M_p)_+\|_2$. For the lower tail, replacing $A_k$ by $A_h$ acting on the $h<k$ lowest bits changes only the columns with all those bits one. By min-max on the kernel of the change, the singular value distribution functions differ by at most $2^{-h}$. Thus
$$
 \Pr(\ell(A_k)<-C_R h\log(2h))\le 2^{-h}
$$
for every $h\ge1$, using the inverse bound directly when $h\ge k$. These tails give the assertion.

### Cutting the product

For invertible matrices, the sum of the first $k$ descending singular logarithms of a product is at most the sum for the factors, by taking the norm of the $k$th exterior power, with equality for the full sum by the determinant. By convexity of the square and the triangle inequality, $\|\ell(XY)\|_2\le\|\ell(X)\|_2+\|\ell(Y)\|_2$. Applying this also with $Y^{-1}$ bounds the change on deleting $Y$. A scalar centering on the first list causes no difficulty since it corresponds to multiplying $X$ by a scalar. For the positive part use the increasing convex function $(x_+)^2$ and the partial sum inequalities alone. Equivalently, maximize each partial sum after subtracting a threshold times the length, then integrate the resulting positive-part bound over thresholds. This upper estimate allows singular matrices. Eigenvalue moduli satisfy the same partial sum upper bounds by spectral radius on the exterior powers.

Set
$$
 H_n=\prod_{j<n} f^j(A_n),\quad
 \sigma_n=\|\ell(H_n)-ng\|_2,\quad
 \beta_n=\mathbf E\ell(H_n)-ng
      =\sum_{k=1}^n(2^{-k}\log|Z_k-b|-g)=O_R(1).
$$
Cut at $l+r=n$, $l,r>0$, with $l$ the number of low bits. Compare $H_n$ to the product acting as $H_l$ on the low and $H_r$ on the high bits. From each product delete the $h=\min(l,\lceil8\log_2(2n)\rceil)$ factors just before the cut. Each deletion changes the centered norm by at most $C_R$ by commutativity and the preceding bound. The factors starting on the high side agree. Those starting at $j<l-h$ agree unless all bits $j,\ldots,l-1$ are one. Thus by telescoping the products the rank fraction of the change is at most
$$
            \sum_{j<l-h} 2^{-(l-j)}\le 2^{-h},
$$
and is zero if $h=l$. The centered log lists for the retained products have absolute values at most $C_R n^2\log(2n)$ by the individual norm and inverse bounds. Integrating the difference of counting functions against the derivative of the square shows the squared norms differ by at most $C_R n^4\log^2(2n)2^{-h}=O_R(1)$ if $h<l$.

Singular logarithms of the tensor product are sums of independent samples from the two lists. Restoring deleted factors therefore gives
$$
 \sigma_n\le(\sigma_l^2+\sigma_r^2+2\beta_l\beta_r)^{1/2}+C_R\log(2n)
           \le(\sigma_l^2+\sigma_r^2)^{1/2}+C'_R\log(2n).
$$
Bisecting gives $\sigma_n=O_R(\sqrt n)$. Indeed the maximum of $\sigma_n/\sqrt n$ up to $2^k$ exceeds the corresponding maximum up to $2^{k-1}$ by at most $C_R(k+1)2^{-k/2}$.

Finally compare $L^p$ and $H_p$ by deleting the last $\min(p,\lceil8\log_2(2p)\rceil)$ factors in each. The same rank argument applies, using the comparison of a cyclic shift of $M_p$ with the open factor on the remaining high bits. For the closed product only an upper bound on the centered positive part is needed. The log lists are bounded above by $C_Rp\log(2p)$, and the deleted closed factors cost $O_R(\log(2p))$ by the positive-part inequality and the bound on $\ell(M_p)_+$. This proves (2).

## 3. Individual phases and shrinking radii

Define the normalized logarithmic potential
$$
     u_p(c,t)=d^{-1}\log|\det(cI-C_p(t))|,\qquad
     h=2\log^+|t|.
$$
For $|c|\le R$ one has
$$
  u_p(c,t)\le \max(h,G(c))+\delta_p,\qquad
  \delta_p=C_R p^{-1/2},\qquad
  u_p(0,t)\ge h-O(p^{-1})\quad (ph\ge2).                             \tag{3}
$$
To see this, count the $D$ fixed points $x$ of $f^p$ at a generic parameter and write $\gamma_x=p^{-1}\log|(f^p)'(x)/2^p|$. These are precisely the normalized log moduli of the eigenvalues of $L^p$. In (1) replace each logarithm by the larger log modulus plus $\log 2$. Since there are $O(D/p)$ cycles (the proper periods account for $O(\sqrt D)$ points), we get
$$
       u_p(c,t)\le 2\mathbf E_x\max(h/2,\gamma_x)+O(1/p).
$$
Use (2) and Cauchy–Schwarz for the upper bound, extending by continuity of the absolute determinant to every parameter. At zero all nonzero periodic points of exact period $m$ have multiplier $2^m$. For each period-$p$ cycle one loses at most $-\log(1-e^{-ph/2})$ below the leading logarithm. For proper periods one loses at most $O(\log(2p))$ per cycle. The point at zero contributes exactly $\log |t|$. This gives the last assertion in (3).

For $0<h\le1$ all roots lie in a common disk. Indeed for large $|c|$ a bounded orbit must stay within $2\sqrt{|c|}$ and each of its moduli is therefore at least $\sqrt{|c|-2\sqrt{|c|}}$. Take the disk large enough that the latter exceeds $e^{1/2}$. This also handles $|t|\le1$. Write $dm=dA/\pi$ and use the normalized exterior map $\Psi(w)=w+b_0+\sum_{j\ge1} b_j w^{-j}$ of $M$, with $G(\Psi(w))=\log|w|$.

In the estimates below, suppress the fixed second argument of $u_p$. Write $B_R$ for the open disk of radius $R$ centered at zero, and $m_{\mathbb T}$ for circle probability. Choose $R$ sufficiently large that all roots and $\{G\le1\}$ are in $B_{R-1}$. For $0<\eta<h/2$ and $ph\ge2$,
$$
 \int_{B_R}|u_p-\max(h,G)|\,dm
        \le C\left(\delta_p e^{C/\eta}
                         +\frac{\eta^2+\delta_p}{h^2}\right).      \tag{4}
$$
Here and below one may enlarge the fixed constants.

Indeed put $\Omega_s=\{G<s\}$. On $\Omega_h$ the function $v=h+\delta_p-u_p$ is nonnegative superharmonic, with $v(0)\le C\delta_p$. For a conformal map $\varphi:\mathbb D\to\Omega_h$ taking zero to zero,
$$
           \int_{\mathbb D} v\circ\varphi\,dm\le v(0)
$$
by the circle mean inequality. The preimage of $\Omega_{h-\eta}$ is contained in $|z|\le 1-e^{-C/\eta}$. To see this consider the curve of height $h-\eta$. Parametrize using $\Psi(e^w)$ on the strip $0<\operatorname{Re} w<h$. The lift to $\mathbb D$ by $\varphi^{-1}$ contracts hyperbolic length. On the line $\operatorname{Re}w=h-\eta$ the strip density is at most $2/\eta$ by inclusion of Euclidean disks, so the lifted curve has length at most $4\pi/\eta$. It surrounds zero. For a curve point farthest from zero, use the intersection of the curve with the opposite ray. The hyperbolic distance between the two points is at least the distance from zero to the first, which proves the radius bound. Cauchy now bounds $|\varphi'|$ on the indicated preimage by $C e^{C/\eta}$. Since $|h-u_p|\le v+\delta_p$ on $\Omega_h$, this controls the interior contribution in (4).

On every exterior level $s>0$ the angular mean of $u_p(\Psi(e^{s+i\theta}))$ is at least $s$ by Jensen applied to each root and the normalization of $\Psi$ at infinity. Therefore (3) gives
$$
 \int_{\mathbb T}|u_p(\Psi(e^s\zeta))-\max(s,h)|dm_{\mathbb T}(\zeta)
                   \le 2\delta_p+(h-s)_+ .
$$
For $s\ge h-\eta$ up to any fixed upper height, $|e^s\Psi'(e^s\zeta)|\le C/h$ by boundedness on a larger exterior collar and Cauchy. Integrating now gives the second term of (4).

## 4. The area

Take $h\to0$ with $h(\log p)^{2/3}\to\infty$ and choose $\eta=K/\log p$ with a sufficiently large fixed $K$. Then (4) is $o(h)$. The function $\max(h,G)$ is the log potential of the pushforward of circle probability under $\Psi(e^h\zeta)$. This follows by Jensen on the exterior applied to $\Psi(w)-c$, which has one zero there when $G(c)>0$ and none otherwise. The disk mean of $\log|z-b|$ on $B_R$, integrated against $dm(z)$, is $R^2\log R-R^2/2+|b|^2/2$ for $|b|\le R$. Taking the difference gives
$$
 \begin{aligned}
       \frac1d\sum_{\lambda\in\operatorname{spec} C_p(t)}|\lambda|^2
                    &=B(e^h)+o(h) \quad (|t|=e^{h/2}),\\
       B(v)&=\int_{\mathbb T}|\Psi(v\zeta)|^2dm_{\mathbb T}(\zeta)
                 =v^2+b_0^2+\sum_{n\ge1}b_n^2v^{-2n}.
 \end{aligned}                                                        \tag{5}
$$
The error is uniform in the phase. Count eigenvalues with algebraic multiplicities. In particular for $k=\lceil p/\sqrt{\log p}\rceil$ define $t_p=2^{k/p}$, so $h=2k\log2/p$. Then
$$
   \boxed{\quad
 a=\lim_{p\to\infty}\frac{p}{4kd\log 2}
   \sum_{i=1}^d\big(|\lambda_i(C_p(t_p^2))|^2
                      -|\lambda_i(C_p(t_p))|^2\big).\quad}        \tag{6}
$$
Indeed the ordinary area theorem gives $a=1-\sum_{n\ge1}n b_n^2$, so $B(e^{2h})-B(e^h)=2ha+o(h)$. The characteristic polynomials in (6) can also be made rational by keeping only the exact period $p$, using $2^{p+2k}$ and $2^{p+k}$ as the multiplier targets. Indeed each product over a given exact period is invariant over the rational function field for a rational multiplier target and is integral over the polynomial ring, hence polynomial. For the other, possibly algebraic targets work over their field in the same way. Each point in a bounded orbit is $O(\sqrt{|c|})$ at infinity, so each exact-period product has degree at most half its number of points. The factors at proper divisors therefore have total degree $O(p2^{p/2})$ and bounded roots, so their removal is legitimate before the division by $h$.

For the phase average there is a simpler limit at every radius $r>0$,
$$
 \lim_{p\to\infty}\frac1d\int_{\mathbb T}
      \sum_{\lambda\in\operatorname{spec} C_p(r\zeta)}
                        |\lambda|^2 dm_{\mathbb T}(\zeta)=B(\max(1,r^2)).
$$
Indeed the average potential is exactly $2\mathbf E_x\max(\log r,\gamma_x)$ by Jensen. If $G(c)>0$, its lower bound from the determinant uses $D^{-1}\log|Z_p|\to g$, and for $G(c)=0$ one can use the same bound wherever the critical orbit is attracted to a noncritical cycle. The [joint exceptional theorem](swarm/exceptional/ZeroExceptional.lean) gives this after omitting centers. Together with (2) this gives the desired limiting potential $\max(2\log r,G)$ almost everywhere. The averaged potentials are locally bounded above by (3) and below by $2\log r$. Apply the disk mean formula on a large enough disk as before. For $r\ge1$ the constant lower bound suffices on $M$.

Thus the derivative of the limiting phase average with respect to $\log r$ jumps by $4a$ at radius one. The normalized squared Frobenius norm is smooth through the transition. Indeed
$$
 \lim_{p\to\infty}\frac1d\int_{\mathbb T}\|C_p(r\zeta)\|_F^2
                 dm_{\mathbb T}(\zeta)=2+\frac{2r^2}{2-r^2}
                        \qquad(0<r<\sqrt2).
$$
For fixed $p$ take $S,R$ at dimension $d$ again. For the constant term use $\|(I-R)e_k\|^2=1+v_2(k+1)$. For positive powers the columns of $W$ are each supported at a single $l$, picked with squared weight $r^{2(q_l+1)}$. The extra term targets $l=0$ with a different power. For fixed $q$ the interval of $l$ with $q_l=q$ has density $2^{-q-1}$ and mean $1+v_2(l+1)$ tending to two. Its sum of these weights without the $r$-powers is $O(d\,2^{-q})$ since the interval lies in the prefix of that length. Dominated convergence proves the formula.

## 5. A constant bilinear form

In this section use $G$ for the iterate. For generic $c$ define
$$
 [Q,Y]=\sum_{G(z)=z}\frac{Q(z)Y(z)}{G'(z)-1},\qquad G=f_c^p .
$$
In the basis of §1 this form has the constant matrix
$$
                 [V_i,V_j]=\mathbf1_{i+j=D-1}
                                     +\mathbf1_{i=j=D-1}.          \tag{7}
$$
Indeed this is the coefficient of $V_{D-1}$ modulo $G-z$ by interpolation. Write $a_k$ for the exponent of $z_k=f^k(z)$ in the product, at most two. Each reduction $z_k^2=z_{k+1}-c$ either sends one factor forward or sends none. Each site fires at most once in any reduction, since the first firing for the second time would require at least two incoming factors. To retain every final site, a firing thus requires two initial factors and one incoming factor. Working backwards around the ring, either every site started with two factors and all carry terms were chosen, or there was no firing and every site started with one. This proves (7) including $p=1$.

Let $P$ now denote cyclic permutation and $Z$ multiplication by $z$ on the quotient. Use $\sharp$ for the adjoint with respect to (7) without complex conjugation. Then $Z^\sharp=Z$, $P^\sharp=P^{-1}$, $L=ZP$ and
$$
           L^\sharp L=Z-c,\qquad LL^\sharp=Z^2 .
$$
For arbitrary lists $a_i,b_i$ we get
$$
 \sum_{G(z)=z}\frac{\prod_{i<p}(z_i+a_i)(z_i+b_i)}{G'(z)-1}
               =1+\prod_{i<p}(a_i+b_i).                           \tag{8}
$$
For two actual orbits through $x,y$ the product on the right is $(G(x)-G(y))/(x-y)$, and the left numerator is the product of two differences $(G(x)-z)/(x-z)$ and $(G(y)-z)/(y-z)$. The one-factor version has right side one. Therefore for a marked $x$ we have the signed trace
$$
 \sum_{G(z)=z}\frac{G(x)-x}{(x-z)(G'(z)-1)}=1.
$$
More generally insertion of any $Q(z)$ of degree less than $D$ in this last sum gives $Q(x)$ by interpolation. The bilinear form evaluates many products without conjugation. The norm of the roots in (6) is precisely where such a pairing alone has yet to give a finite evaluation.
