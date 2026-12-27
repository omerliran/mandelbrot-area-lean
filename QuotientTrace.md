# A fixed target and a polynomial quotient

Informal work, 27 December. Write $P=P_m$, $P_0(c)=c$, $P_{m+1}=P_m^2+c$, $D=2^m$, $m\ge2$, $dm=dA/\pi$, $a=m(M)$. Use ordinary Euclidean division in the parameter and set
$$
       H_m=\operatorname{quotient}(P^2,P'),\qquad Q_m=H_m'.
$$
The highest coefficient of $Q_m$ is $(D+1)/D$. For **any fixed** $|t|>2$, I get
$$
  \boxed{\quad
    \frac{Q_m}{P_m-t}\longrightarrow\mathbf1_{\mathbb C\setminus M}
      \quad\text{in local }L^1,\qquad
    \sum_{P_m(z)=t}\bar z\,\frac{Q_m(z)}{P_m'(z)}
                                           \longrightarrow a .
      \quad}                                                        \tag{1}
$$
This holds locally uniformly in $t$ outside the closed disk of radius two. It also holds for **almost every fixed complex $t$ in the disk**, along the full sequence. All input polynomials have rational coefficients, and one may use the integer $t=3$. No synchronization, averaging of targets, geometric theorem about the nonattracting locus or choice of large target is needed. For a real target twice the sum is $\frac{d}{du}|_{u=0}J(P_m-t-uQ_m)$, with $u$ real and $J$ the sum of squared root moduli.

An evaluation of (1) is still missing. The calculation below finds all the limiting dependence on the index when the trace is resolved in a Faber basis. This exposes how much of the trace one has to determine independently. At a fixed target an uncorrected trace can retain a moment of the critical orbit. The derivative of the polynomial quotient cancels that term.

## 1. The limiting profile

Use the [$b_j,F_l,f_l$ of the center formula](CenterInterpolation.md), so $f_l=F_l'/l$ and $\Psi(w)=\sum_{j\ge-1} b_j w^{-j}$. For any Lipschitz function $\phi$ on $[-1,1]$ put
$$
       T_m(\phi)=\sum_{j=-1}^{D-1}(-j)b_j \phi(j/D) f_{D-j},\qquad
       L_m(\phi,t)=\sum_{P(z)=t}\bar z\,\frac{T_m(\phi)(z)}{P'(z)} .
$$
Skip critical values of the countably many polynomials. All have modulus at most two by the [connected sublevel argument](AngularError.md#1-comparison-at-the-inner-circle). We have
$$
         T_m(1)=P,\qquad T_m(1-x)=Q_m.                               \tag{2}
$$
Here $x$ denotes the argument of the test function. Simultaneously on bounded sets of Lipschitz tests, in both ranges of targets in (1),
$$
        L_m(\phi,t)=a\,\phi(0)+\big(L_m(1,t)-a\big)\phi(1)+o(1).
                                                                         \tag{3}
$$
The error is uniform on compact subsets of $|t|>2$. For such targets one can take $m=k!+s$ with $s$ a fixed integer and obtain
$$
       L_m(1,t)\ \longrightarrow\ \int_M\frac{t}{t-Z_s(c)}\,dm(c)
                                                                         \tag{4}
$$
where $Z_s$ is the limiting phase of $P_{k!+s}$ in each attracting component. Only this interpretation uses [exceptional nullity](swarm/exceptional/ZeroExceptional.lean).

To verify (2), the first equality is (6) of the center formula. The second amounts to
$$
 H_m=\frac1D\sum_{j=-1}^{D-1}(-j)b_j F_{D-j}+\text{constant}.
$$
Indeed $\Phi^D=P+O(c^{1-D})$ at infinity. Consequently
$$
             \frac{P^2}{P'}=\frac{\Phi^{D+1}}{D\Phi'}+O(c^{2-D}).
$$
At $c=\Psi(w)$ the leading expression on the right is $w^{D+1}\Psi'(w)/D$. Take the polynomial part and differentiate.

## 2. The cumulative sums

Let $-1\le y\le1$, $S_m(y)=T_m(\mathbf1_{[-1,y]})$, and $\ell_m(y,t)=L_m(\mathbf1_{[-1,y]},t)$. Values at individual $y$ will not matter. Let $\|\cdot\|_Y$ denote the $L^2$ norm in $dy$ on $[-1,1]$. We prove
$$
      \left\|\ell_m(y,t)-a\mathbf1_{\{y>0\}}\right\|_Y\longrightarrow0 .
                                                                         \tag{5}
$$
Thus for **one common set of full planar measure** in $t$ we can test (3) simultaneously. Indeed
$$
       L_m(\phi,t)=\phi(1)L_m(1,t)-\int_{-1}^1\phi'(y)\ell_m(y,t)\,dy.
$$
The error in (3) is at most $\|\phi'\|_Y$ times the error in (5). This also works for absolutely continuous tests with derivative in $L^2$.

For any fixed $B>0$ put $K_m=\{G\le B/D\}$ with $G$ the exterior Green function, zero on $M$. Apply (8) in [the center calculation](CenterInterpolation.md#2-a-norm-bound-for-all-the-tests-together) to $S_m(y)$ at each $y$. Its squared coefficient norm integrated over $y$ is exactly
$$
  E_m^2=\int_{-1}^1\sum_{\substack{-1\le j<D\\j\le yD}}
                   \frac{j^2 b_j^2}{D-j}\,dy
           =\frac1D\sum_{j=-1}^{D-1} j^2 b_j^2 .
$$
In particular
$$
 \sum_{m\ge2} E_m^2<\infty,\qquad
 \left(\int_{\{G\le h/D\}}\|S_m(y)(c)\|_Y^2\,dm(c)\right)^{1/2}
                   \le e^{(1+1/D)h} E_m                              \tag{6}
$$
for $h\ge0$. For the summation use $\sum_{2^m>j}2^{-m}\le2/j$ when $j>0$ and the area theorem. The vanishing integration length $1-j/D$ at the last index is essential.

Here is the stronger estimate used for (5). On each fixed sufficiently large disk $U$ in the parameter plane, put
$$
   \mathcal E_m(t)=\int_U
      \left\|\frac{S_m(y)(c)}{P(c)-t}-
           \mathbf1_{\{y>0\}}\mathbf1_{\{G(c)>B/D\}}\right\|_Y dm(c).
$$
For $|t|\le R$ fix $B$ so large that $e^B>4(R+4)$. For any $0<\delta<R-2$ we have
$$
 \sum_m\sup_{2+\delta\le|t|\le R}\mathcal E_m(t)^2<\infty,\qquad
 \sum_m\|\mathcal E_m\|_{L^{2,\infty}(|t|\le R)}^2<\infty .           \tag{7}
$$
The second norm can use $\sup_{\lambda>0}\lambda\,m\{|g|>\lambda\}^{1/2}$. Thus the errors tend to zero almost everywhere by the first Borel–Cantelli lemma at each positive rational threshold. The corresponding error with $\mathbf1_{\mathbb C\setminus M}$ in place of the moving cutoff tends to zero as well, since $m(K_m\setminus M)\to0$. We make no square summability claim for this last geometric error.

## 3. Proof of (7)

On $K_m$, (6) bounds the $L^1(dm(c))$ norm of $A_m(c)=\|S_m(y)(c)\|_Y$ by $C_B E_m$. For a planar measurable set $W$ of finite area, uniformly in $x$,
$$
                     \int_W |t-x|^{-1}dm(t)\le 2m(W)^{1/2}.
$$
Use the centered disk of the same area. Thus the contribution on $K_m$ has weak $L^2$ norm at most $2 C_B E_m$ by integrating first on any superlevel set in $t$.

For $2+\delta\le|t|\le R$, take a disk of radius $\rho=\min(1,\delta/2)$ about $t$. Its full inverse under $P$ lies in $K_m$ by $|P(\Psi(w))-w^D|\le3$. There are $D$ disjoint inverse branches $z_i$ there by properness and absence of critical values. On each branch $A_m(z_i(u))|z_i'(u)|^2$ is subharmonic, being the norm of a holomorphic vector. Integrating against $1/|u-t|$ costs at most $2/\rho$ times the unweighted integral by monotonicity of the circular means. Off these disks the cost is at most $1/\rho$. This proves the uniform estimate on $K_m$.

On $DG>B$,
$$
            |1/(P-t)-\Phi^{-D}|\le C_R e^{-2DG}.
$$
Use (6) on $B+k<DG\le B+k+1$, $k\ge0$, and Cauchy–Schwarz on $U$. The resulting error is at most $C_{U,B,R} E_m$ on summing the geometric series. To compare the remaining test to $\mathbf1_{\{y>0\}}$, use $c=\Psi(w)$. In this variable the error multiplied by $\Psi'(w)$ is
$$
 \begin{aligned}
 &\sum_{j\ge-1}(-j)b_j
     \big(\mathbf1_{\{j<D,\,y\ge j/D\}}-\mathbf1_{\{y>0\}}\big)w^{-j-1}\\
 &\hspace{32mm}-\sum_{l\ge1}l\,d_l(y)w^{-D-l-1},
 \end{aligned}
$$
where $d_l(y)$ are the negative Laurent coefficients of a primitive of $S_m(y)$ composed with $\Psi$. Again by the primitive identity (8), the second line has joint $L^2(dy\,dm(w))$ norm at most $E_m$ on the exterior. The first line on $e^{B/D}<|w|<C_U$ has squared norm bounded by
$$
      \frac{C_U^2}D+
      \sum_{j\ge1}j b_j^2\min(1,j/D)\exp(-2Bj/D).
$$
This is summable in $m$. Indeed the weight has bounded sum over dyadic $D$, uniformly in $j$. Finally the remaining factor $|\Psi'|$ for change of area costs at most $m(U)^{1/2}$ by Cauchy–Schwarz on the actual preimage of $U$. This proves (7).

## 4. The trace and the remaining coefficient

Take $U$ to be a disk centered at zero that contains $K_m$ and all the roots, for all $m$ under consideration. By partial fractions
$$
         \int_U\frac{S_m(y)(c)}{P(c)-t}\,dm(c)
                    =m(U)\mathbf1_{\{y\ge-1/D\}}-\ell_m(y,t).
$$
Hence (7) proves (5) with error bounded by
$$
          \mathcal E_m(t)+m(U)D^{-1/2}+m(K_m)-a .
$$
Integrating the cumulative test in $y$ gives (1) since $Q_m=\int_{-1}^1 S_m(y)\,dy$. The almost-everywhere conclusion on all disks follows by a countable exhaustion.

For $|t|>2$,
$$
              L_m(1,t)=\int_{\mathbb C}\frac{t}{t-P(c)}\,dm(c)
$$
by partial fractions and $P(z)=t$ at the roots. The integral is absolutely convergent at infinity for $D>2$. Its part in $M$ gives (4) by bounded convergence. Here are details for the exterior. On any compact range $2+\delta\le |t|\le R$, use the inverse disks of §3. They lie outside $M$ and their total area tends to zero since they lie in $K_m\setminus M$. The same $2/\rho$ bound with the constant numerator gives convergence to zero on the disks. Elsewhere on the exterior, use bounded convergence on compact sets and $|P(c)|\ge(|c|-3)^D-3$ for $|c|$ large. These arguments give local uniformity, since away from the disks the integrand is bounded by a constant and tends to zero uniformly in the indicated targets for each fixed exterior $c$.

For an example of the information lost by the cancellation, take $\phi(x)=e^{-s x}$ in (3) for $s\in\mathbb C$. The full profile is
$$
       L_m(\phi,t)=(1-e^{-s})a+e^{-s}L_m(1,t)+o(1) .                \tag{8}
$$
The error is uniform on compact $s$ sets. Thus derivatives in $s$ at zero give no further independent coefficients. Even the whole function of this variable leaves the same scalar to evaluate. A fixed target inside the critical-value disk such as $t=0$ cannot be selected from the almost-everywhere assertion. That case is the reason for keeping the separate [center calculation](CenterInterpolation.md) with a different type of cutoff.
