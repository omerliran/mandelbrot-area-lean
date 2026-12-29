# Gamma moments for the quadratic return multipliers

Informal proof for review, 29 December 2026. Let $n\ge1$, $D=2^n$, $d=D-1$, and read all indices modulo $n$. Take separate parameters $\mathbf c=(c_0,\ldots,c_{n-1})$ in
$$
                 z_{i+1}=z_i^2+c_i,\qquad
                 v=\prod_{i=0}^{n-1}2z_i .
$$
At zero the $D-1$ nonzero orbits with marked phase have $z_i=\xi^{2^i}$, $\xi^d=1$. They all have multiplier $D$. Let $v_\xi$ be the corresponding multiplier germ, with $\log(v_\xi/D)$ zero at the origin. The single extra germ starts at $z_i=0$. We work first with the nonzero orbits.

## 1. A simultaneous Gamma formula

For $0\le j<n$ put
$$
 b_j=\frac{2^{n-1-j}}d,\quad
 a_i=\sum_{j=0}^{n-1} k_{i-1-j} b_j,\quad
 C_i=c_i\,\xi^{-2^{i+1}},
$$
where $k_i\in\mathbb N$ is a multi-index. Thus $\sum b_j=1$ and $2a_{i+1}=a_i+k_i$. For any complex $\rho$,
$$
 \boxed{\displaystyle
 \frac{d}{v_\xi-1}\left(\frac D{v_\xi}\right)^\rho
      =\sum_{\mathbf k\ge0}
          \prod_i \frac{(1+\rho+a_i)_{k_i}}{k_i!}\,C_i^{k_i}.}          \tag{1}
$$
Here the rising factorial is a polynomial even at nonpositive integers. This is an identity of analytic germs. Convergence on the full parameter set is a separate issue.

For a proof set $z_i=\xi^{2^i} x_i$ and
$$
 q_i=\frac{x_i^2}{x_{i+1}}=1-t_i,\qquad
 x_i=\prod_j q_{i+j}^{b_j},\qquad C_i=t_i x_{i+1}.
$$
The fractional powers equal one at the base point. The expression for $x$ follows by inverting $2I-S$, $Sx=(x_{i+1})_i$, in logarithms. In particular $v_\xi=D\prod_i q_i$. The logarithmic Jacobian from $t$ to $C$ is
$$
 \begin{aligned}
 \det\left(I-S(2I-S)^{-1}\operatorname{diag}(t_i/q_i)\right)
 &=\frac{\det(2I-S\operatorname{diag}(1/q_i))}{\det(2I-S)}\\
 &=\frac{v_\xi-1}{d\prod_i q_i}.
 \end{aligned}
$$
In the Cauchy coefficient integral for the left side of (1) this cancels the multiplier denominator. The remaining coefficient is that of $\prod t_i^{k_i}$ in $\prod q_i^{-1-\rho-a_i}$. The coordinate change is legitimate near zero since $C_i=t_i$ times a holomorphic unit equal to one there. Deforming the small product circles by those units preserves the winding around all coordinate hyperplanes. This proves (1).

The identity $2a_{i+1}=a_i+k_i$ gives
$$
   \prod_i (1+\rho+a_i)_{k_i}
            =\prod_i\frac{\Gamma(1+\rho+2a_i)}{\Gamma(1+\rho+a_i)}.     \tag{2}
$$
Use meromorphic continuation for any apparent singularity on the right. The product identity uses the cyclic coupling of the $a_i$. The separate factors can differ.

## 2. A positive law and an exact integrable cycle

Let $\rho>-1$ be real, $h=(1+\rho)/2$, and take independent
$$
            U_i\sim\Gamma(h+1/2,1),\qquad
            B_i\sim\operatorname{Beta}(h,h),\qquad Y_i=U_i B_i .
$$
The Gamma rate is one. Put $X_i=\prod_j Y_{i+j}^{b_j}$, so $X_i^2/X_{i+1}=Y_i$. Then
$$
 \boxed{\displaystyle
   \frac{d}{v_\xi-1}\left(\frac D{v_\xi}\right)^\rho
                =\mathbb E_\rho\exp\left(4\sum_i C_i X_{i+1}\right) .} \tag{3}
$$
In fact duplication gives
$$
 4^a\mathbb E_\rho Y_i^a
   =4^a\frac{\Gamma(h+1/2+a)\Gamma(h+a)\Gamma(2h)}
                    {\Gamma(h+1/2)\Gamma(h)\Gamma(2h+a)}
   =\frac{\Gamma(1+\rho+2a)}{\Gamma(1+\rho+a)}
                 \qquad(a\ge0).
$$
The power of $Y_i$ in the term $\mathbf k$ of the exponential is $a_i$. The series may be integrated absolutely when $\max |C_i|<1/4$, since the weighted arithmetic-geometric mean gives $\sum X_i\le\sum Y_i\le\sum U_i$. In particular the formula gives a single-valued continuation of the left-hand germ wherever $\max\Re C_i<1/4$.

At $\rho=0$, $Y_i$ has law $\Gamma(1/2,1)$ by its moments or the gamma splitting rule. The density of the $X_i$ is
$$
       d\,\pi^{-n/2} e^{-H(X)}\prod_i X_i^{-1/2}\,d^nX,\qquad
       H(X)=\sum_i X_i^2/X_{i+1}.
$$
Indeed the logarithmic Jacobian is $d$ and $\prod_i X_i=\prod_iY_i$.

For $\xi=1$ and all $c_i=-s/4$ with $s\ge0$, $v_1=(1+\sqrt{1+s})^n$. The continuation to this ray follows directly from the positive fixed point solution. Writing $\Delta=\{u_i>0,\ \sum_i u_i=1\}$ and $U$ for a Dirichlet vector with all parameters $1/2$, integration in the common radial variable yields
$$
    \boxed{\displaystyle
      \mathbb E (s+H(U))^{-n/2}
                 =\frac1{(1+\sqrt{1+s})^n-1}.}                         \tag{4}
$$
Thus for every $n$ we have evaluated a full cyclic integral with the true nearest-neighbor interaction. Equivalently set
$$
 K(x,y)=\frac{x}{\sqrt\pi\,y^{3/2}}e^{-x^2/y},\qquad x,y>0.
$$
It has Laplace transform $\int K(x,y)e^{-t y}\,dy=e^{-2x\sqrt t}$. The cyclic product of $K(X_i,X_{i+1})e^{-s X_i}$ integrated over the positive orthant is exactly (4), since the numerator $X_i$ cancels one power in the preceding denominator.

The same radial calculation in (3) gives all nonzero return branches at once. With the same $U$ and the powers chosen near zero,
$$
      \boxed{\displaystyle
      \frac1{v_\xi-1}
       =\mathbb E\left(H(U)-4\sum_i c_i\xi^{-2^{i+1}} U_{i+1}
                 \right)^{-n/2}.}                                    \tag{5}
$$
We have $H(U)\ge1$ by Cauchy-Schwarz. Thus (5) is also a convergent integral when $\max\Re C_i<1/4$. Its critical-value problem reappears when continuing beyond that region.

## 3. Removing the index denominator by positive laws

Use $M_t$ for the law of the vector $X$ in §2 when $\rho=t-1$, $t>0$. For $s_i\ge0$ set $c_i=-s_{i+1}/4$ and
$$
             V(s)=D/v_1,\qquad
             \mathcal L M_t(s)=\int e^{-\sum s_i x_i}\,dM_t(x).
$$
Then
$$
 \boxed{\displaystyle
  N_t=\frac{D M_t-M_{t+1}}{D-1}\ \text{ is a probability law},\quad
  \mathcal L N_t=V^t,\quad N_t*N_r=N_{t+r}.}                            \tag{6}
$$
This supplies a convolution semigroup in the **same** $n$ variables as the separate parameters.

Here is a direct positivity check. If $m_t$ denotes the one-coordinate law of $Y_i$, the moment formula gives
$$
             \frac{\mathbb E_{m_{t+1}}Y^k}{\mathbb E_{m_t}Y^k}
                       =\frac{t+2k}{t+k}=2-\frac{t}{t+k}.
$$
Thus $2m_t-m_{t+1}$ is the law of $YB$ with $Y\sim m_t$ and independent $B\sim\operatorname{Beta}(t,1)$. The moments determine these finite signed measures by the exponential tail. Consequently $m_{t+1}^{\otimes n}\le 2^n m_t^{\otimes n}$ as measures. The same comparison survives the common map $Y\mapsto X$, which proves positivity in (6). The total mass is one. Formula (3) gives the Laplace transform near zero by
$$
             \mathcal L M_t=\frac{d}{D}\frac{V^t}{1-V/D}.
$$

To see that this expression holds for the entire positive orthant, solve
$x_i=\sqrt{x_{i+1}+s_{i+1}/4}$ with all $x_i\ge1$. These updates take a large common interval into itself and have derivative at most $1/2$, so their cyclic composition has a unique fixed point in that interval. This branch is regular and continues the germ. Thus $\mathcal L N_t=V^t$ for all $s_i\ge0$, proving the semigroup assertion by uniqueness of Laplace transforms. Set $N_0=\delta_0$. As $t\downarrow0$ this extension is weakly continuous, since the first moments of $N_t$ are $t/4$ in each variable by differentiating at the origin.

Consequently
$$
                    M_t=\sum_{j\ge0}\frac{d}{D^{j+1}}N_{t+j}.         \tag{7}
$$
The right-hand side is a probability mixture with the required transform. Truncation at $j<K$ discards exactly $D^{-K}$ of its mass. This gives a representation of the inverse multiplier power itself,
$$
             \left(\frac D{v_\xi}\right)^t
                    =\int e^{4\sum_i C_i x_{i+1}}\,dN_t(x)            \tag{8}
$$
in the open product $\max\Re C_i<1/4$, with the same convention of continuation from the origin. This follows by (6), (3) and domination by $D M_t/d$. In particular phases need not be chosen again when varying $t$.

## 4. A separate positive law for each orbit point

In fact the convolution parameter may be chosen independently at every site. Fix $l$ and let $t>0$. Put $\rho_i=t b_{i-l}$, so $2\rho_i=\rho_{i-1}+t\mathbf1_{i=l}$. Use independent variables
$$
 W_i\sim\Gamma\left(\frac{1+\rho_{i-1}}2,1\right),\qquad
                 B\sim\operatorname{Beta}\left(\frac t{2d},1+\frac t2\right).
$$
Set $Y_i=W_i$ for $i\ne l$ and $Y_l=B W_l$, then $X_i=\prod_j Y_{i+j}^{b_j}$ as before. Denote this law of $X$ by $N_{l,t}$. It satisfies
$$
     \boxed{\displaystyle
    x_l^{-t}=\left(\frac{\xi^{2^l}}{z_l}\right)^t
       =\int e^{4\sum_i C_i X_{i+1}}\,dN_{l,t}(X).}                    \tag{9}
$$
In particular $N_{l,t}*N_{l,r}=N_{l,t+r}$ and the convolution over all sites at equal $t$ is $N_t$.

To prove this, keep the change of variables in §1 and put $A_i=a_i+\rho_i$. The Jacobian in the coefficient integral for $\prod q_i^{-\rho_i}$ now leaves two terms. Explicitly
$$
 \begin{aligned}
 [C^{\mathbf k}]x_l^{-t}
  &=\frac1d\left(D\prod_i\frac{A_i}{A_i+k_i}-1\right)
                   \prod_i\frac{(1+A_i)_{k_i}}{k_i!}\\
  &=\frac{t}{2d a_l+t}
                   \prod_i\frac{(1+A_i)_{k_i}}{k_i!}.               \tag{10}
 \end{aligned}
$$
Here $A_{i-1}+k_{i-1}=2A_i-t\mathbf1_{i=l}$.

After cyclic rearrangement the product of rising factorials becomes
$$
 \prod_i \frac{\Gamma(1+\rho_{i-1}+2a_i)}{\Gamma(1+\rho_i+a_i)}.
$$
Duplication gives the moments of $4W_i$ after normalization by the constant Gamma factors, which cancel in the product. The second numerator from duplication cancels the denominator for $i\ne l$. At $i=l$ it gives the extra ratio
$$
             \frac{(1+t/(2d))_{a_l}}{(1+tD/(2d))_{a_l}},
$$
using $(x)_a=\Gamma(x+a)/\Gamma(x)$. Multiplication by $t/(2d a_l+t)$ makes this exactly $\mathbb E B^{a_l}$. Thus (10) proves (9) with convergence on the same open product as in §2. Convolution follows by multiplication on the negative real orthant as in §3.

The limit at zero gives an explicit jump measure for each orbital logarithm. With expectation now in the unmodified $M_1$ of §3,
$$
 \boxed{\displaystyle
 -\log x_l
    =\frac1{2d}\int_0^1
        \mathbb E\left[\exp\left(4\sum_i C_i X_{i+1} r^{b_{l-i-1}}\right)-1\right]
                                                        \frac{dr}{r}.} \tag{11}
$$
Indeed for every nonzero $\mathbf k$ we have $a_l>0$, so differentiation of (10) at $t=0$ multiplies the $\rho=0$ coefficient in (1) by $1/(2d a_l)$. This is precisely the radial integral in (11). Absolute convergence holds near the origin since $a_l\ge1/d$ for each nonconstant term. Throughout $\max\Re C_i<1/4$ the small-$r$ difference has the integrable gain $r^{1/d}$ before division by $r$, by the exponential tails. This proves the continuation claim for (11).


## 5. The exact residue weights from integer loops

Specialize to $c_i=c$, $f_c(z)=z^2+c$. For $i,j\in\mathbb N$ define
$$
       (B_\rho)_{ij}
       =\begin{cases}
          \displaystyle\binom{2j+\rho}{2j-i}c^{2j-i},&i\le 2j,\\
          0,&i>2j.
         \end{cases}
$$
Traces of positive powers are coefficientwise finite. In a closed path of length $n$ and degree $m$, the sum of the state labels is $m$, so no state above $m$ is used. We get
$$
 \boxed{\displaystyle
    \sum_{\xi^d=1}\frac{(D/v_\xi)^\rho}{v_\xi-1}
                    =\operatorname{Tr} B_\rho^n .}                  \tag{12}
$$
Indeed summing (1) on the characters requires $d\mid\sum_i2^ik_i$ since $d$ is odd. This sum divided by $d$ is precisely $a_0$. Then all $a_i$ are integers by the backwards recurrence, and conversely every allowed integer loop gives $k_i=2a_{i+1}-a_i$. The factor at site $i$ in (1) is the entry from state $a_i$ to $a_{i+1}$ after removing its character.

For example the point law (10) gives an entirely positive coefficient formula. Put $Z_n=f_c^n(0)$, $z_*=(1-\sqrt{1-4c})/2$. For $m\ge0$,
$$
 [c^m]\left(\frac1{Z_n}-\frac1{z_*}\right)
   =\sum_{\substack{A_i\ge1\\ \sum A_i=m+1}}
    \frac1{2A_0-1}\binom{2A_0-1}{A_{n-1}}
                   \prod_{i=0}^{n-2}\binom{2A_{i+1}}{A_i}.           \tag{13}
$$
Terms with an invalid binomial are zero. In fact, summing $1/z$ over the roots of $f_c^n(z)-z$ gives $1/Z_n$ by the logarithmic derivative at zero. Remove $1/z_*$ and apply (10) with $l=0$, $t=1$ and the extra character $\xi^{-1}$. Surviving terms have $1+2\sum_i 2^ik_i$ divisible by $d$, equivalent to $A_0=a_0+D/(2d)$ being integral since $d$ is odd. This gives all $A_i$ integral, now strictly positive, with $\sum A_i=m+1$. Conversely the paths in (13) with valid binomials give precisely these indices. The character sum times the prefactor of (10) is $d/(2d a_0+1)=1/(2A_0-1)$.

For the area, put
$$
 K_n(c)=\frac1n\sum_{f_c^n(z)=z}\frac1{(f_c^n)'(z)}.
$$
This is a rational function. Since $(1-v^{-1})/(v-1)=v^{-1}$, restoring the small fixed point gives
$$
 \boxed{\displaystyle nK_n=(2z_*)^{-n}+
                \operatorname{Tr}B_0^n-D^{-1}\operatorname{Tr}B_1^n.} \tag{14}
$$
At $u=4c$ the two traces on the right, including the factor $D^{-1}$, count loops with the same degree weight $u^{\sum a_i}$ and respective transition weights from $j$ to $i$
$$
      P_{ij}=\frac{\binom{2j}{i}}{2^{2j}},\qquad
      Q_{ij}=\frac{\binom{2j+1}{i+1}}{2^{2j+1}} .
$$
Here the step runs from the column to the row, so traverse each path backwards. The $P$ step is a binomial count. The $Q$ step uses one extra trial and subtracts one success, discarding negative states. On each loop the $Q$ weight divided by the $P$ weight is exactly $\prod_i(2a_i+1)/(2a_i+2)$. Thus the difference of the traces after scaling has nonnegative coefficients and includes a specific loss at each state.

Only a finite part of these traces is needed at each $n$. Let $\Phi_p$ be the monic polynomial of centers of exact period $p$, so $Z_n=\prod_{p\mid n}\Phi_p$. Indeed the latter critical polynomial is monic and simple by reduction modulo two. Put
$$
                      \mathcal Q_n=\prod_{p\mid n}\Phi_p^{n/p},\qquad h=\deg \mathcal Q_n .
$$
At a center $b$ of period $p\mid n$ let $q=n/p$, and write the inverse multiplier chart of its component $U$ as $g_U(\lambda)=b+\sum_{j\ge1}b_{U,j}\lambda^j$. Near $b$,
$$
                 K_n=\frac1{q\lambda^q}+\text{holomorphic},
            \qquad \operatorname{Res}_b K_n=b_{U,q}.
$$
Indeed the $p$ marked points give the stated term. The other reciprocal multipliers are bounded there since an orbit with zero multiplier must contain the critical point. The residue follows by substitution $c=g_U(\lambda)$. These are the only poles, and at infinity all periodic points have modulus asymptotic to $\sqrt{|c|}$, so $K_n$ vanishes there. Hence $\mathcal Q_n K_n$ is a polynomial of degree less than $h$. Use (14) in degrees through $h-1$ at zero, including its principal part, and keep the coefficients of degrees $0,\ldots,h-1$ after multiplication by $\mathcal Q_n$. This recovers $K_n$ exactly.

By the disk area formula $\sum_{j\ge1}j|b_{U,j}|^2=|U|/\pi$ and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean),
$$
 \boxed{\displaystyle
   \frac{|M|}\pi=
    \sum_{n\ge1}\ \sum_{b:Z_n(b)=0}
        \operatorname{ord}_b(\mathcal Q_n)
                      \left|\operatorname{Res}_b K_n\right|^2 .}      \tag{15}
$$
The pole calculation identifies $K_n$ with the logarithmic coefficient of the critical derivative series in [CenterResidues](CenterResidues.md), since that function has the same principal parts and vanishes at infinity. In particular (12)–(14) obtain the correct *paired* series by finite binomial paths, without continuing each separate Gamma integral to the centers. The absolute square in (15) still needs to be taken at the same geometric root. The construction gives no closed evaluation of that last sum.

The [exact checks](check_cyclic_gamma.py) compare (1) and (10) with the original separate quadratic equations through total degree six for $n\le5$. They also check (13) and the entire rational function (14) against the critical recurrence for $n\le7$. For an alternative calculation keeping the physical parameter pairing during integration, see [CyclicBeta](CyclicBeta.md).
