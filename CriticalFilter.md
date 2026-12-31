# A finite algebraic filter on the critical orbit

31 December 2026. Informal. In the notation of [SatelliteAliases](SatelliteAliases.md), take $f_c(z)=z^2+c$, $x_j(c)=f_c^j(0)$, $dm_c=dA(c)/\pi$, $a=m_c(M)$. In a period-$p$ hyperbolic component $U$ let $g=g_U$ be the inverse multiplier, $b=g(0)$ its center and $s_U=|g'(0)|$. Here we use $m$ for a complex multiplier. Set
$$
         X_j(m)=x_{pj}(g(m)),\qquad
         J_U(m)=(\overline{g(m)}-\bar b)m g'(m)\quad(|m|=1).
$$

For each $k\ge1$ a linear combination of logarithmic derivatives of $X_j$, $k\le j\le3k$, gives an algebraic function $B_{U,k}$ with the following properties.

* In the disk $B_{U,k}=1+O(m^k)$ at zero, with no pole. The first error coefficient is universal and nonzero.
* Uniformly over all components, for any integer $q\ge C_0 k^3$,
$$
 \boxed{\displaystyle
 \left|\frac1q\sum_{m^q=1} J_U(m) B_{U,k}(m)-m_c(U)\right|
                                  \le C s_U^2\theta^k,\quad 0<\theta<1.} \tag{1}
$$
The sum uses **all** $q$th roots, including 1. The interior estimate, the grid size and the decay rate are independent of $p$. In particular (1) sums with the same relative error over **any** set of components. For the full family use $\sum_U s_U^2\le a$ and the [joint Lean theorem](swarm/exceptional/ZeroExceptional.lean). There is no bound on the discarded periods implicit in (1).

The same cancellation leads to a rational function in the parameter with explicit simple poles and an exact quadrature for **holomorphic** polynomials of degree growing quadratically with $k$ (§6). We separate this identity from the mixed area problem. Even if a finite algebraic sum in (1) is available for each period, we have no independent evaluation of the sum over all periods. In particular (1) retains the pairing with the conjugate of each individual root. We give a test of what would be lost in discarding it.

## 1. Definition

Let $E$ shift the positive integer $j$ forward by one, $\Theta=m\partial_m$, and interpret $\Theta\log X=m X'/X$ rationally with no branch of logarithm required. Define
$$
 \begin{aligned}
    W_k(m)&=(1-m^k)\prod_{d=1}^{k-1}(1-m^d)^2,\qquad
    V_k(m)=\sum_{i=0}^{k-1}m^i[t^i]\frac1{W_k(t)},\\
    D_k(m,E)&=(1-E)(1-m^{-k}E)\prod_{d=1}^{k-1}(1-m^{-d}E)^2,\\
    B_{U,k}(m)&=2m^{-k^2}V_k(m)
              \left.D_k(m,E)\Theta\log X_j(m)\right|_{j=k}.
 \end{aligned}                                                       \tag{2}
$$
Apply the derivative **before** the shift polynomial. For example
$$
      B_{U,1}=\frac2m\left(\Theta\log(X_1/X_2)
                              -m^{-1}\Theta\log(X_2/X_3)\right).
$$
On the grid, the required values of the inverse multiplier and its first derivative are algebraic by the polynomial multiplier equation and local algebraic branches, including at 1. The only other operations in (2) are rational operations on the critical orbit, its parameter derivative and the roots of unity.

## 2. The normalized inverse on a critical basin

Fix $0<|m|<1$. Use $F_m=f_{g(m)}^p$ and the periodic point $Z(m)$ of the critical immediate phase, continued from $Z(0)=0$. The return on this simply connected phase is proper of degree two with sole critical point zero. The Koenigs coordinate
$$
 K_m(y)=\lim_{j\to\infty}m^{-j}(F_m^j(y)-Z(m)),\qquad A(m)=K_m(0),
$$
is holomorphic in the immediate phase. Near a given nonzero multiplier use a local contraction factor smaller than $\sqrt{|m|}$, sum the divided quadratic errors and iterate compact subsets into that neighborhood. This also gives local holomorphic dependence on $m$. Here $A(m)\ne0$. In the disk coordinates of [NeutralMeans §2](NeutralMeans.md), the critical point has modulus $|m|/(1+\sqrt{1-|m|^2})<|m|$, the modulus of the other preimage of the fixed point. By Schwarz the critical orbit never lands on the fixed point. Apply local injectivity of $K_m$ there.

There is a jointly holomorphic inverse $h_m(s)$ for $|m|,|s|<1$, with
$$
 \begin{aligned}
     h_m(0)&=Z(m),\qquad h'_m(0)=A(m),\\
     F_m(h_m(s))&=h_m(ms),\qquad h_m(m^j)=X_j(m)\quad(j\ge1).
 \end{aligned}                                                       \tag{3}
$$
Indeed start with the local inverse at $A(m)s$. Extend it by lifting $h_m(ms)$ through the degree-two return, increasing the radius by $1/|m|$ until the unit disk is reached. The critical value $F_m(0)$ is avoided on the right since a hit would imply $m A(m)s=m A(m)$. The inverse relation gives injectivity in $s$ for $m\ne0$. The Taylor coefficients at zero depend holomorphically on $m\ne0$, and $|h_m|\le2$ gives joint holomorphy and removability at $m=0$.

To justify the specific critical values in (3), write $F_m(y)=G_m(y^2)$ with $G_m(t)=f_{g(m)}^{p-1}(t+g(m))$. Then
$$
 Z(m)=z_1m+O(m^2),\quad 2z_1G'_0(0)=1,\quad
 X_1(m)-Z(m)=-z_1m^2/2+O(m^3).
$$
These follow from $m=2Z G'_m(Z^2)$ and $G'_0(0)\ne0$. For small $m$, with $e_j=X_j-Z$, we have $e_{j+1}=m e_j+O(e_j^2)$ and $|e_j|\le C|m|^2(2|m|)^{j-1}$ for $j\ge1$. Summing the divided errors gives $A(m)=-z_1m/2+O(m^2)$. By quarter $X_1$ lies in the inverse disk for small nonzero $m$. Its Koenigs coordinate is $m A(m)$, hence $h_m(m)=X_1$. Analytic uniqueness and iteration prove the last part of (3). At $m=0$ the equation $F_0(h_0(s))=0$ gives $h_0\equiv0$.

For $m\ne0$ set $H_m=h_m/Z(m)$. It omits zero since $F_m\circ h_m$ is injective. With the logarithm zero at $s=0$, put
$$
                  \log H_m(s)=\sum_{\ell\ge1} a_\ell(m)s^\ell .
$$
These functions extend at $m=0$. In fact $H_m$ is normalized to one at $s=0$, and
$$
            |(\log H_m)'(s)|\le 4/(1-|s|^2)                        \tag{4}
$$
by quarter at each point using the omitted value. This also gives absolute bounds on compact subdisks independent of the parent.

## 3. A universal diagonal

On the full bidisk there is a holomorphic $R_m(z)$ with $R_m(0)=1$ and
$$
        H_m(s)=\sqrt{1-s}\,R_m(ms),\qquad
        R_0(z)=\sqrt{\frac2{1+\sqrt{1-z}}}.                         \tag{5}
$$
All roots here equal one at zero. To see this, the $p-1$ conformal phase maps after the first step give an inverse branch
$$
              I_m(z)=(f_{g(m)}^{p-1}|_{D_1})^{-1}(h_m(z))
$$
where $D_1$ is the next immediate phase, $D_1=D_0$ if $p=1$. It satisfies
$$
  I_m(m)=g(m),\qquad I_m(0)=g(m)+Z^2,\qquad
  h_m(s)^2=I_m(ms)-I_m(m).
$$
Write $L_m(z)=(I_m(z)-I_m(0))/I'_m(0)$, a normalized univalent function. Its Taylor coefficients depend holomorphically on $m\ne0$ by the inverse germ at the cycle, and it extends at zero by the uniform Koebe bounds. With $D_L(z,t)=(L(z)-L(t))/(z-t)$ extended on the diagonal, take
$$
                 R_m(z)^2=\frac{D_{L_m}(z,m)}{D_{L_m}(0,m)} .
$$
The quotient is nonvanishing by univalence, including in the limit at zero. Substitution proves the first equality of (5). This gives $H_0(s)=\sqrt{1-s}$. The local inverse defining $I_m$ near zero has nonzero limiting derivative as a function of $h_m$ since $G'_0(0)\ne0$. Therefore $L_0(z)=2(1-\sqrt{1-z})$ by the first-order expansion of $h_m(z)=Z(m)H_m(z)$. This yields the second equality of (5).

In particular, writing $\gamma_\ell=4^{-\ell}\binom{2\ell}\ell$,
$$
 a_\ell(m)=-\frac1{2\ell}+m^\ell r_\ell(m),\qquad
 r_\ell(0)=\frac{\gamma_\ell}{4\ell},\qquad
 \sup_{\ell,U,|m|<1}|r_\ell(m)|<\infty .                            \tag{6}
$$
Indeed $r_\ell(m)=[z^\ell]\log R_m(z)$ and
$z(\log R_0)'(z)=((1-z)^{-1/2}-1)/4$. To get the uniform bound, apply Cauchy to (4) at $|s|=1-1/\ell$ for $\ell\ge2$ and evaluate directly for $\ell=1$. This gives $|a_\ell|\le C$. Now use the order-$\ell$ zero in (6) and Schwarz.

## 4. Cancellation before any integration

At $0<|m|<1$, use (3) to write
$$
     \Theta\log X_j=\Theta\log Z+
                  \sum_{\ell\ge1}m^{j\ell}
                           (\Theta a_\ell+j\ell a_\ell).
$$
All manipulations converge locally normally. The first factor $1-E$ in (2) removes the common $\Theta\log Z$. The remaining terms have $a_\ell$ replaced by $u_\ell=(1-m^\ell)a_\ell$. Each squared factor with $d<k$ removes the term $\ell=d$ exactly, since the expression after removing $m^{j\ell}$ is affine in $j$. On $\ell=k$ the factor $1-m^{-k}E$ first produces $-k u_k m^{jk}$. The other factors and normalization therefore give the contribution
$$
          -2k V_k W_k a_k=V_k W_k(1-2k m^k r_k).                   \tag{7}
$$
In particular the constant is one.

For $\ell>k$ the shifts on $m^{j\ell}$ bring factors $m^{\ell-d}$ of positive degree. On $|m|\le r<1$ the sum of absolute coefficients of the resulting shift polynomial is at most $\prod_{\nu\ge1}(1+r^\nu)^2$. The shifted index is at most $3k$ and $u_\ell,\Theta u_\ell$ are uniformly bounded there by (6) and Cauchy. Also $|V_k(m)|\le\prod_{\nu\ge1}(1-r^\nu)^{-2}$. The total of the remaining terms is thus
$$
                  O_r\left(\sum_{\ell>k}(1+k\ell)
                     |m|^{k(\ell-k)}\right)=O_r(k^2|m|^k).
$$
The coefficient of $m^k$ in this remainder comes only from $\ell=k+1$ with no shifts after $1-E$. It is $2k(k+1)u_{k+1}(0)=-k$. Since $V_kW_k$ agrees with one through degree $k-1$ we have proved the exact local formula
$$
 \boxed{\displaystyle
 B_{U,k}=1-\left(k+[t^k]W_k(t)^{-1}+\frac{\gamma_k}2\right)m^k
                                    +O_k(m^{k+1}).}                \tag{8}
$$
For every fixed $0<r<1$ we also have
$$
       \sup_{U,\ |m|\le r}|B_{U,k}-1|\lesssim_r \theta_r^k,
                         \qquad 0<\theta_r<1.                     \tag{9}
$$
Indeed $1/W_k$ is uniformly bounded on any slightly larger compact disk, so the Taylor truncation error on $|m|\le r$ is exponentially small. Use (7) for the rest.

[Exact checks](check_critical_filter.py) verify (8) at all centers of periods one through four for several $k$. They work directly in the quotient by each exact center polynomial and lift both the marked equation and its multiplier equation. No approximate roots or fitted coefficients enter the check.

## 5. The grid and its error

The function $B_{U,k}$ extends analytically to $|m|<1+c_1/k^2$ for an absolute $c_1>0$. In the annulus $||m|-1|\le c_1/(2k^2)$ we have
$$
                          |B_{U,k}|\le C_1^k.                     \tag{10}
$$
To see this use [PhaseCusps §6](PhaseCusps.md) through time $3pk$. The marks involved are nonzero and pairwise distinct on this collar. At $m=1$ this still follows because a parabolic map cannot have a finite critical orbit. At $m=0$ the cancellation is already proved. In particular on disks of radius $c_2/k^2$ about each unit $\xi$ the ratios $X_j/X_{j+1}$ used after $1-E$ omit both zero and one.

On the inward radius at $m=(1-c_2/(2k^2))\xi$, the logarithms of the moduli of these ratios are $O(\log(2k))$ by (3) and (4). Thus throughout the concentric disk of half the radius
$$
                 |\Theta\log(X_j/X_{j+1})|
                                   \lesssim k^2\log(2k).
$$
Here are details of the uniformity. Select a holomorphic logarithm of the ratio with imaginary part at the inward point in $[-\pi,\pi]$. Scale the disk to unit size and divide the logarithm by $\log(2k)$. The value at the inward point is bounded. The functions omit $2\pi i\mathbb Z/\log(2k)$, hence are locally uniformly bounded. Indeed on any sequence take two distinct omitted values tending to distinct finite limits, normalize them by affine maps to zero and one, and use Montel. A meromorphic limit cannot have an isolated pole by Hurwitz for the reciprocals of the normalized maps, and the bounded base value rules out the identically infinite limit. Now apply Cauchy. Finally the total backward exponent in (2) is at most $2k^2$, the shift polynomial has coefficient absolute sum at most $4^k$ on the circle, and $V_k$ has coefficient sum $O(2^k)$ by evaluation of $1/W_k$ at $1/2$. This proves (10) after decreasing $c_1$.

Use [UniformContacts (1)](UniformContacts.md) to extend $J_U$ to a common annulus with bound $C s_U^2$ by replacing $\overline{g(m)}$ with $\overline{g(1/\bar m)}$. The constant Fourier coefficient of $J_U$ is $m_c(U)$ by Green. The corresponding coefficient of $J_U(B_{U,k}-1)$ is $O(s_U^2\theta^k)$ by moving to a fixed inner circle in the annulus and using (9). By (10) and Cauchy the nonzero coefficients of $J_U B_{U,k}$ at multiples $\ell q$ are bounded by
$$
                      C s_U^2 C_1^k e^{-c_3|\ell|q/k^2}.
$$
The $q$-point average keeps exactly these multiples and the constant coefficient. Sum the geometric tails and take $C_0$ sufficiently large to prove (1).

The grid can be rotated arbitrarily. In particular take $m^q=-1$ to avoid 1. Also one can drop $\bar b$ for **all periods up to $k$ at once** in (1), with a total exponentially small error. Indeed the constant Fourier coefficient of $m g' B_{U,k}$ is zero. The other coefficients at multiples of $q$ cost $C s_U C_1^k e^{-c_3 q/k^2}$ in total after increasing $C_0$. Since $|b|\le2$ and there are at most $2^{p-1}$ centers at period $p$, Cauchy–Schwarz gives $\sum_{p\le k}\sum_{U:p_U=p}s_U\le2^{k/2}\sqrt a$. Alternatively take $q\ge C_0 k^2(k+p)$ at period $p$ and sum this error over all periods. This controls the **signed** sum over the grid for each chart before summing over charts.

## 6. A rational identity across periods

Here one can actually take a full trace. Fix $p,k$ and put
$$
 \begin{aligned}
   D_k(m,t)&=\sum_{i=0}^{2k} d_i(m)t^i,\\
   w_{k,r}(m)&=2m^{-k^2} V_k(m)
                   \sum_{\substack{0\le i\le2k\\r\mid k+i}}d_i(m).
 \end{aligned}
$$
The second line is a polynomial in $1/m$ with no constant term. Let $\mathcal C_p(c)$ be the multiset of exact period-$p$ cycle multipliers at generic $c$, counted once per cycle and specialized by the multiplier polynomial at other parameters. For a center $b$ of exact period $d$ set $r_b=d/\gcd(d,p)$. Let $\mathcal B_p$ be the set of exact period-$p$ centers. For $2\le r_b\le3k$ put
$$
                     \tau_b=\sum_{m\in\mathcal C_p(b)}w_{k,r_b}(m).
$$
For every polynomial $Q$ of degree strictly less than $p(k^2-k+1)/2$ we obtain the finite identity
$$
       \boxed{\displaystyle
             \sum_{b\in\mathcal B_p}Q(b)
                 =-\sum_{2\le r_b\le3k}\tau_b Q(b).}               \tag{11}
$$
All centers on the right have period at most $3pk$. The weights use inverse multipliers at these actual centers, with no chart matching.

To prove it take the rational function
$$
   T(c)=
   \sum_{m\in\mathcal C_p(c)}
       2 m^{-k^2} V_k(m)
       \sum_{i=0}^{2k} d_i(m)
               \frac{x'_{p(k+i)}(c)}{x_{p(k+i)}(c)}.              \tag{12}
$$
Here the prime is in the parameter. The [multiplier polynomial](PeriodTrace.md) is defined over the rationals, and the sum of negative powers of its roots is rational in $c$. Its only possible finite poles come from a zero multiplier, hence from exact period-$p$ centers. A drop to a proper subperiod at multiplier zero is impossible by simplicity of the periodic equation. At each $b\in\mathcal B_p$ the vanishing multiplier is simple in $c$ since it is the inverse of $g$. Its term in (12) is
$$
               \frac{m'(c)}{m(c)}B_{U,k}(m(c)).
$$
Thus (8) gives a simple pole with residue one. For any other multiplier the common residue of the critical logarithmic derivatives cancels by $D_k(m,1)=0$. Indeed the center equations have simple roots and each subsequent multiple of the critical period has the same nonzero parameter derivative there, by the zero spatial derivative on return.

At another center $b$ of period $d$ this critical residue is one exactly for the indices satisfying $d\mid p(k+i)$, equivalently $r_b\mid k+i$. It is zero otherwise. This gives precisely $\tau_b$, with cancellation if $r_b=1$. There are no other poles. As $c\to\infty$ every periodic phase has modulus comparable to $|c|^{1/2}$ by the escape bound and $z_i^2=z_{i+1}-c$. Hence every multiplier in (12) has modulus comparable to $|c|^{p/2}$. The logarithmic derivatives are $O_{p,k}(1/|c|)$ so
$$
                      T(c)=O_{p,k}(|c|^{-1-p(k^2-k+1)/2}).
$$
The residue at infinity of $Q T$ is zero in the claimed degree range, proving (11).

The [finite checks](check_one_exterior.py) construct (12) by Newton sums, reduce the denominator and compare its partial fractions with the predicted weights at all participating centers for small $p,k$.

There is an arithmetic check on the denominators in (11). Each $\tau_b$ belongs to $\mathbb Z[1/2,b]$. Indeed let $E_d$ be the monic polynomial of centers of period $d$. The factorization $x_n=\prod_{d\mid n}E_d$ is integral by induction and monic division. Distinct $E_d$ have resultant $\pm1$. Over any residue field a zero of $x_n$ of true period $d$ has the same multiplicity in $x_n$ as in $x_d$, since $f_c^d(y)=x_d(c)+O(y^2)$ as a polynomial in $y$. Induction on divisors shows this root occurs only in $E_d$. This excludes every prime divisor of a cross-resultant.

For generic $c$, the monic polynomial of points of exact period $p$ has constant coefficient $E_p(c)$ by the same factorization of $f_c^p(z)-z$ in $z$. Thus
$$
                  \prod_{m\in\mathcal C_p(c)}m=\pm 2^{N}E_p(c)
$$
with $N$ the number of points of exact period $p$. The multiplier polynomial has coefficients in $\mathbb Z[c]$ by integrality and symmetry over $\mathbb Q(c)$. At $b$ in (11) the factor $E_p(b)$ is a unit in $\mathbb Z[b]$ by the resultant. The denominator claim now follows by the inverse power sums. This arithmetic concerns a holomorphic trace and imposes no such denominator bound on the area.

## 7. A test at period three

For period three the multiplier equation, written $u=m/8$, is
$$
            c^3+2c^2+(1-u)c+(1-u)^2=0 .
$$
For example, form the resultant in $z$ of $(f_c^3(z)-z)/(f_c(z)-z)$ and $m-8z f_c(z)f_c^2(z)$. Expanding gives the cube of $64$ times the displayed cubic, with the factor $64$ inside the cube. In particular the three charts $g_i(m)=\sum_{j\ge0}g_{i,j}m^j$ satisfy $\sum_i g_{i,j}=0$ for $j\ge1$.

At zero the cubic is irreducible with discriminant $-23$. Thus its Galois group is the full permutation group on three labels. Conjugation acts by a transposition $\sigma$. Each Taylor coefficient $g_{i,j}$ and each coefficient $B_{i,t}=[m^t]B_{U_i,k}$ belongs to the field of the corresponding center and transforms equivariantly. The continuous version of (1) at this period has terms
$$
                  \sum_i j\,g_{i,j} B_{i,t}g_{\sigma(i),j+t}
                       \qquad(j\ge1,\ t\ge0).                    \tag{13}
$$
The full rational trace average of **each** expression (13) vanishes. Relabeling $i$ after each permutation replaces $\sigma$ by the uniform average over the three transpositions. At each fixed $i$, these send $i$ to the three labels exactly once, and $\sum_j g_{j,n}=0$ for positive $n$. This is a termwise calculation on algebraic numbers. It makes no assertion that a field automorphism acts continuously on a series. In the physical embedding (13) sums absolutely for each $k$ and tends in total to the strictly positive period-three area as $k\to\infty$ by (9).

There is already a difference in the coefficient with $j=1,t=0$. Write $P(c)=c^3+2c^2+c+1$, let $b_*$ be its real zero and $s(b)=(b+2)/(8P'(b))$. Implicit differentiation and Newton sums give
$$
     \sum_{P(b)=0}s(b)^2=-\frac{13}{736},\qquad
     \sum_{P(b)=0}|s(b)|^2=3s(b_*)^2+\frac{13}{736}.
$$
For the first equality multiply by $64\operatorname{disc}(P)$ and sum $(b+2)^2(-4b-3b^2)$ over the roots. For the second use the conjugate pair and the vanishing sum of the slopes. The physical expression is genuinely cubic. A rational value of $s(b_*)$ would give a nonzero equation in $b_*$ of degree at most two, and an element of a cubic field with rational square must be rational.

Thus (11) cannot be applied to (13) by simply taking a full algebraic trace. That operation loses the entire period-three contribution. A mechanism to keep the distinguished real embedding while evaluating the mixed sum, or an independent relation among periods, is still missing.
