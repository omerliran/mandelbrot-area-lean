# Cross terms between distinct primitive periods

Informal proof for review, December 28, 2026. Here the angular Dirichlet pairing between different period classes can be summed before taking the parameter average. It vanishes whenever neither period divides the other. In all other off-diagonal cases the entire answer is an explicit log of a polynomial. We keep track of the signed parameter moment separately.

Write $f=f_c$, $f_c(Y)=Y^2+c$, $dm=dA/\pi$, $W=1/x$, $c=\Psi(W)$, $C=xc$, with $\Psi$ the normalized exterior parameter map. At a harmonic landing take $Y=\psi_c(1/s)$ where $\psi_c$ is the dynamic exterior map. Use the odd germs
$$
 H_j(Y)=\operatorname{atanh}\frac{Y}{f^j(Y)},\qquad
 G_n(Y)=\sum_{j\mid n}\mu(n/j) H_j(Y)
       =\sum_{\ell\ge1\ {\rm odd}}g_{n,\ell}(c) s^\ell .
$$
Here $\mu$ denotes the arithmetic Möbius function. The definition of $g_{n,\ell}$ uses $Y=\psi_c(1/s)$, so
$$
      H_j(\psi_c(1/s))
           =\operatorname{atanh}\frac{\psi_c(1/s)}{\psi_c(1/s^{2^j})}.
$$
It follows that the coefficients are rational polynomials in $c$ with degree at most $(\ell-1)/2$ using the degree bound for the dynamic Laurent coefficients. In particular $H_j$ begins with $s^{2^j-1}$. These are the odd logarithms of the two orientations in [PairLog](PairLog.md). The derivative here first acts on $s$.

## 1. An angular evaluation

Define the monic polynomials
$$
       B_n(Y,c)=\prod_{j\mid n}(f^j(Y)-Y)^{\mu(n/j)},\qquad
       R_{nm}(c)=\operatorname{Res}_Y(B_n,B_m).
$$
Their elementary properties are checked in §2. For $n\ne m$,
$$
 \boxed{\quad
   \lim_{\rho\uparrow1}\sum_{\ell\ge1\ {\rm odd}}
       \ell\,\rho^{2\ell}g_{n,\ell}(c)\overline{g_{m,\ell}(c)}
                =-\log|R_{nm}(c)|.
     \quad}                                                       \tag{1}
$$
This holds at every $c\in M$ for which the filled Julia set $K_c$ has zero area and the two polynomials are relatively prime. In particular it holds at almost every harmonic landing, by the [nullity statement used here](MandelbrotArea/FaberPullInteriorIdentity.lean). No diagonal convergence is asserted.

Indeed the germ $G_n$ equals
$$
       \tfrac12\log\frac{B_n(-Y,c)}{B_n(Y,c)}
              =\sum_{B_n(a,c)=0}\operatorname{atanh}(a/Y)
$$
with roots counted with multiplicity. The roots lie on periodic orbits and so do their images under $f$, which permutes each multiset by the generic identity in §2. Their negatives lie in $K_c$ as well. Each log difference has an analytic determination vanishing at infinity in the dynamic exterior.

For $a\ne\pm b$,
$$
 \int_{\mathbb C}
    \left(\operatorname{atanh}(a/Y)\right)'
    \overline{\left(\operatorname{atanh}(b/Y)\right)'}\,dm(Y)
                   =\log\left|\frac{a+b}{a-b}\right|.             \tag{2}
$$
The integrand is absolutely integrable. To verify the constant, use
$$
 \int_{|Y|<R}\frac{dm(Y)}{(Y-a)(\bar Y-\bar b)}
                  =2\log R-2\log|a-b|+o(1).
$$
Indeed integrate $\partial_{\bar Y}\log|Y-b|^2$ against $1/(Y-a)$ with small disks about $a,b$ deleted, then shrink the disks. The outer circle gives $2\log R+o(1)$, the inner circle at $a$ gives $-\log|a-b|^2$ and the one at $b$ gives zero. Now use the half difference of the poles at $-a,a$ and likewise for $b$.

If $a$ ranges over $B_n$ and $b$ over $B_m$ with no common root, $a=-b$ is impossible since two periodic points with the same image coincide. The product of all $a+b$ equals one by $f(a)-f(b)=(a-b)(a+b)$ and the two permutations. The product of all $a-b$ is $R_{nm}$. Thus the sum of (2) is exactly the right side of (1). The left side at $\rho<1$ is the same integral on $\psi_c(\{|u|>1/\rho\})$ by conformal change of variables and Parseval. Let $\rho$ increase to one and use area nullity.

## 2. The resultant

Let $\nu_n=\sum_{j\mid n}\mu(n/j)2^j$ and let $\Phi_d$ be the ordinary cyclotomic polynomial. With $1\le n<m$ we have
$$
 R_{nm}(c)=
 \begin{cases}
  1,& n\nmid m,\\
  \displaystyle\prod_{B_n(a,c)=0}\Phi_d((f^n)'(a)),&m=dn .
 \end{cases}                                                       \tag{3}
$$
The monic polynomials $B_n$ belong to $\mathbb Z[c][Y]$, of degree $\nu_n$ in $Y$. Indeed for generic $c$ the roots of $f^n(Y)-Y$ are simple, since this holds at $c=0$. They split by least period, so division by the product of the already constructed proper factors is exact over the rational function field. Monicity makes the same division integral. In particular $f$ permutes the roots of $B_n$ at generic $c$. This multiset assertion specializes by polynomial identities in the roots.

For $n\nmid m$, put $r=m\bmod n$. Since $f^m=f^r$ on the roots of $B_n$,
$$
            \prod_{j\mid m} R_{n j}=\prod_{j\mid r}R_{n j}.
$$
Use induction on the larger index of an incomparable pair. Every proper divisor on either side which is incomparable to $n$ contributes one. The comparable divisors on both sides are exactly those dividing $\gcd(n,m)$, so they cancel. The interchange of the two indices has no sign since all the $\nu_n$ are even.

If $m=dn$ with $d>1$, first take generic $c$. At each root $a$ the factors $f^j(Y)-Y$ with $n\mid j$ cancel their simple zeros in the Möbius product for $B_m$, since $\sum_{e\mid d}\mu(d/e)=0$. The remaining derivative factors are
$$
    \prod_{e\mid d}(((f^n)'(a))^e-1)^{\mu(d/e)}
                      =\Phi_d((f^n)'(a)).
$$
The product of the other factors over $a$ is one. Indeed, for $j\mid m$ with $n\nmid j$, only $R_{nk}$ for $k\mid j,\ k\mid n$ matter by the first part. For each proper divisor $k$ of $n$ the combined exponent is
$$
       \sum_{k\mid j\mid m}\mu(m/j)
          -\sum_{n\mid j\mid m}\mu(m/j)=0.
$$
This proves (3) by specialization.

All zeros of $R_{n,dn}$ lie in $M$, since a cycle with multiplier of modulus one cannot occur for an escaping critical point. Each periodic point $a$ satisfies $a^2=-c+O(\sqrt{|c|})$ as $|c|\to\infty$, uniformly in the period. This follows by the escape bound beyond $2\sqrt{|c|}$ for large $|c|$. Hence with $\varphi$ the Euler totient and $D=n\nu_n\varphi(d)/2$,
$$
             \deg_c R_{n,dn}=D,\qquad
             |\operatorname{lc}_c R_{n,dn}|=4^D.                    \tag{4}
$$
In fact the absolute value of every multiplier in (3) is asymptotic to $2^n|c|^{n/2}$.

## 3. Every fixed phase weight

Let $A_{nm}(\theta)$ denote (1) at the parameter $\Psi(e^{i\theta})$. Write $\mathbb E_\theta$ for normalized circular average. For $n<m$ incomparable all these pairings vanish. For $m=dn$ we obtain
$$
 \begin{aligned}
  \mathbb E_\theta A_{nm}&=-2D\log2,\\
  \mathbb E_\theta e^{ik\theta} A_{nm}
       &=\frac1{2k}\sum_{R_{nm}(b)=0} F_k^M(b),\qquad k\ge1,           \tag{5}
 \end{aligned}
$$
where $F_k^M$ is the monic parameter Faber polynomial. Thus the nonconstant Fourier coefficients are rational and can be evaluated by polynomial arithmetic alone.

To justify all integrals, the absolute integral of $1/(|Y-a||Y-b|)$ over $|Y|\le8$ for bounded $a,b\in K_c$ is at most $C_0(1+\log^+(1/|a-b|))$. Split at twice the separation from $a$, rescaling the inner portion. The tail in (2) is bounded uniformly by decay of the two differences. Summing the bounds for the four sign choices, all distances are at most four, their opposite-sign product is one and their same-sign product in absolute value is $|R_{nm}|$. Thus a bound for the sum of the absolute integrals is
$$
                C_{nm}\big(1+\log^+(1/|R_{nm}(c)|)\big).
$$
This is integrable since the logarithmic potential of parameter harmonic probability is zero on $M$. In particular one may integrate before taking the Abel limit.

Factor the polynomial and expand the logarithms by the defining identity
$$
       \log\frac{\Psi(W)-b}{W}
                   =-\sum_{k\ge1}\frac{F_k^M(b)}{kW^k}.
$$
Real parts on $|W|=R>1$ converge in $L^1$ to the boundary real parts. Indeed the positive parts are uniformly bounded near the circle, radial limits exist almost everywhere, and the mean is zero both before and after passage. Apply convergence of integrals to a constant minus the real part. This and (4) give (5). Rationality follows from the rational Laurent series of $\Psi$ and Newton sums for $R_{nm}$.

For example $R_{12}=4c+3$. With $T=\mathbb E_\theta$ denoting the same harmonic average, the Gram entries are
$$
  T A_{12}=-2\log2,\qquad
  T(e^{i\theta}A_{12})=-1/8.
$$
Here $F_1^M(c)=c+1/2$.

For every fixed $n$ the entire sequence of the constant averages has a simple Dirichlet series. For real $u>2$ one has
$$
 \sum_{d\ge2} \frac{T A_{n,dn}}{d^u}
      =-n\nu_n\log2\left(\frac{\zeta(u-1)}{\zeta(u)}-1\right).        \tag{6}
$$
Indeed (5) reduces the statement to the ordinary totient series, obtained by summing $\sum_{d\mid k}\varphi(d)=k$. This sum is over different primitive periods and contains no self-energy.

## 4. The planar sum gives an indicator function

We now use the **whole-plane** version of the pairing. Write
$$
       I_{nm}(c)=\int_{\mathbb C}G_n'(Y)\overline{G_m'(Y)}\,dm(Y)
                  =-\log|R_{nm}(c)|,
$$
with derivative in $Y$. This version holds also when $K_c$ has positive area, indeed at all parameters off the finite set where $R_{nm}=0$. As always for this formula the order is to integrate the signed pair at a fixed parameter first. Define
$$
 \begin{aligned}
 S_n(c)&=\frac{\tfrac12 I_{n,4n}(c)-I_{n,2n}(c)}{n},\\
 \mathcal L_N(F)&=\frac1{\log N}\sum_{n<N}(1-n/N) F_n .
 \end{aligned}
$$
Then
$$
 \boxed{\displaystyle
       \mathcal L_N(S)\longrightarrow\mathbf1_M
             \quad\text{in }L^1(B,dm)
                   \text{ on each fixed parameter disk }B.}         \tag{7}
$$
In particular (5) gives $T S_n=0$ at **every** period, while (7) gives
$$
   \frac{|M|}{\pi}=\lim_{N\to\infty}
      \mathcal L_N\left(\frac{J(R_{n,2n})-\tfrac12 J(R_{n,4n})}{2n}\right),
       \qquad J(R)=\sum_{R(b)=0}|b|^2.                               \tag{8}
$$
Here we use a disk centered at zero containing $M$ and the elementary identity
$\int_{|c|\le R}\log|c-b|\,dm(c)
=R^2(\log R-1/2)+|b|^2/2$ for $|b|\le R$. Both leading terms cancel by (4). The families in (8) consist of the multiplier $-1$ and the two multipliers $\pm i$, counted with the multiplicities in (3). Formula (8) also follows from [LinearPhase](LinearPhase.md), which estimates the integrated scalar. We prove (7) to retain the whole parameter distribution.

To prove (7), take $\rho>1$ within the common extension radius in [PeriodTrace (5)](PeriodTrace.md). Write $\lambda_L$ for the multiplier of a cycle $L$ of exact period $p_L$ and count cycles once. For $j\ge1$ set
$$
       U_{p,j}(c)=\Re\sum_{p_L=p,\ |\lambda_L|>\rho}\lambda_L^{-j}.
$$
We claim that for each fixed positive $j$
$$
         \mathcal L_N(U_{\bullet,j})
                \longrightarrow\mathbf1_{j=1}\mathbf1_M
                    \qquad\text{in }L^1(B,dm).                     \tag{9}
$$
At angle zero the [transfer estimate (5)](OrbitOrders.md) at order $j$ gives (9) initially with $U_{n,j}$ replaced by
$$
       \sum_{pl=n}\frac{1}{l}
                \Re\sum_{p_L=p,\ |\lambda_L|>1}\lambda_L^{-jl}.
$$
Indeed a cycle of period $p$ contributes $p$ fixed points of the $n$th iterate with derivative $\lambda_L^l$. The comparison sequence at an attracting parameter of period $p_0$ is $\mathbf1_{p_0\mid n}\,p_0/n$ for $j=1$ and zero for higher orders. Its logarithmic mean tends to one for $j=1$, bounded by the normalized harmonic sum. At escape parameters the comparison is zero. Use the [exceptional nullity theorem](swarm/exceptional/ZeroExceptional.lean).

The part on $1<|\lambda_L|\le\rho$ costs $O(1)$ before division by $\log N$. Indeed the absolute sum over $l$ is bounded there by $-\log(1-|\lambda_L|^{-1})$, integrable on the multiplier annulus. Apply PeriodTrace (5) and sum the areas of the disjoint components. For $|\lambda_L|>\rho$ the terms with $jl\ge6$ altogether cost $o(\log N)$ in $L^1$ before that division. For each such cycle the absolute sum of these terms is bounded by $C_\rho|\lambda_L|^{-6}$, and the sum of this bound over a dyadic period block tends to zero in $L^1$ by [CyclePacking (3)](CyclePacking.md).

For $j\ge6$ the claim follows directly from the same bound. Descend from $j=5$ through $1$. Each remaining term with $l\ge2$ is
$$
            \frac{\log(N/l)}{l\log N}\,\mathcal L_{N/l}(U_{\bullet,jl}),
$$
which tends to zero by descent, since $jl>j$. The weights are defined for real cutoffs. This proves (9).

By (3), for generic parameters
$$
 S_n(c)=\sum_{p_L=n}
       \left(\log|1+\lambda_L^{-1}|
                  -\tfrac12\log|1+\lambda_L^{-2}|\right).
$$
The summand extends continuously at zero and has only integrable log singularities at $-1,\pm i$. On $|\lambda_L|\le\rho$ use PeriodTrace (5) as before. Otherwise expand in inverse powers through order five. The coefficient of $\Re(\lambda_L^{-1})$ is one, the remaining coefficients are fixed reals and the error costs $O_\rho(|\lambda_L|^{-6})$. Thus (9) gives (7).

## 5. All finite means

Both (7) and (9) hold in every finite $L^q(B,dm)$, $1\le q<\infty$. Here is the extra estimate needed. Write $b$ for a center, $U_b$ for its component, $g_b$ for its inverse multiplier and $s_b=|g_b'(0)|$. For a compactly supported nonnegative weight $H$ on $|v|\le\rho$, and $q>1$,
$$
   \left\|\sum_{L} H(\lambda_L)\right\|_{L^q(B)}
                   \le C_{q,r}\|H\|_{L^r(\{|v|\le\rho\})}
                   \qquad(r>q).                                  \tag{10}
$$
Sum over every finite periodic orbit, once per cycle. Indeed the multiplier chart extends past $\rho$, with $|g_b'|\le C s_b$ on a slightly larger disk. Its normalized family $(g_b-b)/s_b$ is normal there, with limiting functions nonconstant by the derivative at zero. It therefore has bounded valence on the smaller closed disk. Otherwise take a convergent subsequence and a converging sequence of target values, then count zeros on an intermediate circle avoiding zeros of the limit, a contradiction.

Let $q',r'$ be the conjugate indices. Test against $F\ge0$ in $L^{q'}$ extended by zero. By the multiplier polynomial identity of PeriodTrace, change variables with multiplicity and apply Hölder in measure $|g_b'|^2dm$. With $D_b$ a disk centered at $b$ of radius $C s_b$ containing the chart image, the result is at most
$$
       C'\|H\|_r \sum_b s_b^{2/r}
                      \left(\int_{D_b} F^{r'}dm\right)^{1/r'} .
$$
The disks $D_b^0$ of radii $s_b/8$ lie in the disjoint components by Koebe. On each $D_b^0$ the Hardy–Littlewood maximal function of $F^{r'}$ dominates a fixed multiple of its mean on $D_b$. Hence the sum is bounded by a constant times
$$
          \int_{\cup_b D_b^0}\big(\mathcal M F^{r'}\big)^{1/r'} dm
                            \le C''\|F\|_{q'} .
$$
The last inequality uses $q'/r'>1$ and the bounded total area. This proves (10), first for finite periods then by monotone convergence. It applies to each of the logarithmic weights in §4. CyclePacking and OrbitOrders already use all finite $L^q$ bounds, so the same proof gives the asserted extension.

## 6. Three iterates suffice for the whole-plane pairing

It is possible to remove every primitive-period filter in the integrand. Put
$$
   D_n=H_n-\tfrac32 H_{2n}+\tfrac12 H_{4n},\qquad
   V_n(c)=\frac1n\int_{\mathbb C}
                    H_n'(Y)\overline{D_n'(Y)}\,dm(Y).
$$
Then
$$
 \boxed{\quad
   \mathcal L_N(V)\ \longrightarrow\ \mathbf1_M
                  \quad\text{in every finite }L^q(B,dm).
       \quad}                                                     \tag{11}
$$
Further, replacing just $H_n'$ in this integral by $G_n'$ gives $S_n$ exactly. Indeed
$$
 D_n=\tfrac12(H_{4n}-H_{2n})-(H_{2n}-H_n).
$$
In the second difference the primitive indices divide $2n$ but do not divide $n$, so the only one comparable with $n$ is $2n$. In the first difference the only one comparable with $n$ is $4n$. All incomparable pairings vanish even in the full plane by (2)–(3).

For $H_n$ itself, at a generic parameter take all the roots $a$ of $f^n(Y)-Y$ and put $v_a=(f^n)'(a)$. The differences $H_{2n}-H_n$ and $H_{4n}-H_{2n}$ correspond respectively to the polynomials
$$
      \frac{f^{2n}(Y)-Y}{f^n(Y)-Y},\qquad
      \frac{f^{4n}(Y)-Y}{f^{2n}(Y)-Y}.
$$
Their values at $a$ are $1+v_a$ and $1+v_a^2$. Since the respective root sets are invariant under $f$ and disjoint from the first set, the two products of sums of roots across sets again equal one. Thus
$$
 \begin{aligned}
  V_n(c)&=\frac1n\sum_{f^n(a)=a}L(v_a)
           =\sum_{pl=n}\frac1l\sum_{p_L=p} L(\lambda_L^l),\\
  L(v)&=\log|1+v|-\tfrac12\log|1+v^2| .
 \end{aligned}                                                     \tag{12}
$$
In the cycle subscript the letter $L$ denotes a cycle, separately from the displayed scalar function. The generic statement suffices for the asserted integrals.

For $|v|<1$, $L(v)=\sum_{k\ge1}d_k\Re v^k$ with $d_1=1$, $|d_k|\le 2/k$. Also $L(v)=L(1/v)$ for $v\ne0$. On $|v|\le\rho$ we have the integrable majorant for repetitions
$$
       \sum_{l\ge1}\frac{|L(v^l)|}{l}
          \le C\left(1+\log^2\!\left(1-\min(|v|,|v|^{-1})\right)\right)
$$
away from the unit circle and zero, by bounding the double series by $2\sum_{l\ge1}[-\log(1-u^l)]/l$ at $u=\min(|v|,|v|^{-1})$. Split at $l=(1-u)^{-1}$ and use geometric decay above the split. This weight belongs to every finite $L^r$ on the multiplier disk. Use (10) to drop the weak multipliers.

On $|\lambda_L|>\rho$ expand $L(\lambda_L^l)$ in inverse powers. Orders $kl\ge6$ cost at most a constant times $|\lambda_L|^{-6}$ altogether on a fixed cycle, so disappear by CyclePacking. Each of the finitely many terms left is handled by (9) with the cutoff $N/l$. Only $k=l=1$ survives. This proves (11).

There is a contrast between (11) and any fixed finite list of angular coefficients. Indeed the exterior series for $H_n$ starts at $s^{2^n-1}$. At a null-filled harmonic landing, evaluating the full-plane integral in the dynamic coordinate requires precisely such high frequencies. The harmonic mean of $V_n$ is nevertheless zero for every $n$ by (5), or by comparing the two monic quotients at infinity as in (4).

## 7. A fixed combination works on a single band

One can remove the logarithmic averaging in (7) and (11). This part needs the multiplier charts, CyclePacking, the fixed point residue theorem and exceptional nullity. It is independent of the transfer determinants of OrbitOrders. Compare the single-band rational functions of [PeriodBands](PeriodBands.md). The functions here are logarithms of ratios of periodic resultants.

Use seven rational coefficients
$$
 \beta_j=-\frac{\varphi(j)}j\quad(1\le j\le5),\qquad
      \beta_6=\frac{214}{15},\qquad \beta_7=-\frac{54}5 .
$$
They have $\sum\beta_j=\sum j\beta_j=0$. Put
$$
 \begin{aligned}
       W_*(v)&=\sum_{j=1}^7\beta_j\log|1-v^j|,\\
       T_n(c)&=-\frac1n\int_{\mathbb C} H_n'(Y)
                \overline{\sum_{j=1}^7\beta_j H_{jn}'(Y)}\,dm(Y),\\
       \eta_n(c)&=\frac pn\mathbf1_{p\mid n}
           \quad\text{on components of period }p,\qquad
                    0\quad\text{elsewhere}.
 \end{aligned}
$$
Then for every $1\le q<2$,
$$
   \boxed{\displaystyle
     \left\|\sum_{N<n\le 2N}|T_n-\eta_n|\right\|_{L^q(B)}
          \longrightarrow0 .}                                      \tag{13}
$$
Thus the estimates work also with arbitrary bounded weights on a band. In particular
$$
 \boxed{\displaystyle
       \sum_{N<n\le2N}T_n\longrightarrow(\log 2)\mathbf1_M,\qquad
       \frac1N\sum_{N<n\le2N} n T_n\longrightarrow\mathbf1_M
             \quad\text{in }L^q(B).}                               \tag{14}
$$
Indeed substitute $\eta_n$ and use the harmonic sum or count on multiples of a fixed $p$. The results are uniformly bounded, so use dominated convergence and exceptional nullity.

The two vanishing sums ensure respectively that the second factor has no common poles with $H_n$ at generic $c$ and that $W_*(v)=W_*(1/v)$. As in (12), the product formula gives
$$
       T_n=\frac1n\sum_{f^n(a)=a} W_*(v_a).
$$
Indeed $(f^{jn}-Y)/(f^n-Y)$ has value $(v_a^j-1)/(v_a-1)$ there. For $|v|>\rho$, the coefficient of $\Re v^{-k}$ in $W_*$ is $-k^{-1}\sum_{j\mid k}j\beta_j=1$ through $k=5$. Consequently
$$
  E(v)=W_*(v)-\Re\frac1{v-1}-\mathbf1_{\{|v|<1\}}
              =O_\rho(|v|^{-6})\qquad (|v|>\rho).                  \tag{15}
$$
The sum of $1/(v_a-1)$ vanishes by the residues of $1/(f^n(Y)-Y)$, which has no residue at infinity. The indicator contributes exactly $\eta_n$ after division by $n$. Thus
$$
 \sum_{N<n\le2N}|T_n-\eta_n|
   \le \sum_{\substack{L,l\\N<p_L l\le2N}}
                       \frac{|E(\lambda_L^l)|}l .
$$
First take $|\lambda_L|>\rho$. For each fixed $l$ use (15) and bound its part by $C_\rho\rho^{-6(l-1)}/l$ times the sum in CyclePacking (3) with block endpoint $2N/l$. That sum tends to zero in $L^q$ at fixed $l$ and is uniformly bounded over all endpoints. Summation proves convergence of this part.

For $|\lambda_L|\le\rho$ the sum over **all** cycles in this range and all $l\ge1$ of $|E(\lambda_L^l)|/l$ already belongs to $L^q(B)$. To see this take $q<r<2$ and substitute $w=v^l$,
$$
  \int_{|v|<\rho}|E(v^l)|^r dm(v)
    =\frac1l\int_{|w|<\rho^l}|E(w)|^r |w|^{2/l-2}dm(w)
    \le \frac{C_r}l .
$$
Indeed $E(w)=O(|w|)$ near zero, (15) gives decay at infinity, and on compact annuli only logarithmic singularities and one simple pole bound occur. Minkowski shows $\sum_l |E(v^l)|/l\in L^r$ on the multiplier disk. Now apply (10), using any exponent strictly between $1$ and $r$ if $q=1$. Dominated convergence gives the claim on a moving band and finishes (13).

The same conclusions hold for **every finite** $q$. This uses the cancellation at contacts in [PeriodBands §§3–5](PeriodBands.md), so we give the distinction from the preceding shorter proof. Discard from $T_n$ all $|\lambda_L|<\rho$. Their absolute band cost goes to zero in each finite $L^q$ by (10) applied to the integrable powers of the majorant for $L$ in §6, with $W_*$ in place of $L$. Indeed $W_*$ has the same $O(1/k)$ coefficient bound, is invariant under inversion, and that argument sums *all* repetitions before restriction to a moving band. On strong cycles replace $W_*(\lambda_L^l)$ by $\Re(1/(\lambda_L^l-1))$ using the strong bound of (15) as before. The full residue sum gives the negative of the weak pole part.

In [PeriodBands (14)](PeriodBands.md) the weights $w(n)$ there may be any measurable $w(n,c)$ bounded by one, for the estimate on a fixed disk in parameter space. To verify, the two removed terms at a common pole always have the same $n$, so cancellation is pointwise before integration, with the same factor. Both bounds of (13) there only use the moduli of the weights, and the passage by (7) there only uses support and norm bounds. One can therefore choose the signs of each real error at each $n,c$ itself. This gives (13) here in every finite $L^q$, by taking real parts. As in PeriodBands the disk for the local estimates can be enlarged by an arbitrary fixed amount.

For the resulting root formula let
$$
 R^{[j]}_n(c)=\operatorname{Res}_Y\left(f^n(Y)-Y,
                              \frac{f^{jn}(Y)-Y}{f^n(Y)-Y}\right).
$$
These are integer polynomials. Their degrees in $c$ are $n\,2^{n-1}(j-1)$ and leading coefficients have modulus four to that power by the same proof as (4). Their roots are parabolic parameters, since a root requires $v_a\ne1$ with $v_a^j=1$. Hence
$$
  \boxed{\displaystyle
  \frac{|M|}{\pi}
    =\lim_{N\to\infty}\frac1{2N}
         \sum_{N<n\le2N}\sum_{j=2}^7\beta_j J(R_n^{[j]}).}           \tag{16}
$$
Indeed $n T_n=\sum_{j=2}^7\beta_j\log|R_n^{[j]}|$. Integrate on a disk as in (8), using $\sum(j-1)\beta_j=0$.

## 8. An exact positive limit at fixed period

Here is an alternative which retains the parameter support exactly in the limit at each fixed $n$. The input still consists of pairs of *different* periods.

For an integer $h\ge5$ define $\beta_{j,h}=-\varphi(j)/j$ for $1\le j\le h$. Use a constant value on each of $h<j\le2h$ and $2h<j\le3h$ chosen so that
$$
      \sum_{j=1}^{3h}\beta_{j,h}=\sum_{j=1}^{3h}j\beta_{j,h}=0 .
$$
These rational coefficients are uniformly bounded. Indeed the two added blocks have length $h$ with mean indices separated by $h$, and the first block has sums $O(h)$ and $O(h^2)$, respectively. Define $W_h,T_{n,h}$ by the same prescriptions as $W_*,T_n$ with these coefficients.

Off the unit circle the pointwise limit is
$$
 W_\infty(v)=
 \begin{cases}
      \Re(v/(1-v)),& |v|<1,\\
      \Re(1/(v-1)),& |v|>1.
 \end{cases}
$$
This follows by the divisor sum $\sum_{j\mid k}\varphi(j)=k$ inside and inversion outside. In particular for generic $c$ the residue sum gives
$$
 \boxed{\displaystyle
 nT_{n,\infty}(c):=\sum_{f^n(a)=a} W_\infty(v_a)
  =\begin{cases}
     p\,\dfrac{1-|\lambda|^{2l}}{|1-\lambda^l|^2},
                  & c\in U_b,\quad p=p_b,\quad \lambda=g_b^{-1}(c),
                         \quad n=p l,\\[4pt]
     0,&\text{otherwise}.
  \end{cases}}                                                     \tag{17}
$$
In fact subtract $\Re(1/(v-1))$ for all the fixed points. What is left is the real part of $(1+v)/(1-v)$ inside and zero outside. The possible neutral multipliers lie on a countable union of images of circles by the multiplier charts, a null set.

For $1\le q<r<2$ one has on each fixed parameter disk $B$
$$
 \boxed{\displaystyle
 \sup_{N\ge1/2}
 \left\|\sum_{N<n\le2N}|T_{n,h}-T_{n,\infty}|\right\|_{L^q(B)}
      \le C_{q,r,B} h^{1/2-1/r}.}                                  \tag{18}
$$
The restriction on $q$ matters. For instance in the period-one chart $g(w)=w/2-w^2/4$, the term $n=2$ is not square integrable near $w=-1$ because $g'(-1)\ne0$ and the Poisson kernel grows at least as fast as $1/|1+w|$ in a fixed inward cone.

For a proof write $E_h=W_h-W_\infty$. Inside the unit circle this is the real part of a series in degrees $k>h$ with coefficients bounded by $C\sigma_{-1}(k)$, where $\sigma_{-1}(k)=\sum_{d\mid k}d^{-1}$. In particular
$$
  \sum_{k\le K}\sigma_{-1}(k)^2
     \le K\sum_{i,j\ge1}\frac1{ij\operatorname{lcm}(i,j)}
     \le K\zeta(3)\zeta(2)^2
$$
by grouping by $\gcd(i,j)$. For $0<t<1$, Parseval and partial summation now give
$$
   \int_{0}^{2\pi}|E_h(te^{i\theta})|^2\frac{d\theta}{2\pi}
                 \le C\frac{t^h}{1-t}.
$$
Indeed bound $t^{2k}\le t^h t^k$ first. As in §7, substitute $w=v^l$ in the weak multiplier disk. On $1<|w|<\rho^l$, invert and use $|w|^{2/l}\le\rho^2$ before inverting. The angular bound and Hölder give
$$
  \int_{|v|<\rho}|E_h(v^l)|^r dm(v)
     \le \frac{C_r}l\int_0^1 t^{hr/2-1}(1-t)^{-r/2}dt
     \le \frac{C_r'}l h^{r/2-1}.
$$
Use Minkowski with weights $1/l$ and apply (10) as before. For $|v|\ge\rho$ the series also gives
$|E_h(v)|\le C_\rho \rho^{-h/2}|v|^{-6}$, with an enlarged constant for small $h$. The uniform block bound used for (15) finishes (18).

Thus (14) and (16) continue to hold for $h=h(N)\to\infty$ in place of the seven terms, with $q<2$ for the function limits. Indeed (13) for $T_{n,\infty}$ follows directly from (17) by the summable weak multiplier argument, since its difference from $\eta_n$ uses only $2\Re(v/(1-v))$ inside the unit disk. Apply (18) for the varying $h$.

For $q=1$ we can take $r=1$ as well in (18), giving $O_B(h^{-1/2})$. The angular proof is unchanged and (10) for $q=r=1$ follows directly by summing $|g_b'|^2\le C s_b^2$ in the change of variables.

Here is the fixed-period scalar form. Define
$$
 \mathcal D_b(\zeta)=
   \int_0^{2\pi}\left|\frac{g_b(e^{it})-g_b(\zeta)}{e^{it}-\zeta}\right|^2
                         \frac{dt}{2\pi},\qquad |\zeta|=1 .
$$
Then
$$
  \lim_{h\to\infty}\frac12
      \sum_{j=2}^{3h}\beta_{j,h}J(R_n^{[j]})
     =\sum_{p l=n}p\sum_{b:p_b=p}\frac1l\sum_{\zeta^l=1}\mathcal D_b(\zeta).
                                                                    \tag{19}
$$
To see this, (18) allows integration of (17) on the same disk as in (16). On a component change variables by $g_b$ and use
$$
 \frac{1-|w|^{2l}}{|1-w^l|^2}
   =\frac1l\sum_{\zeta^l=1}\frac{1-|w|^2}{|\zeta-w|^2}.
$$
The integral of the individual Poisson kernel against $|g_b'(w)|^2dm(w)$ on the disk equals $\mathcal D_b(\zeta)$. Indeed for monomials of degrees $j,k\ge1$ the polarized forms on both sides have value $\min(j,k)\zeta^{j-k}$. The chart is holomorphic past the circle, so summation is valid.

The scalar in (19) admits a stronger error estimate than (18). Let $\mathcal J_{n,h}$ be the expression before taking the limit on the left, and $\mathcal J_{n,\infty}$ the right side. For some $\tau>1$,
$$
 \boxed{\displaystyle
  \sup_{N\ge1/2}\sum_{N<n\le2N}
    \frac{|\mathcal J_{n,h}-\mathcal J_{n,\infty}|}{n}
                       \le C\tau^{-h}.}                           \tag{20}
$$
Here we take the signed integral separately for each $n$ before taking absolute values. Enlarge the disk of integration to include all the closed multiplier chart images for $|v|\le\rho$. On the strong part the exponential estimate in the proof of (18) already suffices. On the weak part use the exact change of variables of PeriodTrace. For each chart and repetition the integral to estimate is
$$
 \int_{|v|\le\rho} E_h(v^l) |g_b'(v)|^2 dm(v) .
$$
For each radius $t\le\rho$, the angular Fourier coefficients of $|g_b'(te^{i\theta})|^2$ at orders $k$ have moduli at most $C s_b^2 \tau_0^{-|k|}$ with $\tau_0>1$ independent of $b,t$, since the derivative is bounded by $C s_b$ on a larger disk. At $t\ne1$, the first factor has frequencies only at $\pm kl$, $k>h$, with coefficients bounded by $C\sigma_{-1}(k)$. After angular integration the bound is therefore $C s_b^2 \tau^{-hl}$ with a possibly smaller $\tau>1$. The resulting bounds are summable over all $b,l$ even before restriction to a band. This proves (20).

## 9. A minimal positive phase formula

Here we give each root of unity a separate weight, with positive weights away from one and the fewest possible phases at each order. The power in (18) doubles for this variant.

Let $L\ge5$ be an integer. Use the $L$ roots $\zeta=e^{i\theta}$ of $\zeta^L=-1$ and put
$$
 b_\zeta=\frac1{L(1-\cos\theta)},\qquad
 \widehat W_L(v)=\sum_{\zeta^L=-1}b_\zeta
                        \log\left|\frac{v-\zeta}{v-1}\right|.
 \tag{21}
$$
The weights are positive real algebraic numbers. The function is invariant under $v\mapsto1/v$ and agrees through order $L$ with $W_\infty$ at both zero and infinity. In the disk its analytic series has coefficients
$$
      \frac{d_k}{k},\qquad d_k=\operatorname{dist}(k,2L\mathbb Z).
$$
In fact $d_k=\sum b_\zeta(1-\cos k\theta)$. The sum on the right is even and $2L$ periodic with values zero and one at $k=0,1$. Its second difference at $k=1,\ldots,L-1$ is $2\sum L^{-1}\cos k\theta=0$. This proves the formula.

Write $F_L(u)=\sum_{k> L}(d_k/k-1)u^k$ for the analytic error inside the disk. The generating function of the triangular sequence gives
$$
            F_L'(u)=-\frac{2u^L}{(1-u)^2(1+u^L)} .
$$
For every $1\le r<2$,
$$
         \int_{|u|<1}|F_L(u)|^r\,\frac{dm(u)}{|u|^2}
                                      \le C_r L^{r-2}.             \tag{22}
$$
To see this, put $u=t e^{i\theta}$ with $|\theta|\le\pi$. For $t\le1/2$, the integral is exponentially small by the power series. For $t>1/2$ and $|\theta|\le1/L$ integrate the derivative radially, using $|1+s^Le^{iL\theta}|\ge1$ and $|1-se^{i\theta}|\gtrsim1-s+|\theta|$. This gives
$$
 |F_L(t e^{i\theta})|
       \le C\,\frac{t^{L/2}}{1-t+|\theta|}.
$$
On scaling $x=L(1-t), y=L|\theta|$ its $r$th power contributes at most $C_rL^{r-2}$, since $r<2$. For the other angles the radial derivative bound gives
$$
 |F_L(t e^{i\theta})|
   \le C |\theta|^{-2}\int_0^t\frac{s^L}{1-s^L}\,ds
   \le \frac{C}{L|\theta|^2}\log\frac1{1-t^L}.
$$
The angular integral of $|\theta|^{-2r}$ outside $1/L$ is $O_r(L^{2r-1})$, while the $t$ integral of the $r$th power of the logarithm is $O_r(1/L)$ by $x=L(1-t)$ and $t^L\le e^{-x}$. This proves (22).

Use $\widehat T_{n,L}=n^{-1}\sum_{f^n(a)=a}\widehat W_L((f^n)'(a))$. As in (18), substitution $w=v^l$ gives
$$
 \int_{|v|<\rho}|\widehat W_L(v^l)-W_\infty(v^l)|^r\,dm(v)
                         \le C_{\rho,r} L^{r-2}/l.
$$
For the outer annulus use $|w|^{2/l}\le\rho^2$ before inversion and apply (22) on each side. For $|v|\ge\rho$ the error is at most $C_\rho \rho^{-(L-5)}|v|^{-6}$ by the Taylor coefficients. Thus the proof of (18) gives
$$
 \sup_{N\ge1/2}\left\|\sum_{N<n\le2N}
          |\widehat T_{n,L}-T_{n,\infty}|\right\|_{L^q(B)}
             \le C_{B,q,r} L^{\,1-2/r}
 \quad(1\le q<r<2,\ \text{or }q=r=1).
 \tag{23}
$$
In particular the $L^1$ error is $O(1/L)$ uniformly over bands. For fixed $L\ge5$ the proof in §7 likewise applies to (21), including the upgrade to all finite $q$.

Use
$$
 Q_{n,\zeta}(c)=\operatorname{Res}_Y
         (f_c^n(Y)-Y,(f_c^n)'(Y)-\zeta).
$$
All these polynomials have the same leading coefficient, degree $n2^{n-1}$ and roots in $M$. For each $n$,
$$
    \int_B n\widehat T_{n,L}\,dm
       =\tfrac12\sum_{\zeta^L=-1}b_\zeta
            [J(Q_{n,\zeta})-J(Q_{n,1})]
$$
on centered disks containing $M$. The constants in the disk means cancel. One can therefore replace the left side of (19) by the limit of this expression and (16) by the average of these expressions over the same band. The signed bound (20) holds at this cutoff too by the same Fourier proof. Here $Q_{n,1}$ is the full discriminant factor. The coefficients on roots of a given order need not be equal, so (21) does not follow from a linear combination of the unmarked $H_{jn}$ alone.

### Optimality of the number of phases and limitation of ordinary cyclotomic factors

Suppose a finite positive measure of off-one phases with masses $b_\zeta$ is invariant under conjugation and gives agreement through order $L$ in (21). Its reweighting by $1-\Re\zeta$ is a probability measure by order one. The next $L-1$ equations by second differences say that its first $L-1$ positive Fourier coefficients vanish. Consequently $1,z,\ldots,z^{L-1}$ are orthonormal and the support has at least $L$ points. At equality the evaluation matrix with square-root masses is unitary. Its row norms force equal reweighted masses, and orthogonality between distinct rows forces every quotient of two support points to be an $L$th root of unity. Conjugation and the exclusion of one force exactly the roots of $z^L=-1$. Thus (21) is the unique minimizer under the stated assumptions.

If the positive masses are constant on each full primitive cyclotomic orbit, their total mass $M_0$ must satisfy $M_0\le2$ by the order-one condition. Indeed the average real part on primitive roots of order $d>1$ is $\mu(d)/\varphi(d)\le1/2$. But order five gives $5=\sum b_\zeta(1-\Re\zeta^5)\le2M_0$. This rules out positive off-one weights with the original full-orbit restriction. Order four would force equality and hence support only on primitive sixth roots, where the order-two equation fails.


## 10. Where the scalar sits

For a chart define $J_b(\zeta)=|g_b(\zeta)|^2$ on the unit circle and let $|D|$ multiply frequency $k$ by $|k|$. Then
$$
      \mathcal D_b(\zeta)
       =\Re(\zeta g_b'(\zeta)\overline{g_b(\zeta)})
                            -\tfrac12 |D|J_b(\zeta).
$$
This is $\min(i,j)=(i+j-|i-j|)/2$ on each pair of monomials. The first term cancels exactly in (19) by the [contact identity](RadialSum.md#the-area-quadrature). Consequently with $J_p=\sum_{b:p_b=p}J_b$,
$$
       \mathcal J_{n,\infty}
              =-n\sum_{pl=n}\sum_{j\ge1} j\,\widehat J_p(jl).
                                                                  \tag{24}
$$
Indeed conjugation gives real symmetric Fourier coefficients, and the root-of-unity average selects the multiples of $l$. Equations (16)–(24) isolate the scalar in mixed moments of algebraic roots. The exponential estimate (20) controls the error from using finitely many phases for each $n$. It gives no rate for the limit in $N$. We still need to evaluate that limit in finite form.
