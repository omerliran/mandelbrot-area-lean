# A rational test that reads off selected centers exactly

31 December 2026. Informal, using [OneExterior](OneExterior.md). We strengthen its mixed sum in two directions. First, one can make the numerator independent of the final depth along an arithmetic progression. The answer is a difference of two **unweighted sums of absolute squares** of roots. Second, using common return times, the rational weights at the exterior roots distinguish the periods of the centers exactly, even for higher order poles.

We keep $x_j=f_c^j(0)$, $dm=dA/\pi$, $H_p$ the exact period-$p$ attracting locus, $a_p=m(H_p)$. Choose any finite set of periods $\mathcal P$. For each $p\in\mathcal P$ choose a block length $m_p$ divisible by $p$ and at most $P$. Use
$$
      k\ge1,\qquad N\ge C(2P)^B\exp(Ck),\qquad D\ge P(Nk+2)+2.
$$
All constants are absolute, with $C,B$ sufficiently large. Put
$$
    F=x_D-10,\qquad
    l_p=m_p(Nk+1)+(D\bmod m_p),\qquad
    T=\sum_{p\in\mathcal P}(10-x_{l_p})Z_p.
$$
Here $Z_p$ is the polynomial (4) below. As $D$ increases with its residue classes fixed, $T$ stays fixed. Write $d=\deg F$ and $J_2(F)=\sum_{F(\alpha)=0}|\alpha|^2$, counting multiplicity. Then
$$
 \begin{aligned}
    \sum_{F(\alpha)=0}\bar\alpha\,\frac{T(\alpha)}{F'(\alpha)}
            &=\sum_{p\in\mathcal P}a_p+O(\theta^k),\\
    \frac{J_2(F-\epsilon T)-J_2(F)}{2\epsilon}
            &=\sum_{p\in\mathcal P}a_p+O(\theta^k),
     \qquad \epsilon=2^{-A(P+k)}                                   \tag{1}
 \end{aligned}
$$
for some absolute integer $A$ and $0<\theta<1$. The two polynomials have simple exterior roots and **identical holomorphic power sums** of every degree below $d-\deg T$, where $\deg T\le 2^{P(Nk+2)}$. Their root lists can be used without matching labels.

Now take $m_p=M$ for every chosen period, so $\mathcal P$ is any subset of the divisors of $M$. Take $D$ divisible by $M$, and set $P=M$. With a fixed even integer $L$ specified below, let $J=\lfloor k/L+1/2\rfloor$. If $J\ge1$, the following rule holds for every rational function $Q$ with finite poles only at the zeros of $x_M$, of orders at most $J$, with $\deg_\infty Q+\deg T<d-1$. Here $\deg_\infty$ is numerator degree minus denominator degree. Then
$$
   \boxed{\displaystyle
        \sum_{F(\alpha)=0}Q(\alpha)\frac{T(\alpha)}{F'(\alpha)}
                =\sum_{\substack{x_M(b)=0\\p_b\in\mathcal P}}
                             \operatorname{Res}_{c=b}Q(c)}           \tag{2}
$$
where $p_b$ is the least period of zero at $b$. If all divisors are used, the answer is just the coefficient of $1/c$ at infinity in $Q$. The left side of (2) uses exactly the weights in the first line of (1).

Letting $M$ run through factorials with $k\to\infty$, all the divisor areas together tend to $a=m(\mathcal M)$ for the Mandelbrot set $\mathcal M$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). We have no rate for the omitted area. To evaluate $a$ by (2) one would need a rational substitute for $\bar\alpha$ accurate in this particular sum **and** an independent evaluation of its coefficient of $1/c$. The following calculation makes the cost of the second step precise.

## 1. Prescribing derivatives by a finite substitution

Put $\gamma_j=4^{-j}\binom{2j}{j}$. With a fixed integer $l\ge1$ to be chosen, define
$$
 \begin{aligned}
     B(z)&=(1-z)\sum_{j=0}^l\gamma_j z^j,\qquad
     \xi(z)=1-B(z)^2,\qquad L=2l+2,\\
     \omega_{k,h}&=[z^k]\frac{\xi(z)^h}{1-z}
               \quad(1\le h\le k+1).                              \tag{3}
 \end{aligned}
$$
The polynomial $B$ has constant coefficient one, all other coefficients negative and $B(1)=0$. Thus $\xi$ has coefficient norm at most three and vanishes at zero. In particular $|\omega_{k,h}|\le3^h$ and $\omega_{k,k+1}=0$. The same monotone coefficients give $|B(z)-\sqrt{1-z}|\le2\gamma_{l+1}$ on the closed unit disk. Indeed multiply the omitted tail of the binomial series by $1-z$ and sum the absolute coefficients. Hence $\xi(z)\to z$ uniformly there as $l\to\infty$.

For each $p$ take $m=m_p$, $r=m/p$, $X_i=x_{mi}$, $Y_i=(X_{i+1}-X_i)/X_1$. For the multiset $\mathcal C_p$ of exact period-$p$ multipliers, put $\lambda=v^r$ for $v\in\mathcal C_p$. Define
$$
  \begin{aligned}
  Z_p^{[h]}
       &=\sum_{v\in\mathcal C_p}\sum_{j=1}^h(-1)^{j-1}
                  e_j(\lambda^{-N},\ldots,\lambda^{-hN})Y_{Nj},\\
  Z_p&=\sum_{h=1}^k(\omega_{k,h}-\omega_{k,h+1})Z_p^{[h]} .          \tag{4}
  \end{aligned}
$$
Here $e_j$ is the elementary symmetric polynomial. Count each cycle of $f_c$ of exact period $p$ **once**, even though we sample the orbit at multiples of $m$.

On the attracting chart of period $p$, the normalized inverse $H_v(s)$ of [CriticalFilter](CriticalFilter.md) gives
$$
        Y_i(g(v))=Y(v,\lambda^i),\qquad
        Y(v,s)=\frac{H_v(\lambda s)-H_v(s)}{H_v(\lambda)}
                   =\sum_{j\ge1} a_j(v)s^j.
$$
Thus (4) of [OneExterior](OneExterior.md) applies with the bracket $1-\prod_{t=1}^h(1-\lambda^{N(j-t)})$. It removes all poles at zero. The full $Z_p$ is polynomial with degree at most $\deg x_{m(Nk+1)}$ as before. The degree bound on $T$ follows.

For a fixed $r_0<1$ sufficiently close to one and a fixed $1<R<1/r_0$, take $l$ so large that $|\xi(z)|<R$ on the closed unit disk. This holds on a disk $|z|\le\rho$ for some $\rho>1$. For $|v|\le r_0$, $Y(v,s)$ has the form
$$
          A_v(s)+\sqrt{1-s}\,C_v(s),\qquad
          A_v(s)=\frac{H_v(\lambda s)}{H_v(\lambda)},\quad
          C_v(s)=\frac{-R_v(vs)}{H_v(\lambda)}
$$
with $A_v,C_v$ analytic and uniformly bounded up to $|s|\le R$. Indeed $|\lambda|\le|v|$ and the uniform bounds of OneExterior §3 apply unchanged. Since $A_v(1)=1$, the continued function $A_v(\xi(z))+B(z)C_v(\xi(z))$ takes value one at $z=1$. Its Taylor truncation through $k$ evaluated at one is $\sum_{j=1}^k\omega_{k,j}a_j(v)$, within $O(\rho^{-k})$ of one uniformly.

The extra gain is **exact**. In each of $A_v(s),C_v(s)$ the coefficient of $v^u$ is a polynomial in $s$ of degree at most $u$, since the $s$ dependence enters only as $\lambda s$ or $v s$. After substitution that coefficient has degree at most $Lu+L/2$ in $z$. Consequently the whole coefficient is retained for $u<J$. Evaluating at one gives
$$
                  \sum_{j=1}^k\omega_{k,j}a_j(v)
                                \equiv 1\pmod {v^J}.                \tag{5}
$$
The attracting contribution to $Z_p$ differs from this by $O(v^{rN})$, by the bracket on the remaining powers $j>h$.

## 2. Exact interpolation and the rational rule

Write $F_m(z)=f_c^m(z)$. As a polynomial in $z$ over $\mathbb Z[c]$ it is even with constant term $x_m$. Thus $x_m$ divides every $X_i$, and
$$
               x_m^{i+1}\mid X_{i+1}-X_i \qquad(i\ge0).
$$
Indeed the case $i=0$ is immediate and the next difference is divisible by $(X_{i+1}-X_i)(X_{i+1}+X_i)$. This gives $x_m^i\mid Y_i$ for $i\ge1$. At each zero $b$ of $x_m$, every nonvanishing multiplier in (4) therefore gives a term vanishing to order at least $N$, after summing over any local branches if necessary. There is a zero multiplier exactly when $p_b=p$, and it is a simple local coordinate. In that case (5) applies to its contribution. We have proved
$$
                     Z_p(c)\equiv\mathbf1_{p_b=p}
                                      \pmod{(c-b)^J}                \tag{6}
$$
at every such $b$.

With one common block and $M\mid D$, the same divisibility gives $x_D-x_{l_p}\equiv0$ modulo $x_M^J$. By (6), $-T/F$ equals one at every selected center through order $J-1$, zero at the other centers of $x_M$ through the same order. Hence the residues of $QT/F$ at the selected centers are minus those of $Q$ there, and at the rest they vanish. The degree condition kills the residue at infinity. This proves (2).

## 3. The integral estimate

The first line of (1) follows by the proof of OneExterior §§3–7. Here are the changes for the simultaneous block choice.

* On the fixed reflected contour, use the $O(\rho^{-k})$ estimate in §1. The bound on the whole multiplier disk used for integrability is $|Y(v,s)|\le4/|x_m|$. For each fixed chart the zeros with $x_m=0$ are absent on its circle since a hyperbolic map cannot also have an indifferent orbit.
* The inverse moment estimate uses $x_m$ in place of $x_p$ and costs at most $C(2P)^{C_1}$. All the numerator marks occur by time $D-2$. Thus (7) there holds with $m$ in its denominator and with $L_{D,p}=(10-x_{l_p})/(10-x_D)$. The two numerator factors jointly grow at most as $O(1+|x_D|^{1/2})$ on the fixed parameter disk, omitting $1/|x_m|$.
* In the repelling estimate $|\lambda|^{-N}\le |v|^{-N}$, and there are still at most $2^p$ cycles per period. Thus (8) there holds with $P$ in place of $p$.
* For the attracting term, use the bracket bounds there with $|\lambda|^N$ in place of $|v|^N$. The two marks in $L_{D,p}$ are at times congruent modulo $m$ with both quotients at least $Nk+1$. They therefore differ by $O(|\lambda|^N)$ for $|\lambda|^N\le1/2$, by the same bounded analytic phase estimate. If a remaining phase takes at least $p$ steps, separate out additional whole periods before applying that estimate. Finally $|\lambda|^N\le|v|^N$ in the attraction disk, giving the same integrated error.

In particular for the real rational function $R_*=-T/F$ we have
$$
                     \int_{\mathbb C} R_*\,dm
                        =\sum_{p\in\mathcal P}a_p+O(\theta^k).
$$
Green's formula gives exactly the first sum in (1).

## 4. Removing the weights

On the inverse disks $|x_D-10|\le1$ we have
$$
                       |T|\le H=\exp(C_2(P+k)) .                   \tag{7}
$$
Indeed all the earlier marks and the parameter have modulus at most four. Each $|x_m|$ there is at least $9^{-m}/8$. Otherwise $f_c^m$ takes the disk $|z|\le 2|x_m|$ into itself. The starting error $|z|^2$ from the critical image is amplified by at most $9^{m-1}$ in the remaining steps since differences stay below one alongside the bounded critical orbit. This contradicts escape. Every multiplier has modulus greater than one, so the elementary symmetric coefficients in (4) have absolute sum at most $2^h$ per cycle. Use the bound $3^h$ in (3) and at most $2^p$ cycles. This proves (7).

For $t=\epsilon H<1/8$, each inverse disk contains exactly one zero of $F-\epsilon T$, counted with multiplicity, by Rouché. This accounts for all the zeros. Since the coefficients at degrees strictly above $\deg T$ are unchanged, the power sums agree through degree $d-\deg T-1$ by Newton's identities.

To estimate the change of the squared norms, integrate the logarithm of the polynomial ratio. For a disk of radius $R$ enclosing $z$, the integral of $\log|c-z|$ with respect to $dm$ is $R^2\log R-R^2/2+|z|^2/2$ by circular means. Monicity, equal degrees and integrable decay therefore give
$$
    \frac{J_2(F-\epsilon T)-J_2(F)}2
               =\int_{\mathbb C}\log|1+\epsilon R_*|\,dm .          \tag{8}
$$
Off the inverse disks, $|R_*|\le H$ by the maximum principle and $\int |R_*|^2\,dm\lesssim H^2$ there, using the zero at infinity of order at least three outside radius 16. Thus replacing the logarithm by $\epsilon\Re R_*$ costs $O(t^2)$ on this part.

On an inverse disk write $w=x_D-10$, $c=\chi(w)$, $b(w)=T(\chi(w))$. Then $|b|\le H$ there. On $|w|\le1/2$, $|\chi'|^2$ is bounded by an absolute constant times the area of that inverse disk, by the submean inequality. On $2t<|w|\le1/2$ the logarithmic error is at most $C t^2/|w|^2$. On $|w|>1/2$ in the disk it is $O(t^2)$.

On $|w|\le2t$, $w-\epsilon b(w)$ has its unique zero $w_*$ with $|w_*|\le t$ and has modulus comparable to $|w-w_*|$ by Cauchy's estimate on $b'$ and integration along a segment. The integral in the $w$ plane of the absolute logarithmic error here is $O(t^2)$. Scale by $t$ and integrate a constant times
$$
                 1+|\log|u-w_*/t||+|\log|u||+1/|u|
$$
over $|u|\le2$. Summing using the disjoint inverse disk areas, the total cost is $O(t^2\log(e/t))$. After division by $\epsilon$ this is exponentially small in $P+k$ for $A$ large. This proves the second line of (1).

The power sums coincide even though the first mixed moment changes. Conversely (2) turns certain rational tests with poles into very simple exact answers. For example $Q(c)=1/x_M(c)$ gives zero on all divisors for $M>1$, and $Q(c)=x'_M(c)/x_M(c)$ gives $\deg x_M$ there. Neither reproduces the area. Counting poles alone does not determine the needed mixed response.

## 5. Exact tests and convergence in absolute mean together

The signed bound on a fixed inner contour does not imply an absolute bound. Here is a variant for which both (2) and convergence in plane norm hold. Fix $1\le s<2$. There are constants $a_0,b_0>0$ depending only on $s$ such that, for all sufficiently large $k$, we can keep
$$
     J\ge a_0\log k,\qquad
     \left\|-\frac T F-\sum_{p\in\mathcal P}\mathbf 1_{H_p}\right\|_{L^s(\mathbb C,dm)}
                \le k^{-b_0}                                       \tag{9}
$$
for $P\le k^{b_0}$ and the same conditions on $N,D$ with enlarged constants. The rate in (1) now becomes polynomial. The rational identity still holds for a common block with $D$ a multiple of that block. Thus one may choose $P=M$ tending slowly through factorials to approximate the full indicator. There is no claim for $s=2$, where even a single simple pole causes a divergence.

To prove this change only $B,\xi,L$ in (3). Write $\sqrt{1-z}=1-\sum_{j\ge1}b_j z^j$ with $b_j=\gamma_{j-1}-\gamma_j>0$. For a small fixed $\delta>0$ set
$$
 l=\left\lceil\frac{k}{\delta\log k}\right\rceil,\qquad
 B(z)=1-\sum_{j=1}^l b_jz^j-\frac{\gamma_l}{l}\sum_{j=l+1}^{2l}z^j,\qquad
 \xi=1-B^2,\qquad L=4l .
$$
This spreads the remaining mass over $l$ terms. We still have $B(1)=0$, $\xi(0)=0$, absolute coefficient sum at most three for $\xi$ and the degree calculation in (5), giving the stated growth of $J$. For $|z|\le1$, the omitted tail and the last average are each bounded by
$$
             C l^{-1/2}\min(1,1/(l|1-z|)).
$$
Use the total mass $\gamma_l$ or summation by parts with decreasing $b_j=O(j^{-3/2})$. Multiplying the bound on $B-\sqrt{1-z}$ by the sum bound $2\sqrt{|1-z|}+|B-\sqrt{1-z}|$ gives $|\xi-z|\le C/l$. Applying the maximum principle to $(\xi-z)/z^L$ outside the unit circle gives
$$
              \sup_{|z|\le 1+1/l}|\xi(z)|\le1+C_3/l .              \tag{10}
$$

Let $U$ be a selected component of period $p$, $m=m_p$, and put $B_*=\sum_{j=1}^k\omega_{k,j}a_j(v)$. On $|v|\le1-2C_3/l$, the continued function of §1 is bounded on the circle (10) by $4/|x_m|$ for $v\ne0$. Indeed $|\lambda\xi|,|v\xi|<1$. The first value $h_v(\lambda\xi)$ has modulus at most two. The continued second value $Z(v)B(z)R_v(v\xi)$ has square $I_v(v\xi)-I_v(v)$ by [CriticalFilter §3](CriticalFilter.md), of modulus at most four. Here $Z(v)$ is the periodic point, not the selector. The Cauchy remainder integral at one now gives
$$
          |B_*-1|\lesssim |x_m|^{-1}\log(2l)e^{-k/(2l)} .
$$
The logarithm bounds the angular mean of $|z-1|^{-1}$ on that circle.

On the rest of the attracting disk use the degree-$k$ Taylor sum of $s'\mapsto Y(v,s')$. Its norm on $|s'|\le1$ is at most $C\log(2k)/|x_m|$ by the one-sided Dirichlet kernel, whose absolute value is bounded by $\min(k+1,2/|1-e^{it}|)$. Use smaller circles and pass to the limit. On the disk of radius $1+C_3/l$ the norm increases by a factor at most $e^{C_3 k/l}$ by the exterior maximum principle. Compose with $\xi$, project again through degree $k$ and evaluate at one. This gives
$$
            |B_*|\lesssim |x_m|^{-1}\log^2(2k)e^{C_3 k/l}.
$$
The first projection makes no change in the final coefficients since $\xi(0)=0$.

Choose $s<u<2$ and write $1/t=1/s-1/u$. OneExterior (6) holds in $L^u$ with a polynomial cost in $P$ by [OrbitMinimum (26)](OrbitMinimum.md), since $u<2$. For the attracting contribution the last strip has area at most $C a_p/l$ by change of variables in the chart. Apply Hölder with exponents $u,t$ for the $L^s$ norm. After summing over $p$, the error for $B_*$ on the components is at most
$$
   C(2P)^{C_4}\log^2(2k)
                  \left(e^{-k/(2l)}+l^{-1/t} e^{C_3 k/l}\right).
$$
Choose $\delta$ small enough that $C_3\delta<1/(2t)$. Both terms then decay by a power of $k$. All other errors of §3 have the corresponding $L^s$ bound
$$
             C_5^k(2P)^{C_6}\left(N^{-1/t}+2^P e^{-cN}\right).
$$
Indeed the weak multiplier sum in OneExterior §5 is bounded by $CP$ pointwise and has $L^1$ norm $O(a_p/N)$, giving a cost at most $CP N^{-1/t}$ in $L^t$. On the attracting locus the factor $|v|^N$ also has $L^t$ norm $O(N^{-1/t})$. The strong multiplier contributions use the same uniform exponential bound on the fixed disk, and outside the disk integrate the decaying power of $|c|$ as there. Taking $b_0$ small enough and increasing the constants for $N$ proves (9).

For the integral over the plane use the $L^s$ estimate on the fixed disk and the same exponentially small tail outside it. This justifies the asserted change in (1). The constants in (7) still apply since the coefficient bound in (3) is unchanged.

## 6. Two exact integrals and a limitation on positive tests

For the common block rule, with $J\ge2$ and $2\mid M$, the actual finite rational function $R_*=-T/F$ satisfies
$$
            \int_{H_1}R_*\,dm=\frac38\mathbf1_{1\in\mathcal P},
            \qquad
            \int_{H_2}R_*\,dm=\frac1{16}\mathbf1_{2\in\mathcal P}.
$$
Indeed the first integral is $3R_*(0)/8-R_*'(0)/16$ by changing variables with $g(v)=v/2-v^2/4$ and integrating the powers of $v,\bar v$ on the unit disk. The second is $R_*(-1)/16$ by $g(v)=-1+v/4$. Now use (6). The [arithmetic tests](check_one_exterior.py) do the truncated polynomial divisions for (6) at once over the entire set $x_m=0$, including $m=6$.

For contrast, consider specifically the **fixed rational substitution of OneExterior (3)** with $p=1$, and write $B_{U,k}$ for its limiting interior function. On a fixed subdisk of the first component the absolute integrals can grow exponentially. Here are details to distinguish this from (9). Choose a real
$$
                 -1<v_0<-\frac{1+\tau}{3-\tau}.
$$
For $0<r\le1$ the maximum of $|\xi(z)|$ on $|z|=r$ is $-\xi(-r)$, by differentiating the quotient $|2-\tau-z|^2/|1-\tau z|^2$ in $\Re z$. Since $-\xi(-1)=(3-\tau)/(1+\tau)$, there is a first $z_*=-r_*$ in $(-1,0)$ with $v_0\xi(z_*)=1$. The crossing is simple. The function $Y(v_0,\xi(z))$ is analytic for $|z|<r_*$ by the continuation in OneExterior §3.

At $z_*$ the value $u=h_{v_0}(v_0\xi(z))$ has a genuine square root by CriticalFilter (5), with nonzero coefficient. The other value $h_{v_0}(\xi(z))$ satisfies $h_{v_0}(\xi(z))^2=u-g(v_0)$ by the dynamics. Along the segment to $z_*$ it is negative by its initial sign and absence of zeros. Its limit is $b=-\sqrt{-g(v_0)}$, so the coefficient of $u$ in $u-h_{v_0}(\xi(z))$ is $1-1/(2b)\ne0$. Neither the constant denominator nor $1-z$ removes the branch. Cauchy–Hadamard gives
$$
                   \limsup_k |B_{U,k}(v_0)|^{1/k}=1/r_*>1.
$$
The normalization in OneExterior (3) tends to one. Submean on a small disk about $v_0$ with $|g'|$ bounded below proves the same lower bound for the limsup of the $k$th roots of the absolute integrals on its image. By OneExterior (8)–(9) the growing lower bound transfers to the actual rational functions for the singleton selection. This is why the signed estimate alone cannot justify a limit in a positive kernel. The moving polynomial in §5 gives that extra norm control while keeping (2). It still leaves the coefficient required for the area unevaluated.

## 7. A rational approximation to the actual conjugate

Use the common block of (2) with $M\ge2$. Write $\mathcal M$ for the Mandelbrot set, $\mathcal H_M$ for the union of all $H_p$ with $p\mid M$, $d_M=2^{M-1}$, and
$$
         \Delta_M=m\big(\{|x_M|\le8\}\setminus\mathcal H_M\big).
$$
This tends to zero along factorials by escape, bounded convergence and exceptional nullity. We can choose **one** proper rational function $Q$ with denominator $x_M^J$ independent of the selected subset, and for any integer $K\ge1$ a polynomial $P_K$ of degree $<K d_M$, such that
$$
 \begin{aligned}
  \sup_{x_D(\alpha)=10}|\bar\alpha-P_K(\alpha)-Q(\alpha)|
         &\le C(2^{-K}+\sigma^J+\sqrt{\Delta_M}),\\
  \sum_{F(\alpha)=0} (P_K+Q)(\alpha)\frac{T(\alpha)}{F'(\alpha)}
         &=\sum_{\substack{U\\p_U\in\mathcal P}}\sum_{n=1}^J n|g_{U,n}|^2,
        \quad g_{U,n}=[v^n]g_U(v),                                 \tag{11}
 \end{aligned}
$$
where $0<\sigma<1$ and the second line requires $K d_M+\deg T<d$. Thus this substitution is accurate in the actual signed pairing too, by (1) and the uniform chart bound. We do not multiply the pointwise error by a possibly large total variation of the weights.

An explicit choice of proper part is
$$
 Q(z)=\sum_{U\subset\mathcal H_M}\sum_{n=1}^J\overline{g_{U,n}}
        \sum_{j=1}^n\frac{[v^{n-1}](g_U(v)-b_U)^{j-1}g'_U(v)}
                             {(z-b_U)^j}.                         \tag{12}
$$
Here $U$ ranges over the attracting components and $b_U=g_U(0)$. Only algebraic center coefficients up to order $J$ enter. The denominator assertion follows from simplicity of the zeros of $x_M$. The residues in (2) give exactly the second line of (11). The full series over $n$ equals the selected area by the disk integral of $|g'_U|^2$, and the tail is $O(\sigma^{2J})$ by [UniformContacts (1)](UniformContacts.md) and $\sum_U s_U^2\le4$ with $s_U=|g'_U(0)|$.

For the pointwise bound set
$$
      \rho(g_U(v))=\overline{\frac{\sum_{n=1}^J n g_{U,n}v^{n-1}}{g'_U(v)}}.
$$
Then for $z\notin\mathcal M$,
$$
                    Q(z)=\int_{\mathcal H_M}\frac{\rho(c)}{z-c}\,dm(c).
$$
Indeed change variables in each component and integrate disk monomials. The resulting coefficient $[v^{n-1}]g'_U(v)/(z-g_U(v))$, with the extraction acting on the full quotient, uses precisely the first $n$ terms of the geometric expansion about $b_U$ in (12). By [UniformContacts (2)](UniformContacts.md) the possible zero of $g'_U$ on the rim costs only one inverse power of $|1-v|$ in the following estimate,
$$
  \int_U|\rho-1|^3\,dm
     =\int_{\mathbb D}\frac{\left|\sum_{n>J} n g_{U,n}v^{n-1}\right|^3}{|g'_U(v)|}\,dm(v)
     \le C s_U^2\sigma^{3J}\int_{\mathbb D}(1+|1-v|^{-1})\,dm(v).
$$
Use $\sigma$ slightly larger than the reciprocal of the common extension radius to absorb polynomial factors. Thus $\|\rho-1\|_3\le C\sigma^J$. Hölder with $|z-c|^{-1}$ in $L^{3/2}$ on the fixed parameter disk shows that replacing $\rho$ by one costs at most $C\sigma^J$ uniformly.

On $|z|<16$ the Cauchy transform of the disk $|c|\le16$ with unit density is $\bar z$. Omitting the set of area $\Delta_M$ costs at most $2\sqrt{\Delta_M}$ by comparison to a disk about $z$. For the exterior part use
$$
 P_K(z)=-\int_{\substack{|c|\le16\\ |x_M(c)|>8}}
        \frac{x_M(z)-x_M(c)}{z-c}\frac{1}{x_M(c)}
        \sum_{j=0}^{K-1}\left(\frac{x_M(z)}{x_M(c)}\right)^j dm(c).
$$
This polynomial has the indicated degree. On $|x_M(z)|\le4$ the geometric remainder costs at most $C2^{-K}$ by integration of $|z-c|^{-1}$. Every exterior root in (11) has $|\alpha|<4$ and $|x_M(\alpha)|<4$, since $D>M$ and a mark of modulus four forces the next one above ten and then escapes. This proves (11).

Two distinctions matter here. First, the coefficients of the proper numerator in (12) are real algebraic and can be approximated by rationals as accurately as desired at each finite stage. Exact pointwise interpolation by a rational function **over the rationals** on the whole exterior list is impossible for $D\ge4$, without any degree bound. There are exactly two real roots. The interval $[-2,1/4]$ has bounded critical orbit and the time-$D$ values increase strictly outwards on both complementary rays. On the negative side set $c=-t$, $t>2$ and start the derivative induction at $x_2=t(t-1)$. The positive root lies in $(1/4,1)$, the negative one in $(-9/4,-2)$ by testing at time four and then using escape. Neither is integral and their sum is strictly between $-2$ and $-1$. By monicity the positive root therefore has a nonreal algebraic conjugate. A rational function over $\mathbb Q$ fixing the positive root would also fix this conjugate, which is incompatible with the required pointwise values.

Second, if any one rational substitute obeying (2) approximates the physical pairing with error $\eta$ simultaneously for all selections, and the error in (1) is $\epsilon_0$, then its grouped residues $r_p$ satisfy
$$
                        \sum_{p\mid M}|r_p-a_p|\le4(\eta+\epsilon_0).
$$
Apply the two error bounds to the four selections determined by positive and negative real and imaginary parts of the differences. For (12) the coefficient of $1/z$ is already the full truncated sum of chart areas for the divisors. Thus the approximation obtains the conjugate in the required pairing, but it leaves precisely this coefficient to be evaluated independently.
