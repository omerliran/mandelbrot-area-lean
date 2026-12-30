# Triple poles inside the main cardioid

**Informal result, December 30, 2026.** The [Hankel quotient](RationalHankel.md) satisfies $R_L\to-\pi/2$ at every noncentral point of the main cardioid. Nevertheless, in **every** neighborhood of $c=3/16$ and for **all sufficiently large** $L$, the rational function $R_L$ has a triple pole. Consequently its $p$th absolute power is not locally integrable there for $p\ge2/3$. The pointwise limit at $3/16$ itself and even its first correction agree with the generic formulas.

We give a separate scalar argument to resolve the missing nodes responsible for this effect. The [exact checker](check_hankel.py) verifies the finite parts of the coefficient test in §5. The [conversation with Curious Orbit](https://sciencejournal.ai/conversations/c2248f34d0310ac688ee0b4d599e0738347dec86e40dcac62a06327fb4f82898) prompted the analysis of this quotient.

## 1. A geometric determinant lemma

Take $0<|q|<1$, $b\ne0$, $z_j=bq^j$, $j\ge0$. The weights are complex, with
$$
       v_j=C j^{-s}(1+\beta/j+O(j^{-2})),\qquad C\ne0,\quad s>1 .
$$
Let $J$ be the finite number of indices $j\ge0$ with $v_j=0$. For $a\ge0$ put
$$
       H_n^{(a)}=\det\left(\sum_{j\ge0}v_j z_j^{a+i+k}\right)_{0\le i,k<n}.
$$
Then $H_L^{(2)}\ne0$ for all sufficiently large $L$, and
$$
 \boxed{\displaystyle
  \frac{H_{L+1}^{(0)}}{H_L^{(2)}} =
  \frac{C}{s-1}L^{1-s}
   + C L^{-s}\left(\frac12-J+\frac{\beta}{s}
                          -2\sum_{r\ge1}\frac{q^r}{1-q^r}\right)
   + o(L^{-s}).}                                                       \tag{1}
$$

For any set $I$ of $L$ nonnegative indices with nonzero weights, put
$$
 W(I)=\prod_{i\in I} v_i z_i^2\prod_{i<j\in I}(z_i-z_j)^2 .
$$
Cauchy–Binet, grouping the numerator by the first $L$ indices and then the last index, gives
$$
 H_L^{(2)}=\sum_I W(I),\qquad
 H_{L+1}^{(0)}=\sum_I W(I) T(I),\qquad
 T(I)=\sum_{j>\max I} v_j\prod_{i\in I}(1-q^{j-i})^2 .              \tag{2}
$$
No conjugation is used. For each finite determinant the sums converge absolutely by summability of $|v_j|$. Enumerate the nonzero support by $r_0<r_1<\cdots$, eventually $r_i=i+J$. The first $L$ support indices give $I_0$. Each $I$ is uniquely indexed by a partition $\kappa_1\ge\cdots\ge\kappa_L\ge0$ with entries in decreasing order
$$
                     i_h=r_{L-h+\kappa_h}\qquad(1\le h\le L).
$$
Write $m=|\kappa|$. For fixed $\kappa$, as $L\to\infty$,
$$
 \frac{W(I)}{W(I_0)}\ \longrightarrow\
 w(\kappa)=q^{2\sum_{h\ge1}h\kappa_h}
    \prod_{h<k}\left(\frac{1-q^{k-h+\kappa_h-\kappa_k}}
                             {1-q^{k-h}}\right)^2.                    \tag{3}
$$
The leading powers follow by factoring each difference at its smaller index. The ratios of individual $v$ tend to one. Only finitely many rows move and the tails of the remaining products converge by geometric decay.

The convergence is summably dominated even with any fixed power of $1+m$. Indeed, with $\rho=|q|$ and $\ell$ nonzero parts, each changed row costs at most a fixed factor in the $v$ ratio since $|v_{r_i}|\asymp(1+i)^{-s}$. For each changed row, the unfactored products of terms $1-q^{i_h-i_k}$ in modulus and their reciprocals also cost at most a fixed factor, using $i_h-i_k\ge k-h$ for $h<k$. Each changed support index increases by at least $\kappa_h$. Thus
$$
  |W(I)/W(I_0)|\le C_1^\ell \rho^{2m+\ell(\ell-1)}
                            \le C_2\rho^{2m}.
$$
Finally $\sum_\kappa x^{|\kappa|}=\prod_{j\ge1}(1-x^j)^{-1}<\infty$ for $\rho^2<x<1$.

To evaluate the sum of (3), take all the weights equal to one in the **denominator** only. We can do this because $z_j^2$ gives geometric decay. The same normalized weights have the same limit. The geometric matrix has entries $b^{2+i+k}/(1-q^{2+i+k})$. By the Cauchy determinant formula
$$
  \frac{H_L^{(2)}}{W(I_0)}=\prod_{0\le i,k<L}(1-q^{2+i+k})^{-1},
 \qquad \sum_\kappa w(\kappa)=\prod_{j\ge2}(1-q^j)^{1-j}\ne0 .       \tag{4}
$$
Applying this common limit to the original weights proves eventual nonvanishing.

## 2. The last summation and the first correction

Let $N=L+J+\kappa_1$. For $L$ sufficiently large $N=1+\max I$. Define
$$
 U_L(\kappa)=-\kappa_1+\sum_{j\ge N}
              \left(\prod_{i\in I}(1-q^{j-i})^2-1\right).
$$
The product minus one is $O(\rho^{j-N+1})$ since the exponents are distinct positive integers at least $j-N+1$. Consequently $U_L=O(1+m)$, and for each fixed $\kappa$ it has a limit $U(\kappa)$ independent of the finitely many missing indices. In the product at $j=N+r$ the first exponents, in increasing order, are eventually $r+h+\kappa_1-\kappa_h$ for each fixed $h$.

Expanding the tail of $v_j$ from $N$ onwards gives
$$
 T(I)=\frac{C}{s-1}L^{1-s}
     + C L^{-s}\left(\frac12-J+\frac\beta s+U_L(\kappa)\right)
     +O((1+m)^2 L^{-s-1}).                                         \tag{5}
$$
Indeed $\sum_{j\ge N} j^{-s}=N^{1-s}/(s-1)+N^{-s}/2+O(N^{-s-1})$ by the trapezoid rule, and the next term gives $\beta N^{-s}/s+O(N^{-s-1})$. Taylor expansion from $L$ is uniform in the stated error since $N\ge L$. In the exponentially weighted correction one can replace $v_j$ by $C L^{-s}$ at a cost $O((1+m)L^{-s-1})$.

It remains to evaluate the weighted mean of $U$. Use the model $v_j=t^j$ for $0<t<1$, with no missing sites. The same Cauchy determinant now gives
$$
 \frac{H_{L+1}^{(0)}}{H_L^{(2)}}
       =\frac{t^L}{1-t}\prod_{j=1}^L
                                  \frac{(1-q^j)^2}{(1-tq^j)^2}.
$$
Subtract $(1-t)^{-1}-L$ and let $t\uparrow1$. The right hand side tends to $-2\sum_{j=1}^L q^j/(1-q^j)$. On the left use (2) with the same subtraction inside the last sum. There $t^N/(1-t)-(1-t)^{-1}+L$ tends to $-\kappa_1$ and has modulus at most $L+N$. The remaining part is dominated by a geometric sum, so the limit gives the mean of $U_L$ under the normalized constant-weight denominator. The bounds after (3) apply uniformly as $t\uparrow1$ since relative powers of $t$ can only decrease the modulus. Letting $L$ tend to infinity gives
$$
 \frac{\sum_\kappa w(\kappa)U(\kappa)}{\sum_\kappa w(\kappa)}
                      =-2\sum_{j\ge1}\frac{q^j}{1-q^j}.
$$
Substitute in (5) and (2), using the original weights and (4), to obtain (1). In taking the weighted average the first term of (5) is independent of $I$, so no rate of convergence in (4) is needed.

The limits (1) and (4) are uniform on compact parameter sets on which $q$ stays in a compact subset of $0<|q|<1$, $C$ is bounded away from zero, the asymptotic expansion is uniform and the finite set of missing indices is constant, with the other weights continuous and nonzero. Indeed all bounds in the partition argument then have uniform constants, and the fixed-partition limits are uniform as well.

## 3. Two moment measures on the main component

Put $x_j=f_c^j(0)$ for $j\ge1$, $a_0=1$, $a_j=1/\prod_{i=1}^j x_i$ and $a_j=0$ for $j<0$. Use
$$
 D_n^{(r)}(p)=\det(a_{i+j+r}^{\,p})_{0\le i,j<n},
 \qquad
 R_L(c)=\frac{D_{L+1}^{(-2)}(2)}{D_L^{(0)}(2)}
            \left(\frac{D_L^{(1)}(1)}{D_{L+1}^{(-1)}(1)}\right)^3.
$$
Assume $c=\lambda/2-\lambda^2/4$ with $0<|\lambda|<1$. Use the chart $\psi=\psi_1$ from [SignedCount §1](SignedCount.md), so $\psi(0)=\lambda/2$, $\psi(\lambda)=c$ and $\psi(w)^2=\psi(\lambda w)-c$. Set
$$
 T(w)=\frac{\psi'(\lambda)}{\psi'(w)},\qquad t_{p,k}=[w^k]T(w)^p .
$$
Differentiating the conjugacy along the critical value gives $a_j=(2/\lambda)^j T(\lambda^{j+1})$ for $j\ge0$. Thus for $p=1,2$ define
$$
 z_{p,k}=2^p\lambda^{k-p},\qquad
 v_{p,k}=\lambda^k t_{p,k}/z_{p,k}^{\,p}.
$$
Then $a_{j-p}^{\,p}=\sum_{k\ge0}v_{p,k}z_{p,k}^j$ for $j\ge p$. We verify that this extends to $0\le j<p$ and that the lemma applies.

Write $u=1-w$. Near $w=1$,
$$
 \begin{aligned}
 \psi(w)&=\sigma\sqrt u(1+\gamma u+O(u^2)),
 &\sigma^2&=-\lambda\psi'(\lambda),\qquad
 \gamma=-\frac{\lambda\psi''(\lambda)}{4\psi'(\lambda)},\\
 T(w)&=\frac{2\sigma}{\lambda}\sqrt u(1-3\gamma u+O(u^2)).
 \end{aligned}
$$
This follows by Taylor expansion under the square root, with the sign of $\sigma$ fixed by the sheet. The radicand has just one zero in $|w|<1/|\lambda|$ by injectivity, and $\psi'(\lambda w)$ has no zeros there. Thus $T(w)=2\psi(w)T(\lambda w)/\lambda$ has only this one slit singularity through the unit circle. For $p=2$ use
$$
             T(w)^2=\frac4{\lambda^2}(\psi(\lambda w)-c) T(\lambda w)^2 .
$$
In particular $T^2$ is analytic throughout $|w|<1/|\lambda|$ with its first singularity at $w=1/\lambda$. The term involving $-c$ on the right is analytic there since $T(\lambda w)^2$ is analytic through that circle. The remaining term has expansion in $v=1-\lambda w$
$$
      \frac{16\sigma^3}{\lambda^4}v^{3/2}
                          (1-5\gamma v+O(v^2)).
$$
Here $T^2$ extends to a slit disk of radius strictly larger than $1/|\lambda|$ by the same identity.

Using
$$
 [w^k](1-w)^\nu=\frac{k^{-1-\nu}}{\Gamma(-\nu)}
     \left(1+\frac{\nu(\nu+1)}{2k}+O(k^{-2})\right)
$$
for the half integers here, the weights have the asymptotics
$$
 \begin{aligned}
 v_{1,k}&=-\frac{\sigma}{2\sqrt\pi}\, k^{-3/2}
           (1+\beta_1/k+O(k^{-2})),&
             \beta_1&=\frac38+\frac92\gamma,\\
 v_{2,k}&=\frac{3\sigma^3}{4\sqrt\pi}\, k^{-5/2}
           (1+\beta_2/k+O(k^{-2})),&
             \beta_2&=\frac{15}8+\frac{25}2\gamma .
 \end{aligned}                                                       \tag{6}
$$
The binomial formula follows from the Gamma quotient and Stirling. In each case the factor multiplying the fractional power extends analytically past its circle of convergence after factoring out that power, by the square-root description. Thus the remainder estimate follows by convolution with exponentially decaying Taylor coefficients. In the second line the rescaled coefficient variable is $\lambda w$, and the factors $\lambda^k$ cancel.

The continuations satisfy $T(1)=0$ and $T^2(1/\lambda)=0$. The series for both of these values converge absolutely by (6). These are exactly the zero moments $a_{j-p}^{\,p}=0$ required when $j<p$, including $T^2(1)=0$. We have proved
$$
        \frac{D_{L+1}^{(-p)}(p)}{D_L^{(2-p)}(p)}
               = \frac{H_{L+1}^{(0)}}{H_L^{(2)}}
$$
with $q=\lambda$, $b=2^p\lambda^{-p}$ and weights $v_{p,k}$.

## 4. The role of the missing nodes

Let $J_p$ count the zero Taylor coefficients of $T^p$, a finite number by (6). Substitution into (1) yields nonzero denominators for all large $L$ and
$$
 \boxed{\displaystyle
 R_L(c)=-\frac{\pi}{2}\left(1+\frac{1}{L}
    \left[\frac34\left(1-\frac{\lambda\psi''(\lambda)}{\psi'(\lambda)}\right)
                     +\frac32(J_1-J_2)\right]+o(L^{-1})\right).}       \tag{7}
$$
Indeed the leading factors of the two quotients are $-\sigma/\sqrt{\pi L}$ and $\sigma^3/(2\sqrt\pi L^{3/2})$. In the first relative correction the two copies of the Lambert series, including the half from the trapezoid rule, cancel since $5/2-1=3(3/2-1)$. The remaining coefficient is $3\beta_2/5-\beta_1=3/4+3\gamma$ plus the correction for missing sites.

## 5. Two different missing nodes at one parameter

Use $R=2\psi/\lambda$, $U=T/T(0)$ and $p=-R'(0)\ne0$ in this section, with $p$ temporarily denoting a scalar and $R(w)$ an auxiliary chart function distinct from $R_L(c)$. Then
$$
 R(w)^2=1+\frac2\lambda(R(\lambda w)-1),\qquad
 U(w)=R(w)U(\lambda w).
$$
Write $R=1-\sum_{k\ge1} c_k(pw)^k$, $U=\sum_{k\ge0}u_k(pw)^k$ and $B_k=\sum_{j=0}^k u_j u_{k-j}$. The missing coefficients of $T,T^2$ are exactly zeros of $u_k,B_k$ respectively. The identities give $c_1=u_0=1$ and
$$
 c_k=\frac{\sum_{j=1}^{k-1}c_j c_{k-j}}{2(1-\lambda^{k-1})}\quad(k\ge2),
 \qquad
 u_k=-\frac{\sum_{j=0}^{k-1}c_{k-j}\lambda^j u_j}{1-\lambda^k}\quad(k\ge1).
$$
Squaring $U(w)=R(w)U(\lambda w)$ gives the additional recurrence
$$
 (1-\lambda^k)B_k=-2\lambda^{k-1} b_k,\qquad
 b_k=\sum_{j=0}^{k-1}c_{k-j} B_j=p^{-k}[w^k](1-R(w))U(w)^2 .
$$
For example direct substitution gives
$$
 u_2=\frac{\lambda-1/2}{(1-\lambda)(1-\lambda^2)},\qquad B_4=\frac{\lambda^3(4\lambda^2-1)(5\lambda-3)}
 {4(1-\lambda)(1-\lambda^2)(1-\lambda^3)(1-\lambda^4)} .
$$
Both displayed zeros at $\lambda_*=1/2$ are simple. For $0\le k<120$ the [exact checker](check_hankel.py) verifies that these are the only zeros by reducing the recurrences modulo $1000000007$ and checking every division. Nonzero reductions suffice for the exclusions.

Here is a direct tail bound for both lists. In the rest of this section take $\lambda=\lambda_*$. The chart is real on the real radius by conjugation and uniqueness, with $R(0)=1$, $R(1/2)=3/4$. Thus $R'<0$ there, and Koebe growth gives $1/8\le p\le9/8$. In the disk of radius $3/2$ cut along $[1,3/2]$ use
$$
 R(w)^2=4R(w/2)-3,\qquad U(w)=R(w)U(w/2),
 \qquad \Phi(w)=(1-R(w))U(w)^2 .
$$
On the upper side of the cut at $1<x\le3/2$ put $S(x)=\sqrt{3-4R(x/2)}$. Then $R(x+i0)=-iS(x)$, so
$$
 \Im U(x+i0)=-S(x)U(x/2),\qquad
 \Im\Phi(x+i0)=-S(x)^3 U(x/2)^2 .
$$
Each has constant sign along the cut. For $1\le x\le1+1/k$, $k\ge120$, the argument $x/2$ is at most $5/8$. Koebe distortion gives
$$
 |R'(x/2)|\ge\frac18\frac{1-5/8}{(1+5/8)^3}>\frac1{100},
 \qquad |U(x/2)|=\frac p{|R'(x/2)|}
      \ge\frac{(1-5/8)^3}{1+5/8}>\frac1{32}.
$$
Consequently $S(x)^2\ge(x-1)/50$ on the short interval. The absolute slit contribution to either coefficient of order $k$ is at least
$$
 \frac1\pi\int_1^{1+1/k}\frac{(x-1)^{3/2}}{4\cdot 50^{3/2}\,32^2}\,dx
 >2^{-25}k^{-5/2},
$$
since $(1+1/k)^{k+1}\le4$. On the outer circle the growth and derivative estimates give $|R(w/2)|<15$ and $|U(w/2)|<22$. Thus $|R(w)^2|\le65$ and $|U|,|\Phi|\le 10\cdot65\cdot22^2<2^{19}$. The circle contributes at most $2^{19}(2/3)^k$, strictly smaller than the slit bound for $k\ge120$ by the inequality at 120 and monotonicity. There is no endpoint contribution in the limit by boundedness. This proves $u_k,b_k\ne0$ and hence $B_k\ne0$ in the entire tail. Thus the only missing indices at $\lambda_*$ are $h_1=2$ and $h_2=4$, one in each family.


## 6. A triple pole

Return to $p=1,2$. Work on a small closed multiplier disk about $\lambda_*=1/2$. For each family put $s=p+1/2$ and let $C$ be the corresponding leading constant in (6), holomorphic and nonzero there. The slit and binomial estimates in §3 are uniform on a sufficiently small disk. Indeed one can fix the larger radius for $\psi(\lambda w)$, and the nonvanishing analytic factor in $T(w)/\sqrt{1-w}$ stays bounded and bounded away from zero there by compactness. For the second power apply the same argument in the rescaled variable $\lambda w$. Hence all sufficiently late coefficients are uniformly nonzero. Shrinking the multiplier disk once more, §5 ensures that only $v_{p,h_p}$ vanishes there, simply and only at its center.

Write $h=h_p$ and let $W'_0$ be the weight (2) on the first $L$ indices $0,\ldots,L-1$ with the factor $v_{p,h}$ omitted, leaving all node factors intact. We take $L>4$. Define
$$
 P_{p,L}=\frac{H_L^{(2)}}{W'_0},\qquad
 N_{p,L}=\frac{H_{L+1}^{(0)}}{W'_0\,C L^{1-s}/(s-1)},\qquad
 \mathcal S(q)=\prod_{j\ge2}(1-q^j)^{1-j}.
$$
These normalized determinants are holomorphic. On the disk boundary, (4) and (1) give
$$
 P_{p,L},\ N_{p,L}\ \longrightarrow\ v_{p,h}\mathcal S(\lambda)
$$
uniformly, hence throughout the disk by the maximum principle. Rouché's theorem gives exactly one simple zero of each normalized determinant there for all large $L$. Their derivatives converge uniformly on smaller disks by Cauchy's formula.

The two zeros of a given family must be distinct. Otherwise along a subsequence the ratio $N_{p,L}/P_{p,L}$ would extend holomorphically to the disk. By (1) the functions
$$
 L\left(\frac{N_{p,L}}{P_{p,L}}-1\right)-
 (s-1)\left(\frac12+\frac{\beta_p} s-2\sum_{j\ge1}
                                   \frac{\lambda^j}{1-\lambda^j}\right)
$$
would converge uniformly to zero on its boundary and therefore throughout. At the center (1) with one missing node gives the nonzero limit $-(s-1)$.

For either zero the distance to $\lambda_*$ is comparable, with constants independent of $L$, to
$$
                 L^{-s}\,2^{-(L-h)(L-h+1)}.                         \tag{8}
$$
Indeed evaluate $P_{p,L}$ at $\lambda_*$. The first $L$ nonzero indices replace $h$ by $L$. By (4) the resulting weight times $\mathcal S(\lambda_*)+o(1)$ gives the denominator determinant. The ratio of the new weight to $W'_0$ is
$$
 v_{p,L}\left(\frac{z_{p,L}}{z_{p,h}}\right)^2
   \prod_{\substack{0\le i<L\\i\ne h}}
            \left(\frac{z_{p,L}-z_{p,i}}{z_{p,h}-z_{p,i}}\right)^2.
$$
Factoring out the larger node from each difference gives the power of $1/2$ in (8), with all remaining products bounded above and away from zero by geometric convergence. Equation (6) gives the power of $L$. The same order holds for $N_{p,L}(\lambda_*)$ by (1). Uniform convergence of the derivatives to a function nonzero at $\lambda_*$ gives (8) by integrating the derivative along the segment from the center to the zero.

Finally the scales in (8) for $p=1,2$ have ratio $L\,2^{-4L+10}\to0$, so no zero of one family coincides with either zero of the other. Since $R_L$ is a nonvanishing analytic factor times
$$
                 \frac{N_{2,L}P_{1,L}^3}{P_{2,L}N_{1,L}^3},
$$
the simple zero of $N_{1,L}$ gives an actual triple pole. The coordinate $c=\lambda/2-\lambda^2/4$ is regular with nonzero derivative at $\lambda_*$, which proves the claim near $3/16$. Local integration of a power $|R_L|^\alpha$ at a triple pole requires $3\alpha<2$.
