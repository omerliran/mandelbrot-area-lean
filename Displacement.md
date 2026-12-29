# One displacement in a periodic orbit

Informal argument. Put $f_c(z)=z^2+c$, $F_j(c,z)=f_c^j(z)-z$, $dm=dA/\pi$, $a=m(M)$. Let $k$ be a nonnegative compactly supported smooth density, $\int k\,dm=1$, $k_h(u)=h^{-2}k(u/h)$. For clarity suppose its support lies in the unit disk. With $n\ge3$ consider
$$
 Z_n(h)=\int_{\mathbb C^2} k_h(F_n(c,z))\,dm(z)dm(c).
$$
Only the final step of the orbit is displaced. This differs from [independent noise at every step](Noise.md).

The two orders of limits give very different answers. Averaging in length first gives a correlation of the attracting cycle with the whole filled Julia set. Shrinking the displacement first gives a logarithmic divergence with an exact coefficient at every length. We then extract an area contribution from individual scales in that logarithm, with no prime restriction. We do not yet have a finite evaluation of $a$.

## 1. The two limits

Denote the attracting locus by $\mathcal H$. Write $K_c$ for the filled Julia set, $p=p(c)$ for the attracting period on $\mathcal H$, and $\xi_0,\ldots,\xi_{p-1}$ for the attracting cycle. For every $0<h\le1$,
$$
 \begin{aligned}
 \lim_{N\to\infty}\frac1N\sum_{n=3}^N Z_n(h)
  &=\int_{\mathcal H}\frac1p\sum_{i=0}^{p-1}
                     \int_{K_c} k_h(\xi_i-z)\,dm(z)dm(c)=B(h),\\
        0\le B(h)&\le a,\qquad\lim_{h\downarrow0} B(h)=a.           \tag{1}
 \end{aligned}
$$
For the reverse order write $g_U$ for the inverse multiplier map of a component $U$, and $p_U$ for its period. Then
$$
 \begin{aligned}
   Z_n(h)&=2L_n\log(1/h)+O_{n,k}(1),\\
   L_n&=\sum_{p_U q=n}\frac{p_U}{q^2}
                  \sum_{\zeta^q=1,\ \zeta\ne1}|g'_U(\zeta)|^2>0,\qquad
   \sum_{n\ge3}\frac{L_n}{n}<\infty .                               \tag{2}
 \end{aligned}
$$
In particular $N^{-1}\sum_{n=3}^N L_n\to0$, by domination with $L_n/n$. This statement does not provide uniform control of the constant terms.

For (1), if $|F_n|\le1$ take the largest modulus of the first $n$ orbit entries, including the initial point. Squaring it gives at most that modulus plus $|c|+1$. For $|c|>16$ this puts every entry below $2\sqrt{|c|}$ and hence above $\sqrt{|c|}/2$ by applying the same equation to the preceding entry. We can integrate first in $z$ since
$$
           |(F_n)_z|=\left|\prod_{j<n} 2 f_c^j(z)-1\right|
                          \ge |c|^{n/2}/2 .
$$
The degree is $2^n$, so the integral for fixed $c$ is at most $4(2/|c|)^n$, giving an integrable bound that tends to zero. For $|c|\le16$ the possible initial points are in a common bounded disk. At a hyperbolic parameter the Julia set has zero planar area and every point in the filled set outside the Julia set tends to the attracting cycle. In the escape locus the filled set has zero area. See [the basin argument](Noise.md#1-traps-and-the-attracting-period) for capture of the critical orbit and uniqueness of the attracting cycle. The [joint exceptional nullity theorem](swarm/exceptional/ZeroExceptional.lean) covers the remaining parameters. For almost every pair $(c,z)$, averaging in $n$ therefore gives either the displayed cycle average or zero. Use bounded convergence at fixed $h$. The inner integral is bounded by one and tends to one at every cycle point, since the latter is interior to $K_c$. This gives (1).

For completeness, if the critical point tends to an attractor (including infinity), take an open $V$ on the sphere containing both critical points with $f_c(\bar V)\subset V$, all its points tending to the corresponding attractors. Start with trapping neighborhoods of the cycles and add small neighborhoods of the finite initial critical orbit backwards. The inverse image of $X=\widehat{\mathbb C}\setminus\bar V$ is relatively compact in $X$ and maps to $X$ as a covering. On the compact survivor set avoiding $V$ at every time, the hyperbolic metric of $X$ therefore expands uniformly, by strict comparison with the metric of $f_c^{-1}(X)$ on that set. This excludes any point of $\operatorname{int}K_c$ there by Cauchy estimates. On $\partial K_c$ one has inverse branches of every order over a disk of fixed radius since critical values are separated. Expansion gives shrinkage and the [inverse disk density argument](AtOne.md#zero-area-of-the-julia-boundary) gives null area.

## 2. The crossing coefficient

For a smooth compactly supported weight $W$ on $\mathbb C^2$ the analogous integral with factor $W$ is
$$
  2\log(1/h)\sum_{\substack{F_n=(F_n)_z=(F_n)_c=0}}
                     \frac{W(c,z)}{|(F_n)_{zc}(c,z)|^2}+O_{W,n,k}(1).       \tag{3}
$$
The singular points are precisely the points on cycles of period $p$ whose multiplier $\zeta$ satisfies $\zeta^{n/p}=1$, $\zeta\ne1$. Indeed the multiplier of the iterate must equal one. At a cycle of exact multiplier one the parameter derivative of $f_c^p(z)-z$ is nonzero by [the nonvanishing of the sum of inverse derivatives](MandelbrotArea/ParabolicValue.lean), and repetition multiplies it by $n/p$.

For $\zeta\ne1$ write $q=n/p$. At a cycle point take its analytic continuation $b(c)$ as a fixed point of $f_c^p$ and use $v=z-b(c)$. Write
$$
 F_n(c,b(c)+v)=v H(c,v),\qquad H(c,0)=\lambda(c)^q-1,
$$
where $\lambda$ is the continued multiplier. Its parameter derivative is $1/g_U'(\zeta)\ne0$ by the [regular marked point argument](RadialSum.md#eliminating-components-inverse-functions-and-derivatives). Also $H_v(c,0)=0$ at the contact, since the quadratic coefficient of the $q$th iterate is a multiple of $1+\zeta+\cdots+\zeta^{q-1}=0$. Thus
$$
               (F_n)_{zc}=H_c=\frac q{\zeta g_U'(\zeta)}
$$
there. In the exact local coordinates $v,u=H(c,v)$ the Jacobian modulus at the origin is $|(F_n)_{zc}|$. Away from the finitely many crossings the coarea integrals on compact subsets are bounded by ordinary submersion coordinates near the zero fiber.

In a small bidisk of radius $r$,
$$
 \int k_h(uv)\,dm(u)dm(v)
   =2\int k(w)\log^+\!\left(\frac{r^2}{h|w|}\right)dm(w)
   =2\log(1/h)+O_{r,k}(1)
$$
by setting $u=hw/v$. Multiplication by $O(|u|+|v|)$ costs only $O(1)$ by the same substitution and symmetry. A smooth partition gives (3). The tail bound in §1 permits removal of the cutoff for $W=1$. Counting the $p$ points gives (2), strictly positive already from the main cardioid.

For summability use the [common derivative bound](PeriodTrace.md#2-all-the-weak-multipliers-together), $|g'_U(\zeta)|\le C|g'_U(0)|$, $\sum_U|g'_U(0)|^2\le a$. In fact with the same formula defining $L_2$ locally (the whole integral at $n=2$ has an infinity divergence),
$$
 \sum_{n\ge2}\frac{L_n}n
    =\zeta(3)\sum_{V\ {\rm satellite}} d_V |g'_V(1)|^2\le C^2 a \zeta(2).       \tag{4}
$$
At $n=2$ the four roots for each target of modulus at most one and $|c|>16$ are simple with derivative at most $16|c|+1$ by the same escape argument as in §1. Their contribution is at least $4/(16|c|+1)^2$, which is not integrable at infinity.

In (4), $d_V$ is the relative period over the parent. Indeed each angle of order $d$ occurs at all $q$ divisible by $d$ with weight $q^{-3}$. Apply $g'_V(1)=-\zeta g'_U(\zeta)/d^2$. This identifies the part from nontrivial turns in the [reciprocal trace mass](ReciprocalTrace.md#4-a-rational-sum-that-survives-coalescence).

## 3. The area from a fixed width in log radius

Choose any smooth compact cutoff $\chi$ equal to one on $\{|c|\le3, |z|\le3\}$. Let $n=mb$ with integers $m\ge1$, $b\ge2$ (including $n=2$ with the cutoff), and take
$$
 V_{m,b}(r)=\frac1{2\log 2}
       \int_{r<|F_m|<2r}
       k_{r^2}(F_{mb})\,\chi(c,z)\,\overline{c(F_{mb})_{zc}}\,dm(c)dm(z).
$$
No leading divergence has to be subtracted. In the notation of [the area quadrature](RadialSum.md#the-area-quadrature), put
$$
 s_p(q)=\frac{S_p(q)}{\pi}
       =\frac1q\sum_{p_U=p}\sum_{\zeta^q=1}
                   \zeta g'_U(\zeta)\overline{g_U(\zeta)}.
$$
Then
$$
 \begin{aligned}
    V_{m,b}(r)&=V_{m,b}+O_{m,b,k}(r),\\
    V_{m,b}&=\sum_{p\mid m}p\left(s_p(bm/p)-\frac1b s_p(m/p)\right)
            =\sum_{p\mid m}p s_p(bm/p),\\
    a&=\lim_{N\to\infty}\frac1N\sum_{m=1}^N V_{m,N+1}.                    \tag{5}
 \end{aligned}
$$
In particular the geometric restriction of one crossing to a single annulus retains the entire area in the limit. Without that restriction the signed coefficient in (3), with $W=\chi\,\overline{c(F_n)_{zc}}$, is
$$
       \sum_{p\mid n}p\left(s_p(n/p)-\frac p n s_p(1)\right)
                       =-\frac1n\sum_{p\mid n}p^2s_p(1)
$$
inside the factor $2\log(1/h)$.

To prove (5), $F_m$ divides $F_{mb}$ as a polynomial. Set $X=F_m$, $Y=F_{mb}/F_m$. On $X=0$ one has $Y=1+\mu+\cdots+\mu^{b-1}$ with $\mu=(f_c^m)'(z)$, by iterating the difference identity. More precisely each difference $f_c^{(j+1)m}-f_c^{jm}$ is divisible by $F_m$, and modulo $F_m$ the quotient is $\mu^j$. Thus the common zeros are exactly the cycles with $p\mid m$, $\zeta^{bm/p}=1$, $\zeta^{m/p}\ne1$. They are crossings of §2, all in the region where $\chi=1$. Here $X_z=\mu-1\ne0$ and $Y_z=0$ since $(F_{mb})_{zz}=0$. The Jacobian in the order $(z,c)$ is
$$
                  X_zY_c-X_cY_z=(F_{mb})_{zc}\ne0.
$$
The support condition forces $|Y|\le r$, so for small $r$ the integral is entirely in these coordinate neighborhoods by compactness. In the new coordinates the smooth factor including the inverse Jacobian at each origin is $\bar c/(F_{mb})_{zc}$, up to an error $O_{m,b}(r)$. The scalar integral left is exactly
$$
       \int_{r<|X|<2r} k_{r^2}(XY)\,dm(X)dm(Y)
                   =\int_{r<|X|<2r}\frac{dm(X)}{|X|^2}=2\log 2 .
$$
Summing the values gives the first expression in (5). The [contact cancellation](RadialSum.md#the-cancellation-law) removes the second term and also gives the unrestricted formula above.

The bound $|s_p(q)-\sum_{p_U=p}m(U)|\le C p \rho^{-q}$ for some $\rho>1$ from [PeriodTrace](PeriodTrace.md#4-cancellation-among-components-of-one-period) gives total error at most $C' N^2\rho^{-N}$ in the average in (5) by summing $p^2$ over divisors. The remaining average is $\sum_U p_U\lfloor N/p_U\rfloor m(U)/N$, converging to $a$ by domination. This only bounds the quadrature error. The component tail is separate, as in the [Lean proof of the unweighted sum](RadialSum.md#one-sequence-giving-the-full-unweighted-sum).

## 4. The unrestricted signed coefficient

The cancellation at a fixed $n$ in §3 does **not** lose the area after averaging. Let
$$
 H_n=\sum_{F_n=(F_n)_z=(F_n)_c=0}\frac{\bar c}{(F_n)_{zc}},
 \qquad
 \omega_N(x)=(1-x/N)_+,\qquad
 \mathscr L(X_n)=\lim_{N\to\infty}\frac1{\log N}\sum_{n<N}\omega_N(n)X_n .
$$
Then
$$
  \boxed{\displaystyle
      \mathscr L(H_n/n)=\zeta(2)\,a,\qquad
      \mathscr L(V_{m,b}/m)=a\quad\text{for every fixed integer }b\ge2 .}       \tag{6}
$$
For the second formula the average is over $m$. Here $b=2$ is enough. Both assertions use [the logarithmic first-coefficient theorem](LinearPhase.md#1-the-result). We detail the issue with exchanging the sums.

Write $a_p=\sum_{p_U=p}m(U)$,
$$
 T_p(\zeta)=\sum_{p_U=p}\zeta g_U'(\zeta)\overline{g_U(\zeta)},\qquad
 g_U(w)=g_U(0)+\sum_{j\ge1} u_{U,j}w^j,\qquad
 B_{p,j}=-\sum_{p_U=p}\overline{g_U(0)}\,u_{U,j}.
$$
On the unit circle
$$
 T_p(\zeta)=-\sum_{j\ge1}j B_{p,j}\zeta^j+E_p(\zeta),
 \qquad |E_p(\zeta)|\le C a_p .
$$
Indeed $E_p$ pairs the derivative with $\overline{g_U(\zeta)-g_U(0)}$. The common chart estimates give the same bound on a fixed annulus, using the reflected series for conjugation. The constant Laurent coefficient is exactly $a_p$. Thus for some $S>1$,
$$
 s_p(q)=a_p-\sum_{q\mid j}j B_{p,j}+O(a_p S^{-q}).
$$
Decrease $S$ if necessary so [LinearPhase (4)](LinearPhase.md#1-the-result) also holds with this $S$. It follows that
$$
 \begin{aligned}
 \mathscr L(T_p(\zeta))&=-a\zeta,\qquad \mathscr L(s_p(1))=-a,\\
 \left|\sum_p\omega_X(p)(s_p(q)-a_p)\right|
      &\le C S^{-q} \log(2X)\quad(X\ge1,\ q\ge2),\\
 \mathscr L(s_p(q)-a_p)&=0\qquad(q\ge2).                            \tag{7}
 \end{aligned}
$$
Indeed the weighted sum of the absolute values of the averaged coefficients $j B_{p,j}$ for $j\ge2$, with weights $S^j$, is $o(\log X)$. Bounded $X$ uses just finitely many charts. Real windows follow by linear interpolation in $1/X$ between adjacent integer windows. The $E_p$ contributions are summable in $p$.

By §3, $H_n/n=-\sum_{pq=n}q^{-2}s_p(1)$. For fixed $q$ the inner average at $X=N/q$ normalized by $\log N$ tends to $-a$ and it is bounded independently of $q\le N$, by (7). Summing gives $\zeta(2)a$. For the annulus formula instead
$$
 \sum_m\omega_N(m)V_{m,b}/m
       =\sum_{q\le N}\frac1q\sum_p\omega_{N/q}(p)s_p(bq).
$$
By (7) the cost of replacing $s_p(bq)$ by $a_p$ is $o(\log N)$ for the entire sum, using domination by $C S^{-bq}/q$ after dividing by $\log N$. For fixed $p$ the harmonic sum of $\omega_N(pq)/q$ over $q$ divided by $\log N$ tends to one, uniformly bounded. The claim follows since $\sum a_p=a$.

## 5. Which crossings survive the length average?

The individual multiplier orders give a different answer if their sum is exchanged with the limit. At each singular pair in (3) write $\zeta$ for the multiplier of the *shortest* cycle and $d=\operatorname{ord}\zeta>1$. For continuous $\varphi:[0,1]\to\mathbb C$ and a fixed nonnegative integer $k$ define
$$
 W_N(k,\varphi)=\sum_{n<N}\frac{\omega_N(n)}{n}
       \sum_{F_n=(F_n)_z=(F_n)_c=0}
          \frac{\bar c\,\zeta^k}{(F_n)_{zc}}\,
                  \varphi\left(\frac{\log d}{\log N}\right).
$$
Put $M_k=\int_{\mathcal H}\lambda(c)^k\,dm(c)$ for the attracting multiplier of least period, so $M_0=a$. Then
$$
 \boxed{\displaystyle
 \lim_{N\to\infty}\frac{W_N(k,\varphi)}{\log N}
       =a\left(\zeta(2)-\sigma_{-1}(k+1)\right)\varphi(0)
                        +M_k\int_0^1\varphi(t)\,dt .}                    \tag{8}
$$
Here $\sigma_{-1}(u)=\sum_{v\mid u}v^{-1}$. Moreover $|M_k|\le C a S^{-k}$ for some $S>1$. For example at $k=0$ the contributions of all fixed orders taken after the limit add up to $(\zeta(2)-1)a$. The entire remaining $a$ is spread uniformly over the log order interval. These are limits of signed sums, not probability assertions about the unweighted set of contacts.

Write $n=pd l$, $p$ the least period. By (3) and the expression for $(F_n)_{zc}$, the contribution at $(p,d,l)$ before $\varphi$ is
$$
       \frac{\omega_N(p d l)}{d^2 l^2}
                          \sum_{\operatorname{ord}\zeta=d}\zeta^k T_p(\zeta).
$$
Use the splitting of $T_p$ in §4. The contribution of the center terms pairs $-j B_{p,j}$ with the Ramanujan sum
$$
        c_d(k+j)=\sum_{\operatorname{ord}\zeta=d}\zeta^{k+j}
            =\sum_{v\mid(d,k+j)}v\,\mu(d/v).
$$
This identity follows by divisor inversion. For $m\ne0$ we have $|c_d(m)|\le\sigma_1(|m|)$ with $\sigma_1$ the ordinary sum of divisors. For $X\ge1$,
$$
      \left|\sum_p\omega_X(p) j B_{p,j}\right|\le C S^{-j}\log(2X)
$$
by the same input as (7). Thus after grouping by $p$ first, and dividing by $\log N$, the bound $C_\varphi S^{-j}\sigma_1(k+j)/(d^2l^2)$ is summable. Only $j=1$ remains in the limit. The identity
$$
          \sum_{d\ge1}\frac{c_d(m)}{d^2}
                            =\frac{\sigma_{-1}(m)}{\zeta(2)}
                  \qquad(m\ne0)
$$
follows by the same divisor formula. Summing $l$ and dropping $d=1$ gives the first term of (8).

For the remaining $E_p$ terms use its Laurent coefficients of modulus at most $C a_p S^{-|j|}$. All terms with $k+j\ne0$ cost a bounded amount **before** normalization since $\sum a_p<\infty$. The mode $j=-k$ has coefficient
$$
     M_{p,k}=\sum_{p_U=p}\sum_{i\ge1} i u_{U,i}\bar u_{U,i+k}
            =\sum_{p_U=p}\int_{\mathbb D} w^k |g'_U(w)|^2 dm(w).
$$
This proves the decay of $M_k=\sum_p M_{p,k}$. The mode contributes with $c_d(0)=\phi(d)$, Euler's totient. For fixed $p,l$,
$$
 \lim_{N\to\infty}\frac1{\log N}\sum_{d\ge2}\omega_N(p d l)
        \frac{\phi(d)}{d^2}\varphi\left(\frac{\log d}{\log N}\right)
         =\frac1{\zeta(2)}\int_0^1\varphi(t)\,dt ,
$$
where terms beyond the cutoff are always omitted. Indeed $\sum_{d\le X}\phi(d)/d^2=(\log X)/\zeta(2)+O(1)$ by $\phi(d)/d=\sum_{v\mid d}\mu(v)/v$ and harmonic summation. Removing the linear taper inside the cutoff costs $O(1)$ before normalization. This proves the limit first for interval indicators and then by uniform approximation. The normalized sums are bounded independently of $p,l$, so sum against $M_{p,k}/l^2$. This proves (8).

There is an exceptional frequency. At $k=-1$ the same definition gives
$$
  \boxed{\displaystyle
      \lim_{N\to\infty}\frac{W_N(-1,\varphi)}{(\log N)^2}
                          =-a\int_0^1(1-t)\varphi(t)\,dt .}              \tag{9}
$$
Now the center term $j=1$ pairs with $\phi(d)$. Every other term costs $O(\log N)$ by the previous estimates. With $X=N/(d l)$, replace $\sum_p\omega_X(p) B_{p,1}$ by $a\log X$, at cost $o((\log N)^2)$ overall. Indeed the error is bounded by $\epsilon\log X+C_\epsilon$ for all $X\ge1$. At fixed $l$, $\log X/\log N$ differs from $1-\log d/\log N$ by $\log l/\log N$. Apply the totient average on the untapered interval $2\le d\le N/l$, then dominated convergence in $l$. This gives (9).

Neither the single nor the double logarithm supplies the missing normalization. A finite expression for one leading coefficient independent of the area would suffice.

## 6. Exact checks

The [check script](check_displacement.py) iterates the first and mixed derivatives on the first two charts modulo cyclotomic polynomials. For $g_0(w)=w/2-w^2/4$ and $g_{-1}(w)=-1+w/4$ one gets
$$
 \begin{array}{c|ccc}
 n&2&3&4\\ \hline
 L_n&1/4&1/6&5/32\\
 H_n&3/8&3/8&11/16
 \end{array}
 \qquad
 V_{1,b}=3/8,\quad V_{2,b}=1/2\quad(b\ge2).
$$
For example at $n=4$ the multiplier $-1$ on the main cardioid contributes $3/16$ to $H_4$. Its points are excluded by the annulus for $m=2,b=2$, leaving $11/16-3/16=1/2$. The script also checks the rearrangement of primitive and repeated turns at finite orders. It does not certify the convergence statements.
