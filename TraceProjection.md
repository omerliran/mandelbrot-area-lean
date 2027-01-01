# Removing the longest iterate from the contact trace

1 January 2027. Informal proof. In [MultiplierPoles (2)](MultiplierPoles.md) the fixed point equation of degree $2^n$ supplies two power sums. Their quotient also has unwanted poles. Here a cyclic projection does the pole selection automatically. All the fixed point equations used have degree at most $2^{n/2}$. We locate the first surviving holomorphic moment and bound the next range as well. The area uses a conjugate moment.

## 1. A projection onto cycles

Let $f=f_c$, $f_c(z)=z^2+c$, and let $F=f_c^n$. Work at a generic parameter with rational continuation in $c$. In the algebra $\mathbb Q(c)[z]/(F(z)-z)$ let $A$ multiply by $(1-F')^{-1}$, let $\sigma h=h\circ f$, and set $\Pi=n^{-1}\sum_{i=0}^{n-1}\sigma^i$. Then $\sigma^n=I$, and $A$ commutes with $\sigma$ since $F'$ is constant along each cycle on this fiber. Use
$$
 M_{r,k}(c)=\sum_{f_c^r(z)=z}\frac{1}{1-((f_c^r)'(z))^k},
 \qquad T_{j,n}=\operatorname{Tr}(A^j).
$$
In particular $M_{r,1}=0$ by summing residues of $1/(z-f_c^r(z))$. Write $\lambda_C$ for the multiplier of a cycle $C$ at its exact period. With $R_n$ the projection in [MultiplierPoles](MultiplierPoles.md),
$$
 \begin{aligned}
 R_n(c)
 &=\operatorname{PP}_{\mathrm{poles}(T_{2,n})}(T_{3,n}/T_{2,n})
   =\operatorname{Tr}(\Pi A) \\
 &=\boxed{\displaystyle\frac1n\sum_{\substack{k\mid n\\ k>1}}
                     \varphi(k) M_{n/k,k}(c)}\\
 &=\sum_{pq=n}(1-1/q)\sum_{C:\,\mathrm{per}(C)=p}
                    \frac1{1-\lambda_C^q}.
 \end{aligned}                                                     \tag{1}
$$
Here $\operatorname{PP}$ sums just the indicated principal parts with zero at infinity. The empty sum at $n=1$ is zero.

Indeed the invariant subspace has one coordinate per cycle. Its trace is the sum over cycles with period dividing $n$ of $1/(1-\lambda_C^{n/p})$. This is the multiplier logarithmic derivative at target one in [SingleTarget](SingleTarget.md), hence the indicated principal parts by [MultiplierPoles (2)](MultiplierPoles.md). Subtracting $M_{n,1}/n$ gives the last line. For the boxed equality use the point basis. At $i$ only the points fixed by $f^r$, $r=\gcd(i,n)$, contribute, with $F'$ equal to the power $n/r$ of the $r$-iterate derivative there. There are $\varphi(n/r)$ such indices and $i=0$ gives zero.

Let $dm=dA/\pi$ and integrate on a large disk $B$ centered at zero. The finite scalar and its asymptotic are
$$
 A_n=\int_B R_n\,dm=-\sum_b\bar b\operatorname{Res}_b R_n
      =\sum_{p\mid n}a_p+o(1),                                      \tag{2}
$$
where $a_p$ is the total normalized area in exact period $p$. Use the simple poles from [MultiplierPoles](MultiplierPoles.md), $\int_B(c-b)^{-1}dm=-\bar b$, then [SingleTarget §§3,5](SingleTarget.md). The normalized Mandelbrot area is $a=\sum_p a_p$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). Hence $A_{m!}\to a$.

For a finite comparison, put $d=2^n$, $N_n=n^{-1}\sum_{k\mid n}\varphi(k)2^{n/k}$. Then
$$
 \frac{T_{3,n}(0)}{T_{2,n}(0)}=\frac{d-2}{d-1},\qquad
 R_n(0)=1-\frac{N_n-1}{d-1}.
$$
At zero there is one superattracting point and $d-1$ points of derivative $d$. The number of cycles is $N_n$ by the projection applied to the identity operator. Thus the two evaluations already differ for $n=2$.

One can also count the distinct poles in (1). Each period $p$ contributes one contact per inverse multiplier chart for each nonidentity $(n/p)$th root of unity. Uniqueness of the parent cycle at a satellite and its nonzero residue follow as in [MultiplierPoles §1](MultiplierPoles.md). There are $\nu_p/2$ charts by [PeriodTrace §2](PeriodTrace.md), where $\nu_p$ counts generic points of exact period $p$. Using $\sum_{p\mid n}\nu_p=2^n$ and $\sum_{p\mid n}\nu_p/p=N_n$, the number of poles is
$$
 \frac12\sum_{p\mid n}\nu_p(n/p-1)=\frac12(nN_n-2^n).
$$

## 2. A finite recurrence and the first visible power

For $d_r=2^r$ write $J_{r,h}=\sum_{f_c^r(z)=z}((f_c^r)'(z))^{-h}$. One can take ordinary traces modulo $f_c^r-z$. Alternatively the critical orbit determinants of [OrbitOrders (1)](OrbitOrders.md) give
$$
 J_{r,h}=r[t^r]\log(S^{[h+1]}(t,c)/S^{[h]}(t,c)),\qquad S^{[1]}=1.
$$
For $M_{r,k}$ use Newton's recurrence through $d_r$,
$$
 e_0=1,\qquad e_i=-\frac1i\sum_{j=1}^i J_{r,kj}e_{i-j},\qquad
 M_{r,k}=\frac{\sum_{i=1}^{d_r} i e_i}{\sum_{i=0}^{d_r} e_i}.
$$
Indeed $\sum e_i x^i$ is the product of $1-x/((f_c^r)'(z))^k$ over the indicated fixed points. Take its logarithmic derivative at $x=1$.

For $n>1$, $L=\lceil n/2\rceil$, the leading power is
$$
 R_n(c)=C_n(-c)^{-L}+O(c^{-L-1}),\qquad
 C_n=
 \begin{cases}
 -\dfrac1{n2^n}\displaystyle\sum_{k\mid n,\ 2\mid k}
             \varphi(k)2^{n/k}, & 2\mid n,\\[4pt]
 \varphi(n)2^{-n}, & 2\nmid n.
 \end{cases}                                                       \tag{3}
$$
Set $c=-s^{-2}$ and $y_i=sz_i$ along a pointed orbit of period dividing $r$. Then $y_i^2=1+s y_{i+1}$ cyclically. There is an analytic solution near each sign word $\epsilon_i=\pm1$ by the implicit function theorem. These account for all $2^r$ solutions. For $rk=n$, with $\Lambda=(f_c^r)'(z_0)$,
$$
 \Lambda^{-k}=2^{-n}s^n\prod_i\epsilon_i^{-k}
           \left(1-\tfrac k2s\sum_i\epsilon_{i+1}+O(s^2)\right).
$$
In $M_{r,k}$ the kernel is $-\Lambda^{-k}+O(s^{2n})$. The first sign sum survives just at even $k$. If $n$ is odd then all $k$ are odd, and the next sign sum survives just at $r=1$, where the signed linear coefficient before the kernel minus sign is $-k$. Insert in (1) and use that only even powers of $s$ survive in a rational function of $c$.

Thus $-\sum_b P(b)\operatorname{Res}_b R_n=-[c^{-1}]P(c)R_n(c)$ first sees a nonzero answer at polynomial degree $L-1$. This vanishing is exact, regardless of coefficient size.

## 3. Exponential suppression past the first moment

One can go further with the actual quadratic recurrence. If $\deg P\le 3n/5$, then for a uniform constant $C$
$$
 \boxed{\displaystyle
 \left|\sum_b P(b)\operatorname{Res}_b R_n\right|
 \le Cn\|P\|_M\left(\frac{(41/2)^{3/5}}{\sqrt{151/4}}\right)^n.}    \tag{4}
$$
The base is strictly below one since $(41/2)^6<(151/4)^5$. Here $\|P\|_M$ is the sup norm on the Mandelbrot set. The difficult term in (1) is $k=2$. Treating all its fixed points by absolute values would miss this bound.

Work on $|c|=20$. Any periodic orbit has maximum modulus at most $5$ by $x^2\le x+20$ at its largest point. Hence every point has modulus at least $\sqrt{15}$. For $rk=n$ and $k\ge3$ this gives
$$
 |M_{r,k}|\le 2\cdot 2^{n/3}(2\sqrt{15})^{-n}\le 2(151/4)^{-n/2}
$$
since $15\cdot2^{4/3}>151/4$.

For $k=2$ put $x=\Lambda^{-1}$. The elementary identity
$$
 -\frac{x^2}{1-x^2}-x=-\frac{x}{1-x}+\frac{x^3}{1-x^2}
$$
and $M_{r,1}=0$ give
$$
 |M_{r,2}-J_{r,1}|\le 2\cdot 2^r(2\sqrt{15})^{-3r}.
$$
To bound $J_{r,1}$ use the critical orbit $P_0=c$, $P_{j+1}=P_j^2+c$, $D_0=1$, $D_{j+1}=2P_jD_j$. By [OrbitOrders (1)](OrbitOrders.md),
$$
 J_{r,1}=r[t^r]\log S^{[2]}(t,c),\qquad S^{[2]}(t,c)=\sum_{j\ge0}t^j/D_j .
$$
We have $|P_1|\ge380$ and $|P_j|\ge380^2-20$ thereafter. For $T=151/4$ and $|t|\le T$,
$$
 |S^{[2]}-1|
 \le \frac{T}{40}+
       \frac{(T/40)^2}{19}\frac1{1-T/(2(380^2-20))}
 <\frac{199}{200}.
$$
The log is uniformly bounded there, so $|J_{r,1}|\le C r T^{-r}$. This settles $k=2$, and (1) gives $|R_n|\le C n T^{-n/2}$.

For the normalized exterior map $\Phi$ of $M$, $|\Phi(c)|\le 41/2$ on our circle. Indeed $|P_1|\le420=(41/2)^2-1/4$. The difference $(41/2)^{2^j}-|P_j|$ remains at least $1/4$ by induction. Take $2^j$th roots and pass to the limit. By the maximum principle on the exterior applied to $P/\Phi^{\deg P}$, $|P(c)|\le \|P\|_M(41/2)^{\deg P}$. Integration on the circle proves (4).

In particular replacing $\bar b$ by one such polynomial with subexponential norm gives a limit zero even on factorials. The nonzero limit in (2) then remains the full error of the replacement.

## 4. Pointwise interpolation has a different cost

If $n\ge6$, let $s_n=(nN_n-2^n)/2$. Suppose a rational function $P$ takes the value $\bar b$ at **each** pole $b$ of $R_n$. Then
$$
 \deg P\ge (s_n+5)/5,\qquad
 \deg P\ge (s_n+2)/3\ \text{ if it is a polynomial}.                 \tag{5}
$$
For degree at least two these follow directly from the [Khavinson–Neumann and Khavinson–Świątek zero bounds](https://arxiv.org/pdf/math/0401188#page=1) for $P(z)-\bar z$. To exclude degrees zero and one, use the main chart $g(v)=v/2-v^2/4$. All $v^n=1$ except $v=1$ give physical poles $g(v)$. Clearing denominators in $P(g(v))=g(1/v)$ gives a polynomial of degree at most four when $\deg P\le1$. Five distinct turns would force the identity. This is impossible since the left side is invariant under $v\mapsto 2-v$ while the right side has a pole at zero and is regular at two.

On even iterates $s_n\ge2^{n/2-1}$ from the $k=2$ term of its formula. This rules out low-degree exact interpolation on the full list. A formula using cancellation only in the weighted pairing would evade (5).
