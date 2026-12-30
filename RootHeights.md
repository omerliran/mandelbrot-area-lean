# Root heights and the real section of the Mandelbrot set

Informal proof for review, December 30, 2026. The first absolute height and the squared height of the same roots detect different measures. The first power has a jump. Its size is the length of the real nonattracting parameters times a known factor. Section 4 gives the full transition in terms of real Lyapunov exponents.

Write $dm=dA/\pi$, $a=m(M)$, $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $d=2^n$ and
$$
                 Q_{n,k}=cP_n'+kP_n.
$$
For $n\ge1$ take explicit Gaussian integer weights
$$
           j=\lfloor n^{1/3}\rfloor,\qquad s=j\log2,\qquad
           K=2^{n-j}=d e^{-s},\qquad k=(1+i)K .
$$
Sum with multiplicities and write
$$
 D_n(p)=\sum_{Q_{n,2k}(b)=0}|\Im b|^p
              -\sum_{Q_{n,k}(b)=0}|\Im b|^p .
$$
Then
$$
   \lim_n D_n(1)=\frac{9\log2}{4\pi},\qquad
   \lim_n D_n(2)=a\log2 .                                           \tag{1}
$$
For every fixed real $p>1$
$$
  \lim_n D_n(p)=D(p)=
          \frac{p(p-1)\log2}{2}\int_M |\Im c|^{p-2}\,dm(c) .         \tag{2}
$$
Let $\mathcal H$ be the union of the attracting components in the parameter plane, and let $L$ be the ordinary length of $\mathbb R\cap\mathcal H$. Then
$$
                  \lim_{p\downarrow1} D(p)
                      =\frac{L\log2}{\pi}<\frac{9\log2}{4\pi}.       \tag{3}
$$
Thus the jump, divided by $(\log2)/\pi$, is precisely the positive length of the real parameters in $M$ with no attracting cycle. This conclusion uses known theorems about real and complex parameters stated in §3. It does not require the nullity of the entire complex boundary.

## 1. The real interval

The second formula of (1) is [AddedZeros (8) and §8](AddedZeros.md#8-the-same-area-law-at-complex-weights) with $h(c)=(\Im c)^2$. To establish the first, use the real logarithmic derivative
$$
               V(x)=xP_n'(x)/P_n(x).
$$
We show that $V/K\to0$ in length measure on $[-2,1/4]$. This interval contains real parameters with chaotic critical orbits that cannot simply be discarded.

Fix a closed interval $I$ in $(-2,1/4)$, and put
$$
       \beta=\frac{1+\sqrt{1-4x}}2,\qquad
       X_l=P_l(x),\qquad \sigma_l=\sqrt{\beta^2-X_l^2}.
$$
The $\sigma_l$ stay uniformly positive on $I$. For $x\le0$, the orbit stays in $[x,|x|]$ and $|x|<\beta$. For $x\ge0$ it stays below or at the smaller fixed point. Since $\beta^2+x=\beta$,
$$
 \frac{2|X_l|\sigma_l}{\sigma_{l+1}}
       =\frac{2|X_l|}{\sqrt{\beta+x+X_l^2}}
       \le\sqrt{2\beta}<2.
$$
For complex $z$ put $e_l=|P_l(z)-X_l|/\sigma_l$. Then
$$
             e_{l+1}\le(\sup_I\sqrt{2\beta})e_l+C e_l^2+C|z-x|.
$$
Choose $\lambda$ strictly between $\max(1,\sup_I\sqrt{2\beta})$ and two. Absorbing the quadratic term while $e_l$ is small and iterating the resulting linear bound gives $e_l\le C'\lambda^l|z-x|$ through $l=n$ whenever $|z-x|\le R_n=\epsilon\lambda^{-n}$, for sufficiently small fixed $\epsilon$. In particular $|P_n|\le3$ on these disks.

The set $|P_n|<e^{-20n}$ lies within at most $d$ disks of radius $4\cdot4^{n+1}e^{-20n}$ about centers. Indeed [AddedZeros §1](AddedZeros.md#1-a-small-value-estimate) places the parameter in an attracting component of period dividing $n+1$ with multiplier modulus at most $4^{n+1}e^{-20n}$. All these centers are roots of $P_n$. Apply Schwarz's lemma to the inverse multiplier map after subtracting its central value and dividing by four. The total length covered on the real line is $o(R_n)$. Thus we can choose $O(1/R_n)$ real witnesses with $|P_n|\ge e^{-20n}$ so that their disks of radius $R_n/2$ cover a tube of width $R_n/10$ about $I$, enlarging $I$ slightly at the start. Jensen on the $R_n$ disks counts at most $O(n/R_n)$ roots in the tube.

Remove the tiny sublevel and real points within $r_n=n^3/K$ of a root, of total length $o(1)$ since $n^4\lambda^n/K\to0$. On the remaining $r_n$ disks apply the positive harmonic gradient estimate to $\log(3/|P_n|)$ at the center. This gives $|P_n'/P_n|\le2(\log3+20n)/r_n=o(K)$. Exhaustion by $I$ proves the measure assertion. Outside the real interval $|V|/K\to\infty$ pointwise by the exterior map.

All nonzero roots of the two $Q$ polynomials are off the real axis since $P_n$ is simple by reduction modulo two. On the real axis
$$
           H(x)=\log\frac{V(x)+2k}{V(x)+k}
$$
with the principal complex logarithm is bounded uniformly, including by extension at poles of $V$. Indeed the quotient stays off the nonpositive real axis as $V/K$ varies on the extended real line. It converges in $L^1([-4,4],dx)$ to $(\log2)\mathbf1_{[-2,1/4]}$. For any $g$ holomorphic near the closed upper half disk of radius four, apply the argument principle there to the quotient, cancelling the common zero at zero. All roots lie in the radius-two disk by [AddedZeros §8](AddedZeros.md#8-the-same-area-law-at-complex-weights). The semicircle contribution tends to zero by exterior convergence. Integrating $g\,dH$ by parts on the diameter gives
$$
 \lim_n\left(\sum_{\substack{Q_{n,2k}(b)=0\\\Im b>0}}g(b)
          -\sum_{\substack{Q_{n,k}(b)=0\\\Im b>0}}g(b)\right)
                 =\frac{\log2}{2\pi i}\big(g(-2)-g(1/4)\big).       \tag{4}
$$
The lower half disk gives the opposite sign for the corresponding functions there. Taking $g(b)=b$ and subtracting the imaginary parts gives the first formula of (1). The argument in this section works for any $K=o(d)$ with $\log K/n\to\log2$.

## 2. From heights to planar integrals

On $|c|\le4$ write $y=\Im c$, $V=cP_n'/P_n$ and set
$$
    B_n=\log\left|\frac{Q_{n,2k}}{Q_{n,k}}\right|,
      \quad w_q(y)=q|y|^{q-1},\quad S_n(c)=\mathbf1_{\{|V|\le K\}}.
$$
Single points where $V$ is undefined can be ignored in planar integrals. Use also
$$
           m_*(v)=\min(v,1/v)\quad (0<v<\infty),
                   \qquad m_*(0)=m_*(\infty)=0 .
$$
Here is the comparison proved in §5. Take $0<q\le1$, either fixed or $q=\sigma/s$ for fixed $\sigma>0$ and all large $n$. If on every fixed parameter disk
$$
                  \int m_*(|V|/K) w_q\,dm\longrightarrow0,          \tag{5}
$$
then
$$
      \int_{|c|\le4}|B_n-(\log2)S_n|w_q\,dm\longrightarrow0.         \tag{6}
$$
For fixed $q$ the premise holds and $S_n\to\mathbf1_M$ in weighted measure. Indeed on $E=\{|P_n|\le4\}$, (3) of [AddedZeros](AddedZeros.md) and the polynomial change of variables give
$$
 m\{c\in E:|V|/K>d^{-1/4}\}\le d^{-10}+ C n e^{2s}d^{-1/2}.
$$
At every fixed point outside $M$, $|V|/K\to\infty$ since $V/d\to c\Phi'/\Phi\ne0$ for $\Phi$ the exterior parameter map. The weight is integrable on bounded disks, so use absolute continuity and bounded convergence. This gives (5) and the asserted step limit. For $q>1$ fixed, (6) follows as well by boundedness of $w_q$ and the case $q=1$.

For $p=1+q>1$ multiply $|y|^p$ by a smooth cutoff equal to one on $|c|\le3$ and supported in $|c|<4$. The Laplacian inside the smaller disk is $p w_q$, with no line mass since the first derivative is continuous. The identity expressing $D_n(p)$ as half the integral of the test's Laplacian against $B_n\,dm$ is valid by Green's formula, cutting out small circles at the finitely many roots. The boundary terms across $y=0$ cancel and the local power times a logarithm is integrable. The cutoff terms tend to zero uniformly for bounded $p>1$ since $B_n\to0$ uniformly on their support and the integrals of the weights there stay bounded. On this annulus $S_n$ eventually vanishes. Consequently under (5)
$$
       D_n(p)=\frac{p\log2}{2}
                  \int_{|c|<3} S_n w_q\,dm+o(1).                    \tag{7}
$$
This proves (2) for fixed $p$. The argument allows $q$ to vary in (7) as specified above. In that case the step limit requires new information at real parameters.

## 3. The jump at the first power

Three real and complex dynamics inputs suffice.

* By [Ávila and Moreira](https://annals.math.princeton.edu/2005/161-2/p06), almost every real parameter in $[-2,1/4]$ without an attracting cycle satisfies the Collet–Eckmann condition. The change from $a-x^2$ to our family is reflection in both variable and parameter.
* By [Aspenberg, Bylund and Cui, Theorem 1.1](https://arxiv.org/pdf/2402.19256#page=2), $M$ has planar density zero at each such Collet–Eckmann parameter.
* The real Collet–Eckmann set in the interval has positive length by Benedicks and Carleson, as recalled in [the same introduction](https://arxiv.org/pdf/2402.19256#page=1). Such a critical orbit cannot converge to an attracting cycle.

It follows that for almost every real $x$ the density of $M$ in shrinking squares centered at $x$ tends to $\mathbf1_{\mathcal H}(x)$. At attracting parameters this is just openness. Integrate these densities in $x$ and apply bounded convergence with common compact support. Fubini gives
$$
        \frac{1}{2r}\int_{M\cap\{|y|<r\}}dA\longrightarrow L .
$$
In particular with $F(r)$ the ordinary strip area, $F(r)=2Lr+o(r)$ at zero. For $q\downarrow0$, integration by parts gives
$$
             q\int_0^2 r^{q-1}\,dF(r)\longrightarrow 2L .
$$
Indeed the endpoint term at two tends to zero, and the other term is $q(1-q)\int_0^2 r^{q-2}F(r)\,dr$. The remainder $o(r)$ contributes arbitrarily little after cutting at a small fixed radius. Apply this with $q=p-1$ in (2). We obtain (3), including strictness from positive length.

The whole argument also works on inserting a smooth compactly supported function of $x=\Re c$ as a multiplier in the two Laplacian integrals at the line and in the strip. Their difference in the limit is integration over the real nonattracting parameters with density $(\log2)/\pi$. In comparing the corresponding **root** tests one must also keep the second derivative of the multiplier. Its integral has the same limit from both sides and cancels in the difference.

## 4. What fills the jump

One can resolve the transition by letting the exponent and the degree vary together. On almost all of the real nonattracting set $\mathcal C=[-2,1/4]\setminus\mathcal H$ put
$$
  \chi(x)=\lim_{m\to\infty}\frac1m\log|(f_x^m)'(x)|,
  \qquad T(x)=\frac{\chi(x)}{\log2-\chi(x)} .
$$
Existence of the limit follows from [Ávila and Moreira, Corollary 1, p. 4](https://www.numdam.org/article/PMIHES_2005__101__1_0.pdf#page=4) for the real quadratic family. The exponent is positive by the Collet–Eckmann condition and strictly less than $\log2$ by the bound with $\sigma_l$ in §1, omitting the two endpoints. In particular $0<T(x)<\infty$ almost everywhere on $\mathcal C$.

For every fixed $\sigma>0$ take $p_n=1+\sigma/s$ with the same $s$ and Gaussian integer weights as before. We claim
$$
 \boxed{\displaystyle
 \lim_n D_n(p_n)=\frac{\log2}{\pi}
              \left(L+\int_{\mathcal C}e^{-\sigma T(x)}\,dx\right).} \tag{8}
$$
Thus varying $\sigma$ interpolates the limit at power one in (1) and the value in (3). After subtracting the constant, the transition is the Laplace transform of the indicated distribution of real critical exponents times a known factor. It leaves the integral at the fixed power two unevaluated. We first give the local estimates, then justify the limit using the logarithmic comparison in §5.

### A local estimate at a real expanding parameter

Fix $x\in\mathcal C$ with the preceding exponent. Write $D_j=(f_x^j)'(x)$ with $D_0=1$. We use the unicritical transversality of Ávila and Levin recorded immediately before Lemma 2.9 of [Aspenberg, Bylund and Cui, p. 10](https://arxiv.org/pdf/2402.19256v2#page=10), namely
$$
   \frac{P_m'(x)}{D_m}=\sum_{j=0}^m D_j^{-1}\longrightarrow\tau\ne0.                       \tag{9}
$$
We also have for some $C_x,\kappa_x>0$
$$
                    m\{z:g_x(z)\le v\}\le C_x v^{\kappa_x}
                           \quad(0<v\le1),                           \tag{10}
$$
where $g_x$ is the dynamical Green function. Indeed $\log|D_j|=\chi j+o(j)$ implies $\log|P_j(x)|=o(j)$ by $D_{j+1}/D_j=2P_j(x)$. This verifies the exponentially weighted summability (1) in [LandingRegular](LandingRegular.md), and the zero area premise by the inverse-disk argument in [AtOne](AtOne.md). The proof of (10) in LandingRegular §§1–3 is deterministic at this single parameter. It has no requirement that the parameter be typical for harmonic measure. The density theorem in Aspenberg, Bylund and Cui alone would not supply the escape-time estimate below.

Put $G(c)=g_c(c)$ and $a_x=\log2/\chi(x)$. For every $\epsilon>0$ there is $\eta=\eta(x,\epsilon)>0$ such that, for all sufficiently small $r$,
$$
 \begin{gathered}
  \sup_{B(x,2r)}G\lesssim r^{a_x-\epsilon},\\
  r^{a_x+\epsilon}\le G(c),\qquad
  r^{a_x-1+\epsilon}\le|\Phi'(c)/\Phi(c)|\le r^{a_x-1-\epsilon}
       \quad(c\in B(x,r)\text{ except area }O_{x,\epsilon}(r^{2+\eta})).
 \end{gathered}                                                     \tag{11}
$$
Here $\Phi$ is the exterior normalization of $M$ and the omitted set includes $M$. All constants can depend on $x$.

Let $l=\log(1/r)$, fix a small $\delta>0$ and take $m=\lfloor(1-\delta)l/\chi\rfloor$. Write $h=c-x$ and $\Delta_i=P_i(c)-P_i(x)$. The recurrence gives exactly
$$
      \frac{\Delta_i}{D_i}
       =h\sum_{j=0}^i D_j^{-1}
                     +\sum_{j<i}\frac{\Delta_j^2}{D_{j+1}} .
$$
Now $A_m=\sum_{j<m}|D_j|^2/|D_{j+1}|\le\exp(\chi m+o(m))$ by the exponent limit. Thus $rA_m\to0$. By induction $|\Delta_i|\le C r |D_i|$ for $|h|\le4r$ and $i\le m$. To see it choose $C>8\sum_{j\ge0}|D_j|^{-1}$ and absorb the error $C^2 r^2 A_m$ in the displayed formula. In particular
$$
   P_m(c)=P_m(x)+D_m\big((c-x)(\tau+o(1))+O(r^2 A_m)\big).
$$
By Cauchy on a smaller disk $P_m'/D_m=\tau+o(1)$ uniformly on $B(x,2r)$. Integration on straight segments proves injectivity there and a lower Lipschitz bound $\gtrsim_x |D_m|$. Its image remains bounded since $r|D_m|=r^{\delta+o(1)}$. Consequently
$$
       G(c)=2^{-m} g_c(P_m(c))\lesssim 2^{-m}
                         \lesssim_x r^{(1-\delta)a_x}
                       \qquad(c\in B(x,2r)).                        \tag{12}
$$

On bounded sets, $|g_c(z)-g_x(z)|\lesssim |c-x|^\gamma$ for some $\gamma>0$. Indeed use $h_0(z)=\frac12\log(1+|z|^2)$ and the smooth bounded function $h_0(f_c(z))-2h_0(z)$ on a compact parameter disk times the Riemann sphere. In its telescoping series for $g_c$, take a common Lipschitz bound $A>1$ for $(c,z)\mapsto(c,f_c(z))$ using the spherical metric in $z$. Each summand difference is $O(2^{-j}\min(1,A^j|c-x|))$, summable with a power whenever $A^\gamma<2$ and $0<\gamma<1$.

If $G(c)\le r^{a_x+\epsilon'}$ with $\epsilon'>0$, then
$$
          g_x(P_m(c))\lesssim 2^m r^{a_x+\epsilon'}+r^\gamma
                           \lesssim r^{\min(\epsilon',\gamma)}.
$$
By (10), injectivity and the derivative bound, this portion of $B(x,2r)$ has relative area
$$
             O\left((r|D_m|)^{-2} r^{\kappa_x\min(\epsilon',\gamma)}\right)
              =O\left(r^{\kappa_x\min(\epsilon',\gamma)-2\delta+o(1)}\right).
$$
Choose $\epsilon'<\epsilon/3$ and then $\delta$ sufficiently small with $\delta a_x<\epsilon'$ and $2\delta<\kappa_x\min(\epsilon',\gamma)$.

For the lower derivative bound put $w=\Phi(c)$. The inverse $\Psi$ is univalent on $B(w,|w|-1)$, so Koebe quarter yields
$$
       |\Phi'/\Phi|(c)\ge\frac{|w|-1}{4|w|\operatorname{dist}(c,M)}
                       \gtrsim\frac{G(c)}r.
$$
For the upper bound use the nonnegative subharmonic Caccioppoli estimate
$$
      \int_{B(x,r)\setminus M}|\Phi'/\Phi|^2dA
       =\int_{B(x,r)\setminus M}|\nabla G|^2dA
                       \le C\sup_{B(x,2r)} G^2 .
$$
For instance test subharmonicity of a smooth convolution against the function itself times a squared cutoff, then use Fatou off $M$. Chebyshev and (12) give a relative area bound $O(r^{2(\epsilon-\delta a_x)})$ for exceeding $r^{a_x-1-\epsilon}$. This proves (11).

### Moving towards the real axis

For $q=\sigma/s$, substitute $|y|=e^{-ts}$ on $0<|y|\le1$. On either half plane $w_q(y)|dy|=\sigma e^{-\sigma t}dt$. On bounded regions with $|y|>1$ the mass tends to zero. For either choice of sign we will show
$$
 S_n(x\pm i e^{-ts})\longrightarrow
       F(x,t)=\mathbf1_{\mathcal H}(x)
               +\mathbf1_{\mathcal C}(x)\mathbf1_{\{t>T(x)\}}
                         \quad\text{in local }L^1(dx\,dt),           \tag{13}
$$
on $\mathbb R\times(0,\infty)$, taking the second term as zero off $\mathcal C$. In the same sense $m_*(|V|/K)$ at these parameters tends to zero.

Fix $t>0$, put $r=e^{-ts}$ and first consider **area** in $B(x,2r)$. At $x\in\mathcal C$ as above, (11) implies outside a vanishing relative area that $dG\ge\exp(n\log2-O_{x,t}(s))$. On this part
$$
                 V=(1+o(1))d\,c\Phi'(c)/\Phi(c).
$$
Indeed $P_n(\Psi(w))-w^d$ is bounded by three on $|w|>1$, where $\Psi=\Phi^{-1}$, as in [OrbitSamples](OrbitSamples.md). The derivative of the error is $O((|w|-1)^{-1})$ by Cauchy's estimate. With $w=\Phi(c)$ both relative errors therefore tend uniformly to zero. Since $x\ne0$, allowing $\epsilon$ arbitrarily small in (11) gives in relative area
$$
             s^{-1}\log(|V|/K)\longrightarrow 1-t(a_x-1).
$$
This is negative precisely for $t>T(x)$. At an attracting $x$ off the countable set of centers, $V$ stays bounded in a neighborhood by local uniform convergence of the critical orbit along each phase of its limiting cycle, which omits zero. Outside the real interval use local uniform exterior convergence. The two desired limits thus hold in area on the disks for almost every $(x,t)$, since the graph of $T$ is null.

To justify (13), average the argument on a compact rectangle of the strip under the maps
$$
   (x,t)\mapsto(x+v e^{-ts},t+h/s),\qquad
                       -1\le v\le1,\quad 0\le h\le1 .
$$
The sampled point is $x+r(v\pm i e^{-h})$. Its density under uniform sampling is bounded by $C/r^2$ in $B(x,2r)$. Thus the mean absolute difference of the sampled indicator from $F(x,t)$ tends to zero for almost every $(x,t)$ and hence in integral. The maps preserve $dx\,dt$ and tend uniformly to the identity on the rectangle. Pullback of $F$ under them converges to $F$ in $L^1$ uniformly in $v,h$ by continuous approximation on a larger rectangle. Starting on a slightly larger rectangle whose images all contain the original one, the triangle inequality and change of variables give (13). The same argument with zero limit applies to $m_*$. Truncation at small and large $t$ now gives convergence with density $\sigma e^{-\sigma t}$ for bounded $x$. This proves (5). Substituting into (7), the two signs contribute equally, and $\int_{T(x)}^\infty\sigma e^{-\sigma t}dt=e^{-\sigma T(x)}$, proving (8) subject to §5.

## 5. Controlling cancellation with a singular weight

We prove (6) from (5). All estimates below allow $q=\sigma/s$ with fixed $\sigma>0$ as well as fixed $0<q\le1$. Write $W=w_q(y)$. On a fixed bounded disk $W\,dm$ has uniformly bounded mass and a subset of area $m_0$ has mass $O(m_0^q)$ by splitting at $|y|=m_0$. On a disk of radius $R$ anywhere the mass is $O(R^{1+q})$, by translation towards the line and scaling.

### The inner sublevel

On $E$ we adapt [AddedZeros §§1–2 and 8](AddedZeros.md). Let $r=1000n/|k|$ and use the bad set $\{|V|/K>d^{-1/4}\}$ in $E$. Its $W$-mass is $O(e^{-c n q})$ for an absolute $c>0$ by §2. Off this set $S_n=1$ and $B_n=\log2+O(d^{-1/4})$. On it the witness and Poisson estimates of that proof apply separately to $Q_{n,k}/k$ and $Q_{n,2k}/(2k)$ using their respective radii. In the integrated Jensen estimate for a polynomial of degree $d$, replace $dR^2/2$ by the bound $C dR^{1+q}$. Indeed for each root $b$,
$$
 \int\log^+(R/|c-b|)\, W\,dm
          =\int_0^R\int_{|c-b|<t}W\,dm\,\frac{dt}{t}
          \le C R^{1+q}.
$$
Averaging in phase gives the same bound for the positive part of a polynomial logarithm. The Poisson majorization on larger disks is pointwise before integration, so the estimate for the bad set becomes
$$
               O(d r^{1+q}+ n e^{-c n q})=o(1).
$$
In fact $\log(d r^{1+q})=-q n\log2+(1+q)s+O(\log n)$, and $s^2=o(n)$ was chosen for just this reason. This proves (6) on $E$.

### The parameter exterior and the real axis

In the varying exterior $|P_n|>4$ use $c=\Psi_n(w)$ as in [AddedZeros §3](AddedZeros.md#3-the-exterior-coordinates). Write
$$
  R=|w|,\qquad X=\log R=\frac1d\log|P_n/4|,\qquad
  F=\frac{d}{V}=\frac{w\Psi_n'(w)}{\Psi_n(w)}
      =\frac{1}{c(X_x-iX_y)} .
$$
Here $x=\Re c$. In particular $F$ is holomorphic, $|c|\ge1/4$ and $|F|^2|\nabla X|^2=|c|^{-2}$. We use a fixed annulus $1<R<R_0$ whose image covers the part of this exterior in $|c|\le4$, with a margin at its outer edge. The images are uniformly bounded by escape.

Take $z=k F/d$ or $2k F/d$, and put $t=K/d$. We will control $\log|1+z|$ near $z=-1$. The following subharmonic function is useful because its two quadratic terms cancel,
$$
    B(z)=\log|1+z|+\log|1+i z|-\Re((1+i)z).
$$
Taylor expansion at zero and the growth bound at infinity give
$$
       B^+(z)\le C |z|^2 m_*(|z|).
$$
The same bound holds for $|B|$ off fixed small disks about $-1$ and $i$. By (5), since $|z|$ is comparable to $K/|V|$,
$$
 \int_{1<R<R_0} W|\nabla X|^2 |z|^2 m_*(|z|)\,dm(c)=o(t^2).         \tag{14}
$$
In this integral the domain is specified by $R$ and the integration variable is the parameter $c$.

For $y\ne0$ direct differentiation using harmonicity of $X$ gives
$$
 \Delta(X^2 W)=W\left(2 X_x^2+
          2\left(X_y-(1-q)X/y\right)^2+
                     q(1-q)(X/y)^2\right).                         \tag{15}
$$
In particular this is nonnegative. The lower bound $2W X_x^2$ remains useful even as $q\downarrow0$. If $|y|$ is sufficiently small and $z$ is sufficiently close to $-1$, then
$$
                   |X_x|\ge c_0|\nabla X|                            \tag{16}
$$
with $c_0>0$ independent of $n$. Indeed $c$ lies near the real axis and has modulus at least $1/4$, while $F$ has argument near $3\pi/4$ because $k=(1+i)K$. Apply the displayed formula for $F$. This is where the choice of phase enters.

### Cutoffs and integration by parts

Take a smooth cutoff $\eta$ in the annulus, valued in $[0,1]$. It is a product of a radial cutoff equal to one except in a fixed outer band and vanishing near $R_0$, and a cutoff of $|\Im w|/(R-1)$ vanishing below $\delta$ and equal to one above $2\delta$. Take $\delta>0$ sufficiently small and fixed. In the outer band $F$ stays bounded uniformly by local convergence. In the cones $|\Im w|\le 2\delta(R-1)$ the argument of $F$ is uniformly small. To see this, take the closer real point $w_0=\pm R$. On the real axis $\Psi_n'$ is positive by normalization and univalence, and $\Psi_n(w_0)$ has the sign of $w_0$ since the omitted set contains zero. We have $|w-w_0|\le4\delta(R-1)$. On the disk about $w_0$ of radius $R-1$ the univalent distortion estimate gives $\Psi_n'(w)/\Psi_n'(w_0)=1+O(\delta)$, for instance by Cauchy on the normalized univalent function on the half disk. The quotient $\Psi_n(w)/\Psi_n(w_0)$ is also $1+O(\delta)$ by growth and $(R-1)|\Psi_n'(w_0)|\le4|\Psi_n(w_0)|$ from Koebe quarter. Thus both singularities of $B(z)$ are avoided by a fixed distance on these cones, and also on the outer band for large $n$.

On the support of $\eta$ a disk about $w$ of radius $c_\delta(R-1)$ stays in the exterior and avoids the real axis. Its image avoids the real axis by reflection and injectivity. Koebe quarter gives
$$
      |y|\gtrsim_\delta (R-1)|\Psi_n'(w)|,\qquad
                        X/|y|\lesssim_{\delta,R_0}|\nabla X| .
$$
Here $|\nabla X|=1/(R|\Psi_n'|)$. Derivatives of the cutoff in $w$ up to order two are bounded by constants times $(R-1)^{-1}$ and $(R-1)^{-2}$ respectively. Conformal change of variable for the gradient and Laplacian gives
$$
    |\nabla\eta|\lesssim|\nabla X|/X,\qquad
    |\Delta\eta|\lesssim|\nabla X|^2/X^2 .
$$
Consequently $|\Delta(\eta X^2 W)|\lesssim W|\nabla X|^2$.

Subharmonicity in $c$ gives
$$
               0\le\int B(z)\,\Delta(\eta X^2 W)\,dm(c).
$$
To justify the test, first include a smooth factor vanishing for $X\le\epsilon$ and equal to one at $X\ge2\epsilon$, with derivatives $O(1/\epsilon)$ and $O(1/\epsilon^2)$. The same Laplacian majorant works. For fixed $n$ the level $|P_n|=4$ is regular. Indeed the connected open sublevel has all $d-1$ critical points by properness, simple connectivity and Riemann–Hurwitz. Thus $X$ extends smoothly near the level from the outside, and the logarithms are locally integrable there even with the weight $q|y|^{q-1}$, since they have at worst isolated logarithmic singularities. Dominated convergence permits removing this factor.

On the cutoff transition regions (14) bounds the entire absolute error by $o(t^2)$. Where the cutoff is one, (15) applies, and the integral of the positive part is $o(t^2)$ again by (14). Hence the integral there of $B^-\Delta(X^2 W)$ is $o(t^2)$. On the set where $|1+z|$ and $|y|$ are sufficiently small, the cutoff is one and (16) applies. There $|\nabla X|\gtrsim t$ by the formula for $F$. We obtain
$$
             \int_{\{|1+z|<\epsilon_0,\ |y|<\epsilon_0\}}
                        B^-(z) W\,dm(c)=o(1)
$$
in the indicated exterior region for sufficiently small fixed $\epsilon_0$. Its weighted mass is $o(1)$ by (5), so the same conclusion holds for $|\log|1+z||$ there.

Finally apply these estimates to both choices of $z$ in the log ratio. Off the two singularity neighborhoods the ratio's log modulus differs from $(\log2)S_n$ by at most $C m_*(|V|/K)$, using the expansions at zero and infinity and boundedness on the intermediate region. Where $|y|\ge\epsilon_0$ the weight is bounded and the unweighted exterior convergence of [AddedZeros §8](AddedZeros.md#8-the-same-area-law-at-complex-weights) suffices. Indeed $S_n\to0$ there almost everywhere on the varying exterior when extended by zero to the rest of the disk. Together with the inner sublevel estimate this proves (6) and completes the proof.

## 6. Consequence for continuation in the power

The convergence in (2) is locally uniform for complex $p$ with $\Re p>1$. Take real logarithms of the positive heights in defining complex powers and omit the common root at zero. For each compact subset the absolute values of all the Laplacians needed in §2 are bounded by a constant times $1+|y|^{q-1}$ for some fixed $0<q\le1$. Apply the weighted comparison (6) at that $q$ and the unweighted comparison. Thus the same holomorphic moment formula holds throughout this half-plane.

There can be no subsequence locally bounded on an open disk about $p=1$. Otherwise Montel's theorem would give a holomorphic subsequential limit on a disk there, necessarily agreeing with (2) to the right of one and taking the first value of (1) at one. This contradicts (3). This argument concerns convergence of the finite root statistics across the line. It does not rule out continuation of the single limiting function from the right, or a closed value at two.

To see the localization directly, insert any smooth bounded multiplier in the integral of $S_n w_{\sigma/s}$ in (7) equal to one on a fixed strip around the real axis. This leaves (8) unchanged since the mass of $w_{\sigma/s}$ off the strip in the disk tends to zero. Such a multiplier can change (7) at $p=2$, for instance by deleting a disk in the upper half of the main component. This test concerns the information retained by the transition itself.
