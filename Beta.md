# A beta transform and the time derivative of the angular columns

Informal proof for review, December 28, 2026. We use [Phase](Phase.md), [Twist](Twist.md) and [Spectrum](Spectrum.md). Equations (2) and (8) evaluate the angular sum and its bilinear pairing. The family in (13) starts at the area series and ends at a function whose signed area is explicit. The signed sums diverge on approach to that endpoint. All the following identities are for the actual disk $|z|<1$, with $w=1/z$, $W=w^2$, $c=\Psi(W)$, $X=X_\sigma(w)$ the dynamical equilibrium sample in analytic sign coordinates, $q=(c-X)/W$ and $C=c/W$. Write $\mathcal D=z\partial_z$. Spatial derivatives on the dynamical inverse $\psi_c$ keep the parameter fixed. We keep $0<\alpha<1,\ \beta=1-\alpha$.

## 1. The moving radial point

Set
$$
 \begin{aligned}
  F(t)&=\frac tW\psi_c(W/t),&
  a(t)&=F(t)-t C,& J(t)&=\frac{a(t)}{1-t},\\
  A(t)&=F(t)-t F'(t)=\psi'_c(W/t),&
  K(t)&=a(t)+tq.
 \end{aligned}
$$
The argument $z$ is suppressed. Derivatives in these expressions are in $t$. Thus
$$
             A(t)=J(t)-t(1-t)J'(t).
$$
These functions extend analytically past $|t|\le1$ for any disk time, on compacta uniformly in the signs. The dynamic map is univalent above height $\log|w|$, and the mark $c$ has height $2\log|w|$. Thus $a$ has exactly one simple zero in this range, at $t=1$, and $J,A,K$ do not vanish, by $\psi_c(W)=c$ and the fact that $X$ stays at height zero. All the functions other than $a$ are one at $z=0$, and $a=1-t$ there. Use powers based at one.

For fixed degree $l$ in $z$ all the displayed coefficients are polynomials in $t$. Indeed the dynamic inverse series has terms $b_{2j-1}(c)t^{2j}/W^{2j}$ in $F$, starting at degree at least $2j$ by the bound on polynomial degree. Division by $1-t$ is exact for $J$, so at positive degree $l$ one has $\deg [z^l]J\le l-1$, and for $A,K$ the bound is $l$. The variable $t$ can thus be averaged exactly using only moments.

Two sign integrals used below are
$$
   \mathbb E_\sigma\log K(t)=0,\qquad
   \mathbb E_\sigma\frac1{K(t)}=\frac1{A(t)}.                       \tag{1}
$$
Indeed the real part of the first identity is the equilibrium potential at $\psi_c(W/t)$ plus $\log|t/W|$. Holomorphy and the initial value give the complex identity. Apply $1-t\partial_t$ to the logarithm in the sense that $1-t\partial_t\log K=A/K$ to get the second identity. In particular $\mathbb E(1/q)=1/A(1)$.

## 2. Removing the discrete angular sum

Use the normalized first column $u_{\alpha,\lambda}$ of Twist (10). Let $\mathcal B_{\alpha,\lambda}$ be integration against the probability beta law with parameters $(\alpha-\lambda,\beta)$ when $\lambda$ is real and less than $\alpha$, or its linear continuation on polynomials,
$$
 \mathcal B_{\alpha,\lambda} t^j
                 =\frac{(\alpha-\lambda)_j}{(1-\lambda)_j}.
$$
Then
$$
 \boxed{\quad
  u_{\alpha,\lambda}(\sigma)
      =\mathcal B_{\alpha,\lambda}
           \left[\left(\frac{q_\sigma}{J(t)}\right)^\alpha
                                  \frac{A(t)}{K_\sigma(t)}\right].
       \quad}                                                      \tag{2}
$$
In particular every time layer of degree $l$ is rational in $\lambda$ with at most simple poles among $1,\ldots,l$ and bounded at infinity. The top limit and the first angular evaluation are
$$
  u_{\alpha,\infty}=A(1)^\beta q^{-\beta},
           \qquad u_{\alpha,\alpha}=q^\alpha.                       \tag{3}
$$
Here the first limit is along real negative values in the open time disk, and also coefficientwise at spectral infinity. At $\lambda=\alpha+n$ the moment rule truncates through order $n$.

To prove (2), write $P_p$ for the fractional Faber polynomials of $H(v)=(c-\psi_c(-Wv))/W$. From Twist (2)–(4), at $t$ small and positive
$$
      \sum_{n\ge0} (-1)^n t^{n+\alpha}\,P_{n+\alpha}(q)
               =t^\alpha(1-t)^{-\alpha}
                     (q/J(t))^\alpha A(t)/K(t).                    \tag{4}
$$
Indeed apply $t\partial_t$ to the generating series $\mathcal L_\alpha(q/H(-1/t))$ after removing $e^{\pi i\alpha}$ by the choice of log, or differentiate coefficientwise before inserting the negative argument. The derivative factor is $A(t)/a(t)$ and the geometric denominator supplies $a(t)/K(t)$.

The left side converges for $0<t<1$ in the sign norm by the column bound of Twist §3, which also holds inside the time disk by the maximum principle. Thus (4) holds throughout that interval by analytic continuation. For real $\lambda<\alpha$ multiply by $t^{-\lambda-1}$ and integrate up to one. On the series side one gets
$$
 \sum_{n\ge0}\frac{(-1)^n P_{n+\alpha}(q)}{n+\alpha-\lambda}
   =\frac{\pi}{\sin\pi\alpha}\,(I-\lambda M_\alpha)^{-1}\mathbf1.    \tag{5}
$$
The sum uses Abel limits for the part with denominator $n+\alpha$. To justify it, in boundary angular coordinates the positive Fourier expansion of the constant has coefficients $(-1)^n\sin(\pi\alpha)/(\pi(n+\alpha))$. The indicated Faber sum adds negative Fourier components. Their convergence and cancellation at $\lambda=0$ can instead be seen directly by integrating (4) up to $b<1$. The primitive is
$$
            \int_0^{bq/K(b)} r^{\alpha-1}(1-r)^{-\alpha}\,dr,
$$
continued from $z=0$ by the substitution $r=tq/K(t)$. At $b=1$ its value is $\pi/\sin(\pi\alpha)$. Indeed near $z=0$ the path is a small deformation of the real interval fixing its endpoints. Throughout the disk the integral of the right side of (4) divided by $t$ continues analytically with uniform bounds on compacta. For the difference between $\lambda$ and zero absolute convergence follows from $\|P_p(q)\|_2\le(1+p/\beta)^{1/2}$ and the extra inverse power. This proves (5) by the resolvent formula of Twist §3, extended on that real interval. The integrated right side of (4) divided by $r_\alpha(\lambda)\pi/\sin(\pi\alpha)$ is just the expectation in (2). The degree statement follows from §1 and the beta moments, and (3) follows by evaluation at $t=1,0$ respectively.

## 3. The differential equation

Write $D_0$ for the diagonal on nonempty Walsh words $S$ with entry $2^{-\max S}$, extended by zero on constants. Use the variables $x=q_\sigma,\ y=q_\tau$ in a kernel and put
$$
 Q_{\sigma\tau}
    =\frac{\mathcal D X_\sigma-\mathcal D X_\tau}{X_\sigma-X_\tau}
    =\frac{\mathcal D x-\mathcal D y}{x-y}-2,\qquad
 b_\sigma=\mathcal D\log q_\sigma-2.
$$
The values on the zero-probability diagonal do not matter. Then $Q=D_0-\mathcal D\Sigma$ by the normalized pair log in Phase, since $D_0$ has kernel equal to common prefix length minus one. In particular $Q$ is analytic Hilbert-Schmidt in the open disk and $Q\mathbf1=0$. Also $\mathbb E b=-2$ by (1) at one. Define
$$
 \mathcal Q_{\alpha,\sigma\tau}
       =(x/y)^\alpha(Q_{\sigma\tau}-b_\sigma).
$$
The identity $x(Q-b_\sigma)=y(Q-b_\tau)$ gives $\mathcal Q_\alpha^\top=\mathcal Q_\beta$. We have $\mathcal Q_\alpha(0)=D_0+2P$ for the projection $P$ onto constants. Moreover
$$
 \mathcal Q_\alpha q^{\alpha-1}=2q^{\alpha-1},\qquad
 \mathcal Q_\alpha(q^\alpha f)=q^\alpha Q f\quad(\mathbb E f=0).
$$
For the first formula use transposition and the identity above to integrate $Q-b_\tau$. Since $\mathbb E(1/q)\ne0$, these formulas actually give similarity with $2\oplus Q|_{\mathbf1^\perp}$ at each disk time. The map sends $(d,f)$ to $d q^{\alpha-1}+q^\alpha f$ and has bounded inverse. All multiplications are bounded at fixed disk time, by compactness of the sign space and the nonvanishing there. Continuous dependence on signs for the analytic log follows by integration along the radius. Also, for the actual marked point $c$,
$$
 \mathcal Q_{1/2}=2 B^\top Q B,\qquad
           (B f)(\sigma)=\sigma_0 f(S\sigma),
$$
where $S$ deletes the first sign. Indeed $X_\sigma=i w\sigma_0\sqrt{q_{S\sigma}}$ and the odd-odd compression is the half difference of the two kernels with initial relative sign plus and minus. The even compression is $Q/2$ with the initial signs omitted.

The normalized column satisfies an equation with a common time connection for all its spectral values,
$$
 \boxed{\quad\mathcal D u_{\alpha,\lambda}
     =\lambda(2I-\mathcal Q_\alpha)u_{\alpha,\lambda} .\quad}        \tag{6}
$$
Here is a direct proof. Denote the integrand of (2) by $R_\alpha(t)$ and the right side of (4) by $Z_\alpha(t)$. For the primitive
$$
   L_\alpha(t)=\int_0^{tq/K(t)}r^{\alpha-1}(1-r)^{-\alpha}dr
$$
we have $t\partial_tL_\alpha=Z_\alpha$. The identity
$$
        \mathcal D L_\alpha=(2I-\mathcal Q_\alpha) Z_\alpha          \tag{7}
$$
follows from (1). In detail, put $u=H(-1/t)=-a(t)/t$, $h=A(t)/a(t)$. Then $\mathbb E\,u/(u-y)=1/h$ and $\mathbb E\,\mathcal D y/(u-y)=(\mathcal D u)/(u h)$, the latter by differentiating $\mathbb E\log K=0$. Thus
$$
 \begin{aligned}
 (1-x/u)\mathbb E_\tau\frac{Q-b_\sigma}{1-y/u}
 &= 2-\mathcal D x/x
                -\mathbb E_\tau\frac{y\mathcal D x/x-\mathcal D y}{u-y}\\
 &=2+\frac{\mathcal D\log u-\mathcal D\log x}{h}.
 \end{aligned}
$$
Multiplication by $Z_\alpha(\sigma,t)$ gives $\mathcal Q_\alpha Z_\alpha$ on the left and proves (7) using the derivative of the primitive. Comparing coefficients at $t=0$ proves
$$
 \mathcal D P_p(q)=p(2I-\mathcal Q_\alpha) P_p(q),
                         \qquad p\in\alpha+\mathbb N_0 .
$$
The normalized values $u_{\alpha,p}$ are precisely these columns divided by $(-1)^{p-\alpha}(\alpha)_{p-\alpha}/(p-\alpha)!$ by (4) and the beta rule, or by residues in (5). The rational-in-$\lambda$ identity on each time degree extends from the infinite list $p$ to give (6).

## 4. Summing the bilinear interaction

Use real-basis transposes, hence no conjugation of time. The complete two-variable response satisfies
$$
 \begin{aligned}
   \Xi_\alpha(t,s)&=\mathbb E_\sigma R_\alpha(\sigma,t)R_\beta(\sigma,s)\\
    &= \boxed{\displaystyle
      \frac{a(t)A(s)-a(s)A(t)}
           {(s a(t)-t a(s))J(t)^\alpha J(s)^\beta}} .                \tag{8}
 \end{aligned}
$$
Indeed $q/(K(t)K(s))$ is $(a(t)/K(t)-a(s)/K(s))/(s a(t)-t a(s))$. Use (1) and extend the diagonal by continuity. Hence
$$
 \begin{aligned}
   u_{\alpha,\lambda}^\top u_{\beta,\mu}
         &=\mathcal B_{\alpha,\lambda}^{(t)}
           \mathcal B_{\beta,\mu}^{(s)}\,\Xi_\alpha(t,s),\\
   u_{\alpha,\lambda}^\top\mathcal Q_\beta u_{\beta,\mu}
         &=\left(2-\frac{\mathcal D}{\lambda+\mu}\right)
                         u_{\alpha,\lambda}^\top u_{\beta,\mu}
                      \qquad(\lambda+\mu\ne0).                      \tag{9}
 \end{aligned}
$$
The second identity uses (6) and transposition. At $\mu=-\lambda$ the first expression is one, since its derivative vanishes and its value at zero is one. For positive angular indices $p,d$ of complementary types, $P_p(q)^\top P_d(q)=(p+d)E_{\alpha,pd}/\sqrt{pd}$ in Spectrum notation. Thus
$$
 \frac{P_p(q)^\top\mathcal Q_\beta P_d(q)}{\sqrt{pd}}
                 =\frac{2(p+d)-\mathcal D}{pd} E_{\alpha,pd}.        \tag{10}
$$

Some endpoint values of (8) are
$$
 \begin{aligned}
 \Xi_\alpha(t,0)&=\frac{J(t)-(1-t)J'(t)}{J(t)^\alpha},&
 \Xi_\alpha(1,s)&=(A(1)/J(s))^\beta,\\
 \Xi_\alpha(t,-t)&=\frac{C A(t)}{F(t)J(t)^\alpha J(-t)^\beta},&
 \Xi_\alpha(0,0)&=C .
 \end{aligned}
$$
In the last row we used $F(-t)=F(t)$. Write $F_2,J_2,A_2$ for $F,J,A$ with $W$ replaced by $W^2$ and the mark replaced by $P_1(c)=c^2+c$. The critical relation gives
$$
        J(t)J(-t)=J_2(t^2),\qquad F(t)A(t)=A_2(t^2),               \tag{11}
$$
by squaring and differentiating the dynamical equation. In particular $J(-1)=C$, $A_2(1)=C A(1)$, and $\Xi_{1/2}(t,-t)=C A(t)/(F(t)\sqrt{J_2(t^2)})$.

## 5. Critical rescaling and an exactly summable endpoint

Consider the second line of (8) at $s=-t$, a family containing the area signal as its central value. It has a conservation law. With $h(t)=Ct/F(t)$, the identities $F(t)\mp t C=(1\mp t)J(\pm t)$ give
$$
 \Xi_\alpha(t,-t)=h'(t)
          \left(\frac{1-t}{1-h(t)}\right)^\alpha
          \left(\frac{1+t}{1+h(t)}\right)^\beta,\qquad
 \frac{\sin\pi\alpha}{\pi}\int_{-1}^1
        \frac{\Xi_\alpha(t,-t)\,dt}{(1-t)^\alpha(1+t)^\beta}=1.     \tag{12}
$$
Indeed $h(\pm1)=\pm1$ and the identity follows by substitution near $z=0$, then analytic continuation. In particular at the half exponent the arcsine mean of each positive time coefficient is zero.

To approach a second value, specialize to the half exponent, write $x=z^2=1/W$ and let $v=x t^2$. All functions $C,F,J,A$ here use even time degrees so we view them as functions of $x$. Set
$$
 \begin{aligned}
  B(x,v)&=\frac{x a(v)-v a(x)}{x-v},
  &\mathcal P(x,v)&=\frac{A(v)}{J(v)}\frac{C}{\sqrt{B(x,v)}} .
 \end{aligned}
$$
The singularity of $B$ at $v=x$ is removable. Both $B$ and $\mathcal P$ are holomorphic on $|x|<1,\ |v|\le1$, meaning also near each point of the indicated boundary. In fact $a(x)=C^2$ by $F(x)=x^2P_1(c)$. The numerator of $B$ at nonzero $x,v$ is $v x^2(\psi_c(W/v)-\psi_c(W^2))$, so the only zero is simple at $v=x$ by univalence. $B(0,v)=B(x,0)=1$. Choose the square root with value one there. The actual dynamical relation in the first variable is
$$
           F(t)^2=a(x t^2),\qquad F(t)A(t)=A(x t^2).
$$
Also $J(t)J(-t)=B(x,x t^2)$ from (11). Thus
$$
 \boxed{\quad
    (1-v)\Xi_{1/2}(t,-t)=\mathcal P(x,v),\qquad
    \mathcal P(x,0)=C,\qquad \mathcal P(x,1)=\sqrt{1-x}.
       \quad}                                                       \tag{13}
$$
The expression on the left is initially read with $v=x t^2$, $|t|<1$, and the right provides its continuation. The last equality uses $J(1)=A(1)$ and $B(x,1)=C^2/(1-x)$. For each fixed $n$, $[x^n]\mathcal P(x,v)$ is a polynomial in $v$ of degree at most $2n$. This follows from the $2n$ degree bound for $A,J$ and the bound for $B$, the latter by expanding
$$
                    B= F(v)+ v\frac{F(v)-F(x)}{x-v}
$$
with $F$ held at the same time $x$.

The endpoint at $v=1$ thus has a simple exact signed area in the convention
$$
          \mathcal A(f)=\sum_{n\ge0}(1-n)|[x^n]f|^2.
$$
Specifically $\mathcal A(\mathcal P(\cdot,1))=3/\pi$, whereas $\mathcal A(\mathcal P(\cdot,0))=|M|/\pi$. For the first, $\|\sqrt{1-x}\|_{H^2}^2=4/\pi$ by direct integration. Also $\Re(x\partial_x\log\sqrt{1-x})=1/4$ on the unit circle off $1$, and multiplication by the squared modulus gives an integrand bounded by $1/2$ on smaller circles. Radial integration gives the remaining $1/\pi$.

## 6. The signed area becomes unbounded on approach to that endpoint

In fact
$$
 \lim_{v\uparrow1}\sum_{n\ge2}(n-1)|[x^n]\mathcal P(x,v)|^2
                          =+\infty.                                \tag{14}
$$
Thus using the endpoint in (13) for the weighted sum is invalid even with a degree-by-degree polynomial continuation. The mechanism is seen at many separate parameter angles.

Write $v=e^{-\tau}$ and choose a dyadic unit root $\omega$ near $-1$, say $\omega^{2^k}=1$. Use exterior parameter rays
$$
          x=\omega^{-1} e^{-s},\quad
          c=\Psi(\omega e^s),\qquad s=\kappa\tau,\ \kappa=1,2.
$$
By [TipMass (9)](TipMass.md), $c$ stays uniformly near $-2$ when $s$ and $|\omega+1|$ are small. The argument below will also give existence of the landing $c_\omega$ at these dyadic directions. At such a parameter consider the dynamic ray of angle zero, which lands near the repelling fixed point $p(c)$ near $2$. We give the precise local uniformization needed.

For $c$ in a neighborhood of $-2$ let $\lambda(c)=2p(c)$, choose the Koenigs coordinate $L_c$ of $p(c)$ with derivative one, and set
$$
                    h_c(r)=L_c(\psi_c(e^r)).
$$
For small fixed $r_0>0$ this is analytic in $r$ near $[r_0,2r_0]$ and continuous in $c$ after shrinking that neighborhood. Indeed the chart varies holomorphically on compact arcs at fixed positive heights, and $L_c$ is obtained by the local inverse branch limit uniformly near $-2$. Explicitly, the inverse branch $g_c$ fixing $p(c)$ contracts there by a factor $b<1$ with $b^2\sup|\lambda|<1$, so the differences of successive $\lambda^j(g_c^j-p(c))$ sum normally. On this band at $c=-2$ one has $\psi_c(e^r)=2\cosh r$ and $h_c(r)=r^2$ by the normalization. Continue $h_c$ to all positive real $r$ by
$$
                 h_c(2r)=\lambda(c)h_c(r).
$$
On the indicated initial band and a neighborhood the rule agrees with the local chart wherever both are used, by the dynamical equation. The extension and its first derivative hence converge uniformly to $r^2$ and $2r$ on compact subintervals of $r>0$ as $c\to-2$. At sufficiently small $r$ with $r>G(c)/2$ the formula $\psi_c(e^r)=L_c^{-1}(h_c(r))$ is exact. Both sides agree near the initial band and continue down the positive axis as long as the exterior chart exists. Uniform smallness for the inverse of $L_c$ follows from $|\lambda|>1$.

Now $f_c^k$ carries $\psi_c(\omega e^r)$ to $\psi_c(e^{2^k r})$ for $s\le r\le s+\tau$. At $r=s$ the former point is $c$, so each cluster point $b$ has $f_b^k(b)=p(b)$. These belong to a finite set by the polynomial equation $f_b^{k+1}(b)=f_b^k(b)$. The cluster set is compact and connected. This gives a single landing $c_\omega$. The spatial derivative of this iterate at $c_\omega$ is nonzero. Otherwise the critical point would be periodic on an orbit ending at a repelling fixed point. Thus for each fixed $\omega$ a regular local inverse branch composed with $L_c^{-1}$ carries $h_c(2^k r)$ to $\psi_c(\omega e^r)$ on this short interval for all sufficiently small $\tau$. The branch agrees at the left endpoint by construction and the path before lifting stays arbitrarily near zero in the $L_c$ coordinate.

With $R=2^k\tau$ we obtain
$$
 \frac{A(v)}{J(v)}
    =\frac{(1-e^{-\tau})\,\partial_r\psi_c(\omega e^r)|_{r=s+\tau}}
             {\psi_c(\omega e^{s+\tau})-\psi_c(\omega e^s)}
    =(1+o(1))\frac{R h_c'((\kappa+1)R)}
                 {h_c((\kappa+1)R)-h_c(\kappa R)} .
$$
The first equality differentiates only the ray variable. For the second the common nonzero derivative of the local inverse cancels by Taylor expansion. The last quotient is invariant under $R\mapsto2R$. It may therefore be evaluated with $1\le R\le2$. Uniform convergence on the resulting compact intervals shows it is arbitrarily close to $2(\kappa+1)/(2\kappa+1)$ if the arc about $-1$ is sufficiently small and then $\tau$ is small. The denominator stays away from zero on these rescaled intervals. Separately $a(v)\to0$ by the same inverse-branch estimate, whence $|C/\sqrt B|\to |1-\omega^{-1}|^{1/2}$.
The two rational factors are $4/3$ and $6/5$. Thus there is a common $\epsilon>0$ and an infinite set of distinct directions such that
$$
      \left|\mathcal P(\omega^{-1} e^{-\tau},v)
             -\mathcal P(\omega^{-1} e^{-2\tau},v)\right|\ge\epsilon
$$
for all sufficiently small positive $\tau$ at each fixed direction. No uniformity in the depths $k$ is needed.

Take any finite number of those directions. For sufficiently small $\tau$ the disks of radius $3\tau/4$ centered at the midpoints of these segments are disjoint and inside the unit disk. Each contains the disk of radius $\tau/5$ about every point of its segment. The submean inequality for $|\partial_x\mathcal P|^2$ and integration along the segment imply that each disk carries at least $\epsilon^2/25$ in the integral of $|\partial_x\mathcal P|^2\,dm(x)$. This proves divergence of the Dirichlet integral. The first Taylor coefficient is bounded by §5, so (14) follows by Parseval.

The mixed pairing has therefore survived the exact bilinear formula. Even the continuation in (13), which at the terminal point sums the entire signed energy, has no continuous passage of that energy to the endpoint. This calculation does not decide whether a finite evaluation at $v=0$ exists.
