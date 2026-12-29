# Matching the two quadratic recurrences

Informal argument for review, December 29, 2026. Use the normalized planar measure $dm=dA/\pi$, $a=m(M)$, and write
$$
       P_0(z)=z,\qquad P_{j+1}(z)=P_j(z)^2+z,\qquad D=2^m .
$$
Here is a formula with exactly $m$ additional binary steps after computing $P_m$. Its only nonrational factor is $\Gamma(1/4)^4/(16\pi^2)$. In [§9](#9-only-the-target-exponent-needs-to-change), an integer version uses just the difference in the maximum coefficient bit lengths at $T$ and $2T$. That version requires no inner product or rounding of a transcendental number. Neither limit is evaluated in finite terms here.

## 1. The rational operations

Take $m\ge 3$, and put
$$
 T=2^{\lfloor D/m\rfloor},\qquad
 L=2^{\lfloor m/4\rfloor},\qquad F(X)=4(X^3-X).
$$
Start with the pair
$$
             A_0(X)=TL^2 F(X),\qquad
             B_0(X)=T-P_m(L(X+1/2)).
$$
For $1\le j\le m$ let $y_1,y_2$ be the two formal roots of $Y^2-2XY+(-1)^j$. Set
$$
 \begin{aligned}
       B_j(X)&=B_{j-1}(y_1)B_{j-1}(y_2),\\
       A_j(X)&=\tfrac12\left(A_{j-1}(y_1)B_{j-1}(y_2)
                           +A_{j-1}(y_2)B_{j-1}(y_1)\right).
 \end{aligned}                                                       \tag{1}
$$
Only rational polynomial arithmetic is needed, since $y_1y_2=(-1)^j$ and the sums of their powers satisfy a two-step recurrence. Degrees stay at most $D$. Keep all common factors.

Use the following inner product on polynomials of degree at most $D$.
$$
     [U,V]_D=\sum_{j=0}^D\binom Dj^{-1} ([X^j]U)\overline{([X^j]V)}.
$$
The main formula is
$$
   \boxed{\displaystyle
       a=\frac{\Gamma(1/4)^4}{16\pi^2}
                \lim_{m\to\infty}\frac{[A_m,B_m]_D}{[B_m,B_m]_D}.} \tag{2}
$$
There is no test for root separation or for a favorable iterate. More precisely let $G$ be the parameter Green function extended by zero on $M$ and $M_\delta=\{G\le\delta\}$. For $\delta=(\log T)/D$ we have
$$
    \frac{\Gamma(1/4)^4}{16\pi^2}
          \frac{[A_m,B_m]_D}{[B_m,B_m]_D}
               =m(M_\delta)+O(m D^{-1/4}).                          \tag{3}
$$
Here $m$ in $m(M_\delta)$ denotes measure. It is the error relative to this level which is exponentially small in the number of steps. Continuity of measure from above gives (2). To obtain the ordinary area, multiply by $\pi$.

The two quadratics in (1) implement a single map on a square torus, in alternating coordinates. The inverse-binomial pairing controls the entire set of possible near collisions of poles in these coordinates.

## 2. A bound for the whole pole list

Let $\omega$ be uniform probability on the complex projective line. Use unit representatives in $\mathbb C^2$ and write $\chi(u,v)=|\det(u,v)|$ for chordal distance, with maximum one. For a nonzero homogeneous polynomial $B$ of degree $d$ put
$$
 d\omega_B(u)=\frac{|B(u)|^2}{\int|B|^2\,d\omega}d\omega(u).
$$
Absolute values are well defined at projective points. Write $p_1,\ldots,p_d$ for its zeros with multiplicity. For $0<q<2$ we have
$$
       \boxed{\displaystyle
           \int\sum_{\nu=1}^d\chi(u,p_\nu)^{-q}\,d\omega_B(u)
                         \le\frac{2d}{2-q}.}                         \tag{4}
$$
Thus weighting by the squared denominator does at least as well on this sum as sampling uniformly. It matters that the distance is to a zero of the very same polynomial.

For fixed $s>0$ choose $v=(u+s e^{i\theta}u^\perp)/\sqrt{1+s^2}$ with uniform $\theta$ and a unit orthogonal vector $u^\perp$. This transition preserves $\omega$ by rotational invariance. With $u$ sampled under $\omega_B$, the mean of $|B(v)/B(u)|^2$ is exactly one. Hence the mean of the logarithm of the absolute ratio is at most zero.

Factor $B$ into its linear forms. By the circular logarithm formula, conditional on $u$ the mean of that logarithm is
$$
    -\frac d2\log(1+s^2)+\sum_\nu
        \left(\log s+Y_\nu\right)_+,\qquad
      Y_\nu=\log\frac{\sqrt{1-\chi(u,p_\nu)^2}}{\chi(u,p_\nu)} .
$$
The same calculation under $\omega$ gives total mean zero, since the marginals coincide. All the logarithms are integrable, by their simple local form on the sphere. It follows that for every real $t$ the mean sum of $(Y_\nu-t)_+$ under $\omega_B$ is at most its mean under $\omega$.

The function $g(y)=(1+e^{2y})^{q/2}$ is convex, with $g(-\infty)=1$ and $g'(-\infty)=0$. Write it as $1+\int_{\mathbb R}(y-t)_+g''(t)dt$ and use Tonelli. This gives the same comparison for $g(Y_\nu)=\chi(u,p_\nu)^{-q}$. Under $\omega$, the squared chordal distance to a fixed point is uniform on $[0,1]$, giving (4).

For ordinary polynomials $A,B$ of degrees at most $d$, homogenize both to degree $d$, putting the missing zeros at infinity. Direct integration gives
$$
 \int A(u)\overline{B(u)}\,d\omega(u)=\frac{[A,B]_d}{d+1},\qquad
             \frac{[A,B]_d}{[B,B]_d}
                    =\int\frac{A}{B}\,d\omega_B.                     \tag{5}
$$
Indeed angular integration leaves equal exponents and the remaining integrals are $\int_0^1 t^j(1-t)^{d-j}dt$. This is the homogeneous Bombieri inner product up to the factor in (5).

## 3. The initial rational function

We need two uniform facts about
$$
             Q(z)=\frac{T}{T-P_m(z)} .
$$
For large $m$ its $D$ poles $b$ lie in $|z|<4$, are simple, and their residues $\lambda_b=-T/P_m'(b)$ satisfy
$$
 \max_b|\lambda_b|\le C m/D,\qquad
 \int_{\mathbb C}|Q-\mathbf1_{M_\delta}|\,dm\le C m^2/D.          \tag{6}
$$
Here and in the proof below $C$ is an absolute constant allowed to increase.

Use the exterior inverse $\Psi$ with leading coefficient one and the [comparison](FixedTargetMoments.md#outside-the-mandelbrot-set)
$$
              |P_m(\Psi(w))-w^D|\le3,\quad
              |\Psi(w)-w|\le3,\quad |w|>1 .
$$
In particular $|\Psi'|\le C/\delta$ for $|w|\ge e^{\delta/2}$ by Cauchy. On $|u-T|\le T/2$ take the $D$ analytic determinations $z_j(u)=\Psi(u^{1/D})$. Their images are disjoint. Each $P_m(z_j(u))-T$ has one simple zero $u_j$ there by Rouché, with $|u_j-T|\le 3$. On the disk,
$$
       |z_j'|\le C m/(DT),\qquad
       \left|\frac{u-u_j}{P_m(z_j(u))-T}\right|\le 3
$$
by the chain rule and the boundary estimate for the removable quotient. This proves the residue estimate. The disk bound on $b$ follows from the root bound for $P_m$ and $T<2^D$.

On each of the $D$ images the integral of $|Q|+1$ costs at most $C m^2/D^2$, by the two estimates and integration of $T/|u-u_j|$. In the remaining band $|G-\delta|\le(\log 2)/D$ the integrand in (6) is bounded and the band has area $O(m^2/D)$ by the exterior change of variables. Below this band on $G\le\delta/2$ the error is $O(T^{-1/2})$. On the rest of the lower region it is $O(e^{D(G-\delta)})$, while above the band it is $O(e^{-D(G-\delta)})$. These integrate to $O(m^2/D)$ by the same derivative bound and the area factor $e^{2G}$. This proves (6). In particular $\|Q\|_1$ stays bounded.

## 4. The binary steps on a torus

Use the square torus $E=\mathbb C/\Lambda$ with Weierstrass function $x(t)=\wp(t)$ normalized by
$$
               x'(t)^2=F(x(t)),\qquad x(t)=t^{-2}+O(t^2).
$$
Its real period is
$$
      2\int_1^\infty\frac{dX}{\sqrt{4(X^3-X)}}=
              \tfrac12\mathrm B(1/4,1/2),
 \qquad
     \mathcal A=\operatorname{area}(E)=\frac{\Gamma(1/4)^4}{8\pi}
$$
by the beta integral and reflection. Here $\Lambda$ is spanned by the positive real period and $i$ times it. We use the [square lattice](https://dlmf.nist.gov/23.5.iii), [differential equation](https://dlmf.nist.gov/23.3) and [addition formula](https://dlmf.nist.gov/23.10.E1). In particular $x(it)=-x(t)$, and adding $t$ to $it$ gives
$$
            x((1+i)t)=\frac{x(t)-1/x(t)}{2i}.
$$
At level $j$ take the output coordinate $X_j(t)=i x(t)$ for odd $j$, $X_j(t)=x(t)$ for even $j$. Multiply the input $t$ by $1+i$ on odd steps and $1-i$ on even steps. In these coordinates each forward step is
$$
                    Y\longmapsto \frac{Y+(-1)^j/Y}{2}.
$$
Their composition has torus multiplier $\nu=2^{\lfloor m/2\rfloor}(1+i)^{m\bmod 2}$ and $|\nu|^2=D$.

Write $p(t)=L(x(t)+1/2)$ and
$$
                    S(t)=p'(t)^2 Q(p(t)).
$$
Then $S(t)=A_0(x(t))/B_0(x(t))$ exactly. By (1),
$$
          \frac{A_m(X_m(u))}{B_m(X_m(u))}
                     =\frac1D\sum_{\nu t=u} S(t).                    \tag{7}
$$
Indeed each regular inverse fiber gives precisely one representative per sign pair over the two sphere coordinates. More explicitly, away from branch values, each solution of $X_j(v)=X_j(u)$ is $\pm u$. The inverse fiber of $u$ therefore accounts for all the sphere preimages without duplication. Equality extends as a meromorphic identity.

The zeros of $B_m$ counted on the sphere with degree $D$ are the images of the original $D$ zeros under the successive forward steps, with multiplicity. For one linear factor $uY-v$ its product on the two branches is
$$
                   (-1)^j u^2-2uvX+v^2.
$$
As a homogeneous linear form this is nonzero even for $uv=0$, in which case its root is infinity. This also proves $B_m\ne0$ as a polynomial for every $m$.

## 5. Averaging the rational function

Put $C_0=\mathcal A^{-1}\int_E S\,dA_t$. The double cover by $p$ gives
$$
 \begin{aligned}
 C_0&=\frac{2\pi}{\mathcal A}
       \int_{\mathbb C}
        \frac{F(-1/2+z/L)}{|F(-1/2+z/L)|}Q(z)\,dm(z)\\
    &=\frac{2\pi}{\mathcal A}\,m(M_\delta)+O(m^2/D+1/L).              \tag{8}
 \end{aligned}
$$
In fact (6) applies with a modulus-one weight, $M_\delta$ stays in a fixed disk and $F(-1/2)>0$. The integrals are absolutely convergent.

For each pole $b$ of $Q$ choose $a_b$ with $p(a_b)=b$. The two lifts $\pm a_b$ are regular for large $m$, as $x(a_b)=-1/2+O(1/L)$. The poles of $S$ occur only there, since at $t=0$ the zero of $Q$ at infinity absorbs the pole of $p'^2$. The residues at the lifts are $\pm r_b$ with
$$
           r_b=\lambda_b p'(a_b),\qquad |r_b|\le C L m/D .
$$
Use the periodic odd function
$$
        Z(t)=\zeta_\Lambda(t)-\frac\pi{\mathcal A}\bar t,\qquad
                  \zeta_\Lambda'=-x .
$$
Its periodicity follows from the [square quasi-periods](https://dlmf.nist.gov/23.5.E2). It has zero mean and $|Z(t)|\le C/\operatorname{dist}_E(t,0)$. Matching the poles and mean gives
$$
             S(t)=C_0+\sum_b r_b\big(Z(t-a_b)-Z(t+a_b)\big).
$$
The terms linear in $\bar t$ cancel in each difference.

For every nonzero Gaussian integer $\nu$,
$$
       \frac1{|\nu|^2}\sum_{\nu t=u}Z(t-a)
                            =\frac1{\bar\nu} Z(u-\nu a).            \tag{9}
$$
Translation reduces to $a=0$. Both sides have the same $\bar\partial$ off zero, their singular terms there are both $1/(\bar\nu u)$, and the difference is an odd holomorphic function on the torus.

Set $p_b=X_m(\nu a_b)$, the corresponding zero of $B_m$. Since $X_m$ maps into the sphere with a bounded spherical derivative,
$$
    \chi(X_m(u),p_b)
             \le C\operatorname{dist}_E(u,\pm\nu a_b)
$$
for either choice of sign. Equations (7) and (9) now give, away from the poles,
$$
    \left|\frac{A_m(X)}{B_m(X)}-C_0\right|
           \le C\frac{Lm}{D\sqrt D}\sum_b\frac1{\chi(X,p_b)} .
$$
Integrate against $\omega_{B_m}$ and apply (4) at $q=1$ and (5). The cost is $O(Lm/\sqrt D)$. Combining with (8) proves (3).

## 6. A logarithmic derivative of one list

One can discard the cubic in $A_0$ by keeping only its value at $\alpha=-1/2$. In other words take $\widehat A_0=T L^2 F(\alpha)$, with $F(\alpha)=3/2$. In (8) the new multiplier is $F(\alpha)/|F(\alpha+z/L)|$. It is $1+O(1/L)$ on a fixed disk. To control the tail, note that $|P_m(z)|\ge(|z|-2)^D$ for $|z|\ge 4$, since all its zeros have modulus at most two. Thus outside this disk $|Q|\le C T 2^{-D}$. The integral of $1/|F(\alpha+z/L)|$ over the plane is $O(L^2)$ since $F$ is cubic with simple roots. The new lift is $L^2 F(\alpha)Q(p(t))$. The pole estimates change by a bounded factor, and (3) holds for $\widehat A_m$ as well.

Write $\mathcal N_m(B)$ for the polynomial obtained by applying just the $B$ rule in (1) to $B$. Given $U>0$ write
$$
          V_m(U)=\mathcal N_m\big(U-P_m(L(X-\alpha))\big),
          \qquad H_m(U)=[V_m(U),V_m(U)]_D .
$$
The derivative rule for a product gives
$$
      \widehat A_m=\frac{L^2 F(\alpha) T}D V_m'(T).
$$
Here the derivative is in the target. It follows that
$$
       \frac{\mathcal A F(\alpha)L^2}{4\pi D}\,
                  \frac{T H_m'(T)}{H_m(T)}
                 =m(M_\delta)+O(mD^{-1/4}).                          \tag{10}
$$
All constants remain uniform for $\tfrac12\log T\le\log U\le2\log T$ when $\delta$ changes to $(\log U)/D$.

## 7. A difference of integer coefficient lengths

There is a version retaining only the number of binary digits in the largest coefficient. For a nonzero integer polynomial $B$ write $h(B)$ for the binary length of $\max_j|[X^j]B|$. Put $K=\log_2 T$ and take
$$
   V=\mathcal N_m(T-P_m(L(X+1/2))),\qquad
   W=\mathcal N_m(T-P_{m+1}(L(X+1/2))).
$$
Both lists use **the same** $m$ steps and the same $T$. The integers arise because the branch power sums in (1) have integer coefficients and the off-diagonal terms pair in the product. Since $L$ is even from $m=4$ on, the inputs are then integral. We get
$$
 \boxed{\displaystyle
  \frac{\mathcal A F(\alpha)L^2}{2\pi D K}\big(2h(V)-h(W)\big)
      =\frac2\delta\int_{\delta/2}^{\delta} m(M_s)\,ds
                                      +O(D^{-1/4}).}                 \tag{11}
$$
The right side tends to $a$. In particular the left side uses the factor $3\Gamma(1/4)^4/(32\pi^2)$ times a dyadic scale divided by $K$.

To prove this, use the probability mean $\langle\cdot\rangle_E$ on $E$. For every nonzero polynomial $B$ of degree at most $d$ one has
$$
   \log\max_j |[X^j]B|=\left\langle\log|B(X_m(t))|\right\rangle_E
                                                        + O(d+1).   \tag{12}
$$
Factor $B=b\prod (u_i X-v_i)$, with $|u_i|^2+|v_i|^2=1$. Each factor has logarithmic mean bounded in absolute value by an absolute constant. Indeed the pushforward of the torus probability has density in $L^{3/2}$ relative to sphere measure, by the degree-two map with simple branching.
 The logarithm of the absolute factor equals a log chordal distance plus $\tfrac12\log(1+|X|^2)$. Both have uniformly bounded $L^3$ norms for sphere measure. This bounds the difference between the torus mean and $\log|b|$ by $O(d)$. For the maximum coefficient, the upper bound $2^{d/2}|b|$ follows by multiplication. The circular logarithmic mean on the unit circle is at least $\log|b|-\tfrac d2\log2$ and the supremum there is at most $d+1$ times the maximum coefficient. This proves (12).

Averaging the logarithm of the defining product over the torus therefore gives
$$
 \begin{aligned}
       (2h(V)-h(W))\log2
       &=D\left\langle 2\log|T-P_m(p(t))|
                        -\log|T-P_{m+1}(p(t))|\right\rangle_E+O(D).
 \end{aligned}                                                       \tag{13}
$$
Indeed the average of the sum over a degree-$D$ torus fiber equals $D$ times the ordinary average by translation invariance.

For $P=P_m$ or $P_{m+1}$ the difference of $\log|T-P|$ and $\log\max(T,|P|)$ lies between $-\log(1+|T/(T-P)|)$ and $\log 2$. Its torus average is bounded by (6) and the tail bound in §6, since at degree $2D$ the same $T$ still has logarithm comparable to $D/m$. Also $|P|$ differs from $\exp(\deg(P)\,G)$ by at most three, including on $M$. The paired expression inside the average in (13) can therefore be replaced, at average cost $O(1)$, by
$$
          2D\big(\max(G(p(t)),\delta)-\max(G(p(t)),\delta/2)\big)
          =2D\int_{\delta/2}^{\delta}\mathbf1_{M_s}(p(t))\,ds .
$$
For these $s$, the $M_s$ are uniformly bounded. Hence the torus mean of the indicator is
$$
       \frac{2\pi}{\mathcal A L^2}
             \int_{M_s}\frac{dm(z)}{|F(\alpha+z/L)|}
        =\frac{2\pi}{\mathcal A F(\alpha)L^2}
                                     (m(M_s)+O(1/L)).
$$
This yields (11), with errors $O(L^2/K+1/L)=O(D^{-1/4})$.

The same calculation works for any fixed number of additional steps in $P$, with the lower endpoint of the band changed accordingly. If the target in $W$ is instead $T^2$, the two Green function thresholds agree. The maximum terms now cancel exactly, giving $2h(V)-h(W)=O(D)$ with that choice. Keeping a common target retains the full band.

A version of (11) with only powers of two in its rational normalization is particularly simple. In §§7 and 8, for a new index $n\ge1$ take
$$
      m=4n,\qquad D=16^n,\qquad L=2^n,\qquad K=8^n,\qquad T=2^K.
$$
Denote the resulting integer difference $2h(V)-h(W)$ by $J_n$. Then
$$
   \boxed{\displaystyle
           a=\frac{3\Gamma(1/4)^4}{32\pi^2}
                              \lim_{n\to\infty}\frac{J_n}{32^n}.}    \tag{14}
$$
Indeed (11) still holds, with $\delta=2^{-n}\log 2$ and error $O(2^{-n})$. The estimate for the initial kernel needed in (13) only requires a bounded $L^1$ norm. The proof of (6) now gives an error $O(1/(D\delta^2))$ on replacing $m$ in the bound for $|\Psi'|$ by $C/\delta$, since $D\delta$ still tends to infinity. Both $L^2/K$ and $1/L$ equal $2^{-n}$. This argument for (14) uses no estimate for the number or spacing of poles of the final polynomial.

For the actual recurrence the scale $32$ gives the exact identity
$$
   J_{n+1}-32J_n
     =\frac{32^{n+1}}{\mathcal A F(\alpha)/(2\pi)}
        \left(
          2\int_{1/2}^1 \big(m(M_{\delta t/2})-m(M_{\delta t})\big)dt
             + O(2^{-n})\right).                                   \tag{15}
$$
Thus subtracting the scaled previous integer probes an exterior band. The leading coefficient still requires summing these differences or a separate evaluation.

## 8. What the integer difference tests

One question about (14) is whether the exact factor $32$ can lead to an ordinary linear recurrence for $J_n$. In fact there is $c>0$ with
$$
              32 J_n-J_{n+1}\ge c\,32^n n^{-6}                     \tag{16}
$$
for every sufficiently large $n$. In particular the sequence $J_n/32^n$ eventually decreases to its limit with error at least $c' n^{-5}$. The leading terms alone do not control the sum of the integer differences.

To see this let $A(s)=m(M_s)$. For fixed $0<l<h$ the following bound holds as $s\downarrow0$:
$$
             A(hs)-A(ls)\ge c_{l,h}(1+\log(1/s))^{-6}.             \tag{17}
$$
Here are details using the quadratic recurrence. The real branch $c=\Psi(e^u)$ decreases to $1/4$ as $u\downarrow0$, since the real ray to its right escapes and $1/4\in M$. Put $\epsilon=c-1/4$, $x_j=P_j(c)-1/2$, $\Delta_j=x_j^2+\epsilon$. Then
$$
   x_{j+1}=x_j+\Delta_j,\qquad
   \Delta_{j+1}=(1+2x_j+\Delta_j)\Delta_j .
$$
Let $n_0$ be the first index with $P_{n_0}(c)\ge8$. Then $P_{n_0}\le65$ for small $u$, hence $5\le e^{2^{n_0}u}\le68$ by the exterior comparison. The first point entering $[-\sqrt\epsilon,\sqrt\epsilon]$ from the left is at most $-\sqrt\epsilon+2\epsilon$ by monotonicity of the update for $x_j\ge-1/4$. Each step in this interval is at most $2\epsilon$, so $1/\epsilon\le C n_0^2$.

By $P_{j+1}'(c)=(1+2x_j)P'_j(c)+1$, positivity gives
$$
       P'_{n_0}(c)/\Delta_{n_0}
              \le \sum_{j=0}^{n_0}1/\Delta_j\le C n_0^3 .
$$
Differentiate $P_{n_0}(\Psi(e^v))-e^{2^{n_0}v}$ at $v=u$. Its derivative has modulus at most $3/u$ by the bound on $\Re v>0$, while that of the exponential alone is at least $5\log(5)/u$. Thus
$$
                |\Psi'(e^u)|\ge\frac{c_0}{u(1+\log(1/u))^3}.
$$
Now take $u=(l+h)s/2$ and use the disk mean bound on $|\Psi'|^2$ in a disk of radius comparable to $s$ about $e^u$ contained in $ls<\log|w|<hs$. This proves (17). Put $s=\delta t$ in (17) with $l=1/2$, $h=1$ and integrate in (15), yielding (16).

Consequently $J_n$ cannot satisfy an eventual linear recurrence with constant coefficients. Otherwise $J_n/32^n$ would be a convergent exponential polynomial in $n$, hence would converge exponentially. Indeed all terms of modulus greater than one must vanish, as must the nonconstant polynomial parts at modulus one, by dividing by the maximal growth and taking Cesàro means against the distinct leading frequencies. The same test removes all oscillatory terms of modulus one from the convergent sequence. This contradicts (16). No restriction on the arithmetic nature of the limit follows.

For comparison, the same two-list argument works with inputs $(z/b_*)^D$ and $(z/b_*)^{2D}$ for $b_*=1$ or $2$, giving limits $b_*^2$ with the same prefactor in (14). The coefficients are still integral for all sufficiently large $n$. In place of the exterior comparison the identity outside $|z|\le b_*$ is exact with $G=\log(|z|/b_*)$, and inside, both powers have modulus at most one. These examples do not satisfy (16), since the positive band has area $O(2^{-n})$ and the displayed accuracy in (11) remains $O(2^{-n})$. The additive parameter in $P_{j+1}$ is essential for the cusp argument.

## 9. Only the target exponent needs to change

In fact we may take the difference between two bit lengths with **identical input degrees, identical norm steps, and no extra application of the critical update**. Let
$$
  m=3n,\qquad D=8^n,\qquad L=2^n,\qquad K=7^n,\qquad T=2^K .
$$
As in §6 let $V_m(U)=\mathcal N_m(U-P_m(L(X+1/2)))$. Use just
$$
    I_n=h(V_m(2T))-h(V_m(T)),\qquad
    \boxed{\displaystyle a=\frac{3\Gamma(1/4)^4}{32\pi^2}
                                       \lim_{n\to\infty} I_n/2^n.}  \tag{18}
$$
The height bound (12) used separately at $T$ and $2T$ is too coarse for (18). Instead we can carry the derivative estimate through the ordinary coefficient norm. The key estimate is
$$
   \frac{3\Gamma(1/4)^4}{32\pi^2}\frac{I_n}{2^n}
              =m(M_\delta)+O((5/6)^n),\quad \delta=(7/8)^n\log2 .  \tag{19}
$$

For any homogeneous binary form $B$ of degree $d\ge2$ with roots $p_\nu$, use the usual unit circle $|X|=1$ and the measure
$$
     d\eta_B(X)=\frac{|B(X)|^2}{\|B\|_2^2}\frac{d\theta}{2\pi},
       \qquad \|B\|_2^2=\sum_j |[X^j]B|^2.
$$
Use the polynomial in the finite coordinate, with the implicit roots at infinity retained in the list. Then
$$
      \int\sum_\nu \chi(X,p_\nu)^{-1} d\eta_B(X)
                                      \le C d\log(2d).               \tag{20}
$$

Indeed it suffices to bound the Euclidean inverse distances for finite $p_\nu$ with $|p_\nu|\le 2$, since all other chordal distances are bounded below. Translation by $\epsilon e^{i\phi}$ has operator norm at most $e^{d\epsilon}$ in this coefficient norm, by exponentiating differentiation, of norm at most $d$. Thus the mean of $\log|B(X+\epsilon e^{i\phi})/B(X)|$ under $\eta_B$ and independent uniform $\phi$ is at most $d\epsilon$ by Parseval and Jensen. For fixed $X$ the angular mean equals
$$
               \sum_{p_\nu\ne\infty}
                       \log^+(\epsilon/|X-p_\nu|).
$$
Consequently the expected count $n_t$ at Euclidean distance less than $t$ is at most $Cdt$ by taking $\epsilon=2t$. For $t\le d^{-2}$ we have the additional bound $\mathbb E n_t\le C d^4t^3$. Indeed on $|X|\le1+t$ one has $|B'(X)|\le C d^{3/2}\|B\|_2$ by Cauchy–Schwarz. Within $t$ of a zero the density is therefore $O(d^3t^2)$ on arcs of length $O(t)$ per zero. Integrate $\mathbb E n_t$ against $dt/t^2$ on $(0,1)$ to prove (20).

For $U\in[T,2T]$ put $\delta_U=(\log U)/D$. Use §6 with the constant numerator $U L^2 F(\alpha)$, the present parameters and (20) in place of (4). Now (6) has bounds $C/(D\delta)$ and $C/(D\delta^2)$, respectively. The tail bound following (9) uses residues at most $C L/(D\delta)$ and torus multiplier modulus $\sqrt D$. The resulting circle average of $\widehat A_m/V_m(U)$ is its ordinary coefficient pairing ratio with $V_m(U)$ by Parseval. We obtain
$$
 \frac{\mathcal A F(\alpha)L^2}{2\pi D}
       \frac{d}{d\log U}\log\|V_m(U)\|_2
          =m(M_{\delta_U})+
            O\left(\frac{1}{D\delta^2}+\frac1L+
                    \frac{L\log(2D)}{\sqrt D\,\delta}\right).        \tag{21}
$$
Also $m(M_{\delta_U})-m(M_\delta)=O(1/(D\delta^2))$ by the derivative bound of §3. Integrate (21) from $T$ to $2T$ in logarithmic measure and divide by $\log 2$. The cost of replacing the base-two log of each norm by its maximum coefficient length is now just $O(L^2\log(2D)/D)$, since the ratio of the norm and the maximum coefficient is between $1$ and $\sqrt{D+1}$. The main scale is $L^2/D=2^{-n}$. The third error in (21) is $O(n(4\sqrt2/7)^n)$, and the other errors are smaller than $C(5/6)^n$, proving (19). By (17) with $l=7/8$, $h=1$, this also gives $2I_n-I_{n+1}\ge c\,2^n n^{-6}$ for large $n$.

The difference therefore extracts one area level without an intermediate band average. Its ordinary growth constant, like that in (14), has not been evaluated independently here.


The [exact checker](check_binary_torus.py) compares (1) with resultants, verifies the composed fibers at rational values and tests the finite derivative identity in (10). It implements $J_n$ from (14) and $I_n$ from (18), checking both initial cases against independent resultant interpolation of all coefficients. It does not estimate the limiting area.
