# Periodizing the critical orbit at the main cardioid

Informal research, 1 January 2027. We turn [the main-component projection](ComponentProjection.md) into a one-sided convolution calculation. The polynomials in the resulting Laplace frequency satisfy the full $+c$ recurrence. Their projection energies are finite rational combinations of zeta values. The main fixed point and the constant input give the Gram matrix
$$
      \boxed{\displaystyle
          \begin{pmatrix}
            \zeta(2)/4 & \zeta(3)/4\\
            \zeta(3)/4 & 3\zeta(4)/8
          \end{pmatrix}.}                                             \tag{1}
$$
These entries concern projection onto an entire component. We keep them separate from physical area throughout.

Use $b=1/4$ and
$$
 \begin{aligned}
         p(u)&=b-\frac1{4u^2},\qquad
         X(u)=x_*-\frac{\pi^2}{4\sin^2(\pi u)},\qquad
         x_*=b+\frac{\pi^2}{12},\\
         J_1(p(u))&=X(u),\qquad F_1=J_1^{-1}.
 \end{aligned}
$$
The coordinate $u=1/(1-\lambda)$ for the fixed multiplier $\lambda$ takes the main cardioid $U$ to $\Re u>1/2$, with $\lambda/2$ the attracting fixed point. The same function $p$ maps the strip $|\Re u|<1/2$ two to one onto the exterior, with the pole at zero understood. On the upper right quarter of this strip, $X$ maps conformally onto $\mathbb H$ by [ComponentProjection (12)](ComponentProjection.md#5-two-explicit-maps).

For $P$ a polynomial set
$$
             A_P=[P(F_1)]_+,\qquad
             \mathcal R_P(u)=P(p(u))-A_P(X(u)),
$$
using polynomial part at infinity. The difference has a removable value zero at $u=0$.

## 1. An exact periodization

On the strip,
$$
 \boxed{\displaystyle
       \mathcal R_P(u)=-\sum_{k\in\mathbb Z\setminus\{0\}}
                          \big(P(p(u+k))-P(p(k))\big).}              \tag{2}
$$
Every nonzero translate on the right lies in $U$, using evenness for the left half-plane. The sum converges normally on compact sets. To prove the formula, periodize $P(p(u))-P(b)$ over all integer translates. The result is even, has possible poles only at the integers of order at most $2\deg P$ and tends to zero at either imaginary end, by summing an $O(|u+k|^{-2})$ bound. It is a polynomial in $X$ by matching the even principal part at zero and applying Liouville to the remaining entire periodic function. The constant adjustment giving $A_P$ is fixed at $u=0$ by requiring zero constant in the difference there. This gives (2). It also gives, at the other end,
$$
         A_P(x_*)=P(b)+2\sum_{k\ge1}(P(b)-P(p(k))).                 \tag{3}
$$

Define the odd polynomial $h_P$ by
$$
        P(p(u))=P(b)-\int_0^\infty e^{-ut}h_P(t)\,dt
                                      \quad(\Re u>0).
$$
Explicitly
$$
         h_P(t)=-\sum_{l=1}^{\deg P}
             \frac{(-1)^l P^{(l)}(b)}{4^l l!(2l-1)!}\,t^{2l-1}.
$$
The paired shifts in (2) give the equivalent integral
$$
          \boxed{\displaystyle
          \mathcal R_P(u)=2\int_0^\infty
                    \frac{\cosh(tu)-1}{e^t-1}\,h_P(t)\,dt.}          \tag{4}
$$
It converges in the larger strip $|\Re u|<1$. All exchanges are justified by exponential decay at infinity and the removable factors at zero.

## 2. Two weights on the same frequency axis

Let $\Pi_1$ be the orthogonal projection of ComponentProjection (1), $H_P=[P(F)]_+$ for the **full** exterior map $F$, and use the inner product linear in the second argument. We obtain
$$
 \boxed{\begin{aligned}
      \int_U\overline{P'(c)}Q'(c)\,dm(c)
         &=\int_0^\infty t e^{-t}\overline{h_P(t)}h_Q(t)\,dt,\\
      \langle\Pi_1 H_P',\Pi_1 H_Q'\rangle_{\mathcal K}
         &=\int_0^\infty\frac{t}{e^t-1}\overline{h_P(t)}h_Q(t)\,dt .
 \end{aligned}}                                                        \tag{5}
$$
Here $m=dA/\pi$ in integral notation. For the first line pull back the differentials to $\Re u>1/2$ where $(P\circ p)'$ is the Laplace transform of $t h_P(t)$. Plancherel on vertical lines and integration in the real part give the formula.

For the second line take the observation $T$ into the disk Bergman space in [ComponentProjection (13)](ComponentProjection.md#5-two-explicit-maps). With $c_1(\lambda)=\lambda/2-\lambda^2/4$ we have $T H_P'=(P\circ c_1)'$ and $TT^*=I-D$,
$$
           (Df)(\lambda)=\frac1{(2-\lambda)^2}
                                      f\left(\frac1{2-\lambda}\right).
$$
In the coordinate $u=1/(1-\lambda)$ the map $\lambda\mapsto1/(2-\lambda)$ is translation by $+1$. Thus $D$ acting on differentials is multiplication by $e^{-t}$ on the frequency side. By the minimum norm formula used for (13), the squared norm of $\Pi_1H_P'$ is obtained by summing the first-line form with multipliers $e^{-lt}$ for all $l\ge0$. Polarization gives (5).

For real $P$ this can be checked without the disk operator. The contribution in (8) of ComponentProjection outside the closed upper cardioid equals the Dirichlet integral of $\mathcal R_P$ over the upper right quarter of the strip. This is one quarter of the whole strip integral by reflection and evenness. By (4), the vertical Fourier transforms of $\mathcal R_P'$ on the two frequency rays at $\Re u=x$ come from $\pm t h_P(t)e^{\pm xt}/(e^t-1)$ for $t>0$. Thus the quarter integral is
$$
             \int_0^\infty
                   \frac{t\sinh t}{(e^t-1)^2}|h_P(t)|^2\,dt .
$$
The inside contributes half the first line of (5). Adding gives the second line because
$$
              \frac{\sinh t}{(e^t-1)^2}+\tfrac12 e^{-t}
                                       =\frac1{e^t-1}.
$$

In fact one can prescribe any $h$ with finite second norm in (5). The corresponding differential on $\Re u>1/2$ has Laplace density $th(t)$ and belongs to the first space. It has an input of least norm with the stated second norm. To see this, $D$ acts by translation on the whole Bergman space and the geometric series for this prescribed observation is finite. Equivalently, if an output $v$ has bounded $\langle v,(TT^*+\epsilon I)^{-1}v\rangle$, then $T^*(TT^*+\epsilon I)^{-1}v$ has bounded norm and its image tends to $v$ by spectral calculus, giving a preimage by weak compactness. This also follows from density of the odd polynomials in the second weight. Indeed for $h$ orthogonal to all of them, the odd extension to the real line of $t h(t)/(e^t-1)$ has all moments zero and a finite exponential moment for each exponent below $1/2$ by Cauchy–Schwarz. Analyticity and uniqueness of its Fourier transform give $h=0$.

## 3. The critical recurrence

Take $P_0(c)=c$, $P_{n+1}=P_n^2+c$. Write $h_n=h_{P_n}$ **in this note only**, $b_n=P_n(b)$ and $\mathcal R_n=\mathcal R_{P_n}$. Squaring the Laplace formula gives
$$
 \boxed{\begin{aligned}
         b_0&=1/4,\qquad b_{n+1}=b_n^2+1/4,\\
         h_0(t)&=t/4,\qquad
         h_{n+1}(t)=2 b_n h_n(t)-(h_n*h_n)(t)+t/4 .
 \end{aligned}}                                                       \tag{6}
$$
Here $(f*g)(t)=\int_0^t f(v)g(t-v)\,dv$. The forcing $t/4$ is exactly the contribution from $+c$. We have $b_n\uparrow1/2$. The limiting fixed pair $b_*=1/2$, $h_*=1/2$ solves both equations, since $h_* *h_*=t/4$. Its differential in $U$ is that of
$$
              \alpha(p(u))=\frac12-\frac1{2u},\qquad
              \alpha(c)=\frac{1-\sqrt{1-4c}}{2}.
$$
This assertion does not require convergence of $h_n$ in the second norm of (5).

Taking the least inputs of these observations in the order $h_*, h_0$ gives (1) by $\int_0^\infty t^k/(e^t-1)\,dt=k!\zeta(k+1)$ for $k\ge1$. Their actual full-cardioid physical matrix is instead
$$
               \begin{pmatrix}1/4&1/4\\1/4&3/8\end{pmatrix}.
$$
For $h_*$ the exterior field in the strip is the derivative of
$$
       Z(u)=\int_0^\infty\frac{\cosh(tu)-1}{e^t-1}\,dt
                            =\sum_{j\ge1}\zeta(2j+1)u^{2j}\quad(|u|<1).
$$
Indeed approximate $h_*$ by real odd polynomials in (5). Formula (4) converges locally uniformly with its derivatives on $|\Re u|<1/2$ by Cauchy–Schwarz. The strip energy converges by §2. Hence the upper exterior energy of this particular field is $\zeta(2)/4-1/8$. For $h_0$ the corresponding field is the derivative of $p(u)-X(u)$. The real part of the cross integral of the two upper exterior fields equals $\zeta(3)/4-1/8$. One can see it directly from the two terms of (5) since $\alpha'(p(u))=u$ on the cardioid, or from the polarized strip formula for the **real part**. The imaginary part of the exterior integral is opposite to that of the interior integral by (3).

For each finite $n$ the moment
$$
 \begin{aligned}
      \ell_1(P_n)
       &=\langle\Pi_1\mathbf1,H_{P_n}'\rangle_{\mathcal K}
         =\frac14\int_0^\infty\frac{t^2 h_n(t)}{e^t-1}\,dt
         =\frac14[u^2]\mathcal R_n(u)\\
       &=\sum_{k\ge1}
          \left(\frac{3P_n'(p(k))}{8k^4}
                          -\frac{P_n''(p(k))}{16k^6}\right)
 \end{aligned}                                                       \tag{7}
$$
is a finite rational combination of even zeta values. The last expression follows from (2). The period-two counterpart is $P_n'(-1)/16=(-1)^n/16$ by the period-two map in ComponentProjection and the orbit at $-1$. For the physical differential paired with the constant on the full main cardioid the answer is $1/4$ at every $n\ge1$. In fact
$$
             P_n(c_1(\lambda))=\lambda/2+O(\lambda^{n+2})
$$
at zero, by induction subtracting the fixed branch. For $n\ge1$ only the constant coefficient of the derivative contributes against $c_1'=(1-\lambda)/2$ in the disk.

[ProjectedOrbit](ProjectedOrbit.md) proves local convergence $\mathcal R_n\to Z$ with the leading oscillation. In particular $\ell_1(P_n)\to\zeta(3)/4$. The following section checks how far such convergence can be used in an area calculation.

## 4. The norm grows despite the fixed-point formula

The leading coefficient in the last estimate is explicit. Write
$$
       e_n(\lambda)=\lambda/2-P_n(c_1(\lambda)).
$$
Then $e_0=\lambda^2/4$ and $e_{n+1}=\lambda e_n-e_n^2$, so $e_n=\lambda^{n+2}/4+O(\lambda^{n+3})$. By the disk Dirichlet norm,
$$
 \boxed{\displaystyle
    \|\Pi_1 H_{P_n}'\|^2\ \ge\
       \int_U|P_n'|^2dm
        =\tfrac14+\sum_{k\ge n+2} k|[\lambda^k]e_n|^2
        \ \ge\ \tfrac14+\frac{n+2}{16}.}                             \tag{8}
$$
The first inequality is comparison of the two positive weights in (5). The upper exterior energy of $\mathcal R_n$ is at least half this physical lower bound, again by (5). Replacing the full fields by their local limit in an energy integral would therefore change the answer, even on the known component.

More precisely, for every fixed $j\ge1$, convergence at the origin of (4) gives
$$
      \int_0^\infty \frac{t^{2j} h_n(t)}{e^t-1}\,dt
                     \longrightarrow\frac{(2j)!}{2}\zeta(2j+1).
$$
These are exactly the pairings against the dense odd polynomial tests in §2. By (8) this is convergence on a dense family with divergent norms. It does not give weak convergence in the projection Hilbert space. The physical first moment of the entire set is still an independent problem. See [the exact checks](check_component_projection.py).
