# A one-dimensional entropy derivative from the quadratic recurrence

Informal argument, 1 January 2027. Use $dm=dA/\pi$, $\mathbb H=\{\Im z>0\}$, $M$ for the Mandelbrot set, $a=m(M)$ and $P_0(c)=c$, $P_{n+1}=P_n^2+c$. The inverse exterior map is $\Psi(w)=w-1/2+1/(8w)+O(w^{-2})$. The result concerns **ordinary** entropy of a one-dimensional density evolving by a complex Burgers equation.

Let $w=W(z)$ be the solution of $w+w^{-1}=z$ with $|w|>1$ off $[-2,2]$. Set
$$
    F(z)=\Psi(W(z))=z-\tfrac12-G(z),\qquad
    G(z)=\int_{-2}^2\frac{\rho(x)}{z-x}\,dx,\qquad
    M_0=\int\rho(x)\,dx=\frac78.
$$
In particular $G$ has negative imaginary part in $\mathbb H$. For $t\ge0$ take the solution in the lower half-plane of
$$
      G_t(z)=G(z-tG_t(z)),\qquad z\in\mathbb H .
$$
Write $\rho_t(x)=-\Im G_t(x+i0)/\pi$. Define $t(s)=(e^{2s}-1)/2$ and the density with rescaled argument
$$
               q_s(x)=e^s\rho_{t(s)}(e^s x).
$$
Both densities have mass $M_0$. Then
$$
 \boxed{\displaystyle
      a=-2\frac d{ds}\left[-\int_{\mathbb R}q_s\log q_s\,dx\right]_{s=0+}
       =2M_0-2\int_0^\infty u\,|\phi(u)|^2\,du,\qquad
       \phi(u)=\int e^{-iux}\rho(x)\,dx .}                           \tag{1}
$$
Use $0\log0=0$. With probability densities one multiplies the entropy derivative by $M_0$.

The special feature here is that the transport equation in $s$ starts with **exactly the first quadratic residual**, and that all higher residuals satisfy a recurrence with ordinary one-sided convolutions. Sections 4–6 give the formula and its limitations. [CriticalEdge](CriticalEdge.md) gives an exact change in the support at $t=2$. No differentiability of a landing curve or nullity of the Mandelbrot boundary is used in (1).

## 1. From the upper half of the exterior to a density

The map $W$ takes $\mathbb H$ conformally onto the upper half of $|w|>1$. By reflection symmetry and injectivity, $F$ maps $\mathbb H$ onto $\mathbb H\setminus M$. The map $\Psi$ is bounded on $1<|w|\le R$ for each finite $R$, since its inverse is normalized at infinity. Thus $\Im G$ is bounded on $\mathbb H$ by the expansion at infinity and local bounds. Its boundary values are zero off $[-2,2]$, and nonpositive almost everywhere on the interval. The Poisson representation of bounded harmonic functions proves the formula for $G$ with $\rho(x)=\Im F(x+i0)/\pi$. The possible real constant vanishes at infinity and the coefficient of $1/z$ gives $M_0$. See also the related reciprocal transform in [CubicTip §1](CubicTip.md#1-the-atom-and-the-other-third).

Put $E_0=\int_{\mathbb H}|G'|^2dm$. If $b_j=[w^{-j}]\Psi(w)$ for $j\ge1$, then
$$
        G(w+w^{-1})=(1-b_1)w^{-1}-\sum_{j\ge2} b_j w^{-j}.
$$
By conformal change of variables, reflection and orthogonality, the exterior area formula gives
$$
   2E_0=(1-b_1)^2+\sum_{j\ge2} j |b_j|^2
                  =2(1-b_1)-a=2M_0-a .                              \tag{2}
$$
For $\Im z>0$ we have the one-sided transform
$$
            G(z)=-i\int_0^\infty e^{izu}\phi(u)\,du .
$$
At height $y>0$, Plancherel gives $2\pi\int_0^\infty u^2e^{-2uy}|\phi(u)|^2du$ for the integral of $|G'|^2$ in the real coordinate. Integrating in $y$ gives (1)'s last equality by (2). Equivalently, with $p_y=-\Im G(\cdot+iy)/\pi$,
$$
        \int_{\mathbb R}p_y^2\,dx=
                  \frac1\pi\int_0^\infty e^{-2yu}|\phi(u)|^2\,du,
        \qquad
        a=\frac74+\pi\left.\frac d{dy}\int p_y^2\,dx\right|_{y=0+}. \tag{3}
$$
This is a linear Laplace derivative for the same scalar as the nonlinear evolution below.

## 2. The evolving density

This is the semicircle flow of [Biane](https://artefacts-discovery.researcher.life/full_text/DA-2/60/60545163c9ab3bc1acb346727b66d5b1/full_text/52e56cf77391d22ec0cea1d69b733e9f.pdf), with time multiplied by $M_0$ after normalizing the measure to a probability. We give the necessary facts directly. Define
$$
        Q(z)=\int\frac{\rho(x)}{|z-x|^2}\,dx,\qquad
        H_t(z)=z+tG(z),\quad
        D_t=\{z\in\mathbb H:t Q(z)<1\}.
$$
For $z\in\mathbb H$ one has $\Im H_t(z)=(1-tQ(z))\Im z$ and $|G'(z)|\le Q(z)$. The map $H_t$ is a conformal bijection from $D_t$ to $\mathbb H$.

In fact, for $b\in\mathbb H$ the equation $z=b-tG(z)$ has a solution by the fixed point theorem on the closed half-disk $|z-b|\le t M_0/\Im b$, $\Im z\ge\Im b$. The right hand side maps it into itself. Every solution belongs to $D_t$. Since
$$
          |G(z)-G(w)|\le |z-w|\sqrt{Q(z)Q(w)}
$$
by Cauchy–Schwarz, this solution is unique. The derivative bound proves conformality. Write $\omega_t=H_t^{-1}$, so $G_t=G\circ\omega_t$ and $\omega_t(z)=z-tG_t(z)$. Differentiation gives
$$
                         \partial_tG_t=-G_t G_t'.                  \tag{4}
$$
The imaginary part of $G_t$ is bounded by $\pi\|\rho\|_\infty$ in modulus. Near infinity $H_t$ has a holomorphic local inverse with leading term $z$, real on the real exterior, by the inverse function theorem at infinity. On bounded time intervals this holds on a common exterior, as is also seen by taking $|z|$ large in the defining equation. It agrees with $\omega_t$ near positive imaginary infinity and hence throughout the common upper exterior. Thus $G_t=M_0/z+O(z^{-2})$ there. Poisson representation gives
$$
                G_t(z)=\int\frac{\rho_t(x)}{z-x}\,dx
$$
with a common support bound on bounded time intervals, proving the mass and density assertions.

## 3. The derivative at time zero

With $S(t)=-\int\rho_t\log\rho_t\,dx$ one has
$$
          \boxed{\displaystyle
          S'(t)=E(t):=\int_{\mathbb H}|G_t'|^2dm
                         =\int_{D_t}|G'|^2dm }                     \tag{5}
$$
including a right derivative at zero. The second equality is conformal invariance. Consequently this derivative is nonincreasing.

For a proof fix a height $\epsilon>0$ and take $p=-\Im G_t(x+i\epsilon)/\pi$, $h=\Re G_t(x+i\epsilon)$. By (4), $\partial_t p=-\partial_x(ph)$. Integrating by parts and using the Cauchy–Riemann equations gives
$$
 \frac d{dt}\left(-\int p\log p\,dx\right)
     =\int p\,\partial_x h\,dx
     =\frac1\pi\int_{\Im z>\epsilon}|\nabla\Im G_t|^2dA(z)
     =\int_{\Im z>\epsilon}|G_t'|^2dm.
$$
The middle equality is Green's identity with outward derivative $-\partial_y$ at the lower edge. All differentiations at positive height are legitimate by smoothness and the exterior expansion. In detail $p>0$, it is comparable to $\epsilon/x^2$ at infinity for $0<\epsilon\le1$ on bounded time intervals by the common support bound and Poisson's formula, and (4) gives $\partial_t p=O(|x|^{-3})$ there. The boundary terms at infinity vanish.

Integrate in time, then send $\epsilon\downarrow0$. The entropies converge by the uniform bound, almost everywhere boundary convergence and the integrable tail majorant $C(1+\log|x|)/x^2$. Use monotone convergence for the energies. The last integral of (5) is continuous in $t$, by domination by the integrable $|G'|^2$ and because $Q$ strictly decreases on each vertical line in $\mathbb H$, so its level sets are null. This proves (5) at every time. Finally the rescaled entropy is $S(t(s))-M_0 s$. Since $t'(0)=1$, formula (2) gives (1).

## 4. Why the quadratic orbit occurs in the rescaled equation

Put $U_s(z)=e^sG_{t(s)}(e^s z)$, $V_s(z)=z-U_s(z)$ and
$$
         R_s(z)=z^2-V_s(z)^2-2M_0 .
$$
Equation (4) now reads
$$
             \partial_s U_s=\tfrac12\partial_z R_s,\qquad
             \partial_s R_s=V_s\partial_z R_s.                      \tag{6}
$$
On a characteristic starting at $z$ in $D_{t(s)}$, put $Z=e^{-s}H_{t(s)}(z)$. There are exact formulas
$$
 \begin{aligned}
     Z&=z\cosh s-V_0(z)\sinh s,\\
     V_s(Z)&=V_0(z)\cosh s-z\sinh s,\qquad R_s(Z)=R_0(z).
 \end{aligned}                                                       \tag{7}
$$
Indeed $U_s(Z)=e^sG(z)$. The constants are important. Write $L_d(z)=w^d+w^{-d}$ for $w=W(z)$, so $L_1=z$ and $L_{2d}=L_d^2-2$. Because $V_0=F+1/2$ and $P_1(F)=V_0^2-1/4$,
$$
             R_0(z)=L_2(z)-P_1(F(z)).
$$

For $n\ge1$, $d=2^n$ put $B_n=L_d-P_n(F)$. Then
$$
 \begin{aligned}
       B_1&=2zG-G^2-7/4,\\
       B_{n+1}&=2L_d B_n-B_n^2+G-z-3/2,\\
       B_n(z)&=\tfrac12 z^{1-d}+O(z^{-d})\qquad(z\to\infty).
 \end{aligned}                                                       \tag{8}
$$
The recurrence follows by squaring, and the last line follows from [the critical exterior expansion](GrunskyPencil.md#6-the-parameter-block-and-its-first-correction). To see the order directly, $P_n(\Psi(w))=\psi_c(w^d)$ with $c=\Psi(w)$, where $\psi_c$ is the dynamical inverse Böttcher map. For $|w|$ large, $\psi_c(v)$ is univalent on $|v|>|w|^{1/2}$, by the critical escape height. It is odd with first negative coefficient $-c/2$ by the quadratic equation. The area theorem at this radius bounds the coefficient of $v^{-j}$ by $|w|^{(j+1)/2}/\sqrt j$. Hence at $v=w^d$ the tail starting at $j=3$ costs $O(|w|^{2-3d})$, proving the claim.

In particular $B_n$ has the signed Cauchy density
$$
        \beta_n(x)=\Im P_n(F(x+i0))/\pi
$$
on $[-2,2]$. Indeed $B_n$ is bounded for fixed $n$ near the cut and vanishes at infinity. Its imaginary part determines it by the same Poisson argument as in §1. We have $\|\beta_n\|_\infty\le2/\pi$, since the landings are in $M$. In particular $\beta_1=(2\Re F+1)\rho$ almost everywhere, explaining the occurrence of a signed current in (6). Equation (8) gives
$$
       \int x^j\beta_n(x)\,dx=0\quad(0\le j<d-2),\qquad
       \int x^{d-2}\beta_n(x)\,dx=\tfrac12 .                        \tag{9}
$$
These are moment identities of rapidly increasing order, without any angular sampling.

## 5. One-sided convolution with no unknown angular labels

Let $\phi_n$ be the Fourier transform of $\beta_n$ in the convention of (1). For $u\ge0$ write $(p*q)(u)=\int_0^u p(v)q(u-v)\,dv$. We obtain
$$
 \boxed{\begin{aligned}
    \phi_1&=i(2\phi'+\phi*\phi),\\
    \phi_{n+1}&=2L_{2^n}(i\partial_u)\phi_n+i\phi_n*\phi_n+\phi .
 \end{aligned}}                                                      \tag{10}
$$
All inputs are entire functions of $u$ of exponential type at most two. Indeed $z$ multiplying a Cauchy transform is multiplication of its density by $x$, up to a constant polynomial. A real polynomial multiplier behaves the same way, by division by $z-x$. On the Fourier side this uses $i\partial_u$. A product of two transforms of the form $-i\int_0^\infty e^{izu}p(u)\,du$ corresponds to $-i(p*q)$. Real polynomial terms cancel because the left side of (8) vanishes at infinity and the remaining transforms decay up the imaginary axis. Fourier uniqueness at fixed positive height proves (10).

There is a detail about uniqueness. The positive half-line equation ignores polynomials in $z$. Add to (9) the next moment
$$
                    \int x^{d-1}\beta_n(x)\,dx=\tfrac34.             \tag{11}
$$
This follows from the same expansion in §4, using $c=w-1/2+O(w^{-1})$ and $w=z+O(z^{-1})$. It supplies exactly the constant term needed in $2L_d B_n$.

Conversely, among Fourier transforms of bounded real densities on $[-2,2]$, with the specified initial mass, (9)–(11) determine $\phi$ uniquely. Take their one-sided transforms as in §1. The polynomials discarded in (10) are fixed because $2zG$ has polynomial part $7/4$ and $2L_d B_n$ has polynomial part $z+3/2$. Thus (8) holds with both specified polynomials. It gives $B_n=L_d-P_n(F)$ by induction. If two choices of $F$ differ first by $A z^{-l}$ with $A\ne0$, the two values of $P_n(F)$ differ first by $d A z^{d-1-l}$ since $P_n$ is monic of degree $d$ and $F\sim z$. Taking $d>l+1$ contradicts decay at infinity. This proves uniqueness.

The same proof quantifies what finite data guarantee. Through row $n$ the difference in $B_n$ for two admissible initial functions has order $O(z^{-d-1})$ by (9) and (11). Therefore the difference in their $G$ is $O(z^{-2d})$. Conversely, changing $G$ by this order leaves those prescribed moments through row $n$ unchanged. More precisely define the other rows by $L_{2^j}-P_j(F)$ with the changed $F$. If the latter is bounded near the cut and real symmetric, analytic off the cut and has unchanged normalization, then each row is still a signed Cauchy transform there and satisfies (10). No assertion that a bound uniform over all future rows survives is needed for this finite observation.

## 6. A single signed row and the logarithmic derivative

There is a version of (1) that uses just the signed first row as the measuring function. Let $p_y$ be as in (3), $h_y(x)=\Re G(x+iy)$, $\beta_{1,y}(x)=-\Im B_1(x+iy)/\pi$. These are Poisson regularizations of the corresponding boundary values. Then
$$
             \boxed{\displaystyle
           a=-\lim_{y\downarrow0}\int_{\mathbb R}
                  \beta_{1,y}(x)\,\partial_x\log p_y(x)\,dx .}      \tag{12}
$$
In particular neither a derivative of the unregularized density nor pointwise control near its zeros is required.

Indeed (8) gives
$$
      \beta_{1,y}=2(x-h_y)p_y-2y h_y/\pi .
$$
Integrate against $\partial_x\log p_y$. As in §3, $\int p_y\partial_x h_y=\int_{\Im z>y}|G'|^2dm$. For the last term use $\partial_y p_y=-\partial_x h_y/\pi$. Integration by parts gives the exact result
$$
  \int\beta_{1,y}\,\partial_x\log p_y\,dx
    =-2M_0+2\int_{\Im z>y}|G'|^2dm+2y\mathcal S'(y),\qquad
             \mathcal S(y)=-\int p_y\log p_y\,dx.                   \tag{13}
$$
Here the height entropy $\mathcal S$ is distinct from the time entropy $S$. It is finite and continuous down to zero as in §3. It is concave on the positive axis since harmonicity gives
$$
       \mathcal S''(y)=-\int_{\mathbb R}
                    \frac{|\nabla p_y|^2}{p_y}\,dx\le0 .
$$
Here the gradient includes $x$ and $y$. The identity follows by integrating $\Delta(p_y\log p_y)$ in $x$ and using the same tails as in §3 at fixed positive heights. Secants on $[y/2,y]$ and $[y,2y]$ show $y\mathcal S'(y)\to0$. This proves (12).

One can isolate the outstanding scalar in another way. Equation (5) and $t'(s)=1+2t(s)$ give
$$
       2\frac d{ds}\left[-\int q_s\log q_s\right]
                       =2(1+2t)E(t)-2M_0,\qquad t=t(s).
$$
At $s=0$ the area is the negative of this expression. At positive times $E(t)$ omits the contribution from $\mathbb H\setminus D_t$. The missing integral shrinks to zero as $t\downarrow0$, but a formula for the total still requires the weighted energy, or the equivalent integral (12). The [edge calculation and its control family](CriticalEdge.md) show that even the critical time and arbitrarily many terms of the moment constraints cannot by themselves supply that number. A finite evaluation remains open.

[Exact arithmetic checks](check_chordal_heat.py) test the moment orders, convolution signs and normalized evolution.
