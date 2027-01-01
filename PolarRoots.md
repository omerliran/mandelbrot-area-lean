# Pairing inverse roots over two independently moving targets

1 January 2027. Informal proof. Write $P_0(c)=c,\ P_{n+1}=P_n^2+c,\ N=2^n$, $dm=dA/\pi$, $a=m(M)$ and let $\omega$ be harmonic measure of $M$ at infinity. All continuation in this note is on the half-plane
$$
                      \mathcal H=\{s:\Re s>\log2\}.
$$
Write $x_j(s)$ for the $N$ roots of $P_n(x)=e^s$ with indices modulo $N$, labeled by
$$
  x_j(s)\sim\exp((s+2\pi i j)/N)\qquad(\Re s\to+\infty).
$$
All critical values have modulus at most two. Indeed for every regular radius greater than two each sublevel component contains a root and has no holes, by the maximum and minimum modulus principles. All roots are in the connected set $M$ inside the sublevel. Thus the sublevel is a disk and the proper map to the target disk has all $N-1$ finite critical points there by Riemann–Hurwitz. Let the radius decrease to two. In particular the labels on $\mathcal H$ are well-defined, $x_j(s+2\pi i)=x_{j+1}(s)$, and $x_{-j}(\bar s)=\overline{x_j(s)}$.

Let $f,g$ be holomorphic on a neighborhood of the closed disk of radius two. Define
$$
 C_n(s,t;f,g)=\sum_{j\bmod N} f(x_j(s))g(x_{-j}(t)),
 \qquad
 \ell_s(z)=s-\sum_{k\ge1}\frac{z^k e^{-ks}}{k}
                          \quad (|z|\le2).
$$
For compact target sets these expressions are defined for all large $n$ by escape. Then
$$
 \boxed{\begin{aligned}
 C_n(s,t;f,g)
   ={}&N\int f(c)g(\bar c)\,d\omega(c)\\
     &+\int_M f'(c)g'(\bar c)
          \left(\ell_s(P_n(c))+\ell_t(\overline{P_n(c)})\right)dm(c)
          +o(1).
 \end{aligned}}                                                       \tag{1}
$$
The error is locally uniform on $\mathcal H^2$, including every fixed mixed derivative. The terms in the integral are separated in $s,t$ even though every finite pairing involves both targets. No exceptional-set assertion is needed.

The change as one target makes a full positive circuit has the particularly simple form
$$
 \boxed{\displaystyle
 \frac1{2\pi i}\sum_j
     \big(f(x_{j+1}(s))-f(x_j(s))\big)g(x_{-j}(t))
            \ \longrightarrow\ \int_M f'(c)g'(\bar c)\,dm(c).}           \tag{2}
$$
In particular $f=g=\mathrm{id}$ gives $a$ at any two fixed exterior targets. We also give a form with a half-turn and an estimate when the number of circuits increases. These statements still require a limit in degree.

## 1. The diagonal and the exterior error

Let $G$ be the Green function of $M$ extended by zero, with $\Delta G=2\pi\omega$ in distributions. Choose a smooth compactly supported function $H(c)$ equal to $f(c)g(\bar c)$ on a slightly larger disk than $|c|\le2$. On $t=\bar s$ the difference from the leading term in (1) is exactly
$$
 \tfrac12\int_{\mathbb C}\Delta H(c)
              \big(\log|P_n(c)-e^s|-N G(c)\big)\,dm(c)                  \tag{3}
$$
for all large $n$. This follows by moving the Laplacian from the potentials of the two root distributions. The part on $M$ equals the second term in (1), since $\Delta H=4f'(c)g'(\bar c)$ there.

On the compact support of $\Delta H$ the difference $\log^+|P_n|-NG$ is uniformly bounded by the quadratic telescope. Explicitly, $\log^+|z^2+c|-2\log^+|z|$ is bounded there uniformly in $z$, and tends to zero as $|z|\to\infty$. Summing with geometric weights along the orbit shows that the difference tends to zero at every escaping point. Replacing $\log^+|P_n|$ by $\log|P_n-e^s|$ also gives a bounded difference away from a fixed small disk about $e^s$, tending to zero on escape. This is uniform on compact subsets of $\mathcal H$.

For the remaining small disk define
$$
              D_n(w)=\sum_{P_n(c)=w}\frac{1}{|P_n'(c)|^2}
                       \qquad(|w|>2).
$$
It is subharmonic by local inverse branches. Its integral on every bounded annulus away from the disk of radius two tends to zero. Indeed by change of variables the integral is the area of the preimage. The latter is in a bounded disk, avoids $M$, and its indicator tends pointwise to zero by escape. Thus $D_n=o(1)$ locally uniformly by the submean inequality. The small disk may be chosen uniformly inside one such annulus, where the integral of the absolute logarithm times $D_n$ is $o(1)$. This proves the diagonal case of (1).

## 2. Independent motion

For the sum in (1), the only term depending jointly on $s,t$ after subtracting its values on two coordinate lines is small. Indeed
$$
                  \sum_j|x_j'(s)|^2=|e^s|^2D_n(e^s)=o(1).
$$
The derivatives of $f,g$ stay bounded on a slightly enlarged parameter disk. Hence $\partial_s\partial_t C_n=o(1)$ locally uniformly by Cauchy–Schwarz.

Write $E_n$ for the difference between the two sides of (1), omitting the error term. Fix a real $s_0>\log2$. By integrating the mixed derivative along two segments,
$$
 E_n(s,t)=A_n(s)+B_n(t)+o(1),\quad
 A_n(s)=E_n(s,s_0)-E_n(s_0,s_0),\quad B_n(t)=E_n(s_0,t).
$$
In particular $A_n(s)+B_n(\bar s)$ is uniformly small on compact subsets. On each fixed circle inside $\mathcal H$ its first positive Fourier coefficient is the radius times $A_n'$ at the center. Thus $A_n'=o(1)$ locally uniformly. The negative coefficient does the same for $B_n'$. The diagonal case at $s_0$ finishes the proof, including the derivative assertion by Cauchy's formula.

Subtracting at $s+2\pi i$ proves (2). At a real target $r=e^s>2$, the products with no shift sum to a real number for $f=g=\mathrm{id}$. Consequently a single perfect matching suffices for the ordinary area,
$$
          \boxed{\displaystyle
               |M|=\frac12\lim_n \Im\sum_j x_j(s)x_{1-j}(s).}           \tag{4}
$$
This is the value of the paired sum at $(s+2\pi i,s)$, or equivalently the continuation of the squared moment on the fiber over $-r$ as both arguments make a positive half-turn. Indeed at $(s+\pi i,s-\pi i)$ one has the ordinary squared moment. The paired reflection at the end has no fixed index when $N$ is even. At integral $r$ each $x_j$ is an algebraic integer, and the imaginary part of the ordered sum is a real algebraic integer since every pair occurs twice. [A version with algebraic units](UnitMatch.md) uses the actual quadratic step.

## 3. More than one circuit

For any integer sequence $0<|k|=o(N)$ the same result (2) holds with $x_{j+k}$ in place of $x_{j+1}$ and $2\pi i k$ in place of $2\pi i$. Here is a proof that also controls sampling errors needed for the unit sums.

Let $X_N(z)$ solve $P_n(X_N(z))=z^N$ with leading term $z$. It is univalent for $|z|>2^{1/N}$ by the continuation above. There $|X_N(z)|\le2|z|$ by escape. On every compact subset of $|z|>1$ the maps converge to the inverse exterior map $\Psi$ of $M$. To see this, take a normally convergent subsequence using the bound. Uniform convergence of $N^{-1}\log^+|P_n|$ on compact sets gives $G(X(z))=\log|z|$ for its limit. The ratio $\Phi(X(z))/z$, with $\Phi=\Psi^{-1}$, has modulus one and tends to one at infinity by the leading Laurent coefficient. This determines the limit uniquely.

Write $f(X_N(z))=\sum_m f_{N,m}z^{-m}$, $g(X_N(z))=\sum_m g_{N,m}z^{-m}$. Use an outer radius $E>1$ with $2E$ less than the radii of holomorphy. Thus the terms of negative index decay as $O(E^{-|m|})$ in the coefficients. Choose $2<R_0<\min(|e^s|,|e^t|)$, with a fixed margin on a given compact set. Then the nonnegative masses
$$
                m |f_{N,m}|^2 R_0^{-2m/N},\qquad m>0,
$$
are uniformly bounded in sum and tight as $N\to\infty$. Indeed Green's formula on the sublevel $|P_n|\le R_0$ gives
$$
 -\sum_{m\in\mathbb Z} m|f_{N,m}|^2 R_0^{-2m/N}
         = \int_{|P_n|\le R_0}|f'(c)|^2dm(c).
$$
The right side tends to the corresponding integral on $M$. Each fixed coefficient converges by the exterior limit. The same Green formula on the equipotentials of $G$, taking their heights down to zero, identifies the limiting total with the sum for the limiting coefficients by monotone convergence on the positive indices. This proves tightness and applies equally to $g$.

By orthogonality of the $N$th roots of unity, the sum with shift $k$, including the prefactor, is
$$
 \sum_{m\equiv l\bmod N}
     \frac{N(e^{-2\pi i km/N}-1)}{2\pi i k}\,
             f_{N,m}g_{N,l}\,e^{-(ms+lt)/N}.
$$
The multiplier tends to $-m$ at each fixed $m$ and is bounded in absolute value by $\min(|m|,|l|)$. For some $\eta>0$ the sequences
$$
       \sqrt{|m|}\,|f_{N,m}|\,e^{-m\Re(s)/N} e^{\eta |m|/N}
$$
have uniformly tight squared mass by the two radius bounds just proved. The same holds for $g,t$. Each off-diagonal $l=m+jN$, $j\ne0$, therefore contributes at most $o(1)e^{-\eta |j|}$ by Cauchy–Schwarz, since at least one index has absolute value at least $N/2$. For the diagonal, tightness and the polarized Green formula give the limit in (2). In this bilinear version use the conjugate-coefficient function $z\mapsto\overline{g(\bar z)}$ for the second entry of the Hermitian formula.

In particular for $s$ real and each fixed integer $k$,
$$
                    \sum_j|x_{j+k}(s)-x_j(s)|^2=o(1).                \tag{5}
$$
Indeed the sum is minus twice the real part of the numerator in (2) for the identity functions with shift $k$. Dividing by $|k|$ gives the corresponding $o(1)$ statement when $0<|k|=o(N)$.

## 4. What the jump discards

For $f=g=\mathrm{id}$ the first positive circuit adds $2\pi i a+o(1)$ even if the terms involving $P_n$ in (1) oscillate with the residue of $n$ in an attracting component. Every derivative of those logarithms in the target is periodic on the cover. Thus derivatives of the jump have zero limit. The complete trace also loses this information. Indeed for $N\ge2$,
$$
 \sum_{k\bmod N}\sum_j x_{j+k}(s)x_{-j}(t)
            =\left(-\frac N2\right)^2
$$
by the second leading coefficient. The change between two particular matchings is invisible to the complete trace.
