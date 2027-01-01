# Two holomorphic traces recover the conjugate pairing

Informal proof, 1 January 2027. Use $Y$, $T$, $A<0$, $d=2^n$ and $N=n+1$ from [SlitTrace](SlitTrace.md). Its fixed-target sum pairs each root of $Y-1$ with its complex conjugate. This note extracts the same limit by Laurent coefficients alone.

For $2d\le k<3d$ form the polynomials and scalars
$$
 \begin{aligned}
      W_k&=\big[(Y/A)^{k/d}\big]_+,\qquad \rho=(-A)^{1/d},\\
      M_k&=[X^{-1}]\frac{T W_k Y'}{Y-1},\\
      B_k&=[X^{-1}]\frac{(T'-T Y')W_k}{Y-1}.
 \end{aligned}
$$
All Laurent expansions are at infinity, choosing the power with leading term $X^k$. Then
$$
       \boxed{\displaystyle
         \frac{|M|}{\pi}=\lim_{n\to\infty}
                   \frac1d\sum_{2d\le k<3d}\rho^{2k} M_k B_k.}      \tag{1}
$$
The scalar $\rho$ can also be replaced by a rational approximation specified below. This gives an alternative to the [direct rational formula](CuspCharacter.md). It explains a way in which products of holomorphic traces can retain conjugate information.

## 1. Recovering phases

Let $\Pi=J\circ\Psi$ and $r=(N^2)^{1/d}$. By [SlitTrace (3)](SlitTrace.md#2-roots-on-a-moving-annulus) and $A=\gamma(1+O(N^2/d^2))$,
$$
         Y(\Pi(w))/(A w^d)=1+O(1/N)\qquad (|w|\ge r).
$$
Indeed $|A|r^d\asymp N^3/d^2$. The normalized Laurent branch
$$
     Z(\Pi(w))=w\exp\left(\frac1d
                   \log\left(\frac{Y(\Pi(w))}{A w^d}\right)\right)
$$
is therefore single valued there, using the small logarithm. All roots $X_i=\Pi(w_i)$ of $Y=1$ lie outside $\Gamma=\Pi(\{|w|=r\})$ as $|w_i|-1\asymp(\log d)/d$. Their phases
$$
                         \omega_i=\rho Z(X_i)
$$
are the distinct $d$th roots of $-1$. Indeed for each $\omega^d=-1$ consider $\rho Z(\Pi(w))-\omega$ on $|\rho w-\omega|=1/d$. These circles are disjoint for large $n$, outside $|w|\le r$, and the deviation from $\rho w-\omega$ is $O(1/(Nd))$. Rouché's theorem gives one zero inside each, and its image under $\Pi$ is a root of $Y=1$. The construction commutes with complex conjugation.

## 2. Controlling the polynomial truncation

On $|w|=r$ use the disk of radius $(r-1)/2$ around $w$. It lies in the domain of $\Pi$ and excludes each $w_i$, so the quarter theorem gives
$$
                \frac{|\Pi'(w)|}{|\Pi(w)-X_i|}\le\frac8{r-1}.
$$
The Cauchy integral of $Z^k$ on $\Gamma$ against $1/(X-X_i)$ gives, up to sign, the negative Laurent part of $Z^k$ at $X_i$. This follows by deforming from a circle enclosing $X_i$, where the integral gives $W_k(X_i)$. On $\Gamma$, $|Y|\lesssim N^3/d^2$, so
$$
       |\rho^k W_k(X_i)-\omega_i^k|
              \le\frac{8r}{r-1}\big(\sup_\Gamma |Y|\big)^{k/d}
              \lesssim N^6/d^3.                                    \tag{2}
$$
The choice $k\ge 2d$ makes the error small enough for a double sum.

## 3. Pairing

Write $a_i=T(X_i)$ and $b_i=T'(X_i)/Y'(X_i)-T(X_i)$. These are uniformly bounded by [SlitTrace §§2,5](SlitTrace.md#5-replacing-the-inverse-map), applied at $v=1$. Residues give
$$
             M_k=\sum_i a_i W_k(X_i),\qquad B_k=\sum_i b_i W_k(X_i).
$$
Replace the two normalized factors in (1) using (2). The error after summing is $O(N^6/d)$, since for each $k$ there are $d^2$ pairs with bounded coefficients and the outer sum is an average. Now
$$
       \frac1d\sum_{2d\le k<3d}(\omega_i\omega_j)^k
                      =\mathbf1_{\omega_i\omega_j=1}.
$$
The only surviving partner for $j$ has $X_i=\overline{X_j}$. Thus the result differs from $\sum_j\overline{a_j}b_j$ by $o(1)$. This proves (1) by the fixed-target identity.

## 4. An optional rational recurrence

Start at $x_0=-A$, a positive rational less than one for large $n$. For $j=1,\ldots,n$, start at $q=1$ and iterate $q\mapsto(q+x_{j-1}/q)/2$ exactly $20n$ times. Set $x_j$ equal to the result. Each step at least halves the error from above, so
$$
             \sqrt{x_{j-1}}\le x_j\le\sqrt{x_{j-1}}+d^{-20}.
$$
Throughout $x_0\le x_j\le1$. Every power $x^\alpha$ for $0<\alpha\le1$ has derivative at most $1/x_0$ on that interval. Telescoping the propagated errors gives $|x_n-\rho|\le n d^{-20}/x_0$, where $x_0\gtrsim d^{-2}$. Even multiplied by $3d$ this is $o(N^6/d^3)$. Since $\rho^k W_k(X_i)$ is bounded and $\rho\to1$, (2) remains valid with $x_n$ replacing $\rho$.

For smaller intermediate denominators, round upward to a multiple of $d^{-24}$ after every iteration. The inputs then stay at most one and the half-error recurrence adds at most $2d^{-24}$ to the estimate for each $x_j$. The conclusion is unchanged. The only nonrational constant needed in the resulting formula is $\pi$ from the fixed change of coordinates.

The orthogonality step has supplied conjugation by a full moving block of frequencies. The limiting evaluation of that block remains open.
