# The radial area derivative from one real charge statistic

Informal proof, December 28. We give an explicit evaluation of
the first large-$\lambda$ correction in [Polynomial](Polynomial.md).
At fixed radius its second moment consists of a Gaussian term
and a term from rare displacements. Both terms contribute to
the area integral.

Keep the notation there, set $s=\log R>0$, write
$\mathcal A(s)=|\Omega_R|/\pi$ and use
$\Psi(w)=w+b_0+\sum_{n\ge1}b_n w^{-n}$, where $b_1=1/8$
for $M$. Write $\mathbb E_{\lambda,H}$ for the limit of the
neutral mesh law of [Activity](Activity.md) at activity
$\lambda$ with interior coordinate $H$. Thus $X_1=D_x$.
We obtain
$$
 \boxed{\displaystyle
   L(s):=\lim_{\lambda\to\infty}
       \lambda\left(\frac{R^2-b_1}{2}
                      -R^2\mathbb E_{\lambda,H}D_x^2\right)
           =\frac38\mathcal A'(s)-\frac{b_1}2 .}                   \tag{1}
$$
In particular
$$
  1-\frac{|M|}\pi=\frac83\int_0^\infty
       \left(L(s)+\frac{b_1}2-\frac34e^{2s}\right)\,ds .            \tag{2}
$$
Only the first cosine occurs in the statistic. The signed
root sum in [Spin](Spin.md) uses the same area.
We have no independent evaluation of the integral in (2).

## 1. First variation on the disk

Use $Y=Y^\lambda$ of Polynomial (3). Put
$$
      b(\theta)_n=\frac{\sin(n\theta)}{\sqrt n},
      \qquad \langle f\rangle=\int_0^\pi f(\theta)\,\frac{d\theta}\pi ,
$$
with the vector distinguished by its argument from the Laurent
coefficients. For any even polynomial $P$ in finitely many
coordinates one has
$$
 \lim_{\lambda\to\infty}\lambda(\mathbb E P(Y)-P(0))
     =\frac18\sum_{n\ge1} n\partial_{nn}P(0)
       +\frac18\left\langle
         \frac{P(2b(\theta))-P(0)}{\sin^2\theta}
        \right\rangle .                                            \tag{3}
$$
The difference in the numerator is $O(\sin^2\theta)$.
Thus the second term measures finite displacements in this
moment formula. Their weights per unit activity inverse are
$d\theta/(8\pi\sin^2\theta)$.

To prove (3), work coefficientwise in the field
$u(\theta)=\sum w_n\cos(n\theta)/\sqrt n$. Put $v=i b(\theta)^t w$.
In the finite-section formula underlying Polynomial (11),
differentiate with respect to $\lambda^{-1}$ at zero before
any Gaussian substitution. The derivative of the log
characteristic function of $Y$ is
$$
     \tfrac12\operatorname{Tr}((R_u-R_0)G),
        \qquad G=\sin\theta\,\partial_\theta+\cos\theta/2 .          \tag{4}
$$
Indeed the background contribution subtracts the $R_0$ term.
At each fixed weight of the field a sufficiently large even
section gives the exact Taylor coefficient as a rational
function of $\lambda^{-1}$ regular at zero.

Here is a direct diagonal computation of (4). In the kernel
of Polynomial §3 put $x=\cos\theta$, $y=\cos\beta$.
The difference $R_u-R_0$ has kernel
$$
 B(\theta,\beta)=
 -\frac{\cosh(v(\theta)-v(\beta))-1}{x-y}
 -\frac{(1-\cos(\theta-\beta))
          (\cosh v(\theta)\cosh v(\beta)-1)}
          {\sin\theta\sin\beta\,(x-y)} .                           \tag{5}
$$
At each field order it is an antisymmetric polynomial in $x,y$
divided by $\sin\theta\sin\beta$. Indeed in the folded formula
after Polynomial (13) the difference numerator is a symmetric
polynomial vanishing at $x=y$, so divisible by $(x-y)^2$.
After division by $x-y$ it vanishes at all pairs of endpoints,
including opposite endpoints since $v$ vanishes there.

Consequently $B$ at that order is a finite sum of terms
$f(\theta)g(\beta)-g(\theta)f(\beta)$, where $f$ is a sine
polynomial and $g$ is a polynomial in the cosine divided by
the sine. To see this reduce the numerator polynomial in each
variable modulo $1-x^2$ or $1-y^2$. The bilinear remainder
is zero at all four corners and hence identically zero.
For every such term in the trace, only pairings of $g$
with $G f$ are needed since $G$ is skew on the sine basis.
These stabilize in finite sections, and equal the integrals
of the corresponding functions. Integration by parts moves $G$
between the two factors with boundary term
$\sin\theta\,f(\theta)g(\theta)$ equal to zero at each end.
This proves the trace is the integral of
$G_\theta B(\theta,\beta)|_{\beta=\theta}$, where $G$ acts
before restriction.

Use $x-y=-\sin\beta(\theta-\beta)+O((\theta-\beta)^2)$
in (5). The result for (4) is
$$
   \frac14\left\langle (v')^2+
                  \frac{\sinh^2 v}{\sin^2\theta}\right\rangle
   =-\frac18\sum n w_n^2+
       \frac18\left\langle
          \frac{\cos(2 b(\theta)^t w)-1}{\sin^2\theta}
       \right\rangle .
$$
At zero inverse activity the characteristic function is one.
Thus this is also the derivative of the function itself.
Coefficient comparison proves (3).

## 2. Passing the full change of measure

We need (3) for the functions
$$
          P(Y)=e^{Y^t C Y}P_0(Y)
$$
where $C$ is the Grunsky matrix of Polynomial and $P_0$ is an
even polynomial in finitely many exponentially decreasing linear
forms. For the following argument $s>0$ is fixed. First, for any
$\alpha>0$,
$$
   \mathbb E\left[\exp\left(\sum_{n\ge1} e^{-\alpha n}Y_n^2\right)
                         -1\right]=O_\alpha(1/\lambda).            \tag{6}
$$
Use (8) of Polynomial for $k\le\lambda^{1/4}$, where its sum
is $O(k^3\log^2(2k)/\lambda)$ since the ratio tends uniformly
to zero. For higher $k$ use $d_k\le e^{C_1\sqrt k}$, leaving
an exponentially small tail in $\lambda^{1/4}$.

Replace $Y_n$ in $P$ by $z^n Y_n$. The expressions
$\lambda\mathbb E(P(z^\bullet Y)-P(0))$ are holomorphic and
locally bounded uniformly for large $\lambda$ in a disk of
radius strictly greater than one. Indeed by the exponential
sandwich and decay of the linear tests, choose sufficiently
small $\alpha>0$ and $|z|<e^\alpha$ so that the real part
of the quadratic is at most $W^2=\sum e^{-2\alpha n}Y_n^2$
and the linear forms are $O(W)$.
 By evenness the full
absolute difference is bounded by a constant times
$\exp(e^\alpha W^2)-1$, so (6) applies. Use absolute convergence
on a slightly smaller disk and Gaussian domination from
Polynomial (4) for holomorphy. Each Taylor coefficient uses
only finitely many coordinates and converges by (3).
The right side of (3) with the same substitution is also
holomorphic in a disk of radius greater than one. The sequence
$b(\theta)$ can be used directly in the quadratic and linear
forms there by exponential decay and the bound
$|b(\theta)_n|\le\sqrt n\sin\theta$. This also gives the required
uniform double zero after subtraction at the endpoints.
By uniqueness of the Taylor limit, (3) holds at $z=1$.

## 3. Extracting the area

Put $y=\Im F(e^{i\theta})$ and let
$m=R(I-C)e_1$. The first column of $C$ gives
$ b(\theta)^t m=y$. Also
$$
       e^{4 b(\theta)^t C b(\theta)}
               =\frac{|F'(e^{i\theta})|^2\sin^2\theta}{y^2}.         \tag{7}
$$
Indeed take real parts of the Grunsky expansion
$$
    \log\frac{F(z)-F(w)}{R(z-w)}
           =-\sum_{j,k\ge1}\frac{C_{jk}}{\sqrt{jk}}z^{-j}w^{-k}
$$
at $w=z$ by continuity, and at $w=\bar z$, $z=e^{i\theta}$.
The difference on the right is $2 b(\theta)^t C b(\theta)$.

Repeat the differentiation of Polynomial (5) used for (7)
there, taking both directions equal to $e_1$. The expression in parentheses in (1) is
$\mathbb E_* (m^tY)^2$ with the star denoting weighting by
$\exp(Y^t C Y)$ and normalization. Apply (3) in its extended
form to $(m^tY)^2\exp(Y^t C Y)$. The normalizing denominator
tends to one by (6). Using (7) here gives
$$
 L(s)=\frac14\sum n m_n^2+\frac12\langle |F'|^2\rangle
          =\frac12\langle (y')^2+|F'|^2\rangle .                    \tag{8}
$$
All derivatives of $y$ here use the angle.
Since $y=R\sin\theta-\sum b_n R^{-n}\sin(n\theta)$,
$$
 \begin{aligned}
  \langle |F'|^2\rangle&=R^2+\sum n^2 b_n^2 R^{-2n}
                                =\tfrac12\mathcal A'(s),\\
  \langle(y')^2\rangle&=\tfrac12\langle |F'|^2\rangle-b_1 .
 \end{aligned}
$$
This proves (1). The integrand in (2) equals
$\tfrac34\sum n^2 b_n^2e^{-2ns}$. Thus termwise integration
is justified by positivity and gives (2) by the area theorem.
After subtraction of the explicit terms, discarding the
displacements in (3) would recover just one third of that
integral.

## 4. Recovering exterior measure from two coordinates

The displacements in (3) can be separated without subtraction
of a quadratic term. Define
$$
 m^{[2]}=(I-C)(\sqrt 2 R^2 e_2+2 R b_0 e_1),\qquad
 Z=m^t Y,\quad W=(m^{[2]})^tY.
$$
Then $b(\theta)^t m^{[2]}=\Im(F(e^{i\theta})^2)$.
Indeed the polynomial $z^2$ has the stated positive Laurent
modes after composition with $F$. Its negative coefficients
are obtained by multiplication of the normalized positive
vector by $C$, by expanding the same Grunsky logarithm through
the second order at infinity.

Put $x=\Re F(e^{i\theta})$. Under the starred law consider
the finite measures given by the law of $(Z,W)$ weighted
by $\lambda Z^4$. At fixed $s>0$ they converge weakly to
the pushforward of
$$
                   2y^2 |F'(e^{i\theta})|^2\,d\theta/\pi
$$
under $(2y,4xy)$ with an independent fair simultaneous sign.
Indeed test against polynomials in the two coordinates.
Odd terms vanish by symmetry, the second derivatives at zero
in (3) give zero, and the two coordinates of the positive
displacement are $2y,4xy$. Equation (7) gives exactly the
indicated mass. Convergence of all polynomial moments implies
weak convergence here. The second moments give tightness and
the higher even moments give uniform integrability of every
polynomial. The candidate limit is compactly supported, so
its moments force any other limit to have bounded support by
taking arbitrarily high powers of the norm. Polynomial
approximation on the common compact set gives uniqueness.

Consequently for every continuous compactly supported
$g$ on the open upper half-plane $\mathbb H$,
$$
 \boxed{\displaystyle
 \int_{\mathbb H\setminus M}g(z)\frac{dA(z)}\pi =
    2\int_0^\infty
     \lim_{\lambda\to\infty}\lambda\,\mathbb E_*
       \left[ Z^2\,g\left(\frac{W}{2Z}+i\frac{|Z|}{2}\right)\right]ds .}
                                                                    \tag{9}
$$
Use zero when $Z=0$. Indeed dividing the displayed test $g$
by $Z^2$ after the indicated substitution gives a bounded
continuous test on the plane. The weak limit gives
$\tfrac12\langle |F'|^2 g(F)\rangle$ inside the integral.
Conformal change of variables on the upper exterior proves
the result. The inner limit is taken first. No uniform small
$s$ expansion was used.

One can also take $g$ increasing to the indicator of the
upper half of the open disk of radius two, by a sequence of
such nonnegative continuous tests. Then the left side tends
to $(4-a)/2$ by symmetry and the escape bound. The law uses
only the two lowest exterior polynomial directions, but its
change of measure still involves the whole Grunsky matrix.
We do not get a finite evaluation of this probability integral.
