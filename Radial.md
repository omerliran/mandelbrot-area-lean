# Exact finite reduction for rotational transfers

Informal proof, 27 December 2026. The notation $F\mapsto b(F)$ is that of [Transfer](Transfer.md). It treats a transfer on an uncountable set by a finite calculation. It also suggests how to check which features fail for the Mandelbrot boundary.

## 1. The finite equations

Let $r_1>\cdots>r_m>r_{m+1}=0$ and prescribe arbitrary complex values $f_k$ on $r_{k+1}<|z|<r_k$, with $f_0=0$ outside. Ignore the circles. Let $D$ be a diagonal invertible matrix and $p_0$ a column satisfying
$$
                 p_{0,k}^2/D_{kk}=f_k-f_{k-1}.
$$
For example take $D=I$ and any complex square roots. When the data are real one can also take $D_{kk}$ to be the sign of the jump, with a nonzero choice if it vanishes, and take $p_0$ real. Put $S=\operatorname{diag}(r_1,\ldots,r_m)$.

There exists an invertible lower triangular $G$ with positive diagonal for which
$$
   L=G D G^\top,\quad p=G p_0,\qquad LL^*+pp^*=S^2 .                  \tag{1}
$$
The exact answer is
$$
                       \boxed{b(F)=\|p\|^2.}                           \tag{2}
$$
Thus real algebraic data give an algebraic scalar. This is no longer a limit of finite realizations, and the only matrix problem has size equal to the number of radii.

To prove existence minimize
$$
             \|L\|_F^2+2\|p\|^2-4\sum_{k=1}^m r_k^2\log G_{kk}.
$$
If a sublevel is fixed, $L,p$ are bounded. In fact, with $L_{[k]}$ denoting the leading principal block,
$$
 \sum_{k=1}^m r_k^2\log G_{kk}=
      \frac12\sum_{k=1}^m(r_k^2-r_{k+1}^2)
           \log\left|\frac{\det L_{[k]}}{\det D_{[k]}}\right|
$$
is bounded above by a constant plus a multiple of $\log(1+\|L\|_F)$. The same expression is bounded below on the sublevel. All the log coefficients are strictly positive, so no leading minor can tend to zero there. Hence all diagonal entries of $G$ are bounded above and away from zero, and recovering the entries below them from $L=GDG^\top$ column by column bounds the remaining entries. Compactness gives a minimizer.

Vary $G$ by left multiplication by $1+tX$ with $X$ lower triangular and real on the diagonal. The derivative is
$$
                   4\Re\operatorname{Tr} X(LL^*+pp^*-S^2)
$$
by symmetry of $L$. The real diagonal and arbitrary complex lower triangle test the whole Hermitian matrix. This proves (1). For real input matrices the minimization can instead be restricted to real $G$, since the derivative then tests the whole real symmetric matrix.

## 2. A shift with one altered link

On $\ell^2(\mathbb Z;\mathbb C^m)$ take the forward shift $A$ with weights $S$ on every link except from $-1$ to $0$, where the weight is $L$. Let the marked vectors be $i$ given by $p$ at zero and $j$ given by $-\bar p$ at $-1$. They have squared norm $\|p\|^2$ and
$$
                  [A^*,A]=ii^*-jj^*
$$
by (1) and its complex conjugate, since $L=L^\top$.

For $r_{k+1}<|z|<r_k$ solve $(z-A)X=i$. In the right tail square-summability forces the first $k$ coordinates of $X_0$ to vanish. In the left tail it forces the last $m-k$ coordinates of $X_{-1}$ to vanish. The matching equation is
$$
                 zX_0-L X_{-1}=p.
$$
The leading block $L_{[k]}$ is invertible. Thus the first $k$ coordinates of $X_{-1}$ are $-L_{[k]}^{-1}(p)_{[k]}$, with the other block of the equation then determining $X_0$. In particular the homogeneous equation has no nonzero solution. This implies invertibility since $A$ differs by finite rank from the normal shift with all weights $S$, invertible after subtraction from $z$ off the circles. The same reasoning for $k=0$ applies outside the largest circle, and $A$ itself is invertible.

Consequently in the $k$th region
$$
     j^*(z-A)^{-1}i
      =(p)_{[k]}^\top L_{[k]}^{-1}(p)_{[k]}
      =\sum_{l=1}^k p_{0,l}^2/D_{ll}=f_k
$$
by lower triangularity. The empty sum outside is zero. This proves (2) by the uniqueness of mass in Transfer §3. All constraints in (1) are real polynomial equalities or inequalities after separating complex coordinates. Since $\|p\|^2$ is unique, the assertion on algebraic inputs follows by real closed field elimination.

## 3. A monomial on each region

The same finite size suffices for the transfer $z^{d-1}F(z)$ for every integer $d\ge1$. In (1) instead require
$$
               (LL^*)^{1/d}+pp^*=S^2.                                  \tag{3}
$$
Replace $\|L\|_F^2$ in the functional by $d\,\operatorname{Tr}(LL^*)^{1/d}$. It still dominates logarithmic growth, so the compactness proof applies. For an infinitesimal variation $\delta L=XL+LX^\top$ we have
$$
 \delta \left(d\,\operatorname{Tr}(LL^*)^{1/d}\right)
   =2\Re\operatorname{Tr}(LL^*)^{1/d-1}\delta L L^*
   =4\Re\operatorname{Tr}X(LL^*)^{1/d}.
$$
For the last equality use $(L^*L)^\top=LL^*$ by symmetry. Hence (3) holds.

Now write $L=U\Sigma V^*$ with unitary factors and positive diagonal $\Sigma$. Use $d$ successive links from site $-d$ to zero, with product $L$ in forward order. For $d\ge2$ take first $\Sigma^{1/d}V^*$, then $d-2$ times $\Sigma^{1/d}$, and finally $U\Sigma^{1/d}$. At every intermediate site the self-commutator vanishes. At the endpoints (3) and its conjugate give exactly the required two terms for $i=p$ at zero and $j=-\bar p$ at $-d$. The matching equation becomes
$$
                  z^d X_0-L X_{-d}=z^{d-1}p
$$
after eliminating the intermediate values. Thus (2) with the new $G$ computes $b(z^{d-1}F(z))$.

## 4. Natural and normalized amplitudes can have different signs of higher derivatives

The two-circle calculation also gives the natural mass of the annulus indicator $E=\mathbf1_{\sqrt\rho<|z|<1}$, with $0<\rho<1$. With $s>0$ and $b=b(\sqrt s E)$ we have
$$
 b=\rho/\lambda-\lambda,\qquad
 s=\frac{(\rho-\lambda^2)^2(1-\lambda)}
         {(1+\lambda)^2\lambda(\lambda-\rho)},\qquad
                        \rho<\lambda<\sqrt\rho.
$$
To verify the displayed formula, start with any indicated $\lambda$, set $b=\rho/\lambda-\lambda$ and take
$$
 L_0=\begin{pmatrix}u&\sqrt\lambda\\\sqrt\lambda&0\end{pmatrix},
 \qquad u=\sqrt{(1-\lambda)(\lambda-\rho)/\lambda},\qquad
 p_0=(\sqrt b,0)^T.
$$
The matrix $K=L_0^2+p_0p_0^*$ has trace $1+\rho$ and determinant $\lambda(\lambda+b)=\rho$. Orthogonally rotate to put $K$ in the basis with eigenvalues $1,\rho$ in that order and call the transformed link and vector $L,p$. The first projection in the original basis is $(K-\rho I)/(1-\rho)$. Thus
$$
 L_{11}=\frac{\operatorname{Tr}((K-\rho I)L_0)}{1-\rho}
        =\frac{u(1+\lambda)}{1-\rho},
 \qquad p_1^2=\frac{b(1-\lambda)}{1-\rho}.
$$
The inner value is $p_0^*L_0^{-1}p_0=0$. The annular value is $p_1^2/L_{11}>0$, whose square gives the displayed formula. The parameter covers $(0,\infty)$ by its endpoint limits. It is injective by uniqueness of the mass since $\rho/\lambda-\lambda$ is strictly decreasing. Arbitrary phases of the amplitude leave the mass unchanged.

In the normalized variable from JetTrace the transfer is $\gamma=\sqrt x E$, so $s=xb$. Thus the normalized response $\beta(x)$ has the parametrization
$$
  x=\frac{(\rho-\lambda^2)(1-\lambda)}
           {(1+\lambda)^2(\lambda-\rho)},\qquad
                  \beta=\rho/\lambda-\lambda.
$$
For small positive $x$ the parameter is uniquely determined, near $l=\sqrt\rho$, by the inverse function theorem. In fact it is unique for all positive $x$, since both factors $(\rho-\lambda^2)/(\lambda-\rho)$ and $(1-\lambda)/(1+\lambda)^2$ are positive and strictly decreasing on the indicated interval.

Differentiate five times by applying $(dx/d\lambda)^{-1}d/d\lambda$ at fixed $\rho$, then substitute $\lambda=l$ and $\rho=l^2$. This gives
$$
 \frac{\beta^{(5)}(0)}{5!}
   =-\frac{(1+l)^6(l^6-10l^5-769l^4-4204l^3-769l^2-10l+1)}
                    {64l^3(l-1)^4}.
$$
At $l=1/100$ this is strictly negative. Thus $\beta$ fails even to be a Bernstein function of $x$. A nonnegative mixture of $x/(x+c)$ for $c>0$ is impossible, in spite of the positive representation in the natural variable.


## 5. An obstruction already on one circle

The algebraic property of (1) and (3) can fail when two radial Fourier modes are combined. For $G=(1+z)\mathbf1_{|z|<1}$ the boundary Cauchy formula gives
$$
 \lim_{t\downarrow0} b(tG)/t
   =\frac1{2\pi}\int_0^{2\pi}|1+e^{i\theta}|\,d\theta
   =\frac4\pi
$$
by Transfer (9). The function $b(tG)$ on $t>0$ is real analytic by [TransferPick](TransferPick.md). If it satisfied any nonzero polynomial $P(t,b)$ over the real algebraic numbers on an interval, it would satisfy that equation everywhere on the positive axis. In the polynomial $P(t,ty)$ divide by the maximal common power of $t$ and let $t$ decrease to zero. This makes $4/\pi$ a root of a nonzero polynomial over the algebraic numbers, impossible by transcendence of $\pi$.

Consequently there can be no fixed real polynomial system over algebraic coefficients specifying this response with a unique output for all $t$ on a nonempty interval, even with auxiliary variables and inequalities. By real closed field elimination its graph would be semialgebraic, forcing a polynomial equation since the graph has empty interior. This obstruction applies to a family of amplitudes. It says nothing against the possibility of a finite expression for the isolated area.
