# Critical orbit polynomials as laws of tree heights

Informal proof, 31 December 2026. Let $p_n(c)=f_c^n(0)$ where $f_c(z)=z^2+c$. We use $p_0=0$ and $d=2^{n-1}$ for $n\ge1$. In the coordinate $c=u(1-u)$ of [LogisticMoments](LogisticMoments.md), with $\lambda=2u$, the two fixed points of $f_c$ are $u,1-u$. The distance in the complex coordinate from the orbit to $u$ is represented by the polynomial
$$
                     S_n(u)=u-p_n(u(1-u)).
$$

We obtain a probability generating polynomial $W_n$ from the exact orbit. It gives the full area $a=|M|/\pi$ via [TreeArea](TreeArea.md). In this file we compute **every positive limiting moment** of the associated random variable, with an explicit answer in Gamma and zeta. This law is related to the classical theta distribution for the height of large binary trees. Compare [Flajolet and Odlyzko, pp. 206–211](https://algo.inria.fr/flajolet/Publications/FlOd82height.pdf#page=36), which fixes the number of vertices and varies the height. Here we fix the height and vary the number of leaves. We give a direct argument from the iterates, including for positive powers that are not integers.

## 1. A probability law from the two fixed points

On $0\le u\le1$ the polynomial $S_n$ is the distribution function of a random variable on the unit interval. In fact
$$
 S_0=u,\qquad S_n(u)-S_n(1-u)=2u-1,\qquad
 S_{n+1}(u)=S_n(u)(1-S_n(1-u)).
$$
The recursion follows by subtracting the new orbit point from the fixed point. Thus start with a uniform random variable and replace the current law by the law of $\max(X,1-X')$ for independent copies $X,X'$. Equivalently use the intersection of two independent events with the indicated probabilities. The union has probability $1-S_{n+1}(1-u)$. The symmetrization of the distribution about $1/2$ stays uniform at every step.

Put $x=1-2u$ and
$$
         g_n(x)=1-2p_n((1-x^2)/4),\qquad
         g_{n+1}(x)=g_n(x)+\tfrac12(x^2-g_n(x)^2),\qquad g_0=1 .
$$
For $|x|\le1$ real this decreases to $|x|$, by induction using
$g_{n+1}-|x|=(g_n-|x|)(1-(g_n+|x|)/2)$. Define
$$
  H_n(q)=p'_n(q/4),\qquad
  Q_n(q)=g_n''(\sqrt{1-q})=H_n(q)-2(1-q)H_n'(q).
$$
These are polynomials, with $g_n'(x)=xH_n(1-x^2)$. The coefficients of $Q_n$ are **nonnegative**. Indeed $H_n$ has nonnegative coefficients by the original recursion and $H_n(0)=1$ for $n\ge1$. Differentiating twice gives
$$
    Q_{n+1}(q)=2p_n(q/4)Q_n(q)+\int_0^q H_n(t)Q_n(t)\,dt
                         \qquad (n\ge1).                             \tag{1}
$$
The integral equals $1-(1-q)H_n(q)^2$ by differentiation. Start at $Q_1=1$. Thus $g_n$ is convex on the interval. Its derivative runs from zero to one on $[0,1]$ for $n\ge1$.

Define positive weights $w_l=(2l+1)\binom{2l}{l}/4^l$. Since $\int_0^1 (1-x^2)^l dx=1/w_l$, we have
$$
   \boxed{\displaystyle
   W_n(q)=\int_0^1 Q_n(q(1-x^2))\,dx
       =\sum_{l=0}^{d-1}\Pr(L_n=l)q^l,\qquad
   \Pr(L_n=l)=\frac{[q^l]Q_n}{w_l}.}                                 \tag{2}
$$
The total mass is $g_n'(1)-g_n'(0)=1$.

## 2. The exact meaning of the probabilities

A full plane binary tree is a leaf or an ordered pair of such trees joined to a new root. Height counts edges on a longest root-to-leaf path. The coefficient $t_{n,k}=[c^k]p_n$ counts such trees with $k$ leaves and height at most $n-1$, immediately by $p_{n+1}=c+p_n^2$. The unrestricted number is the Catalan number $C_{k-1}=\binom{2k-2}{k-1}/k$ by expanding the solution $(1-\sqrt{1-4c})/2$. Write
$$
          R_{n,k}=t_{n,k}/C_{k-1}\quad(k\ge1).
$$
The normalized coefficients in (2) satisfy
$$
 \boxed{\displaystyle
   \Pr(L_n=l)=R_{n,l+1}-R_{n,l+2},\qquad
   \Pr(L_n\ge l)=R_{n,l+1}.}                                         \tag{3}
$$
Indeed $[q^l]H_n=(l+1)t_{n,l+1}/4^l$, so the coefficient in $Q_n$ follows by differentiation and the ratio of consecutive Catalan numbers. In particular $R_{n,k}$ is decreasing in the weak sense for fixed $n$. Equation (3) exhibits $p_n$ as the mean of the ordinary Catalan series truncated at a random number $L_n+1$ of terms. The probability at $l$ is positive exactly for $n-1\le l\le d-1$, since (1) propagates the support by all the shifts from one through $d$, and the second term adds no other degrees.

## 3. The limiting law and its moments

For every real $s>0$,
$$
  \boxed{\displaystyle
    \lim_{n\to\infty}\mathbb E (L_n/n^2)^s
     =\frac{8s\sqrt\pi\,\Gamma(s+3/2)\zeta(2s+1)}{(2\pi)^{2s+1}}.}      \tag{4}
$$
In particular the limiting mean is $3\zeta(3)/(4\pi^2)$. We include a proof that controls the tail of the distribution as well as the asymptotic near the critical point.

Set $F_n(y)=n g_n(y/n)$. We first show locally uniform convergence on $|y|<1$ to
$$
                     \phi(y)=y\coth(y/2),\qquad \phi(0)=2 .
$$
For $0<y<1$ use $x=y/n$ and $r_j=(g_j(x)-x)/(g_j(x)+x)$. Then
$$
   \frac{r_{j+1}}{r_j}
           =\frac{1-(g_j(x)+x)/2}{1-(g_j(x)-x)/2}.
$$
For large $n$ the logarithm of this ratio is $-x+O(xg_j(x)+x^2)$, uniformly in $j$. At zero the increments of $1/g_j(0)$ are $1/(2-g_j(0))$, so
$$
 \frac1{j+1}\le g_j(0)\le\frac2{j+2},\qquad
             0\le g_j(x)-g_j(0)\le x .
$$
The last bound uses convexity and the endpoint slope. Summing the logarithms gives $r_n\to e^{-y}$ and the stated real limit.

For complex $y$ use $y=i$ as a majorant. For $0\le j\le n$,
$$
           0\le g_j(0)-g_j(i/n)\le j/(2n^2),\qquad g_j(i/n)\ge0.
$$
Induct using that $v\mapsto v-v^2/2$ is increasing and 1-Lipschitz on $[0,1]$, the perturbation is $-1/(2n^2)$, and $1/(j+1)\ge j/(2n^2)$. The difference $g_n(0)-g_n(y/n)$ has nonnegative coefficients as a polynomial in $-y^2$ by the original $p_n$. Thus $|F_n(y)|\le 2+1/2$ throughout the unit disk. Normality and uniqueness give the claimed convergence, including convergence of derivatives on compact subsets.

Define $X_n=L_n/n^2$ and a finite positive measure $\nu_n=\mathbb E[(w_{L_n}/n)\delta_{X_n}]$. From (2),
$$
    \int e^{-z t}d\nu_n(t)=n^{-1}Q_n(e^{-z/n^2})
       = F_n''\big(\sqrt{n^2(1-e^{-z/n^2})}\big)
                          \longrightarrow \phi''(\sqrt z).           \tag{5}
$$
This is locally uniform near zero, with evenness removing the square root ambiguity. In particular the measures have uniformly bounded exponential moments at some positive exponent. They are tight and every subsequential weak limit has the transform (5) near zero, which determines it uniquely.

For $A_m=(2\pi m)^2$, the partial fractions of the hyperbolic cotangent give
$$
   \phi(y)=2+4\sum_{m\ge1}\frac{y^2}{y^2+A_m},
   \qquad
   \phi''(\sqrt z)=8\sum_{m\ge1}\frac{A_m(A_m-3z)}{(z+A_m)^3}.
$$
The first identity follows also by expanding $\cosh(yt)$ in a Fourier series on $[-1/2,1/2]$ and evaluating at $1/2$. The limit of $\nu_n$ is therefore
$$
               d\nu(t)=8\sum_{m\ge1} A_m(2A_m t^2-3t)e^{-A_m t}\,dt
                    \quad(t>0),                                     \tag{6}
$$
with zero mass at zero. Indeed this series is absolutely summable in $L^1$ even with a small exponential weight, since each term has weighted norm $O(1/A_m)$. Its Laplace transform is (5), so uniqueness identifies the signed series with a positive measure. The transform identity extends to all $z\ge0$ directly by the series.

By Stirling's formula $w_l\sim 2\sqrt{l/\pi}$. The laws of $X_n$ are also tight with a uniform exponential bound, since $w_{L_n}/n$ is bounded below by a positive constant where $X_n\ge1$. On compact subintervals of $t>0$, each weak limit has measure $\sqrt\pi\,d\nu(t)/(2\sqrt t)$ by the uniform asymptotic of the weights there. There is no leftover atom at zero, since by positivity and Tonelli
$$
       \frac{\sqrt\pi}2\int_0^\infty t^{-1/2}d\nu(t)
          =\int_0^\infty\phi''(y)\,dy=1.
$$
Thus the law converges, with convergence of all positive moments. In (6) the integrals after multiplication by $t^{s-1/2}$ are absolutely summable termwise for $s>0$, by $\sum A_m^{-s-1/2}<\infty$. Using $2\Gamma(s+5/2)-3\Gamma(s+3/2)=2s\Gamma(s+3/2)$ gives (4). Interchanging this series at $s=0$ would give an erroneous zero.

Consequently a complete limiting law has an explicit evaluation in familiar constants. The issue is whether this determines the area. [TreeArea](TreeArea.md) tests that inference even with linearly many **exact finite** moments in addition to (4).
