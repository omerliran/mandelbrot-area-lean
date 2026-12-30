# Separating area from harmonic measure with orbit polynomials

Informal mathematics, December 30, 2026. Write $P_j(c)=f_c^j(c)$, $f_c(z)=z^2+c$, $dm=dA/\pi$, $a=m(M)$, and $\mu$ for harmonic probability of the Mandelbrot set from infinity. For $m,N\ge1$ and $r\ge2$ let
$$
 \begin{aligned}
       T_{k,r}(c)&=\frac{P_{k+1}(c)-P_k(c)P_{k-r}(c)}{c}
                  =1+\frac{P_k(c)(P_k(c)-P_{k-r}(c))}{c},\\
       S_{m,r,N}&=\frac1N\sum_{k=m+r}^{m+r+N-1}T_{k,r}.
 \end{aligned}
$$
The $T_{k,r}$ are integer polynomials, including at $c=0$. Each summand and the rational average $S=S_{m,r,N}$ are bounded by 24 on $M$ since $|c|\ge1/4$ on the boundary, $|P_k|\le2$ there and the maximum principle applies. The following estimates are uniform in the gap $r$ and block length $N$,
$$
 \begin{aligned}
   \mu\{|S|>v\}&\le 8e^{-bNv^2}+C v^{-2}2^{-m/5} \qquad(v>0),\\
   \int S\,d\mu&=O(2^{-m/10}),\\
   \int S^2\,d\mu&=\frac1N+O(2^{-m/10}),\qquad
   \int |S|^2d\mu=O(1/N+2^{-m/5}).
 \end{aligned}                                                       \tag{1}
$$
Here $b>0$ and $C$ are absolute. The third expression uses a complex square.

For instance, take $m=r=N=h!$ with $h\to\infty$. Then
$$
        S\ \longrightarrow\
     \begin{cases}
      0&\text{in }L^p(\mu),\\
      1&\text{in }L^p(M,dm)
     \end{cases}
       \qquad (1\le p<\infty).                                     \tag{2}
$$
The first statement follows from (1) and boundedness. For the second, on an attracting component of period $q$, eventually $q\mid r$. The two orbit values $P_k,P_{k-r}$ in each term of the average approach the same cycle phase, uniformly on compact subsets, as their smaller time is at least $m$. Thus $S\to1$ locally uniformly, including near zero by removability and the maximum principle. Now use [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) and bounded convergence. In particular the limit of the unnormalized integral of $S$ on $M$ is $a$. Formula (1) evaluates the exterior averages independently, but (2) prevents substitution of that averaging rule in the area integral.

## 1. Comparing the orbits in one coupling

Let $\Psi$ be the inverse exterior map of $M$ and $\psi_c$ that of the dynamical filled set for $c\in M$, both tangent to the identity. Write $C(\theta)=\Psi(e^{i\theta})$ in radial values. Take a uniform angle $\theta$ and an independent $\delta$ uniform on $[0,2\pi 2^{-m}]$. Put
$$
   a_0=C(\theta+\delta),\qquad c=C(\theta),\qquad
   Y_l=\psi_c(e^{i2^l(\theta+\delta)})\quad(l\ge m).
$$
Both parameters have law $\mu$. Conditional on $\theta$, the starting point $Y_m$ has dynamical equilibrium probability $\mu_c$ and $Y_{l+1}=f_c(Y_l)$. The estimates are
$$
   \|a_0-c\|_{L^2}\lesssim 2^{-m/2},\qquad
   \sup_{l\ge m}\|P_l(a_0)-Y_l\|_{L^2}\lesssim 2^{-m/10}.             \tag{3}
$$
The supremum is outside the norm.

The area theorem gives $\sum_{k\ge1} k|b_k|^2\le1$ for the negative coefficients of either exterior map. Thus the first bound follows from $|e^{ik\delta}-1|^2\le C|k\delta|$ and Parseval. For $D=2^l$, the Laurent series of $P_l(\Psi(w))$ is $w^D$ plus a constant and negative powers and the sum of the squared negative coefficients weighted by the index is at most $D$. Indeed the leading form follows from the [exterior orbit bound](FixedTargetMoments.md#outside-the-mandelbrot-set), and the signed area on each circle of radius greater than one is nonnegative by Green's theorem on its enclosed parameter disk with the polynomial $P_l$.

Put $\eta=2^{-m/5}$ and $c'=\Psi(e^{\eta/D+i(\theta+\delta)})$. Radial change, by $(1-e^{-v})^2\le v$ for $v\ge0$, therefore gives
$$
      \|P_l(a_0)-P_l(c')\|_2\lesssim\sqrt\eta,\qquad
      \|c'-c\|_2\lesssim2^{-m/2}.
$$
By the critical Böttcher identity
$$
            P_l(c')=\psi_{c'}(e^{\eta+iD(\theta+\delta)}).
$$
Here for an escaping parameter $b$ one uses the dynamical exterior inverse at heights greater than $G_M(b)/2$. At a fixed angle and height $\eta$, this inverse is holomorphic in $b$ on $G_M(b)<2\eta$ and uniformly bounded there for small $\eta$. One can start at large height and lift by successive square roots, since the critical height is excluded and the parameter sublevel is simply connected. Boundedness follows also from $q_b(y)=\eta$ and the common escape bound as in [MiddleOrbit §2](MiddleOrbit.md#2-boundary-disintegration).

By [exterior distortion](HeatReal.md#2-exterior-spacing-at-the-two-targets), $G_M(b)\le C\operatorname{dist}(b,M)^{1/2}$ near $M$. Consequently replacing $c'$ by $c$ in this inverse costs $O(|c'-c|/\eta^2)$ pointwise. Use Cauchy on a disk about $c$ of radius comparable to $\eta^2$ when $c'$ is close enough, and the uniform bound otherwise. Finally remove $\eta$ at $c$ with $L^2$ cost $O(\sqrt\eta)$ by the area theorem for $\psi_c$, since the angle is uniform conditional on $\theta$. The total cost is $O(\sqrt\eta+2^{-m/2}\eta^{-2})$, as asserted in (3).

## 2. A reverse martingale calculation

Compare $S(a_0)$ with
$$
       Z=\frac1{Nc}\sum_{k=m+r}^{m+r+N-1}
                      \left(Y_{k+1}-Y_kY_{k-r}\right).
$$
Since both parameter moduli are at least $1/4$ almost surely and all orbit values have modulus at most two, (3) gives $\|S(a_0)-Z\|_2\lesssim2^{-m/10}$, independently of how far the block extends.

Conditional on $\theta$, the point $Y_l$ has mean zero given the whole future from time $l+1$. Indeed the two preimages in the equilibrium law have equal probabilities and are opposite. Equivalently the two angular preimages under doubling differ by $\pi$ and $\psi_c$ is odd. Thus both $Y_{k+1}$ and $Y_{k-r}Y_k$, as separate sequences indexed by increasing $k$, are reverse martingale differences. Use the future starting at $k+1$ and at $k-r$ respectively. Each has conditional mean zero given the next future. Their real and imaginary parts after division by $c$ are bounded in absolute value by 16.

Azuma's inequality on each reversed finite sum and a union bound give $\Pr(|Z|>v/2)\le8e^{-bNv^2}$ for some absolute $b>0$. This proves the first estimate in (1) by Chebyshev on the coupling error. Also $\mathbb E Z=0$ and $\mathbb E |Z|^2=O(1/N)$ by orthogonality in each sum, giving the statements for $S$ and $|S|^2$.

For the complex square compute conditionally on $\theta$, suppressing that conditioning in the notation. Since distinct times have zero product mean and $Y_l^2=Y_{l+1}-c$,
$$
    \mathbb E Y_{k+1}^2=-c,\qquad
    \mathbb E (Y_{k-r}^2Y_k^2)=c^2.
$$
Within each separate sum the off-diagonal products average to zero. The cross terms $\mathbb E Y_{l+1} Y_{k-r}Y_k$ vanish by the earliest factor unless $l+1=k-r$. Even then $\mathbb E (Y_{k-r+1}-c)Y_k=0$ since $r\ge2$. Hence
$$
             \mathbb E[Z^2\mid\theta]=\frac{1-1/c}N.
$$
The mean of $1/c$ is zero by the exterior mean-value formula, since $1/\Psi$ is bounded and vanishes at infinity. Boundedness of $Z,S$ and (3) now finish the proof of (1).



## 3. A finite sum using only separated frequencies

There is a consequence for the normalized area $a$. We can use a single $T$ instead of the averages. It need only converge weakly on the exterior circle. In fact we can prove the required cancellation directly by Laurent coefficients, without the probability estimates.

Write
$$
     \Psi(w)=\sum_{n\le1}x_n w^n,\qquad
        x_1=1,\quad x_0=-1/2,\quad x_{-j}=b_j\quad (j\ge1).
$$
These coefficients are real. Take
$$
 \begin{aligned}
    m&=h!,\quad k=2m,\quad D=2^k,\quad L=2^m=\sqrt D,\\
    A_q&=[w^q]\frac{w^{2D}-w^D P_m(\Psi(w))}{\Psi(w)} .
 \end{aligned}
$$
Then
$$
 \boxed{\displaystyle
    a=-\lim_{h\to\infty}\sum_{q=L+1}^{2D-1}
          q A_q \sum_{n=-2D}^1 x_n x_{n-q}.}                        \tag{4}
$$
Every input is rational and all products in the inner sum have index gap greater than $L$. In particular neither the diagonal area formula nor a matrix inverse occurs on the right. This equality supplies a test for a proposed evaluation of the area. It still contains an unevaluated limit.

### Stokes' formula in Fourier coefficients

For $q\ge0$ define
$$
   H_q=\sum_{n\le1}x_nx_{n-q},\qquad
   W=2\Re(e^{-i\theta} C(\theta))-1
        -\sum_{j\ge1}\left|\sum_{l\ge j} b_l e^{-il\theta}\right|^2 .
$$
In particular $H_q$ is the Fourier coefficient of $|C|^2$ at $q$. The sum of squares defining $W$ converges in $L^1(d\sigma)$ for angular probability $\sigma$, by $\sum l b_l^2\le1$. For a polynomial $B$ and $B_q=[w^q]B(\Psi(w))$ we have
$$
       \int_M B\,dm=\int B(C)W\,d\sigma
                         -\sum_{q=1}^{\deg B}q H_q B_q.             \tag{5}
$$

To prove this, first use $X(\theta)=\Psi(\rho e^{i\theta})$ with $\rho>1$ and replace $x_n$ by $y_n=\rho^n x_n$. The complex angular density $R=\bar X X'/i$ has Fourier coefficients
$$
    R_q=\sum_n n y_n y_{n-q},\qquad
    R_{-q}=R_q-q H_q(\rho),\qquad H_q(\rho)=\sum_n y_n y_{n-q}.
$$
Retain $R_q$ for $q\ge0$ and use $R_q$ also for index $-q$ when $q>0$. The resulting real function is
$$
      W_\rho=2\rho\Re(e^{-i\theta}X)-\rho^2
           -\sum_{j\ge1}\left|\sum_{l\ge j} y_{-l}e^{-il\theta}\right|^2 .
$$
Indeed the $n=1$ term gives the first two terms and a negative index $n=-l$ occurs in exactly $l$ of the tail squares. The integral of $B$ against $dm$ inside the level curve equals $\int B(X)R\,d\sigma$ by Stokes. Replacing $R$ by $W_\rho$ therefore requires subtracting $\sum_{q>0}qH_q(\rho)\rho^q B_q$. Now $W_\rho\to W$ in $L^1$, since the tails converge in $L^2(\sigma,\ell^2)$ by Parseval. The polynomials on the curves stay bounded and converge almost everywhere to $B(C)$. The enclosed disks decrease to $M$. This proves (5).

### Two gaps in the spectrum

For $j\ge0$ one has
$$
          P_j(\Psi(w))=w^{2^j}+O(w^{1-2^j})\qquad(w\to\infty).
$$
Indeed the first term and the absence of smaller positive powers were used in §1. Square the expansion, add $\Psi$ and use the same absence for $j+1$ to obtain the error term.

Set $B=T_{k,m}$ and $V=P_m(\Psi)/\Psi$. Then
$$
       B(\Psi)=w^{2D}/\Psi-w^D V+O(w^{L-D}).
$$
In particular $B_q=A_q$ for $q>0$. We use the seminorm
$$
      [F]^2=\sum_{j\in\mathbb Z}|j|\,|\widehat F(j)|^2 .
$$
By Parseval this equals the double integral of
$|F(u)-F(v)|^2/|u-v|^2$ on the circle with product probability, since the corresponding integral on each monomial of index $j$ is $|j|$. The area theorem gives $[C]^2\le2$, and §1 gives $[P_m(C)]^2\le2L$. Thus
$$
       [1/C]^2+[|C|^2]^2=O(1),\qquad [V]^2=O(L)
$$
in boundary values, by the difference formula, $1/4\le |C|\le2$ and $|P_m(C)|\le2$. For $|q|\le D/4$ only coefficients at negative indices of absolute value at least $3D/4$ enter $B_q$ for large $h$. Hence
$$
       \sum_{|q|\le D/4}|B_q|^2=O(L/D).
$$
Together with $|B(C)|\le24$ this proves weak-* convergence to zero in $L^\infty(d\sigma)$ by trigonometric approximation of any $L^1$ test. In particular the first term on the right of (5) tends to zero. Also $\sum_{q=1}^L q|B_q|^2=O(1)$ since $L^2=D$. Its pairing with the fixed square summable vector $(\sqrt q\,H_q)_{q\ge1}$ tends to zero by coordinate convergence. This removes the low frequencies in (4).

### A linear cutoff suffices

For $q>0$ the omitted part of $H_q$ after cutting at $n=-2D$ is the Fourier coefficient at $-q$ of
$$
       F=\left|\sum_{l>2D}b_l e^{-il\theta}\right|^2,\qquad
       \|F\|_1=o(1/D).
$$
The polynomial $\sum_{q=1}^{2D-1} qB_q w^q$ on the unit circle is the convolution of $B(C)$ with
$$
                  w(1+w+\cdots+w^{2D-1})^2
$$
since $B(\Psi)$ has no powers higher than $2D-1$. This kernel has $L^1$ norm $2D$. Removing the terms through $L$ costs at most $24\sum_{q=1}^L q=O(D)$ in the uniform norm. The total error from cutting $H_q$ is consequently $o(1)$. By the same interior argument as for (2), $\int_M B\,dm\to a$. This finishes (4).

For the rational inputs take $s$ with $d=2^s>4D+2$. Solve
$$
       v^dP_s(Y/v)=1\bmod v^{4D+2},\qquad Y(0)=1.
$$
At $v=0$ the derivative in $Y$ is $d$ at $Y=1$, and $Y=v\Psi(1/v)$ solves the equation to this precision by the Laurent gap. Successively solving over the rationals gives all needed $x_n$.


The [finite checks](check_orbit_average.py) compare the signed integral of a primitive on truncated Laurent curves with the two parts of (5). They also check the Laurent gap, projection to positive powers and split of the coefficient tails. Formula (4) gives a finite truncation for each $h$ in the spirit of [the positive shifts](Shift.md#5-one-positive-shift-with-a-varying-polynomial). The convergence of the tests uses the same interior cycle phases, so these are compatible expressions for one mass.
