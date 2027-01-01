# The grid point at zero

Informal proof, 1 January 2027. A fixed polynomial weight can isolate a difference of two adjacent return times. The coefficient of the adjacent time is $-1/16$. We give a reason this term keeps appearing and show how to remove it using a divided difference at the negative tip. Both calculations use only the critical polynomials and the [derivative stopping estimate](DerivativeTiming.md#5-a-small-derivative-forces-a-small-mark).

## 1. Two formulas

Use $dm=dA/\pi$ and
$$
 \begin{aligned}
 P_0&=c,\qquad P_{i+1}=P_i^2+c,\qquad J_0=1,\qquad J_{i+1}=2P_i J_i,\\
 Q_i&=(1-P_i/2)/(c+2)\quad(i\ge1),\qquad
 U_k(t)=\int_{\mathbb C}e^{-t|J_k|^2}dm\quad(k\ge1).
 \end{aligned}
$$
For convenience put $U_0(t)=0$ by definition. For integers $m\ge2$, $N\ge m+1$ and fixed $t>0$, let
$$
    h=4^{-m},\qquad
    k_j=\left\lfloor\frac N{m+j+1}\right\rfloor,\quad
    r_j=N-k_j(m+j+1),\qquad A_j=U_{k_j}(16^{r_j}t)\qquad(j\ge-1).
$$
With $a=|M|/\pi$, we have $A_0\to a$ whenever $N=k(m+1)$ and $k\to\infty$ by [DerivativeTiming §1](DerivativeTiming.md#1-a-single-temperature). In general $0\le A_j\le4+1/(4t)$ by escape beyond two.

Write $\mathcal I_N(B)=\int_{\mathbb C} B(c)e^{-t|J_N(c)|^2}dm(c)$. Both assertions below hold uniformly over $N\ge m+1$ as $m\to\infty$.
$$
 \boxed{\displaystyle
 \mathcal I_N\left(\frac{405}8 h Q_m^5
                  (1+P_m/2)(1+52P_m/7)\right)
                          = A_0-\frac{A_1}{16}+o(1).}               \tag{1}
$$
For the second assertion put
$$
          D_N(c)=\frac{1-J_N(c)/J_N(-2)}{c+2},
                   \qquad J_N(-2)=-4^N .
$$
This is a polynomial, including at $-2$. Then
$$
 \boxed{\displaystyle
 \mathcal I_N\left(\frac{27}{14}h Q_{m+1}
           (736 Q_{m-1}^2-53 Q_m^2)D_N^2\right)=A_0+o(1).}         \tag{2}
$$
All the factors in both formulas are polynomials over the rationals with no root labels. The integrals are real by conjugation. The first uses degree $7\cdot2^m-5$ in the insertion. The second uses the late product in a divided difference, but §5 will replace this by early data alone. Its degree relative to $2^m$ can grow arbitrarily slowly.

For example at $N=(m+1)^2$ one has $k_1=m$, $r_1=1$. The two limits are $15a/16$ and $a$. At $N=k(m+1)$ with $k\to\infty$, $k=o(m)$, the second layer has $k_1=k-1$, $r_1=m+2-k$. Its contribution vanishes by the multiplier threshold, and both limits equal $a$. For the finite test $N=m+1$ both give $1/(4t)$.

## 2. Why the apparent pole is harmless

Let $Y=J_N$ and $B$ be either insertion. On $|Y|\le y$,
$$
  |P_i|\le C(1+y)^2\quad(0\le i\le N),\qquad
  |hQ_{m+e}|\le C(1+y)^2\min(1,h/|c+2|)\quad(e=-1,0,1).
$$
Use the inverse estimate at the beginning of DerivativeTiming §5, and outside $|c|\le4$ use the product for $P_{N-1}$ and one additional squaring. For the inner disk use local uniform cosine convergence with the removable value at $-2$. Likewise
$$
            |D_N|\le C(1+y)\min(4^N,|c+2|^{-1}).
$$
Indeed $4^{-N}J_N(-2+4^{-N}u)$ is locally bounded by the product estimates of [BranchProjector §3](BranchProjector.md#3-the-error-over-the-entire-fiber). This gives the first bound at $|c+2|\le4^{-N}$ by Cauchy's estimate. Elsewhere use the numerator.

For $\delta=4^{-b}$ with $b\le N$, $b$ sufficiently large, the area estimate we need is
$$
         m\{|c+2|\le\delta,\ |Y|\le y\}
                      \lesssim\delta^4(1+y)^8 .                    \tag{3}
$$
For $y\le\delta^{-1/4}$ apply the proof of DerivativeTiming (13) at scale $\delta$. Indeed the only size requirements there are that a product over $N$ ordinary marks exceeds $y$ and the stopping threshold $D_0\delta\max(1,y)$ is below $B_0\sqrt\delta$ for a fixed large $B_0$. The first uses $1.9^N\ge1.9^b$ and $1.9>\sqrt2$. This gives even exponent two in (3). Above that range use the disk area $\delta^2$.

On $\delta/4\le|c+2|\le\delta$, restricted to $|Y|\le y$, the integral of $|B|$ is therefore bounded by
$$
             C(1+y)^{24}
              \begin{cases}
                    h/\delta,&\delta\ge h,\\
                    (\delta/h)^2,&4^{-N}\le\delta\le h .
              \end{cases}                                         \tag{4}
$$
For the first line both weights cost at most a polynomial in $1+y$ times $h/\delta^5$ before integration. For the second line the double pole costs at most $C(1+y)^8 h^{-2}\delta^{-2}$, while the first weight costs at most $C(1+y)^{14}h^{-4}$. The innermost disk $|c+2|\le4^{-N}$ satisfies the second bound at $\delta=4^{-N}$ by the cap on $D_N$. Outside a fixed small disk the bound $C h(1+y)^{14}|c+2|^{-5}$ is integrable. Thus summing geometric tails, followed by unit bands in $y$ with the Gaussian, allows restriction to $|Y|\le y_0$, $\epsilon\le |c+2|/h\le1/\epsilon$ with arbitrarily small absolute error by choosing $y_0$ large and then $\epsilon$ small. There is no exchange involving an unregularized integral at the pole.

## 3. From the orbit to an odd grid

On writing $u=(c+2)/h$ introduce $T=3\pi^2/8$ and
$$
          t_{j,q}=T(q2^{-j})^2,\qquad j\in\mathbb Z,\quad
                                   q\ge1\ \text{odd}.
$$
The argument for DerivativeTiming (14) applies on the fixed annulus in §2. Up to arbitrarily small area in units of $h^4$, the bounded-terminal region lies in a finite list of charts centered at the simple zeros of $P_{m+j}$ with $u\to t_{j,q}$. In such a chart take $w=X_{m+j}=J_{m+j+1}/2$ as coordinate in a fixed disk. By the slope in [BranchProjector §2](BranchProjector.md#2-a-rational-choice-for-the-critical-orbit), with the scale $4^{-m-j}$,
$$
          \frac{dc}{dw}\sim h^2 t_{j,q}4^{-j}.
$$
A sufficiently large fixed $w$ disk covers each of the needed disks of radius $O(h^2)$ in parameter space. One can enlarge the list and each fixed disk before taking limits, using disjointness for every finite list and the absolute error estimates of §2.

Let $\phi(u)$ be the limiting weight $h^4 B(-2+hu)$ away from zero for the first formula. In the second take this limit after dropping the factor $(1-Y/J_N(-2))^2$ in the numerator. This is legitimate on the fixed chart disks inside the integral because
$$
  \sup_{Y\in\mathbb C} e^{-t|Y|^2}
       \left|(1-Y/J_N(-2))^2-1\right|=O_t(4^{-N})
$$
and on each retained disk the remaining rescaled factors are uniformly bounded. Put
$$
      \eta(v)=(Tv^2)^2\phi(Tv^2).
$$
The value at $v=0$ is by continuity. On the chart the rescaled Jacobian times the insertion thus gives $16^{-j}\eta(q2^{-j})$. The Gaussian comparison of DerivativeTiming §§2–5 at this index gives $A_j$ after integration in $w$ and removal of its disk cutoff. If $k_j=0$, use (4) of DerivativeTiming with prefix length $N$ at depth $m+j$ to get divergence of $|J_N|$ on each fixed target disk. In particular the zero convention is correct. Defining $A_j=0$ at $j<-1$ is harmless here since the two weights calculated below vanish at those labels. We have obtained
$$
   \mathcal I_N(B)=\sum_{j\in\mathbb Z} C_j A_j+o(1),\qquad
   C_j=16^{-j}\sum_{q\ {\rm odd}>0}\eta(q2^{-j}).                   \tag{5}
$$
The absolute series for each example is summable since the functions below are $O((1+|v|)^{-6})$ and the $A_j$ are uniformly bounded. This and the absolute tails in (4) justify exhaustion by finite lists.

## 4. What a regular profile loses

Suppose $\eta$ is even and continuous, $O((1+|v|)^{-2-\delta})$ for some $\delta>0$, with continuous Fourier transform supported in $[-B,B]$ in cycles per unit. Suppose also that $\eta(n2^b)=0$ for every nonzero integer $n$ at some fixed $b$. Put
$$
 S_j=\sum_{n\ge1}\eta(n2^{-j}),\qquad
 16^j C_j=S_j-S_{j-1}.
$$
Thus $S_j=0$ for $j\le-b$. Whenever $2^j\ge B$,
$$
         S_j=2^{j-1}\int_{\mathbb R}\eta(v)\,dv-\frac{\eta(0)}2 .     \tag{6}
$$
Indeed periodize on the lattice with spacing $2^{-j}$. Absolute uniform convergence gives a continuous function with Fourier coefficients $2^j\widehat\eta(n2^j)$. Only the constant coefficient survives, including at equality by continuity at the support edge. Evaluate at zero and separate the zero sample.

It follows that $C(z)=\sum_j C_j z^j$ has a rational continuation, a Laurent polynomial plus a geometric tail with ratio $z/8$. In particular
$$
       C(z)=(1-z/16)\sum_j S_j (z/16)^j,\qquad
                    \boxed{C(16)=-\eta(0)/2.}                       \tag{7}
$$
The first equality is initially inside the convergence annulus. At $16$ use (6) and continuation, since the ordinary sum there need not converge. The constant term $-\eta(0)/2$ on the long tail is precisely what cancels the zero of $1-z/16$.

If $\phi$ is bounded at zero in (5), then $\eta(0)=0$. Thus no finite linear combination of such profiles satisfying the assumptions here, even with fixed integer shifts of the layers, has the coefficient sequence $\mathbf1_{\{j=0\}}$. This is a restriction on the coefficients in (5). It does not exclude special identities among the actual $A_j$ or statements on particular schedules.

### The adjacent difference

For (1) set $x=\cos(\pi v/2)$. The cosine limit gives
$$
   \eta(v)=\frac{405}{8}\frac{(1-x)^5(1+x)(1+104x/7)}{(Tv^2)^3}.
$$
It vanishes at zero and at every nonzero even integer. Its Fourier support lies in $[-7/4,7/4]$. For example factor off $(1-x)^3/v^6$ as a constant times $\operatorname{sinc}^6(\pi v/4)$ where $\operatorname{sinc}(z)=\sin z/z$ with removable value one. Each such factor has support in $[-1/8,1/8]$ by the Fourier representation as a uniform average of exponentials. The remaining polynomial in $x$ has degree four.

At $j=0$ the odd terms give $C_0=(405/8)T^{-3}(1-2^{-6})\zeta(6)=1$. To compute $C_1$, the values of
$$
       4T^{-3}\sum_{q\ {\rm odd}>0}q^{-6}(1-\cos(\pi q/4))^b
$$
for $b=5,6,7$ are $47/25920,37/12960,83/17280$ by [TemperatureLayers (3)](TemperatureLayers.md#2-summing-the-odd-squares). Denoting these by $a_5,a_6,a_7$, we get
$$
   C_1=\tfrac{405}8\left(2a_5-a_6+
                     \tfrac{104}7(2a_5-3a_6+a_7)\right)=-1/16 .
$$
Thus $S_1=S_0+16 C_1=0$. Since (6) applies already at $j=1$ and $\eta(0)=0$, all later $S_j$ vanish. This proves (1).

There is a stable inversion that does not require the late divided difference. Let $B_{m,N}$ denote the left side of (1) for $m<N$ and set it to zero for $m\ge N$. Then
$$
           A_0=\sum_{b=0}^{N-m-1}16^{-b} B_{m+b,N}+o(1).            \tag{8}
$$
Indeed shifting $m$ shifts $A_0$ to $A_b$, and (1) telescopes with a final zero by the convention for $U_0$. The uniform error is amplified by at most $16/15$. Since the $B_{m,N}$ are uniformly bounded for large $m$, truncation after $L$ terms costs $O_t(16^{-L})$ in addition to the $o(1)$. This gives a controlled sequence of finite combinations even if choosing $L$ to grow arbitrarily slowly.

### Restoring the zero sample

For (2), with $u=Tv^2$, the limits of $hQ_{m+1}$, $hQ_m$, $hQ_{m-1}$ are
$$
     \tfrac43\operatorname{sinc}^2(\pi v/2),\qquad
     \tfrac13\operatorname{sinc}^2(\pi v/4),\qquad
     \tfrac1{12}\operatorname{sinc}^2(\pi v/8)
$$
respectively. The two powers of $c+2$ in the denominator of the divided difference cancel the $u^2$ in the definition of $\eta$. Consequently
$$
   \eta(v)=\tfrac27\operatorname{sinc}^2(\pi v/2)
             \left(46\operatorname{sinc}^4(\pi v/8)
                       -53\operatorname{sinc}^4(\pi v/4)\right).
$$
This time $\eta(0)=-2$. Again every nonzero even integer is a zero, and the Fourier support is contained in $[-1,1]$.


For the integral, interpret each sinc in the Fourier representation as the characteristic function (in cycles) of a centered uniform random variable. Two copies for $\pi v/2$ give triangular density $2-4|x|$ on $[-1/2,1/2]$. The remaining four copies give the distribution of $S/8$ or $S/4$ where $S$ is the sum of four independent uniforms on $[-1/2,1/2]$. Both have support within the triangle. By symmetry and cutting the simplex at the four faces of the unit cube,
$$
 \mathbb E|S|=2\int_{[0,1]^4}(2-\textstyle\sum x_i)_+\,dx
                 =2(2^5-4)/5!=7/15 .
$$
Thus by Fourier inversion the two product integrals are $2-4(7/15)/8=53/30$ and $2-4(7/15)/4=23/15$. Their indicated combination is zero. Hence (6) gives $S_j=1$ for $j\ge0$ while $S_j=0$ for $j<0$. Taking differences proves (2).

[The exact check](check_grid_transfer.py) also computes both sequences directly from odd cosine sums, independently of the Fourier support argument.

## 5. Using only an earlier product

Fix integers $L_m\to\infty$ with $1\le L_m\le 4^m$. In (2) we may replace $D_N$ by the polynomial
$$
             \boxed{\displaystyle
       D_{m,L_m}=\frac{1-(-hJ_m)^{L_m}}{c+2}.}                      \tag{9}
$$
The whole insertion now has degree at most $(4+2L_m)2^m-5-2L_m$, independent of the later observation time. Alternatively one may use $D_b=(1+4^{-b}J_b)/(c+2)$ for $b=\min(N,m+s_m)$ with arbitrary positive integers $s_m\to\infty$.

Here are the bounds for the substitution. For $1\le i\le N$ and $|Y|\le y$,
$$
               4^{-i}|J_i|\le\max(1,4^{-i}y).
$$
An excess of the product over $4^i$ forces a mark of modulus above two. All following derivative factors then have modulus above four. Thus the power in (9) has modulus at most $e^y$, using $L_m\le4^m$ and $\log x\le x$. In (4) a factor of $C e^{2y}$ is harmless under the Gaussian.

For the last disk in §2 we give a separate check. Fix $c_0>0$ sufficiently small. The part $c_0 4^{-N}\le|c+2|\le4^{-N}$ still uses the numerator bound and (3). In the remaining disk $|Y|\ge4^N/2$ and for every $i\le N$ with $i\ge1$ we have
$$
                |1+4^{-i}J_i|\lesssim4^i|c+2|.
$$
These follow from the same uniform local bound and Cauchy estimate as for $D_N$. Factoring the difference of powers gives
$|D_{m,L_m}|\lesssim L_m4^m e^y\lesssim (1+y)4^N e^y$ since $L_m\le4^m\le2y$. Also $|D_b|\lesssim 4^N$. Thus the bound for the innermost disk still applies up to the integrable extra factor.

It remains to check each fixed chart in §3. There
$$
              -hJ_m\to \operatorname{sinc}(\pi q2^{-j}/2)
$$
by the product limit, uniformly on a fixed $w$ disk. Its limit has modulus strictly less than one. In the clipped construction either $b=N$ or the product includes $P_{m+j}=O(h)$ for all large $m$. In the latter case its normalized modulus is $O(h)$ if all the marks in it have modulus at most two, and otherwise bounded by $4^{-b}|Y|$. After Gaussian damping these estimates allow either numerator in the divided differences to be replaced by one, as in §3. This proves both variants.

Every fixed power in (9) gives a regular profile and loses the zero sample of §4. When $L_m$ grows, the profiles converge away from zero on the real grid. The annulus estimates make that convergence sufficient. They do not require uniform convergence at zero.

## 6. What this evaluates

For each fixed $k$ the formulas transfer a late Gaussian test to one on the shorter product, and the same estimates hold through the passage to arbitrarily many returns. The cancellation is specific to the cosine scaling, the critical derivative at $-2$ and the occurrence of the same quadratic dynamics after return. Replacing the orbit by a monomial on a disk loses these ingredients.

The [two-time converse](GridConverse.md) shows that even varying the coefficients with $m$ cannot give a uniform transfer with bounded relative degree and absolute localization. It uses two early observations on the actual critical products.

The rational numbers in (1) and (2) normalize local mass. Neither calculation evaluates the mass on the return plane. For instance at $N=(m+1)^2$ substitution of the known return limits into (1) gives exactly $a-a/16$. Restoring the zero sample in (2) gives $a$ with no second scalar relation. An independent evaluation of the inserted integral, or an identity connecting it to a known quantity with a surviving nonzero coefficient of $a$, is still needed. No closed form or Lean proof of such an evaluation is asserted.
