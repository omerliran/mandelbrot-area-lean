# Matching two inverse branches of the critical orbit

Informal mathematics, 1 January 2027. Write $dm=dA/\pi$, $a=m(M)$ and
$$
       P_0(c)=c,\qquad P_{n+1}=P_n^2+c,\qquad
       Y_0(t)=t,\qquad Y_{n+1}=Y_n^2-t .
$$
For $n\ge1$, $Y_n(t)=P_n(-t)$ and $d=2^n$. We show that a single real Laplace transform of the critical orbit has the exact signed first moment
$$
   \boxed{\displaystyle
      \int_{\mathbb R} s A(s)^2\,ds
            =m\{|Y_n-B|<R\}+d\,m(U(\mathbb D)).}                       \tag{1}
$$
Here $B\ge0$ is arbitrary, $R=B-y_*$ with $y_*$ the most negative critical value, and $U$ is one specified inverse branch. Both terms are nonnegative. Every translated frequency lattice of spacing at most $d/(d-1)$ gives the same moment, including the endpoint. A shift by $d$ describes exactly how it changes with $B$.

[SeamArea](SeamArea.md) computes a zeta value from two choices of $B$. [SeamLimit](SeamLimit.md) tracks the terms of (1) separately when $B$ grows exponentially in $d$. In that regime the missing mass is spread over exponentially many frequencies and can be resolved by residue class. The finite evaluation of $a$ remains open.

## 1. Inverses at the two ends of the real ray

Take $n$ sufficiently large. By [Collar, equations (I) and (II)](Collar.md#critical-values-near-the-escape-radius), with the index there equal to $n+1$, the unique critical value of largest modulus is $y_*<0$. Its critical point $t_*$ is real and simple and
$$
              2-t_*\sim 2+y_*\sim\frac{3\pi^2}{2d^2}.
$$
There is no higher real critical point. Indeed $Y_n'$ is positive on $[2,\infty)$ by the recurrence. Between $t_*$ and 2 use the convergence, with derivatives, of $Y_n(2-v/d^2)$ to $2\cos\sqrt{2v/3}$ on compact sets from the same proof. The first zero of the derivative of the limit is simple, at $3\pi^2/2$.

Let $V$ be the increasing inverse on $(y_*,\infty)$, so $V(2)=2$. This branch is holomorphic on $\mathbb C\setminus(-\infty,y_*]$ and takes the upper half-plane into itself. To see this, for $\Im z>0$ take $n$ square roots starting at $w_0=z$ with
$$
                   w_{j+1}=\sqrt{t+w_j}.
$$
For $\Im t\ge0$ use the roots with positive real and imaginary parts. The map $t\mapsto w_n$ sends a sufficiently large closed upper half-disk strictly inside itself, since each square root has modulus $O(\sqrt L)$ there for disk radius $L$ tending to infinity. It has a fixed point by the fixed point theorem on compact convex sets. Any fixed point in the upper half-plane is unique and has derivative of modulus less than one by the Schwarz lemma in a disk coordinate, since the image lies in the first quadrant. This gives a holomorphic fixed point solving $Y_n(t)=z$. For $z>2$ and nearby points of the upper half-plane it is the branch $V$, by positivity of the intermediate roots on the real ray and $V'(z)>0$ there. Continue along $(y_*,\infty)$ by the inverse function theorem and reflect. Near $y_*$ this branch has a simple square root singularity.

Put $r=R^{1/d}$ and define
$$
  U(z)=V(B+Rz),\qquad
  Y_n(X(w))=B+Rw^d,\qquad X(w)=r w+\tfrac12+O(w^{-1}).
$$
The constant $1/2$ follows from the coefficient $-d/2$ of $t^{d-1}$ in $Y_n$. The map $U$ is univalent on the unit disk. The map $X$ is univalent on $|w|>1$ and covers $\{|Y_n-B|>R\}$ since every critical value lies in the closed disk of center $B$ and radius $R$. Indeed over the exterior the inverse sheets are permuted cyclically on a single turn by the monodromy at infinity. The substitution $w^d$ makes them single valued. The different rotations $w\mapsto e^{2\pi i j/d}w$ give all $d$ distinct roots. Both $X$ and $U$ are continuous up to the circle, with only analytic or square root behavior there. In particular the possible singularities of $X$ are over $w^d=-1$.

On the sector $|w|>1$, $|\arg w|<\pi/d$ we have
$$
                 X(w)=V(B+Rw^d)
$$
by the common positive branch. Consequently on $[-\pi,\pi]$ the function
$$
         F(\theta)=X(-e^{i\theta})-U(e^{id\theta})
$$
vanishes for $|\theta|\ge\pi-\pi/d$, and the support reaches both endpoints of the remaining interval. Indeed across either first square root the inside and outside continuations follow opposite sides and have different signs of the square root. Define
$$
                    A(s)=\frac1{2\pi}\int_{-\pi}^{\pi}
                                    F(\theta)e^{-is\theta}\,d\theta .
$$
It is entire and real on the real line, of exponential type at most $\pi(1-1/d)$, and $O_{n,B}((1+|s|)^{-3/2})$ there. To check decay integrate once by parts. Near a square root the derivative is $O(|\theta-\theta_0|^{-1/2})$. Integrate this absolutely within $1/|s|$ of the endpoint and by parts again outside, using the second derivative bound of order $-3/2$. The same decay holds for integer coefficients of either boundary map.

## 2. Two positive integral formulas before multiplying by a sine

For $1<\Re s<d$ we have
$$
 \boxed{\displaystyle
          A(s)=\frac{\sin\pi s}{\pi s}
             \int_{V(B)}^\infty
                   \left(\frac{Y_n(t)-B}{R}\right)^{-s/d}dt .}         \tag{2}
$$
The change of variable $t=V(B+R e^{du})$ turns the integral into a bilateral Laplace transform of $dt/du$. For $u<0$ use $U(e^{du})$, for $u>0$ use $X(e^u)$. Write $x_k=[w^k]X$, $v_j=[z^j]U$ and $g_k=x_k-[w^k]U(w^d)$, setting absent coefficients to zero. Integration term by term gives
$$
                       \sum_k\frac{k g_k}{s-k}
                       =s\sum_k\frac{g_k}{s-k},
$$
where $\sum_k g_k=0$ by matching at $w=1$. The integrated absolute values are summable by the preceding coefficient bound, omitting the differentiated constants. The Fourier coefficients of $F$ are $(-1)^k g_k$. Integrating each mode gives (2), including the sign.

Let $\rho(y)=\Im V(y+i0)/\pi$ for $y<y_*$. A second form extending the real integral past the bound $d$ is
$$
  \boxed{\displaystyle
           A(s)=\frac{\sin\pi s}{\sin(\pi s/d)}
                     \int_0^\infty e^{-su}\rho(B-R e^{du})\,du,
               \quad \Re s>1 .}                                       \tag{3}
$$
Use removable values for the trigonometric quotient. In fact, differentiation of the cut formula gives
$$
       V'(B+y)=\int_R^\infty\frac{\rho(B-x)}{(x+y)^2}\,dx
                        \qquad(y\ge0).
$$
This follows from the Cauchy formula around the slit since $V(z)=O_n(1+|z|^{1/d})$ and it is bounded near any finite branch point, with conjugate boundary values. Substitute $Y_n(t)=B+y$ in (2). For $\alpha=s/d$ integrate $y^{-\alpha}/(x+y)^2$ over the positive ray to obtain $x^{-\alpha-1}\pi\alpha/\sin(\pi\alpha)$. Absolute convergence holds in the initial strip. Put $x=R e^{du}$ and continue by convergence on $\Re s>1$. In particular (3) is strictly positive after removing its sine quotient for real $s>1$, by the local square root at $y_*$. The only zeros of $A$ in that real interval are the simple zeros at integers not divisible by $d$.

## 3. The moment and the exact shift

For every $0<h\le d/(d-1)$ and $\sigma\in\mathbb R$, set $s_j=\sigma+jh$. Then
$$
  \boxed{\displaystyle
         h\sum_{j\in\mathbb Z}s_j A(s_j)^2
           =\int_{\mathbb R}s A(s)^2ds
           =r^2-\sum_{k\ge1}k x_{-k}^2+d\sum_{j\ge1}j v_j^2.}         \tag{4}
$$
Here the integration and the sums converge absolutely. Indeed on $[-\pi/h,\pi/h]$ the Fourier coefficients of $e^{-i\sigma\theta}F(\theta)$ in frequencies $jh$ are $h A(s_j)$. Its endpoint values are zero. Pair the Fourier series against the integrable derivative, using absolute uniform convergence and integration by parts, and include the constant shift. The result is
$$
          h\sum_j s_j A(s_j)^2
            =\frac1{2\pi}\int_{-\pi}^\pi
                   \overline{F(\theta)}\,(-iF'(\theta))\,d\theta .
$$
Average in $\sigma$ over one period to obtain the integral in (4). At $h=1,\sigma=0$ the spectra are disjoint except at zero, so we obtain the right side of (4). The exterior area formula on $X$ and the interior one on $U$ prove (1). For the exterior formula use circles tending to one from above. Their enclosed sets decrease to the lemniscate with its boundary, which has planar measure zero. Another exact cancellation is $x_{-jd}=0$ for every $j\ge1$ by summing $X$ over its $d$ rotations and using the constant sum $d/2$ of the roots.

Let $\beta=\log R$, so $B=e^\beta+y_*$. A dot denotes differentiation in $\beta$ at fixed depth. Then
$$
  \boxed{\begin{aligned}
       d\dot A(s)&=s A(s)+(s+d)A(s+d),\\
       \frac{d}{d\beta}\int_{\mathbb R}s A(s)^2ds
                &=d\int_{\mathbb R}\dot A(s)^2ds .
  \end{aligned}}                                                       \tag{5}
$$
For the first formula differentiate $Y_n=B+R e^{id\theta}$ along either boundary map. This gives
$$
         d\dot F=(1+e^{-id\theta})(-iF').
$$
At a branch point the factor vanishes and the product is continuous. Locally in $B$, the expansions in square roots have fixed angular locations and coefficients analytic in $B$, by the simple critical point and the uniform separation from the other critical values. Thus differentiation under the Fourier integral is valid and integration by parts gives the first identity. The same bounds as for $A$ hold for $\dot A$ locally in $B$. At zero one may take the right derivative.

For the second formula use $D=-iF'$. The potentially divergent integral of $|D|^2$ by itself is unnecessary. Indeed
$$
        2\Re(\overline{\dot F}D)
           =\frac{2+2\cos(d\theta)}d |D|^2
           =d|\dot F|^2
$$
away from the finitely many singularities. Integrate, use integration by parts in the first variation of (4), and apply Plancherel. This proves (5) without separating nonsummable terms. The same derivative identity holds on every lattice in (4), with the same normalization, by Parseval on the enlarged interval. Equation (5) describes an increasing moment. Positivity of its derivative by itself does not determine the value at $B=0$.

## 4. The fixed-center limit

Write $\Psi(w)=w-1/2+\sum_{j\ge1} b_j w^{-j}$ for the inverse exterior map and put $\tau(u)=-\Psi(-e^u)$ for real $u>0$. For each fixed $B$ the limit of $A$ is the entire function
$$
       A_\infty(s)=-\frac1{2\pi}\int_{-\pi}^{\pi}
                       (\Psi(e^{i\theta})+2)e^{-is\theta}d\theta .
$$
Here $\Psi$ on the unit circle denotes its radial trace. We obtain
$$
 \boxed{\begin{aligned}
        A_\infty(s)&=\frac{\sin\pi s}{\pi s}
               \int_0^\infty e^{-su}\tau'(u)\,du
               &&(\Re s>1),\\
        a&=\int_{\mathbb R}s A_\infty(s)^2ds
          =h\sum_{j\in\mathbb Z}(\sigma+jh)A_\infty(\sigma+jh)^2
               &&(0<h\le1,\ \sigma\in\mathbb R).
 \end{aligned}}                                                       \tag{6}
$$
In particular the positive real Laplace input in (6) is sufficient via continuation. The actual integral of the squared continuation uses both signs of the frequency.

First the sets $K=\{|Y_n-B|<R\}$ tend pointwise in indicator to $-M$ outside a set of area zero. For $-t\in M$ and $|t|<2$, the critical orbit stays in the disk of radius $(1+\sqrt{1+4|t|})/2<2$ by the escape test.
Thus $t$ is eventually in $K$. For $-t\notin M$ escape gives the other direction. All these sets are uniformly bounded. Hence $m(K)\to a$, and $d\,m(U(\mathbb D))\to0$ by [SeamArea, §1](SeamArea.md#1-scaling-the-entire-inverse-disk).

The exterior coefficients of fixed negative order are eventually
$$
                     x_{-j}=(-1)^{j+1}b_j r^{-j}.                      \tag{7}
$$
Indeed as Laurent germs at infinity $Y_n(-\Psi(-w))=w^d+O(w^{1-d})$. For example the product for the exterior coordinate gives $P_n(c)=\Phi(c)^d(1+O(c^{1-2d}))$ by starting with the factor $1+c/P_n(c)^2$. Comparing inputs with output difference $O(1)$ by the polynomial divided difference, whose leading term has degree $d-1$, gives (7) through $j=d-2$. The scaled inverse in the next note gives $U(0)\to2$. The norm squared of the negative part in (4) tends to $1-a=\sum j b_j^2$ and each coefficient converges. Thus $F$ converges to $-\Psi(e^{i\theta})-2$ in the periodic $H^{1/2}$ norm, in particular in $L^2$. This proves locally uniform convergence of the entire transforms.

To see the first line of (6), use $Y_n(t)^{1/d}\to-\Phi(-t)$ for $t>2$. The integrals in (2) converge by domination away from 2, using a bound by $C t^{-\Re s}$ for large $t$ from the quadratic escape inequality. The starting interval from $V(B)$ to $V(B+R)$ contributes $O_B(d^{-2})$ for fixed $s$, since $V'(B+y)=O_B(d^{-2})$ there by the scaled inverse on compact intervals. On the rest of the ray the integrand has modulus at most one. Substituting $t=\tau(u)$ proves the formula.

Finally approximate the limiting boundary function by
$$
                f_\lambda(\theta)=-\Psi(e^{\lambda+i\theta})
                                          +\Psi(-e^\lambda),\quad \lambda>0 .
$$
These smooth functions vanish at both ends, and converge in periodic $H^{1/2}$ by the convergent weighted coefficient sum. They satisfy $|f_\lambda(\theta)|\le C(\pi-|\theta|)$ uniformly as $\lambda\downarrow0$. Indeed if $\pi-|\theta|\ge\lambda$, use [the uniform quadratic expansion at the tip](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches) near the ends and boundedness elsewhere. If $\pi-|\theta|<\lambda$, apply Cauchy's estimate to that expansion on disks of radius $\lambda/2$ along the arc in logarithmic coordinates.

This gives convergence also in $H^{1/2}$ on the line after zero extension, and on each enlarged period after multiplying by $e^{-i\sigma\theta}$ and extending by zero. For detail, in the double integral of squared differences divided by squared distance, pairs within the original interval are controlled by the original periodic norm plus an $L^2$ term for the smooth multiplier. Pairs across either end cost at most a constant times
$$
             \int_{-\pi}^{\pi}
             \frac{|f_\lambda-f_0|^2}{\pi-|\theta|}\,d\theta ,
$$
which tends to zero by the bound and $L^2$ convergence. For a periodic join use the sum of the two squares when measuring the difference across the join. The double integral norm is equivalent to first absolute frequency weight by Plancherel applied to increments, integrating them against inverse squared displacement.

Apply the interval computation of (4) to $f_\lambda$, for which the endpoint matching suffices when $h\le1$. The signed integral and every lattice moment converge to their counterparts for $f_0$. At unit spacing and zero shift the answer tends to $1-\sum j b_j^2=a$. This proves (6), including absolute convergence. It also explains why the common value of the shifted sums, considered alone, provides no second equation. The same interval calculation works for any smooth function vanishing at both ends. The polynomial recurrence supplies the specific Laplace integral (2), the empty arc and the distribution in [SeamLimit](SeamLimit.md).

## 5. Two lattices isolate the larger component

Let $K_+=U(\mathbb D)$ and $K_-=K\setminus K_+$. These are the two components of $K$. In fact $K_+$ is an entire component by the continuous inverse over the open disk. All components are simply connected by the maximum principle and map properly onto the disk. There are $d-2$ critical points in $K$ counted with multiplicity, so the degree minus ramification count gives two components.

Set
$$
     H(z)=\int_1^\infty \rho(B-Rx)x^{-1-z}\,dx,\qquad \Re z>1/d .
$$
Continue by $A(s)=D_d(s)H(s/d)$ where $D_d(s)=\sin(\pi s)/(d\sin(\pi s/d))$. Equivalently, evaluating $\rho$ on the upper lip by $X(x^{1/d}e^{i\pi/d})$,
$$
   H(z)=\frac{r\sin(\pi/d)}{\pi(z-1/d)}
          -\sum_{k\ge1}\frac{x_{-k}\sin(\pi k/d)}{\pi(z+k/d)} .       \tag{8}
$$
This expansion converges normally off the indicated possible poles. Also $H(-j)=0$ and $H(j)=(-1)^{j+1}v_j$ for positive integers $j$, by evaluating $A$ at multiples of $d$.

For $N=d-1,d+1$ define
$$
         S_N=\frac1{N^2}\sum_{j\ge1}j
                       \big(H(j/N)^2-H(-j/N)^2\big).
$$
The exact pair is
$$
             \boxed{\displaystyle
               S_{d-1}=m(K_-),\qquad
               S_{d+1}=m(K_-)+2m(K_+).}                            \tag{9}
$$
Indeed take $h=d/N$ and zero shift in (4). At $s=jd/N$ the square of $D_d$ equals $1/d^2$ unless $N\mid j$, when it is one. No sample of $H$ hits a pole since $\gcd(N,d)=1$. Using the smaller factor everywhere gives $S_N$. The correction at multiples of $N$ is $(d^2-1)m(K_+)/N$. Compare with $m(K)+d m(K_+)$. This proves (9) and absolute convergence of both series. All positive samples in $S_{d-1}$ are inside the half-plane of the integral. Negative samples use continuation. For $S_{d+1}$ the first positive sample also needs continuation.

At fixed $B$ the positive sum in $S_{d-1}$ tends to one. Here and for the rest of this paragraph take $N=d-1$. At $j=1$ the absolute value of $H(1/N)/N$ equals $(d/N)|A(d/N)|\to1$ by §4. On $1/d<z<1$,
$$
           H(z)=\frac{\sin\pi z}{\pi z}
                  \int_{V(B)}^\infty ((Y_n(t)-B)/R)^{-z}dt
$$
by (2). Thus $H(2/N)$ is bounded and $H(z)\to0$ for each fixed $0<z<1$. Use the same bounds as in §4 with the tail for $2/N$ dominated by $C t^{-2}$, and pointwise decay on $t>2$ for fixed $z$. The function $H$ is positive decreasing in its half-plane on the real axis. Split the sum at $\epsilon N$ for small fixed $\epsilon>0$. The terms from $2$ through $\epsilon N$ cost $O(\epsilon^2)$ and those from $\epsilon N$ up to $N$ tend to zero. On $kN\le j<(k+1)N$, $k\ge1$, the cost is at most $(k+1)H(k)^2$. The sum of these bounds is at most $2m(K_+)$, tending to zero.

It follows from (9) that
$$
       \sum_{j\ge1}\frac j{N^2}H(-j/N)^2\longrightarrow 1-a.
$$
For each fixed $j$, $H(-j/N)/N$ tends to $b_j$ up to sign by §4 and $D_d(-jd/N)=(-1)^j/d$ when $j<N$. Since $A_\infty(-j)=-b_j$, the limit including phases is
$$
       \sum_{j\ge1}j\left|\,(-1)^j H(-j/N)/N+b_j\right|^2
                   \longrightarrow0 .                               \tag{10}
$$
This follows from coordinate convergence and convergence of the squared norm. Thus the negative samples at the largest spacing still contain the full unknown weighted sum. The positive samples at the two spacings cannot simply be subtracted while discarding their continuations. See [exact checks](check_orbit_seam.py).
