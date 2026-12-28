# A stopped Bernoulli walk for the area

Informal argument for review, 28 December 2026. Let $A=K/c$ be any strictly upper triangular contraction of size $N$, in particular [Likelihood](Likelihood.md) §§1,5. Put $D=I-A^*A$, $g$ a standard complex Gaussian, $Z=g^*Ag$. For count variables $x,y$ and $\zeta$ on the circle let
$$
 M_A= I-x D-\sqrt{xy}(\zeta A+\bar\zeta A^*),\qquad
 W_A(x,y)=\int_{\mathbb T}\det(M_A)^{-1}dm_{\mathbb T}.
$$
Its Taylor coefficients are nonnegative,
$$
   W_A=\sum_{a,b\ge0} w_{a,b} x^{a+b}y^b,\qquad
   w_{a,b}=\frac{\mathbb E (g^*Dg)^a |Z|^{2b}}{a!\,b!^2}.
$$
This follows by the Gaussian integral and the angular expansion of its exponential. On $x+y=1$ with $x,y>0$, the matrix is the Gram matrix of $\sqrt y I-\sqrt x \zeta A$, so $y^N W_A(x,y)=1$. This identity holds for the sum of the coefficients by Tonelli.

## 1. Survival probabilities

In fact the formal power series
$$
           S_A(x,y)=\frac{1-y^N W_A(x,y)}{1-x-y}                       \tag{1}
$$
has nonnegative coefficients. To see this write
$$
        A=\begin{pmatrix}0&b^*\\0&C\end{pmatrix},\qquad
        g=(u,v),\quad H=b^*v,\quad Z_0=v^*C v.
$$
Condition on $v$ and integrate $u$ first. Its contribution, with one $y$ and the term $-x|H|^2$ included, is
$$
      \frac{y}{1-x}\exp\left(-x|H|^2(1-y/(1-x))\right).
$$
For $p=y/(1-x)$ the difference satisfies
$$
 \frac{1-p\exp(-x|H|^2(1-p))}{1-x-y}
   =\frac{e^{-x|H|^2}}{1-x}\sum_{k\ge0}
              \frac{x^k|H|^{2k}}{k!}\sum_{l=0}^k p^l .
$$
The factor $e^{-x|H|^2}$ combines with the remaining diagonal term in the exponent to give $\exp(x(\|v\|^2-\|Cv\|^2-|H|^2))$. Its Taylor coefficients are nonnegative by the contraction hypothesis, and the angular average of $\exp(2\sqrt{xy}\Re(\zeta Z_0))$ has the same property. The product including $y^{N-1}$, averaged over $v$, gives exactly $S_A-S_C$. This proves the claim by induction, starting from the empty matrix, whose survival function is zero.

Thus the law
$$
        \Pr\{J=a+b,F=N+b\}=w_{a,b}x^{a+b} y^{N+b}                    \tag{2}
$$
is realizable by a single randomized stopping rule independent of the success probability $x\in(0,1)$ of a sequence of Bernoulli trials. Here $J,F$ are the success and failure counts when the process stops. Indeed at cell $(j,f)$ the incoming coefficient is the sum of the surviving coefficients at its two predecessors, with one at the origin. Split that incoming mass between the terminal and survival coefficients by (1), using their ratio as the probability of stopping (choose arbitrarily on unreachable cells). Induction gives the claimed joint law. The total mass one proves almost sure termination for every fixed $x$.

## 2. Two stopping clocks

Write $T=J+F$. Take $0<x<1$, $y=1-x$ and
$$
             v=\frac{x}{c^2 y},\qquad Q_\zeta=\sqrt y I-\sqrt x\,\zeta A.
$$
Then
$$
 \begin{aligned}
 \mathbb E z^J&=y^N W_A(zx,y)=\mathcal P_v(z),\\
 \mathbb E z^T&=(zy)^N W_A(zx,zy)
       =\int_{\mathbb T}\frac{dm_{\mathbb T}(\zeta)}
          {\det(I+(1/z-1)(Q_\zeta^*Q_\zeta)^{-1})}\quad(0<z\le1).
 \end{aligned}                                                       \tag{3}
$$
For the first equality to the likelihood formula, $M_A(zx,y)$ is
$y(I-wK)^*(I-wK)+(1-z)xI$ where $w=\zeta\sqrt{vz}$. For the second line, $M_A(zx,zy)=(1-z)I+z Q_\zeta^*Q_\zeta$ and $\det(Q_\zeta^*Q_\zeta)=y^N$. In particular the marginal law of successes is exactly $p_j(v)$ from [Likelihood](Likelihood.md).

A stronger version of the second identity uses a rate-one Poisson clock independent of all coin flips and decisions. The time $S$ of the stopping trial is then the sum of $T$ independent standard exponential waiting times. It has the exact distribution
$$
          S\ \overset{\rm law}=\,
              \|(\sqrt y I-\sqrt x\,\zeta A)^{-1} g\|^2,               \tag{4}
$$
where $g$ is a fresh standard complex Gaussian independent of the uniform phase $\zeta$. Indeed their Laplace transforms agree by substituting $z=(1+s)^{-1}$ in (3). It is essential to average in the angle on the right side. This is an identity of probability laws.

## 3. One total-time section

Fix either version of [Likelihood](Likelihood.md) (1), with upper index $D$ in place of $N^B$, and choose $D/N\to\infty$ in the biased case as in §5 there. Write $M_{N,m}^{\rm time}(D)$ for the integral of $v^{m-1}\Pr(T\le D)$ over $v>0$. For $t\ge N$ let $s_{j,f}=[x^jy^f]S_A$ from (1). Then
$$
 \begin{aligned}
 M_{N,m}^{\rm time}(t)
  &= c^{-2m}
     \sum_{\substack{j+f=t\\ f\ge N}}
       \left(\binom tj-s_{j,f}\right)
          \frac{(j+m-1)!(f-m-1)!}{(t-1)!},\\
  M_{N,m}^{\rm time}(D)&\ \longrightarrow\
                      \int_\Omega |w|^{2m-2}\,dm(w).                   \tag{5}
 \end{aligned}
$$
The first equality follows by extending stopped paths through time $t$ with ordinary free coin flips. No stopping occurs before $N$ failures, and $v^{m-1}dv=c^{-2m}x^{m-1}y^{-m-1} dx$ gives the beta integral. Every term is nonnegative.

For the limit take the transform in (3) at $z=\exp(-s/D)$ for fixed $s>0$. Now the parameter is $w=\sqrt v\,\zeta$, with no radial change, and the trace of the positive determinant increment is
$$
 (e^{s/D}-1)(1+c^2 |w|^2)\|(I-wK)^{-1}\|_F^2 .
$$
Thus the bounds of [Likelihood](Likelihood.md) §§2,5 give the desired pointwise convergence and an integrable tail after integrating in $v$. The lower and upper bounds of §5 there apply to the total count as well.


## 4. A local rule with a prescribed number of failures

There is another realization of (2). It splits the waiting time into one stage for each row, working from the end. Suppose the suffix already processed has size $i$ and matrix $C$, and its next row is $b^*$ in the notation of §1. Write $D_C=I-C^*C$. At the current counts $j,f$, set $r=f-i$ and $a=j-r$. Use an auxiliary variable $u$ to form
$$
 L_i(x,y;u)=y^i\int_{\mathbb T}\frac{dm_{\mathbb T}(\zeta)}
                {\det(M_C+x(1-u)bb^*)}.
$$
A draw of $k$ given the counts is made with probabilities proportional to
$$
 [x^jy^fu^k]L_i=
   \frac{\mathbb E[(v^*(D_C-bb^*)v)^{a-k}|b^*v|^{2k}|v^*Cv|^{2r}]}
        {(a-k)!k!\,r!^2}\quad(0\le k\le a)
$$
for standard complex Gaussian $v$ of dimension $i$. Use zero outside the feasible range. These are nonnegative since $D_C-bb^*\succeq0$. The formula follows by expanding the Gaussian integral as before. The sum of the weights is the coefficient of $y^i W_C$. Ignore unreachable states. At the empty suffix use $k=0$.

After the draw run ordinary trials until exactly $k+1$ new failures occur. Count all successes and failures in this stage. This gives the correct law by induction, since, for $A'$ the suffix of size $i+1$, Schur complementation at its first diagonal entry gives
$$
     y^{i+1} W_{A'}=\frac{y}{1-x}\,L_i\left(x,y;\frac{y}{1-x}\right).
$$
Here $(y/(1-x))^{k+1}$ generates the fresh trials through their $(k+1)$st failure. All draws are independent of the trial bias given the old counts. In particular one can test a total-time budget by stopping the simulation at that budget.

For an unconditional view, take $x+y=1$ and average the draw over the current counts. By the determinant lemma the resulting law is an angular mixture of geometric counts,
$$
 \Pr(k=l)=\int_{\mathbb T}\frac{q_\zeta^l}{(1+q_\zeta)^{l+1}}dm_{\mathbb T},
 \qquad q_\zeta=\frac{x}{y}\left\|b^*(I-\sqrt{x/y}\,\zeta C)^{-1}\right\|^2 .
$$
These marginals do not give independence of the draws.
