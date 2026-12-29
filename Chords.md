# A positive sum over pairs of rotated roots of unity

Informal proof for review, 29 December 2026. We recover the exterior parameter landing from an average over choices of endpoints. The area calculation still needs an independent evaluation.

Write $\Psi$ for the normalized inverse exterior map of the Mandelbrot set, and $a=|M|/\pi$. Choose $0<t<\pi$ with $t/\pi$ irrational. Finite calculations can use rational angles avoiding coincidences between ranks. At depth $n\ge0$ set
$$
           d=2^{n+1},\qquad N=d-1 .
$$
At each rank $0\le l\le n$ put points on the unit circle at $2^l\theta=t\bmod\pi$. Pair the two points with the same list
$$
       \big(\operatorname{sgn}\sin(2^j\theta-t)\big)_{0\le j<l}.
$$
At rank zero pair $e^{it}$ with $-e^{it}$. Denote the $N$ pairs by $(a_i,b_i)$ using complex unit points. Order and orientation are immaterial.

Choose **one endpoint** $u_i$ of every pair. On the $2^N$ choices put probability proportional to
$$
            |\Delta(u)|=\prod_{1\le i<j\le N}|u_j-u_i|.
$$
Use $\mathbb E_{n,t}$ for this expectation. Then
$$
 \boxed{\displaystyle
           C_n(t):=2\mathbb E_{n,t}\sum_{i=1}^N u_i^2
                  \longrightarrow\Psi(e^{2it}) .}                    \tag{1}
$$
Convergence is exponentially fast in $n$ for almost every fixed $t$, with both constants allowed to depend on $t$. We have the uniform bound $|C_n(t)|\le 2\sqrt{(d+1)/(d-1)}$. The same answer results on replacing $\sum_i u_i^2$ by $(\sum_i u_i)^2$.

The intervals between the endpoints form $d$ loops of equal length after pairing. A Fourier inequality on these loops controls a square interpolation problem. The determinant expands with all terms of the same phase, giving the probability law above. [The joint moments](ChordMoments.md) give a limiting Gaussian law for every finite list of power sums. Its covariance with conjugation is universal. The covariance without conjugation gives the full dynamical Grunsky matrix.

## 1. The loops

Cut at every endpoint. Continue each positively oriented arc at its end by jumping to the partner and following the arc starting there, always in the positive direction. This gives one loop for each word of $n+1$ signs and every loop has angular length $2\pi/d$.

Indeed start with the original circle as one loop. Just before rank $l$, each earlier word gives one loop with $e^{i2^l\theta}$ traversing the unit circle once. The jumps preserve this coordinate since paired endpoints at rank $h<l$ have equal $2^{h+1}$st powers. The two rank-$l$ endpoints in that loop occur at opposite values of this coordinate. Neither is an old endpoint. Inserting this pair splits the loop into two equal parts with opposite new signs, giving the induction.

The chords do not cross. At each insertion every old chord separates the existing loops into those lying on one closed side or the other. The new chord has both endpoints on one loop, so this property persists. The new two sides separate the two new loops, and any other loop is entirely on one side since no old jump crosses the new chord.

For a particular pair let the counterclockwise arc from $a_i$ to $b_i$ have length $\ell_i$. Let $h_i$ count the chords entirely in its interior. Then
$$
                   d\ell_i=2\pi(h_i+1).                              \tag{2}
$$
Indeed this arc closed by the jump from $b_i$ to $a_i$ has $h_i$ internal pairs. Each splits one loop into two, producing $h_i+1$ loops of the full decomposition. This count also follows by removing innermost pairs one at a time.

## 2. A stable interpolation problem

Write $V_k=(a_i^k-b_i^k)_{i=1}^N$ for $k\in\mathbb Z$, so $V_0=V_d=0$. Set $V=[V_1,\ldots,V_N]$. For any periodic $H^1$ function $g$ with Fourier coefficients $g_k$ in powers of $z=e^{i\theta}$, set
$$
  \mathcal B_d(g)=\sum_{k\in\mathbb Z}\frac{k(k-d)}d |g_k|^2
      =\int\left(\frac{|g'|^2}d+i\bar g g'\right)\frac{d\theta}{2\pi}.
$$
Here a prime differentiates in $\theta$.

If $g(a_i)=g(b_i)$ for all $i$, then $\mathcal B_d(g)\ge0$. Indeed the integral splits over the loops of §1. Each restriction is continuous at every join and is $H^1$ on that loop. Its frequencies belong to $d\mathbb Z$ where the weight is nonnegative.

Thus $V$ is invertible, since every nonzero polynomial with only powers $1,\ldots,N$ has strictly negative form. For each $j\ge1$ solve
$$
      V x_j=-V_{-j},\qquad
      q_{d,j}(z)=z^{-j}+\sum_{k=1}^N x_{jk}z^k,\qquad q_{d,0}=1 .  \tag{3}
$$
The matched values give
$$
            \sum_{k=1}^N k(1-k/d)|x_{jk}|^2\le j(1+j/d).             \tag{4}
$$

For any matched $H^1$ function $g$, apply the loop inequality to $g-q_{d,j}$. This gives the useful comparison
$$
 \sum_{k=1}^N k(1-k/d)|g_k-x_{jk}|^2
     \le \sum_{k<0\ \text{or}\ k>d}
           \frac{k(k-d)}d |g_k-\mathbf 1_{k=-j}|^2.                 \tag{5}
$$
The frequency $d$ costs nothing. This removes a potential problem from the very highest powers in the interpolation matrix.

## 3. Pointwise convergence

For almost every $t$ put $c_*=\Psi(e^{2it})$ and let $\psi_*=\psi_{c_*}$ be the inverse dynamical Böttcher map for $\zeta\mapsto\zeta^2+c_*$. We need the following two facts.

1. [Regularity at a landing](LandingRegular.md) gives a continuous boundary value and an estimate $\sum_{I\in\mathcal D_l}\operatorname{osc}_I(\psi_*)^2\le C\rho^l$ on the standard dyadic intervals, with $\rho<1$. It also gives $H^{1/2+\epsilon}$ regularity for some $0<\epsilon<1/2$.
2. [The landing and the pairs](LandingPairs.md) shows $\psi_*(a_i)=\psi_*(b_i)$ for every pair at every depth. This uses only continuity at the dynamical circle of the chosen landing and an almost-everywhere statement in the parameter angle.

Use the Grunsky normalization of [SlitScale](SlitScale.md), with $A_{11}(c_*)=-c_*/2$. For the monic dynamical Faber polynomial $F_j$ the function
$$
            f_j(z)=\overline{F_j(\psi_*(1/\bar z))}
                  =z^{-j}+\sum_{k\ge1}\gamma_{jk}z^k,\qquad
            \gamma_{jk}=\sqrt{j/k}\ \overline{A_{kj}(c_*)}
$$
has those same properties on the circle, with constants depending on $j$. This follows from boundedness of the range and Lipschitz continuity of a fixed polynomial there. We use the conjugate of the Faber expansion at infinity. In particular $\gamma_{11}=-\bar c_*/2$.

We claim that for every fixed $j$ and almost every $t$,
$$
      \sum_{k=1}^N k(1-k/d)|x_{jk}-\gamma_{jk}|^2
                          \le C_{t,j} e^{-c_{t,j} n}.                \tag{6}
$$
Both constants can be taken strictly positive. First, all gaps between consecutive points have lengths at most $2\pi/d$ by the last rank alone. Almost surely they have lengths at least $c_t/(d(n+1)^2)$. Indeed for different ranks $l<h$, multiplying an angular difference by $2^h$ gives $(2^{h-l}-1)t$ modulo $\pi$ up to sign. By the first Borel–Cantelli lemma, $\operatorname{dist}((2^p-1)t,\pi\mathbb Z)\ge c_t/p^2$ for all $p\ge1$. Equal ranks already have spacing at least $2\pi/d$.

Interpolate the values of $f_j$ linearly in angle on every gap, calling the result $g$. Write $M_n$ for the sum of squared oscillations of $f_j$ on these gaps. Each gap meets at most two dyadic intervals of length $2\pi/d$ in their interiors. Each such interval meets at most $O(n+1)$ gaps since each rank contributes at most two endpoints there. Consequently $M_n=O_{t,j}((n+1)\rho^n)$. The upper and lower gap bounds give respectively
$$
             d\|g-f_j\|_2^2\le C M_n,\qquad
             d^{-1}\|g'\|_2^2\le C_t (n+1)^2 M_n .
$$
For $d>j$ the right side of (5) is at most $2d\|g-f_j\|_2^2+2d^{-1}\|g'\|_2^2$. Use the first term on $-d\le k<0$ and the second on $|k|>d$. Replacing $g_k$ by $\gamma_{jk}$ on the left costs at most $\sqrt d\|g-f_j\|_2$ in the weighted norm. This proves (6). Only the oscillation bound was needed.

In particular, for fixed $j,k\ge1$,
$$
        x_{jk}\longrightarrow\gamma_{jk},\qquad
        x_{j,d-k}\longrightarrow0 .                                 \tag{7}
$$
Both have exponential error in $n$. For the second use also $|\gamma_{j,d-k}|\le C_j/\sqrt{d-k}$ by the area theorem for Faber rows. Alternatively the $H^{1/2}$ boundary bound suffices.

## 4. The phase of the determinant

Expand $\det V$ by multilinearity in its rows. Each term is
$$
        (-1)^{\#\{i:u_i=b_i\}}\left(\prod_i u_i\right)\Delta(u).
$$
All terms have the same phase. To see this, move a single choice from $a_i$ to $b_i$ along the positive arc. It passes exactly $h_i$ other chosen endpoints by noncrossing. For a factor $u-v$ with the other point fixed on the circle, changing $u$ through an angle $\ell_i$ supplies phase $e^{i\ell_i/2}$ and one sign change if the arc passes $v$. This follows by factoring the difference into a sine and a phase. Including the single factor $u_i$ and the row sign, the ratio of phases is
$$
          (-1)^{h_i+1} e^{i(N+1)\ell_i/2}=1
$$
by (2). This proves the assertion since individual flips connect all choices.

For any function $p$ of a unit point we therefore have the finite identity
$$
     \mathbb E_{n,t}\prod_i p(u_i)
       =\frac{\det[\,a_i^k p(a_i)-b_i^k p(b_i)\,]_{i,k=1}^N}{\det V}. \tag{8}
$$
In particular, for $U(z)=\prod_i(1-z/u_i)$,
$$
 \begin{aligned}
    \mathbb E_{n,t}U(z)&=1,\\
    \mathbb E_{n,t}[U(z)U(w)]
       &=1-zw\sum_{k=1}^N x_{1k}\frac{z^k-w^k}{z-w}
          =-zw\,\frac{q_{d,1}(z)-q_{d,1}(w)}{z-w}.                  \tag{9}
 \end{aligned}
$$
Indeed in the first case the columns become $V_k-zV_{k-1}$ and $V_0=0$. In the second they are $V_k-(z+w)V_{k-1}+zwV_{k-2}$. Apart from the $zwV_{-1}$ in the first column this is triangular with ones on the diagonal in the original basis. The first row of the inverse triangular matrix is $((z^k-w^k)/(z-w))_{k=1}^N$. Now use (3) and the single-column determinant formula.

Taking the $zw$ coefficient gives $\mathbb E_{n,t}(\sum_i u_i^{-1})^2=-x_{11}$. The $z^2$ coefficient of the first line gives zero expectation for the off-diagonal elementary symmetric sum. Conjugating yields
$$
          2\mathbb E_{n,t}\sum_i u_i^2
             =2\mathbb E_{n,t}\Big(\sum_i u_i\Big)^2
             =-2\overline{x_{11}}.
$$
Thus (4) and (7) imply all the claims in (1).

## 5. At the exceptional input angles of a finite system

For completeness the solution of (3) extends continuously and piecewise real analytically to all real $t$, with period $\pi$. The limiting systems still have full rank. This concerns finite interpolation only.

Here is a recursive formulation. For a continuous periodic function $g$, first require
$$
                        g(e^{it})=g(-e^{it}).
$$
Take the two lifts of an angle $y$ by doubling, labeled according to the sign of $\sin(\theta-t)$. Define $g_+(e^{iy}),g_-(e^{iy})$ by evaluating $g$ on the corresponding lifts. At the tie $e^{iy}=e^{2it}$ the two values agree. Both functions are continuous there. Now require each of $g_+,g_-$ to match through rank $n-1$ at the original $t$, stopping after rank zero. Away from coincidences this is the original pairing rule, by taking off the first sign. At coincidences it defines the same constraints as approaching through either neighboring interval of fixed sign choices. Indeed on passing to a one-sided limit the top match is always required, and at ties the two evaluations are interchangeable subject to it. Induct on rank for the remaining matches.

For matched $H^1$ functions the two lifts are in $H^1$ since there is no jump at the tie. Doubling and the derivative factor $1/2$ give
$$
               \mathcal B_d(g)
                  =\mathcal B_{d/2}(g_+)+\mathcal B_{d/2}(g_-).
$$
The last form $\mathcal B_1$ is nonnegative on every periodic $H^1$ function. Thus the two one-sided limiting systems have the same kernel, which is trivial on the middle powers by the strict inequality in §2. Since they have $N$ rows they are invertible there. The two inhomogeneous solutions agree by the same recursive characterization. On a fixed interval the entries are analytic in $t$ and have analytic continuations across both ends with nonzero determinant at the ends. Finally shifting $t$ by $\pi$ complements all sign labels without changing their equality.

## 6. One sequence for the area

For $K\ge2$ set $L=K^2$ and use
$$
 B_K(t)=\frac1{L+1}\sum_{n=L}^{2L} C_n(t),\qquad
 \widehat b_{k,K}=\int_0^{2\pi}B_K(t)e^{2ikt}\,\frac{dt}{2\pi}.
$$
Then
$$
 \boxed{\displaystyle
        a=\lim_{K\to\infty}\left(1-\sum_{k=1}^K k|\widehat b_{k,K}|^2\right).} \tag{10}
$$
Indeed [the averaged estimate](ChordRate.md) gives $\|B_K-\Psi(e^{2it})\|_2^2\le C\log^5(2L)/L$. If $b_k$ is the ordinary coefficient of $w^{-k}$ in $\Psi$, Parseval gives
$$
  \sum_{k=1}^K k|\widehat b_{k,K}-b_k|^2\le C K\log^5(2L)/L .
$$
Thus the expression in parentheses differs from $1-\sum_{k=1}^K k|b_k|^2$ by $O(K^{-1/2}\log^{5/2}(2K))$, using $\sum k|b_k|^2\le1$. The latter truncations decrease to $a$ by the area theorem.

[ChordRate §9](ChordRate.md#9-consequence-for-a-single-sequence-of-area-sums) reduces each finite term to algebraic operations and logarithms with branch choices. Formula (10) still has a growing number of terms. The estimate gives no rate for the ordinary area tail and no finite summation.
