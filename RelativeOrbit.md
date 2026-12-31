# Comparing orbit derivatives at two different time cutoffs

Informal proof for review, December 31, 2026. The single-prefix estimate of [TwoVisits](TwoVisits.md) admits a relative version starting at any shorter prefix. It gives an integrable bound for the position of a largest damped term of either series used in the [inverse-square question](DoublingCorrection.md). This bound alone does not control cancellation between the terms.

Let $f(z)=z^2+c$, $x_i=f^i(c)$ and $D_i=|(f^i)'(c)|$, in particular $D_0=1$. Use
$$
  \nu=\log_2(27/4),\qquad
  d(m)=\min_{0\le i<m}D_i,\qquad
  \delta_m=\min\big(\{1\}\cup
       \{|(f^j)'(y)|-1:1\le j<m,\ f^j(y)=y\}\big).
$$
The cutoffs in both minima are strict. Suppose every cycle of least period at most $n$ repels. For $1\le m\le n+1$,
$$
 \boxed{\displaystyle
   \frac{d(n+1)}{d(m)}
        \ \ge\ c_0\,\delta_m^{3/2}\left(\frac{m}{n+1}\right)^\nu .}   \tag{1}
$$
Here $c_0>0$ is absolute. In particular, the only multiplier gap in the relative bound is through the **short** prefix. We only need repulsion at later periods. At $m=1$ use the existing result with constant one.

## 1. One derivative record

Suppose that $D_j$ is a new strict minimum, with $1\le j\le n$. For $|c|\ge2$ there is no such record. We use the last obstruction in [DerivativeFloor §§1–2](DerivativeFloor.md#2-the-scale-at-a-derivative-record). It gives integers $q\ge1$, $k=j-q\ge0$, and $b=|x_j-x_k|>0$ such that there is an inverse of $f^j$ at $x_j$ taking it to $c$ on $B(x_j,b)$. Its image after $i$ forward steps gives the inverse of $f^{j-i}$ through $x_i$ on that same disk.

Take $i<q$ minimizing $R=|x_j-x_i|$. This is positive since a coincidence contradicts strict decrease at $j$ by the multiplier of the intervening iterate. The inverse of $f^q$ through $x_k$ exists on $B(x_j,R)$ since no critical values of $f^q$ occur there.

The estimate in [TwoVisits §1](TwoVisits.md#complex-parameters) only requires existence of the specified inverse branch. Indeed for $l<j$ with inverse on $B(x_j,r)$ and $u=|x_j-x_l|/r$, it gives
$$
 \frac{D_l}{D_j}\le
      \frac{(1+v)^2(u+v)}v \le (1+u^\kappa)^\nu,\qquad
   u=\frac{2v^2}{1-v},\quad \kappa=\frac4{3\nu}.
$$
For the first inequality the image of the disk of radius $vr$ contains the disk about $x_l$ of radius $vr D_l/((1+v)^2D_j)$ by Koebe growth. Failure would make $f^{j-l}$ take the closed disk of radius $vr$ at $x_j$ strictly inside itself. The second inequality is the scalar estimate already verified in [OptimalVisit](MandelbrotArea/OptimalVisit.lean).

Set $A_j=D_j^{-1/\nu}$ and $M(q)=\max_{0\le i<q} A_i$. Apply this estimate to the two pairs $(l,r)=(k,R),(i,b)$. After inversion and taking the $\nu$-th root, the two lower factors sum to one. Taking also $l=k,r=b$ gives
$$
     A_j\le A_k+M(q),\qquad A_j\le 2A_k.                             \tag{2}
$$
Crucially, the lag $q$ need not come from the closest earlier visit.

Put $\rho=b/D_j$. The same obstruction supplies inverse disks at **all** fixed points of $f^q$, of radius at least $\alpha\rho\,d(q)$ for an absolute $\alpha>0$, by [DerivativeFloor (10)](DerivativeFloor.md#4-inverse-disks-at-all-fixed-points-of-a-lag). Apply the [displacement estimate (11)](DerivativeFloor.md#5-displacement-near-repelling-fixed-points) to $f^q$ at $x_k$. Indeed the derivative modulus is $D_j/D_k<1$. Thus
$$
      \rho D_j=b\ge c_1 \delta_{q+1}^{3/2}\rho\,d(q),
 \qquad A_j\le C_1\delta_{q+1}^{-3/(2\nu)}M(q).                    \tag{3}
$$
The previous works used either the two-visit comparison or the chain of displacement estimates. Here (3) only substitutes for (2) at a short lag.

## 2. The moving starting index

Fix $m$ and let $K=\max(2,C_1)\delta_m^{-3/(2\nu)}$. For every $m\le l\le n+1$,
$$
                          M(l)\le K(l/m)M(m).                       \tag{4}
$$
Induct on $l$, starting at $l=m$. For $l=j+1$ with a strict record at $j$ there are three possibilities.

* If $q<m$, (3) bounds $A_j$ by $K M(m)$.
* If $k+1<m$, (2) bounds $A_j$ by $2M(m)$.
* Otherwise (2) and induction at $k+1$ and $q$ give
$$
      A_j\le M(k+1)+M(q)
          \le K\frac{k+1+q}m M(m)=K\frac{j+1}m M(m).
$$

If there is no record, use the preceding bound unchanged. Taking inverse powers proves (1).

One can replace $\delta_m$ by a larger number, using just the periods of the form $q<m$ chosen at records $j\ge m$. In that case take the minimum over all fixed points of these iterates, including the repeats of shorter periods.

## 3. The index of a maximum

For real $\sigma>0$, $h>0$ define
$$
  L_\sigma(h,c)=\max_{j\ge0}\{\sigma\log(1/D_j)-jh\},
 \qquad J_\sigma(h,c)=\max\{j:\sigma\log(1/D_j)-jh=L_\sigma(h,c)\}.
$$
For an orbit with all cycles repelling, (1) with $m=1$ guarantees attainment. We include $j=0$, corresponding to the constant coefficient. For $0<h\le1$, let $m=\lceil1/h\rceil$. We claim
$$
 \boxed{\displaystyle
    hJ_\sigma(h,c)\le C(1+\sigma\log(2+\sigma)
                                     +\sigma\log(1/\delta_m)).}     \tag{5}
$$
For $j\ge m$, comparison with a maximizing undamped index on the short prefix gives, by (1),
$$
 \sigma\log(1/D_j)-jh-L_\sigma(h,c)
 \le 1+\sigma\log(1/c_0)+\tfrac32\sigma\log(1/\delta_m)
                 +\sigma\nu\log(1+jh)-jh .
$$
Subtract $jh/2$ inside the optimization of the last two terms. The maximum of $\sigma\nu\log(1+s)-s/2$ on $s\ge0$ is $O(\sigma\log(2+\sigma))$. This proves (5), since the indices $j<m$ cost at most one. In fact after twice the upper bound in (5), with the constant suitably chosen, the ratio of a single damped term to the maximal term is at most $\exp(-jh/4)$.

On a bounded parameter disk $B$, restrict first to escaping parameters and use $dm=dA/\pi$. By [DerivativeFloor §7](DerivativeFloor.md#7-weak-multipliers-at-the-actual-parameter), $\log(1/\delta_m)$ is bounded by $C+W(c)$ with $W$ admitting a positive exponential moment on $B$. Here $W$ is the sum of logarithmic gaps of all weak repelling cycles, counted once each. An actual escaping orbit has $\inf_j D_j>0$ and $D_j\to\infty$. Hence $J_\sigma(h,c)$ stays bounded as $h\downarrow0$ for each such parameter. It follows that for each fixed $\sigma>0$ there exists $\epsilon>0$ such that
$$
 \int_{B\setminus M}\left(e^{\epsilon hJ_\sigma(h,c)}-1\right)dm
                                  \longrightarrow0 .                \tag{6}
$$
The same majorant gives convergence of all finite moments. This also holds for a finite list through any terminal index if $h\downarrow0$ and the index varies. Shorter lists than $m$ cost at most one.

For example, let $J^{[N]}$ be the maximum index with the list truncated to $0\le j\le N$. The mass at the right endpoint survives on the attracting side. For $B$ containing $M$,
$$
     \frac{J^{[N]}_\sigma(1/N,c)}{N}\longrightarrow\mathbf1_M(c)
                \quad\text{in every finite }L^q(B).                \tag{7}
$$
Indeed at an attracting parameter off the centers, writing $\lambda$ for the multiplier of the attracting cycle and $p$ for its period, one has
$\log D_j=(j/p)\log|\lambda|+O_c(1)$ by exponential approach in each phase. Thus the maximizing index is $N-O_{c,\sigma}(1)$ for large $N$. Omit the countably many centers and the null exceptional set using the [joint theorem](swarm/exceptional/ZeroExceptional.lean). Bounded convergence suffices for (7) itself.

## 4. The signed question

Use the complex derivatives $d_j=(f^j)'(c)$ in this section. For $s=1,2$ put
$$
            F_s(t,c)=\sum_{j\ge0}t^j/d_j^s,
 \qquad R=F_2/F_1 .
$$
These are the two scalar determinants in [OrbitOrders](OrbitOrders.md). On the escape set write $E_s(h,\theta,c)=\log|F_s(e^{-h+i\theta},c)|-L_s(h,c)$. The series do not vanish there for $h>0$. For $0<r_0<r_1<\infty$, (5)–(6) and monotonicity of $J_s$ give
$$
 \sup_{r_0\le x,y\le r_1}\left|L_s(hx,c)-L_s(hy,c)\right|
       \le(r_1-r_0)h J_s(hr_0,c)\longrightarrow0
       \quad\text{in every finite }L^q(B\setminus M).              \tag{8}
$$
Thus at this scale all unresolved variation of $\log|R|$ comes from the two errors $E_s$. The result controls the maximum term even if its logarithm has no integrable limit. It does not justify differentiating a series by keeping only that term.
