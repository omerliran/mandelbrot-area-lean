# How large must the blocks be for the root sum?

Informal argument, December 27. Use $a=|M|/\pi$, $P_0(c)=c$, $P_{h+1}=P_h^2+c$, $D=2^h$ and
$$
       Q_h=P_h/c,\qquad Q_1=1+c,\quad Q_{h+1}=1+cQ_h^2 .
$$
The division is polynomial. Put $J(X)=\sum_{X(z)=0}|z|^2$ with multiplicities. The shifted root comparison in this normalization is
$$
              \lim_h\frac{J(Q_h-D^2)-J(Q_h-D)}{2\log D}=a.           \tag{1}
$$
One can instead apply [matrix balancing](Balance.md) to a recursive sparse pair for $Q_h$. This pair has the advantage that restricting the changes of basis to blocks gives an **exact scalar recursion**. I determine which block sizes still give (1). The recursion alone from scalar blocks gives zero, with an explicit first and second order in the reciprocal.

## 1. The threshold

Use the [Lawrence companion construction described by Chan and Corless](https://arxiv.org/pdf/1606.09132#page=8), up to signs. At height $h$ let $u_h,v_h$ be the first and last unit column of length $2^h-1$, and let $B_h=u_h v_h^*$. Take $C_1=(-1)$ and
$$
            C_{h+1}=
            \begin{pmatrix}
                  C_h&0&-B_h\\
                  v_h^*&0&0\\
                  0&u_h&C_h
              \end{pmatrix}.
$$
Then $\det(cI-C_h-t B_h)=Q_h(c)-t$. Indeed the lower shift entries are one. Expanding in the top corner gives the new constant $1-t$ on top of $c Q_h^2$. The starting case is immediate.

For $1\le k\le h$ allow arbitrary invertible changes of basis within each bottom block $C_k$ and independent scaling on all the intervening single coordinates. Require $G$ block diagonal for this partition. For $R>0$ define
$$
 \begin{aligned}
 E_{h,k}(R)&=\min_G\left(\|G C_h G^{-1}\|_F^2
                                  +R^2\|G B_h G^{-1}\|_F^2\right),\\
 b_{h,k}(R)&=R^2\|G B_h G^{-1}\|_F^2\quad\text{at the minimum}.
 \end{aligned}                                                       \tag{2}
$$
The subscript $F$ denotes the Frobenius norm. The first line is the least mean squared norm of a single simultaneous change of basis for $C_h+tB_h$ over $|t|=R$.

Suppose $\log D\le s=\log R=o(D)$. Set
$$
               q=h-k,\qquad \eta=2^{-q}s .
$$
Then
$$
 \boxed{\begin{aligned}
 b_{h,k}(R)\to a &\iff \eta\to\infty ,\\
 b_{h,k}(R)\to0 &\iff \eta\to0 ,\\
 b_{h,k}(R)^{-1}&=L-3\log L+O(1)
         \qquad(\eta\to0,\ L=\log_2(1/\eta)).
 \end{aligned}}                                                       \tag{3}
$$
On compact subintervals of $0<\eta<\infty$ the output stays separated from both $0$ and $a$. In particular at $R=D$ the cutoff in the block size $2^k-1$ is of order $D/\log D$. For diagonal matrices $k=1$ we have $L=h-\log_2 h+O(1)$ here. The estimate does not use a fit to data.

The full case $k=h$ invokes [the two-sided area theorem](JetTrace.md#5-a-two-sided-area-theorem) and the project's [boundary nullity](swarm/exceptional/ZeroExceptional.lean). No finite evaluation of $a$ follows from the cutoff.

## 2. The root sum and full blocks

All roots of $Q_h$ belong to $M$, and $|Q_h|\le8$ there. In fact $|P_h(c)|\le 2|c|$ for $|c|\le1/4$ by induction, and otherwise use $|P_h|\le 2$ on $M$. Consequently for every $r>8$ the open sublevel is connected by the proof in [UnitLogs](UnitLogs.md). Its exterior has a uniformizing map under which $Q_h$ becomes $r w^N$ with $N=D-1$.

For clarity, take $r=9$. Let $f$ denote this exterior map, $f(w)=9^{1/N}(w+c_0+\sum_{n\ge1}c_n w^{-n})$. Here $\sum n|c_n|^2\le1$ by the area theorem and $c_0$ is bounded by the second leading coefficient. For $D\le T\le D^2$ write $\rho=(T/9)^{1/N}$. The sum $J(Q_h-T)$ differs by $O(\sqrt D/T)$ from
$$
        N\,9^{2/N}\left(\rho^2+|c_0|^2+
                     \sum_{n\ge1}|c_n|^2 \rho^{-2n}\right).
$$
Indeed group the Laurent terms of $f(\rho w)$ modulo $N$ as in [CyclicRoots §2](CyclicRoots.md#2-the-shorter-orbit-and-its-fourier-coefficients). The discarded tail starting at $n=N-1$ has squared norm $O(1/(NT^2))$ also after grouping, by Cauchy–Schwarz with the geometric factors $\rho^{-N}=9/T$ and $n\ge N-1$. The low coefficients have bounded norm. The derivative of the displayed main term in $\log T$ equals twice the normalized sublevel area at $T$. These areas tend uniformly to $a$, since the sublevels are uniformly bounded, eventually include $M$, and each point outside escapes with $\log |Q_h|/D$ tending to a strictly positive number. This proves (1).

Write $b_k(r)=b_{k,k}(r)$. We need the following facts.
$$
 \begin{aligned}
 & b_k(r)\to a\quad(k\to\infty,\ r\to\infty,\ \log r=o(2^k)),\\
 & \frac1{16}\frac{r^2}{r^2+4}\le b_k(r)\le C\max(1,r^2).
 \end{aligned}                                                       \tag{4}
$$
The first follows immediately from [JetTrace (7)](JetTrace.md#5-a-two-sided-area-theorem) with $d=Q_k/r$ tending locally uniformly to zero in $M^\circ$ and $1/d$ doing so in the exterior. The sparse pair is equivalent to the usual companion pair by the basis $u,C_k u,\ldots,C_k^{N-1}u$ with $N=2^k-1$. The subdiagonal ones make this change triangular with diagonal ones, preserving the terminal entry.

For the bounds, by the minimization argument in [Balance §2](Balance.md#2-minimization-and-differentiation) the minimum is attained for both full and restricted changes. The singular value compactness proof applies since even unrestricted changes have bounded condition number on each sublevel. Positive block factors of determinant one suffice. The interpolation by left multiplication with $\exp(tX)$, $X$ Hermitian block diagonal, stays in the class up to left block unitaries. It follows that the minimum is convex in $\log R$, with derivative $2 b_{h,k}(R)$, and every stationary point is minimizing. Convexity is strict. Equality along an interpolation would force $X$ to commute with the changed $C_h$ and the changed $B_h$ to be an eigenvector of the commutator with $X$. Its image line would be an eigenspace direction for $X$. That line is cyclic for the changed $C_h$, forcing $X$ scalar and the logarithmic radius unchanged. Thus the terminal response is strictly increasing. Its quotient by $R^2$ is nonincreasing by concavity of the minimum in $R^2$.

In particular $b_k(1)$ is uniformly bounded by the first part of (4) at larger radii. For the lower bound use the polynomial vector $X$ in the proof of JetTrace (7), with $v^*X=1$, $v$ a unit vector. On the disk of radius $1/4$ at zero we have $|d|\le 2/r$. The Fourier estimate there gives
$$
                   1/16\le \|X(0)\|^2/16\le b_k(r)(1+4/r^2).
$$
The case $k=1$ also follows from $b_1(r)=r^2$.

## 3. The scalar recursion

For some $z_0>0$, start at $x_0=b_k(\sqrt{z_0})$ and use
$$
                  x_{i+1}=x_i-z_i^{-2},\qquad
                  z_{i+1}=x_{i+1}z_i^2 \qquad(0\le i<q).
                                                                        \tag{5}
$$
Require all coordinates positive and $z_q=R^2$. Then the required $z_0$ exists, is unique, and
$$
                           x_q=b_{h,k}(R).
$$
For one step, let $G=\operatorname{diag}(X,g,Y)$ in the decomposition at the top, with $g$ a scalar. Write $a_X=\|Xu\|^2$, $d_X=\|X^{-*}v\|^2$ for the endpoints of the left child, and likewise for the right. Beyond the internal costs for the two children there are exactly three terms
$$
              |g|^2d_X,\qquad |g|^{-2}a_Y,\qquad (1+R^2)a_X d_Y .
$$
Varying the overall scales on the children shows that at a minimum all three must have the same value $w$. In the first variation with respect to $X$ the two terms depending on $X$ then contribute $w\,d\log(a_X d_X)$, where $d$ here denotes differentiation. This is precisely the variation of a single child terminal term at squared radius $w/(a_X d_X)$. Thus the child is optimal at that radius with response $w$. The same holds on the right. Since the response is strictly increasing the squared radii coincide, say with common value $z$. Multiplying the three terms gives
$$
                   w^3=(1+R^2)(w/z)^2.
$$
Thus $R^2=w z^2-1$, and the new terminal response is $wR^2/(1+R^2)=w-z^{-2}$. This proves (5) by descent from a minimizer. Strict increase in the initial $z_0$ at each positive step proves uniqueness. The [exact checks](check_block_balance.py) verify the matrix first variations in the diagonal case and the characteristic polynomials directly.

## 4. The transition

We may take $q\ge1$. From (4), $x_0$ is bounded below by a fixed positive constant if $z_0\ge1$, and otherwise $x_0>z_0^{-2}>1$. Iterating logarithms gives
$$
                  2\eta=\log z_0+\sum_{i=1}^{q}2^{-i}\log x_i .        \tag{6}
$$
If $z_0$ is larger than an absolute constant, $z_{i+1}\ge z_i^{3/2}$ and $x_i\ge x_0/2$ throughout. Indeed these follow by induction since the total drop from $x_0$ then costs at most $2/z_0^2$. Thus $z_0\le C e^{2\eta}$ always. Conversely $x_i\le x_0\le C\max(1,z_0)$, so $z_0$ tends to infinity when $\eta$ does. In this case $k\to\infty$ since $\eta/2^k=s/D\to0$. Apply (4) and the total drop bound to get $x_q\to a$.

When $\eta$ is bounded and $k\to\infty$, $\limsup x_0\le a$ by monotonicity and (4) applied at larger radii. Already $x_1=x_0-z_0^{-2}$ is separated below $a$. We next bound the output away from zero if $\eta$ stays above a positive constant. This restriction implies $k\to\infty$.

Put $t_i=1/x_i$, $p_i=z_i/t_i$. The exact backward equations are
$$
 t_{i-1}=\frac{t_i}{1+1/z_i},\qquad
 p_{i-1}=\sqrt{p_i}(1+1/z_i),\qquad
 t_i-t_{i-1}=\frac1{p_i+1/t_i} .                                     \tag{7}
$$
We have $t_0\le C$. For $z_i<1$ with $i<q$, positivity at the next step forces $t_i<1$. For $z_i\ge1$, $t_i\le 2t_{i-1}$ when $i\ge1$. Hence $t_q\le C 2^q$ and $p_q=e^{2s}/t_q>1$ for large $h$ since $e^s\ge D$. Now $p_i\ge1$ at every step, so $t_q\le C+q$. Consequently
$$
          p_i\ge\exp(2^{i-q}(2s-\log t_q))\ge\exp(\eta 2^i),\qquad
          t_q\le C+\sum_{i=1}^q e^{-\eta 2^i}.                       \tag{8}
$$
This proves both separations on compact positive windows.

## 5. The logarithmic correction

Let $\eta\to0$, $n=\lfloor L\rfloor$. Here $n\to\infty$, $n\le q$, and $t_q-t_n=O(1)$ by (8). Since $z_0$ is bounded, $t_i\ge t_0\ge c>0$, so $z_i=p_i t_i\ge c$. Iterating the middle equation of (7) yields
$$
                   p_i\le C e^{2\eta 2^i},
$$
which is bounded uniformly for $0\le i\le n$. Thus $c'(1+i)\le t_i\le C+i$ throughout that range by the increment in (7). Put $v_i=p_i-1$. Then
$$
             0\le v_{i-1}=\sqrt{1+v_i}-1+\frac{1}{t_i\sqrt{1+v_i}}
                          \le \tfrac12 v_i+1/t_i .
$$
Summing gives $\sum_{i=1}^n v_i=O(\log(n+1))$. Iterating from $n$ gives $v_i=O(2^{i-n}+1/(1+i))$, so the sum of the squares is bounded. Taylor expansion in (7) now gives
$$
 \begin{aligned}
   v_{i-1}&=\tfrac12 v_i+1/t_i+O(v_i^2+t_i^{-2}),\\
   t_i-t_{i-1}&=1-v_i-1/t_i+O(v_i^2+t_i^{-2}).
 \end{aligned}
$$
In particular $t_i=i+O(\log(i+2))$ for $i\le n$, hence $\sum_{i=1}^n 1/t_i=\log n+O(1)$. Summing the first equation gives $\sum_{i=1}^n v_i=2\log n+O(1)$. Summing the second gives $t_q=t_n+O(1)=L-3\log L+O(1)$.

Together with §4, subsequence selection proves (3). In the block regime that preserves the answer, the initial scalar is itself an unrestricted response at increasing size. Its limit in (4) uses the area and does not compute it independently.
