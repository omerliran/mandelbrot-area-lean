# Directional dependence of the marked radius

This informal argument sharpens [the two-sided estimate at the Mandelbrot mark](MarkedEscape.md). Its application to cancellations between different marks is in [the area comparison](MarkedStability.md#7-complex-coefficients-and-cancellations).

Use the notation of that first note. Reflect the slope if necessary so that $\lambda$ is near $1$. Put
$$
 \begin{aligned}
 q(a)&=(a-\nu)/\lambda,\qquad q(a)-a=\xi+\gamma(a+2),\\
 \xi&=(2(\lambda-1)-\nu)/\lambda,\qquad\gamma=\lambda^{-1}-1,\\
 \varepsilon&=|\lambda-1|+|\nu|\asymp|\xi|+|\gamma|,\qquad
 T=\log(1/\varepsilon),\qquad D=\operatorname{dist}(\xi,(-\infty,0]).
 \end{aligned}
$$
For the inverse Laurent coefficients $b_j$ we prove, uniformly in the direction as $\varepsilon\downarrow0$,
$$
 \boxed{\displaystyle
 H=\log\limsup_j |b_j|^{1/j}
     \asymp D+\frac{|\xi|}{\sqrt T}+\frac{\varepsilon}{T^{3/2}}.} \tag{1}
$$
In particular the loss is of order $\varepsilon/T^{3/2}$ on the complex line $\nu=2(\lambda-1)$. On rays in the $(\xi,\gamma)$ coordinates with $\xi$ strictly negative real it is of order $\varepsilon/\sqrt T$, and on all remaining fixed rays it is of order $\varepsilon$.

## 1. A single close return

By [the height identity](MarkedEscape.md#1-critical-heights-and-the-radius), $H$ is the greatest positive critical value of $G(a)=g_a(q(a))$. Fix a critical point at height $h\ge\varepsilon/T^2$. Smaller heights already satisfy the desired upper bound. Set $F(z)=z^2+a$, $x_i=F^i(q)$, $D_i=(F^i)'(q)$, $d=|q-a|$ and take $N$ as in [the return estimate](MarkedEscape.md#3-how-close-an-escaping-mark-can-return), so $2^{-N}\asymp h$. The coarse upper bound in that note gives $N\asymp T$ and
$$
       \varepsilon\le h N^C,\qquad d\le C\varepsilon .
$$
An exponent $C$ on $N$ denotes an absolute constant which may increase. The estimates on orbit products, returns and the terminal separation there work with $d$ in place of $\varepsilon$, since $Nd=o(1)$. In particular, for $r_j=|x_j-q|+d$,
$$
 r_j\gtrsim h\quad(j\ge1),\qquad
               4^j\sqrt{r_j}\gtrsim1\quad(1\le j\le N/2).       \tag{2}
$$
The endpoint $j=N/2$ also follows from terminal separation.

No $x_i$ can vanish at a positive critical value. Otherwise $x_{i+1}=a$ and its parameter derivative is one. Differentiating $2^{i+1}G(a)=g_a(x_{i+1})$ there gives the nonzero gradient of the ordinary exterior potential on the right. Thus [the transfer argument](MarkedEscape.md#4-transfer-and-the-upper-bound) applies. Its layer estimate and source bound give
$$
       I(B)=\int_{\{g_a<B\}}\left|\sum_{i\ge0}
                    \frac1{D_i(z-x_i)}\right|dA(z)\le hN^C .    \tag{3}
$$
Here $B$ can be any sufficiently large fixed constant. This step uses no disk free of returns and no lower bound on $h/d$.

First locate the indices with $r_j\le2^{-N+u}$ where $0\le u=o(N)$. They satisfy
$$
              N/3-O(1+u)\le j\le N/2+O(1+u).                   \tag{4}
$$
Indeed $j\le N$ and terminal separation gives $1\le C4^{N-j}r_j$. For $3j\le N$ compare orbit segments ending one step before $x_j$. The difference-of-squares estimate for that step, using $|x_{j-1}|\le\sqrt{r_j}$, gives
$$
      |x_{i+j}-x_j|\le C4^j r_i(\sqrt{r_j}+4^j r_i)
                                  \quad(i+j\le N).
$$
With $i=j$ and then $i=2j$, use (2) to obtain
$r_{2j}\le C16^j r_j^2$ and $r_{3j}\le C16^{3j} r_j^4$. Thus $1\le C4^{N+3j} r_j^4$ by the same terminal separation, proving (4).

There cannot be two such indices. If $j<k$ are two of them then $l=k-j\le N/6+o(N)$ and
$$
     |x_{l-1}|\le |x_{k-1}|+C4^l r_j\le 2^{-N/2+o(N)}.
$$
This would give $r_l\le 2^{-N+o(N)}$ in contradiction to (4).

Integrate the residue formula on circles about $q$. Up to the nearest positive-index pole or a fixed small radius, the enclosed residue is one. This forces some $|x_j-q|\le C I(B)$ because those disks are contained in $\{g_a<B\}$. Put $R=2^{-N+\sqrt N}$. By (3) and the uniqueness just proved, every circle of radius between $R/2$ and $R$ encloses just $q$ and $x_j$. Another integration gives
$$
      |1+1/D_j|\le C I(B)/R=o(1),\qquad D_j=-1+o(1).            \tag{5}
$$
Below, $r=r_j\le hN^C$ and (4) applies with $u=O(\log N)$.

## 2. The derivative up to the last squaring

Put $M=N-j$, $\Delta_i=x_{j+i}-x_i$ and $s_i=x_{j+i}+x_i$ for $0\le i\le M$. Each subproduct of $|s_i|/4$ for $i<M$ is bounded by an absolute constant, by the summable positive excess of $|x_i|$ above two. We claim
$$
             \prod_{\substack{i<M\\ i\ne j-1}}\frac{|s_i|}{4}
                              \ge N^{-C}.                       \tag{6}
$$
We have $1\le|\Delta_M|\le r\prod_{i<M}|s_i|$. If $j>N/2$ use $4^M r\le CN^C$. If $j\le N/2$ use $|s_{j-1}|\le C(\sqrt r+4^j r)\le C4^j r$ by (2), and $4^N r^2\le CN^C$. This proves (6), and any subproduct of (6) has the same type of lower bound.

Take $m=\min(j-1,\lfloor N/2-C_0\log N\rfloor)$ with $C_0$ large so $m\le M$ by (4) and
$$
                 \sum_{i<m}|\Delta_i|/|s_i|\le C N^C4^m r=o(1).
$$
Replacing $s_i$ by $2x_i$ on this prefix gives $|D_m|\ge4^mN^{-C}$ and $\min_{i<m}|x_i|\ge N^{-C}$. For $m\le i<j-1$ put $l=j-i-1=O(\log N)$. Then
$$
 N^{-C}\le r_l\le r+|x_l-x_j|\le r+C4^l(|x_i|^2+d),
$$
using (2) and comparing the segments starting at $q$ and $x_{i+1}$. Thus $|x_i|\ge N^{-C}$ on this final stretch as well.

Write $E=\exp(C\log^2 N)$ with $C$ again allowed to increase. Multiplication, followed by (5), gives
$$
 |D_{j-1}|\ge4^j/E,\quad |x_{j-1}|\le4^{-j} E,\quad
 |x_j-a|\le16^{-j} E=o(h).                                    \tag{7}
$$
The little-oh follows from (4). In particular $r\le2d+o(h)$, so (2) implies the useful bound
$$
                            h\le C d .                         \tag{8}
$$
Also $a\to-2$. Any limit of the parameters belongs to the ordinary Mandelbrot set, since the orbits are bounded through time $N$ and $q-a\to0$. For $R_a=(1+\sqrt{1+4|a|})/2$ we have $|x_i|\le R_a+C(2R_a)^{i-N}$ by the backwards square-root estimate. A limiting modulus strictly below two would contradict $|D_m|\ge4^mN^{-C}$. On the circle of radius two only $-2$ can satisfy $|a^2+a|\le2$.

## 3. Parameters at least a negative power of N away from the tip

Put $\delta=|a+2|$ and fix a large constant $K_0$. Suppose $\delta\ge N^{-K_0}$. Then $|a|\le2-c\delta$ for all sufficiently large $N$. To see it take $4^{-k}\asymp\delta$ in [the first passage limit](MarkedEscape.md#the-first-passage). Along a convergent subsequence $4^k(a+2)\to x\ne0$ while $4^k(q-a)\to0$. The point $2\cosh\sqrt{-2x/3}$ has bounded orbit at $-2$, since $N-k\to\infty$. It lies in $[-2,2]$ by the Chebyshev formula, forcing $x$ positive real. This proves the claimed inequality. The estimate using $R_a$ then gives the bound $CA^l$ on any product of $l$ secants $s_i$ up to time $M$, with $A=4-c_1\delta$ for some fixed $c_1>0$.

There is an additional factor $\sqrt\delta$ for an initial product. With $J=\lceil C_2\log(1/\delta)\rceil=O(\log N)$ we have
$$
                 \prod_{i<J}|s_i|\le C A^J\sqrt\delta .         \tag{9}
$$
Indeed $|\Delta_i|\le C4^Jr$ is negligible there. If any $|x_i|\le K_1\sqrt\delta$ on this prefix, use that one factor and bound the others as before. Otherwise put $\beta=\beta(a)$ as in [the linearization](MarkedEscape.md#the-first-passage). The identity
$$
           x_{i+1}^2-\beta^2=(x_i^2-\beta^2)(x_i^2+a+\beta)
$$
gives
$$
 \prod_{i<J}2|x_i|
  =2^J\sqrt{\frac{|x_J^2-\beta^2|}{|q^2-\beta^2|}}
       \prod_{i<J}\frac{|x_i|}{\sqrt{|x_i^2+a+\beta|}}
         \le C(2.2)^J/\sqrt\delta .
$$
Here $|q^2-\beta^2|\asymp\delta$, $|a+\beta|\asymp\delta$ and $K_1$ is fixed large enough to bound each factor in the last product by $1.1$. The product of the secants differs by a relative $o(1)$. Taking $C_2$ large gives (9).

For $j>N/2$, terminal separation and (9) give $1\le CA^{N-j}\sqrt\delta\,r$. For $j\le N/2$ they give $|\Delta_{j-1}|\le CA^j\sqrt\delta\,r$ up to the near-critical step. By (4), (7), $r\gtrsim h$ and $A=4-o(1)$ we have $|x_{j-1}|=o(A^j\sqrt\delta\,r)$. Thus $|\Delta_j|\le CA^{2j}\delta r^2$. Continuing to time $M$ gives $1\le CA^N\delta r^2$. In either case
$$
 h\le C r\sqrt\delta\,e^{-cN\delta}
    \le C'(|\xi|+\varepsilon\delta)\sqrt\delta\,e^{-cN\delta}
    \le C''\left(\frac{|\xi|}{\sqrt T}+\frac{\varepsilon}{T^{3/2}}\right). \tag{10}
$$
This completes the upper bound at these parameters.

## 4. Parameters closer to the tip

Suppose $\delta<N^{-K_0}$. We show first that
$$
                          \delta\le 4^{-j} N^C .                \tag{11}
$$
If $\delta\le C_3 d$ for a large fixed $C_3$, use $d\le hN^C$ and (4). Otherwise $|q^2-\beta^2|\gtrsim\delta$. In the product identity proving (9) go up to $m$ from §2. Since $|x_i|\ge N^{-C}$ before $m$, the last product is at most $\exp(CN^{2C+1}\delta)=1+o(1)$ by fixing $K_0$ large enough. The constants in §2 were independent of $K_0$. Thus $4^m N^{-C}\le |D_m|\le C 2^m/\sqrt\delta$. Since $m=j-O(\log N)$ this gives (11).

For $\Re\xi\ge0$ use (8), $d\le |\xi|+C\varepsilon\delta$ and $D=|\xi|$. For $\Re\xi\le0$ we must exploit $D=|\Im\xi|$. Use the [local linearization](MarkedEscape.md#the-first-passage) and put $y=x_j$. For $z=q,y$ define
$$
   v_z=\mu^{j-2}\chi_a(F(z)),\qquad F^{j-1}(z)=L_a(v_z).
$$
By (4), (7), (11) we have $|a+2|+|z-a|\le 4^{-j}N^C$. Taylor expansion at $-2$ as in the first passage, with $(\mu/4)^{j-2}=1+O(j\delta)$, gives $|v_z|\le N^C$ and
$$
 v_z=4^{j-1}(-2(a+2)/3-(z-a))+O(4^{-j}N^C).                    \tag{12}
$$

We need two uniform comparisons when $|v|\le N^C$. Take $n=\lceil C'\log N\rceil$ large enough that $v/\mu^n,v/4^n$ are in a fixed small disk. Then
$$
           |L_a(v/\mu^n)-L_{-2}(v/4^n)|\le C(1+n)\delta
$$
by local holomorphy. If the $a$-orbit through the final $n$ steps is bounded, then $|L_a(v)-L_{-2}(v)|\le N^C\delta$ by comparison one step at a time, since the cost is bounded per step while the distance is at most one. This applies to $v_q$ because those steps lie on the orbit through $j-1$.

Without that boundedness condition we still have
$$
           \left|g_a(L_a(v))-|\Re\sqrt v|\right|\le N^C\sqrt\delta. \tag{13}
$$
Indeed $J(z)=g_{-2}(z)$ is uniformly $1/2$-Hölder for small displacements by integrating the gradient $1/|\sqrt{z^2-4}|$ off the interval $[-2,2]$, using continuity on it. The bound $|J(F(z))-2J(z)|\le C\sqrt\delta$ telescopes to $\|g_a-J\|_\infty\le C\sqrt\delta$. Apply this and Hölder continuity to the two local inputs, multiply the resulting error by $2^n$ and use $J(L_{-2}(v))=|\Re\sqrt v|$.

By the bounded comparison and (7), $|2\cosh\sqrt{v_q}|\le 4^{-j} E$. Since $|\cosh(u+iv)|^2=\sinh^2 u+\cos^2 v$ for real $u,v$, we have
$$
 v_q=-s+O(4^{-j}E),\qquad s=(\pi/2+\pi l)^2\ge\pi^2/4
$$
for an integer $l$, absorbing powers of $N$ in $E$. Equation (12), (7) and $|\gamma|\le C\varepsilon\le4^{-j}N^C$ give
$$
 \tfrac23(a+2)+\xi=4^{1-j}s+O(16^{-j}E),\qquad
 v_y=-s+4^{j-1}\xi+O(4^{-j}E).                                \tag{14}
$$
Thus $b=\Re a\ge-2$ and $|\Im a|\le 2^{-N}N^C$. Also $4^{-j}E=o(4^j h)$ by (4).

If $j\ge2N/5$, then $\Re v_y\le-c<0$, so $|\Re\sqrt{v_y}|\le C|\Im v_y|$. By (11), (13), (14),
$$
 2^{2j-1}h=g_a(L_a(v_y))
      \le C4^j|\Im\xi|+O(4^{-j}E+2^{-j}N^C)
      = C4^j|\Im\xi|+o(4^j h).
$$

For $j<2N/5$, the inequality $4^j\varepsilon=o(1)$ gives $v_y=-s+o(1)$. The bounded comparison applies to $v_y$ since $2j-1<N$. As $L_{-2}'$ is bounded on $\Re v\le-c,\ |\Im v|\le1$ and $L_{-2}$ is real on the real axis,
$$
        z_*=x_{2j-1}=o(1),\qquad
        |\Im z_*|\le C4^j|\Im\xi|+4^{-j}E .
$$
Use the real parameter $b$ above. Put $B_b=\beta(b)$ and $J_b(z)=J(2z/B_b)$. Then $J_b(F_b(z))\le2J_b(z)$, since
$$
            F_b(B_b u)/B_b=(B_b/2)(2u^2-1)+(1-B_b/2)
$$
is a convex combination, the Chebyshev map doubles the interval Green function, and the closed sublevels are convex ellipses containing $1$ in the $u$ coordinate. Hölder continuity and telescoping give $g_a(z)\le J_b(z)+C\sqrt{|\Im a|}$. Near zero $J_b(z)\le C|\Im z|$ by the bounded gradient away from the endpoints. It follows that
$$
 2^{2j-1} h\le C4^j|\Im\xi|+O(4^{-j}E+2^{-N/2}N^C)
             = C4^j|\Im\xi|+o(4^j h)
$$
using (4) again. This proves $h\le C D$ in the remaining case and completes the upper bound in (1).

## 5. The matching lower bound

The [two passages near nonreal parameters](MarkedEscape.md#choosing-a-scale-in-each-direction) already give
$$
            H\ge c\left(|\xi|/\sqrt T+\varepsilon/T^{3/2}\right)
$$
from the factor $\rho\sqrt\delta$ there. It remains to consider $D\ge|\xi|/\sqrt T+\varepsilon/T^{3/2}$. Write $r=|\xi|$, $\zeta=\xi/r$, $\eta=D/r\ge T^{-1/2}$ and take $k$ with $\theta=4^k r\in[1,4]$. For $a=-2+ru$ the first passage expansion on compact $u,v$ sets gives
$$
 F_a^k(a+rv)=L_{-2}(Au+Bv)+O(kr),
                    \qquad A=-2\theta/3,\quad B=-\theta.
$$
This is the expansion leading to (12) with $\mu^{k-1}$ and $(\mu/4)^k=1+O(kr)$. At the mark $v=\zeta+\gamma u$ the error in using $L_{-2}(Au+B\zeta)$ is $O(kr+\varepsilon)$.

Take a fixed $l$ with $x=-\pi^2/4^{l+1}\in[-1/4,0)$ and put $w=x-B\zeta=x+\theta\zeta$. Then $|w|\asymp1$ and $\operatorname{dist}(w,(-\infty,0])\gtrsim\eta$. Indeed on the left half-plane use the imaginary part, and on the right use either that part or a positive real part bounded below. Now $F_a^{k+l}(q(a))$ is within $O(kr+\varepsilon)$ of $L_{-2}(4^l(Au+B\zeta))$ on compact sets. The latter has a uniformly simple zero at $u=w/A$.

By compactness and Rouché, solve $F_{a(t)}^{k+l}(q(a(t)))=\sqrt r\,t$ on a fixed small $t$-disk, with $u(t)=w/A+O(\sqrt r+kr+\varepsilon)=w/A+O(\sqrt r)$ and $a(t)=-2+ru(t)$ locally conformal. The next iterate is $a(t)+rt^2$. Applying the first passage expansion once more and using the Hölder estimate in (13) on a fixed disk gives
$$
       2^{2k+l+1}G(a(t))=|\Re\sqrt{w+Bt^2}|+O(r^{1/4}).
$$
For $|t|\le c_2\sqrt\eta$ with small fixed $c_2$, the model is positive harmonic with minimum at least $c_3\eta$, and its complex derivative has modulus comparable to $|t|$. The error is $o(\eta)$, so the approximants are positive harmonic there too. On the half disk the derivative error is $O(r^{1/4}/\sqrt\eta)=o(\sqrt\eta)$. Rouché gives a simple critical point with height at least $c_4\,4^{-k}\eta\gtrsim D$. This proves (1).

The directional estimate controls the radius of convergence and is independent of any assertion about the arithmetic nature of the area. It leaves a finite expression for that area open.
