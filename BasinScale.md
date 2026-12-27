# Derivatives around a superattracting cycle

This informal estimate is for use in [the time bound for finite cascades](CascadeTime.md). It uses a Lean derivative estimate and the uniform multiplier sheets. The rest, in particular the inverse parameter chart below, is a paper proof.

Write $f_c(z)=z^2+c$, $z_i=z_i(c)=f_c^i(0)$ and
$$
        A_i=(f_c^{i-1})'(c)=\prod_{j=1}^{i-1}2z_j,\qquad i\ge1 ,
$$
where the prime is a **spatial** derivative. At a center $a$ of least period $J$ put $A(a)=|A_J(a)|$, and write $m(a)$ for the area of its hyperbolic component. There is a function $Y(a)\ge0$ and $b>0$ with
$$
 \boxed{\quad
       \sum_a m(a)e^{bY(a)}<\infty,\qquad
       \log^+ A(a)\le C\log(2J)\big(\log(2J)+Y(a)\big).
       \quad}                                                       \tag{1}
$$
All periods are included. This is an estimate on a logarithmic scale. It leaves the existence of an unrestricted positive power moment of $A(a)$ open.

The proof tests drops in the closest return between times $n$ and $2n$. One last test at $g=J$ replaces the zero distance by $1/A(a)$. The essential calculation pairs two inverse images of the critical value neighborhood under $f_c^g$. A pole of a quadratic differential at $c$ must contribute opposite leading terms from those two images.

## 1. A disk in parameter space

Fix $n<g\le2n$, and a center $a$ of period $J\ge g$. Set
$$
                   s=\min_{1\le i\le n}|z_i(a)|>0.
$$
There is a fixed small $d>0$ such that, if $|z_g(a)|<d s g^{-30}$, the polynomial $c\mapsto z_g(c)$ has a univalent right inverse through $a$ on
$$
                         |w|<d s g^{-30}.                           \tag{2}
$$
Its image lies in $|c|\le2$ and its value at zero has exact period $g$. The number $s$ stays fixed during motion. This makes the target disks concentric even for different centers.

At $a$, for $1\le i<g$, we have
$$
                |A_{i+1}(a)|\ge (256i^3)^{-1}.                     \tag{3}
$$
Indeed all cycles of period at most $i$ repel at this hyperbolic parameter. Use [OrbitPower.local_return](MandelbrotArea/OrbitPowerReturn.lean) with first time unit one, $n+1$ there equal to $i$ and its exponent below three.

Work at a running parameter $c$ under the bounds
$$
 |x|\le 2d s g^{-30},\quad x=z_g(c),\qquad
 y_i=|z_i(c)|>0\ (1\le i<g),\quad
 \min_{1\le i\le n}y_i\ge s/2,\qquad
 |A_{i+1}(c)|\ge (512g^3)^{-1}\ (1\le i<g).                         \tag{4}
$$
All marks including $c$ have modulus at most two by escape, since $|x|$ is small. Also $\log^+(1/y_i)\le Cg$ by (4) and $|A_i|\le4^{i-1}$, and $\log^+(1/s)\le Cg$ by (3).

## 2. An inverse of the dynamical iterate

Put $L=A_g$ at the running parameter and $W_i=s|A_i/L|$. Then
$$
                    W_i\le C y_i\quad(1\le i<g),\qquad
                    W_1\le Cg^3 r^2,\quad r=\min_{1\le i<g} y_i.   \tag{5}
$$
For the first assertion, observe that if the disk of radius $R$ about $z_k$ misses $z_1,\ldots,z_{k-i}$, the inverse of $f_c^{k-i}$ taking $z_k$ to $z_i$ exists on that disk and omits zero. Quarter gives $R|A_i/A_k|\le4y_i$. Here and below it suffices for the open disk to miss those points.

Write $S=s/2$. If $r>S/32$, use $k=g$ and $R=S/64$. Otherwise record the strict decreases of the running minimum truncated above by $2r$, ending at $r$. Write their times as $t_1<\cdots<t_b$, and the decreases as $d_l$. They sum to $r$ and each $t_l>n$. For $i<t_l$, use $k=t_l$, $R=d_l$. Between successive listed times $t,k$, including $k=g$ as the last destination, the lag is at most $n$, so
$$
                     |A_k|\ge\frac{S}{8y_t}|A_t|
                               \ge\frac{S}{16r}|A_t|
$$
by taking $R=S/2$. This gain is at least two. Some $l$ has $2^{b-l}d_l\ge r/2$ by summation. Thus $|A_i|/y_i\le4|A_{t_l}|/d_l\lesssim |L|/s$ for $i<t_l$ using all remaining gains, including the last one of size at least $S/(16r)$. For $t_l\le i<g$ use $k=g$, $R=S/2$ directly. At an index $i$ of the minimum $r$, (4) gives $|A_i|\gtrsim g^{-3}/r$, proving the second bound in (5).

For $|u|\le c_0/g$ there is now a univalent inverse $H$ of $f_c^{g-1}$ on the points $x+s u$, satisfying
$$
              H(x+s u)=c+\frac{s}{L}\big(u+O(g|u|^2)\big),\qquad
              H'(x+s u)=\frac1L\big(1+O(g|u|)\big).                \tag{6}
$$
Indeed, write the perturbed orbit from time 1 through $g$ as $z_i+(s A_i/L)t_i$. Then
$$
                   t_{i+1}=t_i+\frac{s A_i}{2 L z_i}t_i^2 .
$$
The quadratic coefficients are bounded by (5). Starting with $t_g=u$, solve backwards using the local inverses at zero. Each changes its argument by at most a fixed constant times its squared modulus on a fixed disk. Summing these changes keeps all $|t_i|\le2|u|$ if $c_0$ is small. The derivative follows by multiplying the inverse derivatives. This proves (6).

## 3. A dual estimate from opposite branches

For vectors indexed from 1 through $g$, use
$$
 Q(v)(z)=\sum_{i=1}^g\frac{v_i}{z-z_i},\qquad
 \mathcal L e_i=\frac{e_{i+1}-e_1}{2z_i}\ (i<g),\quad
 \mathcal L e_g=0.
$$
Let $q=Q(v)$ and $p=(I-\mathcal L)v$. Write $\|\cdot\|$ for area $L^1$ norm on the disk $D$ of radius four at zero. We claim
$$
                s|v_g|\le Cg^{12}\mathcal P(p),\qquad
                \mathcal P(p)=\|Q(p)\|+\sum_i W_i|p_i| .           \tag{7}
$$
The indices are formal, so collisions among marked points are permitted. We keep the weights even if two rational functions coincide.

Normalize $s v_g=1$ and suppose $\mathcal P(p)\le d_1 g^{-12}$, for $d_1$ small. Summing backwards from row $g$ down to row 2,
$$
               \frac{s A_i v_i}{L}=1+O(\mathcal P(p))              \tag{8}
$$
for every $i$, because $A_{i+1}=2 z_i A_i$.

Push a quadratic differential forward by summing $q(w)/f_c'(w)^2$ over the two preimages $w$ of the argument. The operator contracts the norm by change of variables, since $f_c^{-1}D\subset D$. For $q_y(z)=1/(z-y)$ one has
$$
       (f_c)_* q_y=(q_{f_c(y)}-q_c)/(2y)\quad(y\ne0),
                   \qquad (f_c)_* q_0=0 .
$$
Consequently with $\delta=|x|/s\le 2d g^{-30}$,
$$
   e:=\|q-(f_c)_*q\|
        \le\mathcal P(p)+C\delta(1+g+\log^+(1/\delta)),            \tag{9}
$$
using zero for the correction at $\delta=0$. Only the final column requires a correction. For points of bounded modulus the norm of a difference of two simple poles at distance $h$ is $O(h(1+\log^+(1/h)))$. Integrate separately within $2h$ of a pole and bound by $C h$ times inverse squared distance farther out. Here $h=|x|^2$, $|v_g|=1/s$ and $\log^+(1/s)\le Cg$.

Take $t=d_2 g^{-10}$, choosing $d_2>0$ small first, then $d_1,d$ sufficiently small in terms of $d_2$. In the annulus $t<|z|<2t$ set
$$
              h(z)=H(s z),\qquad F(z)=q(h(z))h'(z)^2.
$$
We have
$$
                  |z F(z)-1|\le1/10 .                              \tag{10}
$$
For the pole at $c$, (6) and (8) give $z F_1(z)=1+O(\mathcal P(p)+gt+\delta/t)$. The remaining poles lie at distance at least $r^2$ from $c$, since $z_{i+1}-c=z_i^2$. By (5) we have $|h(z)-c|\lesssim W_1t\lesssim g^3 t r^2$. The residues at these indices have modulus at most $C g^3 |L|/s$ by (4) and (8). Thus the error in $z F$ from all of them together is $O(g^4 W_1 t/r^2)=O(g^7t)$. These choices give (10).

Now $(f_c^g\circ h)(z)=c+s^2 z^2$. Over the image of a half annulus of angular width $\pi$, the two branches $h(z),h(-z)$ are distinct and lie in $D$. Their contributions to the pushforward by $f_c^g$ have the same denominator $(2s^2z)^2$ and numerators $F(z),F(-z)$. All other branches can be bounded by the triangle inequality. Thus with $B$ this half annulus,
$$
 \begin{aligned}
    g e&\ge\|q\|-\|(f_c^g)_*q\|\\
       &\ge\int_B\big(|F(z)|+|F(-z)|-|F(z)+F(-z)|\big)\,dA(z)
         \ \gtrsim\ t .
 \end{aligned}
$$
The first inequality uses contraction and telescoping. The middle one uses change of variables, with the absolute squared denominator canceled by the area Jacobian. The last one uses (10) at the two opposite points. This contradicts (9), since $g e/t$ is as small as desired uniformly in $g\ge2$ when $d_1,d$ are small. It proves (7).

## 4. Continuing the parameter inverse

If $p=0$, (7) gives $v_g=0$ and backward recurrence gives $v=0$. Solve the transpose system
$$
             (I-\mathcal L)^T V=s e_g .
$$
Then $V_{i+1}=2z_i V_i+V_1$ for $i<g$ and $V_g=s$. In particular $V_1\ne0$ and $V_i=V_1 z_i'(c)$ with **parameter** derivatives. The function $u=z_g(c)/s$ has nonzero derivative, and $V_i=dz_i/du$ on its local inverse. By (7), $|\sum p_i V_i|\le C g^{12}\mathcal P(p)$ for every $p$.

Take $p=e_{i+1}-e_1$. Its two poles are at distance $y_i^2$. Their difference has norm $O(g y_i^2)$ by (4) and the pole estimate. Also $W_{i+1}=2y_i W_i\lesssim y_i^2$, and $W_1\le Cg^3 y_i^2$. Hence
$$
             \left|\frac{d}{du}\log z_i\right|
             =\left|\frac{V_{i+1}-V_1}{2z_i^2}\right|
                    \le C g^{15}\qquad(1\le i<g).                  \tag{11}
$$
Taking $p=e_1$ also bounds $|dc/du|$ by $C g^{12}$, since $W_1\lesssim y_1$.

Lift a segment from $z_g(a)/s$ to any point of $|u|<d g^{-30}$. By (11) the modulus of each earlier mark and each derivative product changes by a factor between $3/4$ and $4/3$, decreasing $d$ if needed. Even the logarithmic change of a product of $g$ marks is at most $2Cd g^{-14}$. Thus (4) persists with strict margins from the initial (3). The bound on $dc/du$ gives an endpoint limit on any maximal segment, where local inversion still holds. The lifts define a holomorphic inverse on the disk. Indeed each lifted segment is covered by a finite chain of inverse germs which also works for nearby endpoints, by compactness. A right inverse is injective. Returning to $w=s u$ gives (2), and the earlier nonzero marks give its exact-period assertion.

## 5. Summing the areas

Fix $g\ge2$ and let $n$ be the unique power of two with $n<g\le2n$. At centers $a$ of period $J\ge g$ put
$$
        d_g(a)=
        \begin{cases}
        |z_g(a)| & g<J,\\
        1/A(a) & g=J.
        \end{cases}
$$
For some absolute $d_3>0$ sufficiently small and every $v\ge0$,
$$
         \sum_{\substack{a:\ J\ge g\\ d_g(a)<d_3 g^{-32}e^{-v}s}}
                                m(a)\le Cg^{-4}e^{-2v}.             \tag{12}
$$
Here $s$ is computed separately at each center. Write $\rho_a$ for the component conformal radius at $a$. The disks $D(a,\rho_a/8)$ are disjoint and $m(a)\asymp\rho_a^2$ by the [uniform sheet bound](MultiplierSheets.md).

Write $\phi$ for the inverse in (2) with radius $R=d s g^{-30}$. In both cases
$$
              |a-\phi(0)|+\rho_a\le C |\phi'(0)|\,d_g(a).
$$
If $J>g$, the first term is bounded by Koebe growth since $a=\phi(z_g(a))$. The point $\phi(0)$ belongs to a different component, so $\rho_a\le4|a-\phi(0)|$. If $J=g$ the first term vanishes and
$\rho_a=|\phi'(0)|/(2 A(a))$. Indeed the continued periodic point through zero has parameter derivative $z_g'(a)$ by the fixed point equation, so the multiplier derivative there is $2 A_g(a)z_g'(a)$.

By quarter, $D(a,\rho_a/8)$ lies in $\phi(\{|w|<C_0 g^{-2} e^{-v}R\})$ for a fixed $C_0$ that can be made less than $1/4$ by shrinking $d_3$. At fixed $g$ all such inverse images of **full** disks are disjoint or nested. If two meet, their inverses agree at the same target value, then by local inversion and identity on the smaller disk they coincide there. Their images with the common radius fraction are nested in the same order. For any finite subfamily retain maximal full images, all in $|c|\le2$. In each, Koebe distortion bounds the area of the smaller image by $C g^{-4}e^{-2v}$ times the full area. Summing these estimates proves (12), by finite exhaustion.

For $|c|<1/8$ no center of period greater than one exists, since the disk of radius $1/4$ is invariant and contracting there. Start therefore with $|a|\ge1/8$ for $J>1$. By (12) and summation over $g$ there is $Y\ge0$ with tail $O(e^{-2v})$ in component area such that all $2\le g\le J$ satisfy
$$
           d_g(a)\ge d_3 g^{-32}e^{-Y(a)}
                         \min_{1\le i\le n}|z_i(a)|.
$$
One may take $Y$ to be the maximum of zero and the logarithms of the right-to-left ratios before inserting $e^{-Y}$. In each block $(n,2n]$ the running minimum, including the replacement at $J$, thus falls by a factor at most $d_3^{-1}(2n)^{32} e^Y$. There are $O(\log(2J))$ blocks, including the possibly truncated last one. Taking logarithms gives (1) with any $0<b<2$. The period-one center contributes $A=1$ and we take $Y=0$ there.
