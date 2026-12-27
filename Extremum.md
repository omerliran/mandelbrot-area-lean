# The boundary potential has its unique minimum at −2

Informal proof with an exact integer certificate, December 27, 2026. Write $dm=dA/\pi$, $P_0(c)=c$, $P_{j+1}(c)=P_j(c)^2+c$, and
$$
  X(c)=\int_M |z-c|^{-2}\,dm(z),\qquad
  G(c)=\lim_{j\to\infty}2^{-j}\log^+|P_j(c)|.
$$
For $t\ge2$ and **every** $c$ in the closed sublevel $G(c)\le G(-t)$ we obtain
$$
           \boxed{\,X(c)-X(-t)\ \ge\
                   2^{-48}\frac{t+\Re c}{(t-1)^4}\,.}
$$
In particular the minima on $M$ and on each exterior equipotential occur only on the negative real ray. Together with [HarmonicTip](HarmonicTip.md) this identifies both rate bounds in [SparseRate](SparseRate.md). Formula (5) below expresses the minimum on $M$ by a convergent series. A finite value for the area remains open.

The proof begins with the real-ray analysis and the local comparison in §§1–4. Sections 5–8 prove the global bound, with an [integer verifier](#9-integer-verifier) for the finite inequalities.

Write $e=t-2$, $s=t+\Re c$, $y=\Im c$. Begin with competitors on the same level as $-t$, allowing all of $M$ for $t=2$.

## 1. The comparison at the tip

As $t\to2$ and $c\to-2$ along any such sequence with $c\ne-t$,
$$
 \liminf\frac{X(c)-X(-t)}{s}\ \ge\ \frac4{15}-\frac14>0.             \tag{1}
$$
The numerator is interpreted in the extended reals. In particular $-2$ is a strict local minimum on the boundary, and $-t$ is uniformly a strict minimizer against every competing point in a fixed small neighborhood of $-2$ when $t$ is close enough to 2.

The proof uses a norm for the part of the area near $-2$. In the notation $h>0$, it is
$$
 N(h)=\int_M\frac{h^2\,dm(z)}{|z+2|^2|z+2+h|^2}.
$$
The main estimate is
$$
                         \limsup_{h\downarrow0}N(h)/h<1/4.          \tag{2}
$$
It is important to keep a cancellation between two nearby radial evaluations. A bound on a single diagonal does not give (2).

### The Grunsky inequality on the real ray

Put $u=G(-2-h),\ r=e^{-u}$, with $G=\log|\Phi|$, and let $L=2\cosh u-2$. Write $h=f(L)$, taking $f(0)=0$. Let $B$ be the real symmetric normalized Grunsky matrix $B_{ij}=\sqrt{ij}G_{ij}$ of [ExteriorTrace](ExteriorTrace.md) and $v(r)_j=(-r)^j/\sqrt j$. For two parameters $L,L'$ with corresponding $r,r'$, the Faber identity gives
$$
 \langle (I-B)v(r),v(r')\rangle
                =\log\frac{f(L)-f(L')}{L-L'} .                    \tag{3}
$$
On the diagonal use $\log f'(L)$. Indeed the divided difference for $\Psi$ supplies the $B$ term and the factor $1-rr'$ supplies the Joukowski difference. The Gram matrix of the Cauchy kernels $1/(z+2+h)$ is $I-B^2$ in these vectors. Since $I-B^2=2(I-B)-(I-B)^2$, subtracting two evaluations in (3) gives an upper bound on their squared distance. In §2 we verify $f'(0)=3/2,\ f'(L)\to3/2$. Thus the Cauchy kernels converge in $L^2(M)$ to $1/(z+2)$, by (3) and pointwise convergence off the tip. We obtain
$$
 X(-2)\le 2\log(3/2),\qquad
 N(h)\le 2\log\!\left(\frac32\, f'(L)\frac{L^2}{h^2}\right).        \tag{4}
$$
In fact $(I-B)v(r)$ also converges in norm because $(I-B)^2\le2(I-B)$. The boundary value has the exact convergent representation
$$
 X(-2)=2\log(3/2)-
    \sum_{j\ge1} j\left|[w^{-j}]\log\frac{\Psi(w)+2}{w+2+w^{-1}}\right|^2 .
                                                                    \tag{5}
$$
Use the logarithm tending to zero at infinity. For (5), polarize (3) against $v(r')$ at the limit, then identify coefficients near infinity. This formula still requires an infinite sum.

## 2. A derivative estimate including the periodic term

The following real-ray recursion gives
$$
 h(1-V(u,h))=L,\quad
 V(u,h)=\frac{1+V(2u,h)-h V(u,h)^2}{4\cosh u}.
$$
Indeed the positive dynamical orbit has chart $2\cosh u+h V(u,h)$, and its initial value is $2+h$. For small $|h|$ this operator is a contraction on the closed unit ball of bounded continuous functions on $u\ge0$, with Lipschitz bound $(1+2|h|)/4$. We use its fixed point. It depends analytically on $h$ and is continuously differentiable in the dilation derivative $u\partial_u$. One can differentiate the uniform contraction iterates in this derivative because it commutes with doubling, the coefficients have bounded dilation derivative and the linearized contraction norm stays below one. In particular this derivative tends to zero at $u=0$, also for the $h$ derivatives, by uniform convergence from iterates with this property.

Write $V=A(u)-h D(u,h)$, with $D,D_h$ bounded and $uD_u=o(1)$. Doubling at $h=0$ gives
$$
 A(u)=\frac{\sinh u}{u}\left(\frac13+u^2 W(u)\right),\qquad
 W(u)=\sum_{k\ge1} b(2^k u),\qquad b(v)=\frac1{v\sinh v}-\frac1{v^2}.
$$
In particular $W=O(1+|\log u|)$, $uW'=O(1)$. Set $S=1-V,\ T=-h V_h,\ J=\tanh(u/2)/u$. Implicit differentiation gives
$$
 \frac32 f'(L)\frac{L^2}{h^2}=\frac32\,\frac{S(S+Ju V_u)}{S+T}.
$$
Here $S\to2/3,\ h\sim3u^2/2,\ T=O(h)$, proving the claimed derivative limit. Expanding the right side minus one yields
$$
 \frac32\,\frac S{S+T}
       \left[\frac13-A+Ju A'
              +hD\left(1-\frac2{3S}\right)-hJu D_u
              -\frac{2h^2D_h}{3S}\right].
$$
The last three terms in the brackets are $o(h)$. In the first three, the constant and $W$ terms cancel up to $O(u^4(1+|\log u|))$, and $J u^2(\sinh u/u)=L/2$. It follows from (4) that
$$
              N(h)/h\le u W'(u)+o(1).                              \tag{6}
$$
Replacing $uW'$ by its logarithmic mean without a bound on the ripple would be unjustified.

For an explicit uniform bound use the partial fractions
$$
 v b'(v)=4\sum_{j\ge1}(-1)^{j+1}\frac{v^2}{(v^2+\pi^2 j^2)^2}.
$$
These follow from the ordinary cosecant partial fractions by imaginary substitution and differentiation. Extending the sum over $k$ in $uW'$ to all integers changes it by $O(u^2)$. For each $j$ the resulting inner periodization is that of $g(x)=1/(4\cosh^2 x)$ with period $l=\log2$, at $x=\log(u/(\pi j))$, multiplied by $4(-1)^{j+1}/(\pi j)^2$. The series is absolutely convergent after taking absolute values in $j$ because this periodization is uniformly bounded. The Fourier integral of $g$ is $\pi\xi/(4\sinh(\pi\xi/2))$, by the beta integral after substituting $e^{2x}$. Thus the constant term contributes $1/(6l)$, and the remaining terms in absolute value are at most
$$
 \frac{2}{3l}\sum_{m\ge1}\frac{m d}{\sinh(m d)},\qquad d=\pi^2/l.
$$
This gives (2). For instance $l>69/100,\ d>13$, $x/\sinh x$ is decreasing and $e^{13}>10^5$, so the displayed error is below $1/1000$.

## 3. A parabolic envelope for nearby competitors

For each $c$ in the closed sublevel $G(c)\le G(-t)$,
$$
             |c|\le t,\qquad |P_j(c)|\le P_j(-t)\quad(j\ge1).       \tag{7}
$$
Indeed for $|c|=v\ge2$ the real orbit at $-v$ minimizes successive moduli by $|P_{j+1}|\ge |P_j|^2-v$. The escape rate on the negative exterior ray is strictly increasing with $v$. Once $|c|\le t$, exceeding the real comparison at any positive index would give a strictly larger escape rate under the same lower recursion $x\mapsto x^2-t$. Strictness follows from strict increase of its escape potential above its positive fixed point, for instance by iterating the ratio inequality $(x^2-t)/(b^2-t)\ge(x/b)^2$ for $x>b$ there. At $j=1$, (7) gives $|c+1/2|\le t-1/2$ by the triangle inequality on $(c+1/2)^2$. Thus $s>0$ except at $-t$.

For $e\to0,\ c\to-2,\ c\ne-t$, (7) implies
$$
                  y^2/s\le 4e+o(s+e).                             \tag{8}
$$
The case $s/e\to0$ requires care. Here is a scaling proof. Uniformly on compact complex $b$-sets,
$$
               P_n(-2+4^{-n}b)\longrightarrow 2\cos\sqrt{2b/3}.    \tag{9}
$$
For verification, with $\beta(c)$ the fixed point near 2, linearize the contracting inverse of $z^2+c$ near $\beta(c)$ in a coordinate $\ell_c$ with derivative 1 there. The chart varies holomorphically in $c$, as follows by locally uniform convergence of the normalized inverse iterates. The linear multiplier is $2\beta(c)$ for forward iteration. Start at $-c$ instead of $c$, which gives the same orbit after one step. Then $\ell_c(-c)=-2(c+2)/3+O((c+2)^2)$. At $-2$ the inverse chart is $2\cosh\sqrt{w}$, by doubling and normalization. Since $(2\beta(c)/4)^n\to1$ at this scale, (9) follows in a small disk. Pull the argument back by $4^{-j}$ and use $j$ further polynomial iterates to extend to every compact set. All derivatives converge there as well.

Choose $n\to\infty$ so $4^n(e+s+|y|)\in[1,4]$, and pass to a subsequence with $4^n(e,s,y)\to(E,S,Y)$. For every fixed $j\ge0$, apply (7) at $n+j$ and then (9). Let $j\to\infty$. Growth of the hyperbolic cosine gives
$$
                \Re\sqrt{E-S-iY}\le\sqrt E
$$
with nonnegative real square root part, hence $Y^2\le4ES$. This proves (8) if $S>0$. Otherwise $Y=0,\ E>0$. For fixed $j$ take the local analytic logarithm
$$
 L_{n,j}(b)=\log P_{n+j}(-2-4^{-n}b)
   \longrightarrow L_j(b)=\log(2\cosh(2^j\sqrt{2b/3}))
$$
near $E$, real on the real segment. Put $S_n=4^ns,\ E_n=4^ne,\ Y_n=4^ny$. Expand the real part of $L_{n,j}(E_n-S_n-iY_n)-L_{n,j}(E_n)\le0$. The inequality becomes
$$
   0\ge -L_j'(E)S_n-\tfrac12 L_j''(E)Y_n^2+o(S_n+Y_n^2).
$$
Since $L_j''(E)<0$, $\limsup Y_n^2/S_n\le 2L_j'(E)/(-L_j''(E))\to4E$ as $j\to\infty$. This proves (8) also in the degenerate regime. Taking $e=0$ in (8) shows $\Im z=o(\Re(z+2))$ for $z\in M$ approaching $-2$.


## 4. Proof of (1)

Write $z=-2+p+iq$, $D_t=(p+e)^2+q^2$ and
$$
                 \sigma=s+y^2/s-2e .
$$
Averaging the values for $z,\bar z$, then using convexity of $x\mapsto1/x$, gives
$$
 \frac{X(c)-X(-t)}s\ \ge\
 \int_M \frac{2p-\sigma}{D_t\,[D_t+s(\sigma-2p)]}\,dm(z).           \tag{10}
$$
The second factor in brackets is the mean squared distance. In all cases $\sigma\le3$ by the disk bound in §3. Near the tip $\sigma\to0$ by (8).

The main cardioid $D_1$ and period-two disk $D_2$ contribute $4/15+o(1)$ to (10). Indeed their limiting contributions are the negative $t$-derivatives at $t=2$ of $X_i(-t)=\int_{D_i}|t+z|^{-2}dm$, both $2/15$. The exact formulas used here for exterior $c$ are
$$
 e^{-X_1(c)}=1-\frac{3}{8d}+\frac{\Re c/8-3/256}{d^2},
 \quad d=|c|^2,\qquad
 e^{-X_2(c)}=1-\frac1{16|c+1|^2}.                                 \tag{11}
$$
For the first, pull back by $u/2-u^2/4$ on the disk. The Dirichlet energy of the logarithm gives the product $\prod_{i,j}(1-r_i\bar r_j)$ with $r_1+r_2=1/(2c),\ r_1r_2=1/(4c)$, by factoring the corresponding quadratic. The second is the disk formula.

There is no negative part when $\sigma\le0$. Suppose it is positive, and put $h=\sigma/3$. On $0<p<\sigma/2$ set $v=p/\sigma,\ a=e/\sigma,\ b=s/\sigma$. Then $q=o(p)$ uniformly by §3, since $p\to0$ implies $z\to-2$ by $|z|\le2$. By (8) we have $b+2a\ge1-o(1)$. The absolute value of the negative integrand in (10) is bounded by
$$
                 (1+o(1))\frac{h}{|z+2|^2|z+2+h|^2}.               \tag{12}
$$
Indeed the ratio is at most $1+o(1)$ times
$$
  \frac{3(1-2v)v^2(v+1/3)^2}{(v+a)^2[(v+a)^2+b(1-2v)]}.
$$
For a lower bound on the denominator one may assume $b+2a=1$ up to a uniform factor $1-o(1)$, by scaling both $a,b$ and using the nonnegative coefficients in them. For $b=1-2a,\ 0\le a\le1/2$, the denominator minus $v^2(1-v)^2$ is
$$
 2av(1-3v+4v^2)+a^2[(1-a)^2-(6-8a)v+14v^2]\ge0
$$
by the quadratic discriminants. Finally
$$
 (1-v)^2-3(1-2v)(v+1/3)^2=\tfrac23(1-3v)^2(1+v)\ge0.
$$
This proves (12). Its integral is at most $(1+o(1))N(h)/h$, giving (1) by (2). The choice $h=\sigma/3$ makes the real rational inequality sharp at $v=1/3$.

## 5. Global result and quantitative tip estimate

**Theorem.** For every $t>2$, $X(c)>X(-t)$ at every other point of the equipotential $G(c)=G(-t)$. At $t=2$ the same conclusion holds for every $c\in M\setminus\{-2\}$. Thus, in [ExteriorTrace](ExteriorTrace.md) §7,
$$
 q(x)=Q(-\sqrt x,-\sqrt x)\qquad(0<x<1),
$$
with unique maximizing point, and $H(x)-q(x)\to X(-2)$ as $x\uparrow1$ by monotone convergence. Formula (5) gives this boundary minimum.

The proof uses the exterior map and Grunsky contraction, the real-ray calculation in §§1–2, the explicit first two components and elementary orbit tests. It does not need hyperbolicity or deep area asymptotics.

### A uniform radius for (2)

We use
$$
                   0<h\le1/768\quad\Longrightarrow\quad
                   N(h)/h<247/1000 .                              \tag{13}
$$
The fixed point $V$ of §2 takes values in $[0,1/3]$ for these $h$, by invariance and contraction. An initial $u>0$ satisfying $h(1-V)=2\cosh u-2$ exists by continuity and is identified with the escape rate by iteration. Put $a_0(u)=1/(4\cosh u)$. Then
$$
 D=a_0(u)(D(2u,h)+V^2),\quad 0\le D\le1/27 .
$$
Differentiation of the $V$ equation gives $-V_h\in[0,1/27]$ and $W_1=-u V_u\ge0$, by the contractive linear recursions. Hence $-D_h\in[0,2/243]$. We have $u^2\le h$ and
$$
 0\le S-2/3\le 5u^2/6+4^{-5}/3+h/27\le1/600.
$$
Indeed iterate $1/3-A(u)\le u^2/6+(1/3-A(2u))/4$ five times, using $1-\operatorname{sech}u\le u^2/2$. Now $u^2\le hS$ gives $u\le1/32$.

With $W_2=-uD_u\ge0$, differentiation gives
$$
 W_1(u)\le\tfrac13\min(u^2,u)+\tfrac14 W_1(2u),\qquad
 W_2(u)\le\tfrac1{27}\min(u^2,u)+\tfrac16 W_1(u)+\tfrac14 W_2(2u).
$$
Here the other argument is $h$. In particular $W_1\le2u/3,\ W_2\le8u/27$. Using the quadratic terms for the first five steps and these linear bounds thereafter gives
$$
 W_2(u)\le (5/27+5/6)u^2+(5/9+8/27)u/32.
$$
For example the five $W_1(2^j u)$ terms use $W_1(2^j u)\le(5-j)4^ju^2/3+(2/3)4^{j-5}2^5u$.

The partial fractions of §2 are alternating with decreasing moduli, so $b'(v)>0$. Consequently the full periodization bounds $uW'$ from above even without its asymptotic error, by $ \eta=100/(6\cdot69)+1/1000$. Set $L_0=\sinh u/u$. It is concave in $L=2\cosh u-2$, since $L_0=\int_0^1\cosh(vu)\,dv$ and $\sinh(vu)/\sinh u$ is decreasing for $0<v<1$. Hence $1-L_0+Ju L_0'\le0$. The coefficient of $u^2 W$ in $1/3-A+Ju A'$ is $(2J-1)L_0+Ju L_0'=L_0(L_0-1)/(1+\cosh u)\ge0$. Since $W\le0$, the whole expression is bounded above by $L\eta/2$. In the exact formula preceding (6), $S/(S+T)\le1$. Apply $\log x\le x-1$ in (4) to get
$$
 \frac{N(h)}h\le
 3\left(\frac{401\,\eta}{1200}
   +\frac{1}{27}\frac{1/600}{2/3}
   +\frac{(5/27+5/6)+(5/9+8/27)}{2\cdot32^2}
   +\frac{2}{243\cdot768}\right)<247/1000 .
$$

### Shape inequalities

In addition to (7) and $\sigma\le3$, we use three facts certified in §6. Here $s>0$, and the first two inequalities hold throughout the closed sublevel, including the case $e=0,\ c\in M$.
$$
 \begin{array}{rll}
      s+2e&\ge\sigma/2 & (0<\sigma\le3),\\
      s+4e&\ge31\sigma/32 & (0<\sigma\le1/256),\\
      |q|&\le p/6 & (z=-2+p+iq\in M,\ p\le1/512).
 \end{array}                                                        \tag{14}
$$
The first inequality at $e=0$ also gives $|q|\le p$ on $M$.

### Quantitative comparison for $0<\sigma\le 1/256$

The positive contribution from $D_1,D_2$ in (10) is at least
$$
 \frac{4}{15}(1-2\sigma/3)(1+4e/3)^{-4},
$$
since $p\ge3/4$ there, $D_t\le (1+4e/3)^2(p^2+q^2)$, and the second denominator factor in (10) is at most $D_t$.

In the negative region $0<p<\sigma/2$, retain $v,a,b,h$ of §4, write $d=(q/\sigma)^2\le v^2/31$, $L_1=1+4e/3,\ A_1=\min(2/9,15a/16)$, and $B_1=1-9A_1/2$. We have
$$
 \frac{(v+a)^2+d}{v^2+d}
 \ \ge\frac{(v+31a/32)^2}{v^2}
 \ \ge L_1^2\frac{(v+A_1)^2}{v^2},\qquad
 b\ge L_1^2(31/32)B_1 .
$$
Use $v+A_1\le13/18$, $e=a\sigma$, and $a/32\ge(4e/3)(13/18)$. For the last inequality only $a<32/135$ needs checking. There $b\ge31/32-4a$ by (14), and $(1+a/192)^2(31/32)(1-135a/32)\le31/32-4a$.

To extend the real inequality in §4, substitute as follows.
$$
       (v+A_1)^2[(v+A_1)^2+B_1(1-2v)]\ \ge\ v^2(1-v)^2 .
$$
Indeed after subtracting the right side and dividing by $A_1$, the resulting cubic has nonnegative Bernstein coefficients on $[0,2/9]$. To check, put $c_0=2v-17v^2/2+13v^3,\ c_1=1-11v+24v^2,\ c_2=13v-9/2$. The first three coefficients are $c_0,\ c_0+2c_1/27,\ c_0+4c_1/27+4c_2/243$, each nonnegative by the quadratic discriminant after removing its constant term and factoring $v$. The last is the endpoint value, nonnegative since $(v+2/9)^2\ge v(1-v)$.

Consequently the ratio of the negative integrand in (10), in absolute value, to the right hand kernel of (12) without its error factor is at most
$$
 \frac{32}{31}\left(1+\frac{9}{25\cdot31}\right)L_1^{-4}.
$$
Here $v^2/(v+1/3)^2\le9/25$ controls the extra $d$ in the numerator, and the preceding bounds control both denominator factors. Integrate using (13). The strict inequality
$$
 \frac{247}{1000}\frac{32}{31}\left(1+\frac9{25\cdot31}\right)
     <\frac4{15}\left(1-\frac{2}{3\cdot256}\right)
$$
proves the required comparison. For $\sigma\le0$ it is immediate from (10).

## 6. Certificate for (14)

Each case $s+\kappa e\ge R\sigma$ of (14) reduces to excluding **equality**. If the strict reverse inequality held, fix $c$ and increase $e$. The left side increases and $\sigma=s+y^2/s-2e$ strictly decreases. Equality occurs at a positive $\sigma$ no larger than the original one. The orbital bounds (7) still hold. At equality write $X=\sigma,\ p_*=s/X,\ q_*=e/X=(R-p_*)/\kappa,\ U=1+2q_*-p_*$. By symmetry the data are
$$
 c=-2+X(p_*-q_*+i\sqrt{p_*U}),\qquad t=2+Xq_*,\quad 0<p_*\le R.
$$
Hence two real parameters suffice. The verifier uses variables p and q for $p_*,q_*$ in this step. For the wedge statement in (14), a violation has $p>0$, and $|q|\le\sqrt{3p}<1/8$ by the disk bound. Test $c=-2+X(1+i v)$ for $v\in[1/6,1]$, $X\le1/512$, or $c=-2+X(v+i)$ for $v\in[0,1]$, $X\le1/8$, with $t=2$.

All interval endpoints in these checks have denominator $D=2^{64}$. The verifier rounds down by integer division, up by negating before and after division, and encloses a square root by the integer floor and its successor in the appropriate scale. Boxes are discarded only by an orbit contradiction, otherwise the two inputs are alternately bisected. A disk for the orbit with center $a$ and radius $w$, and a parameter disk with center $c_*$ and radius $w_0$, propagate by
$$
        a\mapsto a^2+c_*,\qquad w\mapsto (2|a|+w)w+w_0.
$$
The extra 3 units in the code cover a floor loss below 1 and Euclidean center error at most $\sqrt2$. The real upper orbit is computed at the upper endpoint of $t$, using its monotonicity for $t\ge2$.

Near $p_*=0$ we also propagate the following scaled real data. Use $Z_0=-c,\ Z_{j+1}=Z_j^2+c,\ T_0=t,\ T_{j+1}=T_j^2-t,\ a_j=4^j X$, and
$$
 A_j=(T_j-2)/a_j,\quad M_j=(\Re Z_j-2)/a_j,\quad
 B_j=\Im Z_j/(4^j y),\quad C_j=(T_j-\Re Z_j)/(4^j s).
$$
At zero denominators use the polynomial recursions. Initially the four values are $q_*,q_*-p_*,-1,1$. The test function computes the exact recursions by interval operations. In order $A,M,B,C$ the increments are, with $d=4^{-j-1}$,
$$
 \tfrac14 a_j A^2-d q_*,\quad
 \tfrac14 a_j(M^2-p_*U B^2)+d(p_*-q_*),\quad
 \tfrac12 a_j M B+d,\quad
 \tfrac14 a_j((A+M)C+U B^2)-d.
$$
Condition (7) requires $(4+a_j(A+M))C\ge a_j U B^2$ and also the direct squared-modulus test. This use of the divided inequality is for actual $s>0$, even in interval boxes touching zero.

### All smaller scales

The variable tail in the verifier covers every $X\le2^{-30}$ at once. Choose $n\ge8$ with $x=4^n X\in[2^{-16},2^{-14}]$ and restart at time $n$. In every disk test write $c=-2+X\zeta$, $|\zeta|\le\sqrt2$, since in the equality tests $|\zeta|^2=p_*+q_*^2$. Then
$$
 \left|Z_n-\left(2-\tfrac23 x\zeta\right)\right|
             \le 2x^2+2^{-16}x .
$$
Indeed $(Z_j-2)/a_j$ starts at $-\zeta$, has increment $a_j((Z_j-2)/a_j)^2/4+4^{-j-1}\zeta$, and stays bounded by 2 through time $n$. The linear solution is $-(2/3+4^{-j}/3)\zeta$, and the nonlinear error is at most $\sum_{j<n}a_j\le x/3$, proving the bound by induction. The analogous estimate covers $T_n$. For later steps we enclose $c$ in the disk at $-2$ of radius $2\cdot2^{-16}x$ and use $T_{j+1}\le T_j^2-2$.

For the scaled real test, all four variables at time $n$ are within $2x+2^{-16}$ of $2/3$ times their initial values. Indeed $0\le U\le3/2$, and under the inductive absolute bound 2 on all four, every nonlinear increment is at most $7a_j/2$. The same geometric sum proves the bound and closes the induction. Subsequently $d$ lies between 0 and $4^{-8-j-1}$ at step $j$ of the restarted recursion.

Together the direct dyadic ranges and these rescaled ranges cover the full input. In the direct calculations for the first shape inequality the first interval is $[1/4,3]$, for the second the largest upper endpoint is $1/256$. The two shape checks visited 120987 and 151065 boxes, the wedge checks 12012 and 2347.

## 7. The weighted table

Let $E=M\setminus(D_1\cup D_2)$ where the two explicit domains of §4 are open, and let $d\nu=|z+2|^{-2}\mathbf1_E\,dm$. We need only $0\le p<3/2$. The verifier arrays weights and qh in §9 have the following precise meaning. For $k=0,\ldots,16$ put $H=2^{-k}$ and split $[H,2H]$ into four equal intervals $I_i=[(4+i)H/4,(5+i)H/4]$, indexed from zero. On each, restricted to $p<3/2$, we have
$$
 \nu\{p\in I_i\}\le H\,{\tt weights}[k][i]/1000,\quad
 p^2+q^2\le (Q/256)p^2\ \text{ on }E,
 \qquad Q=\begin{cases}
 256+{\tt qh}[k][i]^2 & k<6,\\
 512 & k\ge6 .
 \end{cases}                                                       \tag{15}
$$
Bounds on support here need only hold almost everywhere. For $0<p<H_*=2^{-16}$ use $Q=512$ and weight $1008H_*/1000$. Indeed $|z+2+H_*|^2\le(4+1/36)H_*^2$ by (14), so (13) bounds this mass by $(4+1/36)(247/1000)H_*$.

### Square covers for $k<6$

By symmetry and (14) cover $H\le p\le2H,\ 0\le q\le2H$ with two squares. Each surviving square is quartered, making eleven tested levels in total. Besides $p\ge3/2$ and $q>p$ everywhere, discard squares certified inside the period-two disk or the main cardioid, up to null boundaries. For $z=x+iy$ the cardioid inequality is $R(R+x-1/4)\le y^2/4$ with $R=(x-1/4)^2+y^2$, obtained from its disk parametrization. The verifier uses the largest possible $R$ and $x$ and smallest $y^2$, which is safe since a negative second factor already suffices.

The remaining exclusion is by escape. For a square of half-side $h$, take the enclosing parameter disk $c=c_*+r_0 w,\ |w|\le1$, with $r_0$ rounded above $\sqrt2 h$. Propagate
$$
 P_j(c)=a_j+g_j w+\epsilon_j,\quad |\epsilon_j|\le e_j,
 \quad r_j=|g_j|+e_j.
$$
Start at $a_0=c_*,\ g_0=r_0,\ e_0=0$. The next center, linear term and error bound are $a_j^2+c_*,\ 2a_jg_j+r_0,\ 2|a_j|e_j+r_j^2$. The extra 5 units cover the two complex center and coefficient roundings and a floor loss, since $2\sqrt2+1<5$. If $|a_j|>2+r_j$ the square misses $M$. Early termination of this test without escape always keeps the square.

For a kept square with lower corner $(p,q)$, the contribution including reflection is at most $64h^2/(25(p^2+q^2))$ by $\pi>25/8$. Sum rounding upwards, also recording an upper integer bound on $16(q+2h)/p$. These give (15) for $k<6$.

### Vertical strips for $6\le k\le16$

Here use the whole set $M$, with $|q|\le p$. A useful ellipse bound holds for every $z=-2+p+iq\in M$. If $\rho=|p+iq|$, the filled dynamical set is contained in the Chebyshev ellipse with squared semiaxes $4+\ell,\ell$, where $\ell=4\rho/3+\rho^2/9$. To verify, take the smallest containing ellipse with semiaxes $2\cosh v,2\sinh v$. Under $w^2-2$ a contact point maps to the ellipse boundary of parameter $2v$, by the Joukowski formula. That image is at distance at most $\rho$ from the first ellipse because $w^2+z$ stays inside it. The separation of the two boundaries is at least $2(\cosh(2v)-\cosh v)$, by comparing support functions $2\sqrt{\sinh^2 v+\cos^2\theta}$ in every direction. Hence $6(\cosh v-1)\le \rho$, proving the claim. The degenerate case $v=0$ is immediate.

Partition $[H,2H]$ into $2^n$ equal strips, $n=\max(12,6+\lfloor k/2\rfloor)$. For a strip with upper endpoint $h$ we have $\ell\le2h$ because $\rho\le\sqrt2 h,\ h\le1/32$. In the function step write $P_j(z)=A_j+iq B_j$, starting at $A_0=p-2,\ B_0=1$. With $L_2\ge2h$ in real units, the ellipse bound gives
$$
 q^2 B_j^2\le L_2(1-A_j^2/(4+L_2)),\qquad
 A_{j+1}=A_j^2-q^2B_j^2+p-2,\quad B_{j+1}=2A_j B_j+1 .
$$
The variable q inside step is an upper bound for the **square** of the imaginary part, initially at most $h^2$ up to upward rounding. Each interval for $B_j$ excluding zero permits reducing that upper bound. The real orbit interval is intersected with $[-2,2]$. Restart from the resulting height up to five times, never enlarging the allowable set if an iteration stalls. Thus a strip of width $b$, lower endpoint $p$, final upper height $Y$, contributes at most $2bY/(3p^2)$ by $\pi>3$. The sums rounded upwards give (15).

## 8. Compact comparison

Suppose $1/256\le\sigma\le3$. Restrict to the exact level or to $c\in M$ if $t=2$. We may suppose $c$ outside the two closed primary domains, as $X(c)=+\infty$ there by (11) and the disk parametrizations. Put
$$
 r=1/(t-1),\quad S=rs,\quad T=1+r,\quad
 d=r^2|c|^2=T^2-r S(4-\sigma),\quad g=r^2|c+1|^2=1+r S(\sigma-2).
$$
The verified score is a lower bound on
$$
                 \frac{X(c)-X(-t)}{s r^4}.                           \tag{16}
$$

### Primary contribution and negative part

Use $-\log x\ge1-x$ in (11). Writing $E_t=1-3r^2/(8T^2)-(32r^3T+3r^4)/(256T^4)$, the lower bounds from $D_1,D_2$ in (16) are respectively
$$
 \frac{1}{E_t}\left[
 (4-\sigma)\left(\frac3{8T^2d}+
       \frac{(32rT+3r^2)(d+T^2)}{256T^4d^2}\right)
             -\frac1{8d^2}\right],
 \qquad
                  \frac{2-\sigma}{g(16-r^2)}.                       \tag{17}
$$
A convenient second bound for the first term when $|c|\le j/4$, $j=2,3,4,5$, is $m_j/(S r^2)$ for $m_j=3/5,1/3,1/6,1/14$ respectively. Indeed $e^{-X_1(c)}$ is at most the real value at its modulus by (11), the latter increasing by differentiation. Also $E_t\ge E_2=3645/4096$, where the subscript 2 here is the value of $t$. Direct substitution gives $1-e^{-X_1(j/4)}/E_2\ge m_j$. Dividing by $s r^4=S r^3$ even gives the stronger $m_j/(Sr^3)$.

Drop positive contributions from $E$. Apply (10) on this symmetric remainder only. For a table interval $[p,P]$ of mass at most $w$ in (15), put $b=(\sigma-2p)_+$. The possible loss in (16) from this interval is at most
$$
 \frac{w b}{
 [r^2+\frac{256}{Q}(2r(1-r)/P+(1-r)^2/P^2)]\,
 [(1-r+rp)^2+r S b]} .                                             \tag{18}
$$
Indeed the first bracket bounds $r^2D_t/|z+2|^2$ below, since the extra terms decrease with the horizontal coordinate. In the second bracket use $r^2 D_t\ge(1-r+rp)^2$, and $b/(C+r S b)$ increases with $b\ge0$. This justifies using the upper endpoint of the possible numerator in both places. The omitted set $p\ge3/2$ has no negative contribution.

### Compact variables and exclusions

Cover by boxes in $(\sigma,r,S)$ within $[1/256,3]\times[0,1]\times[0,3]$, with $r=0$ and $S=0$ allowed as endpoints. Any feasible point satisfies
$$
 \begin{gathered}
 S\le r\sigma+2(1-r),\qquad S+2(1-r)\ge r\sigma/2,\qquad
 d\ge\max((1-r)^2,r^2/16),\quad g\ge r^2/16,\\
                    (\sigma-2)d\le4-\sigma .
 \end{gathered}                                                     \tag{19}
$$
The first follows from $y^2\ge0$, the second from (14). The first primary domain contains the disk $|c|<1/4$, by its boundary parametrization. The second is exactly the disk of radius $1/4$ around $-1$. Also $|c|\ge e$. In fact for $v=|c|$, the positive upper orbit starting at $v$ under $x\mapsto x^2+v$ stays below the comparison orbit of $-v-2$. Their initial gap at time one is $2v+2$, and it remains at least this by taking differences of squares. Hence $G(c)\le G(-v-2)$, giving the claim on the exact level. The final condition in (19) is (7) at index 1 after dividing by $r S>0$.

The disk test in verifybox bounds $\Re c=(S-T)/r$, $|\Im c|=\sqrt{S V}/r$ with $V=2+r(\sigma-2)-S$, and propagates as in §6. Another exclusion, early, divides the squared-modulus deficit by $S$. At time $j$ use $Z_j$ of §6 scaled by $r^{2^j}$, and scale $T_j$ in the same way. Denote these by $A+i\sqrt{SV}B,\ t_*$, and put $C=(t_*-A)/S$. Start at $A=T-S,\ B=-1,\ C=1,\ t_*=T$. The necessary inequality is $C(t_*+A)\ge V B^2$. With $f=r^{2^{j+1}-1}$ the four updates are
$$
 A^2-SVB^2+f(S-T),\qquad 2AB+f,\qquad
 C(t_*+A)+V B^2-f,\qquad t_*^2-fT.
$$
These polynomial tests have no divisions by parameters tending to zero.

### Checking the lower bound

The code uses common denominator $D=2^{48}$ in this part. The three endpoint pairs in verifybox are $(z,Z),(r,R),(s,S)$ as integer numerators. All feasibility checks round out. The code variables d and f are lower and upper numerators of $d$ with denominator $D^3$, while L and H bound $T$ with denominator $D$. The first score expression rounds each of the three terms in the square brackets of (17) down separately, in units $1/D$. For a positive value divide by the upper bound on $E_t$, and for a negative one double it since $E_t\ge1/2$. Take the optional lower bound from the small-modulus test when available. In the second expression of (17) use upper denominator bounds if the numerator bound is nonnegative, lower ones otherwise.

For (18), the verifier table stores $p,P$ with denominator $D$ and $w$ with denominator $1000D$. In that loop f is the lower numerator of the first bracket with denominator $Q P_{\rm int}^2D^2$, and g the lower numerator of the second with denominator $D^4$, at the chosen upper $b$. Here $P_{\rm int}$ is the integer numerator of $P$. Thus the signed term in the verifier is exactly (18) with minus sign, rounded down in units $1/D$ using these lower denominators. A box passes this part only if the final score is strictly positive. Boxes not certified or excluded are bisected, with a depth and work cap which raises an error on exhaustion.

For $\sigma$ the initial intervals are $[2^{-j},2^{1-j}]$, $j=8,\ldots,1$, and $[j/4,(j+1)/4]$, $j=4,\ldots,11$. The successful run of the code below visited respectively
$$
 181,177,173,173,203,327,795,2095
 \quad\hbox{and}\quad
 1545,2121,3041,4883,8511,72397,251317,39775
$$
boxes. This finishes the comparison including the exact boundary. It yields no finite scalar for (5) or the original area.

### The uniform gap on the whole sublevel

In the compact calculation every positive final score is at least $2^{-48}$ by its integer scale. In §5 for $0<\sigma\le1/256$ the displayed margin exceeds $1/200$ before multiplication by $(1+4e/3)^{-4}$. For $\sigma\le0$ the primary contribution alone gives at least $(4/15)(1+4e/3)^{-4}$ in (10). Since $1+4e/3\le (4/3)(t-1)$, the gap in the introduction follows on the level, including all of $M$ when $t=2$.

For a smaller level take $2\le t'\le t$ with $G(c)=G(-t')$. Differentiation gives
$$
 -\frac{d}{du} X(-u)=2\int_M
       \frac{u+\Re z}{|u+z|^4}\,dm(z)
     \ge\frac4{15}(1+4(u-2)/3)^{-4},\qquad u>2,
$$
by restricting to the same two primary components. Integrate from $t'$ to $t$, using monotone convergence at two if needed, and add the bound at $t'$. This proves the claim on the entire closed sublevel.

## 9. Integer verifier

The following self-contained Python 3 block checks (14), all entries of the left-side weighted table and all boxes of the final comparison. It uses integers and integer square root only. Run the block as a script. Each unresolved box raises an exception. A successful run ends in the word verified.

```python
from math import isqrt
D = 1 << 64

def nn(a):
    return (a, a)

def neg(x):
    return (-x[1], -x[0])

def add(x, y):
    return (x[0] + y[0], x[1] + y[1])

def sub(x, y):
    return (x[0] - y[1], x[1] - y[0])

def cp(x, c):
    return (x[0] * c, x[1] * c)

def div(x, c):
    return (x[0] // c, -(-x[1] // c))

def prod(x, y):
    v = [a * b for a in x for b in y]
    return (min(v) // D, -(-max(v) // D))

def sq(x):
    a, b = x
    return ((0 if a <= 0 <= b else min(a * a, b * b)) // D, -(-max(a * a, b * b) // D))

def mid(x):
    return (x[0] + x[1]) // 2

def halves(x):
    m = mid(x)
    return ((x[0], m), (m, x[1]))
one = nn(D)

def root(T):
    return isqrt(max(0, T))

def disk(p, q, x):
    U = sub(add(one, cp(q, 2)), p)
    R = prod(x, sub(p, q))
    L = prod(p, U)
    I = prod(x, (root(L[0] * D), root(L[1] * D) + 1))
    return orbit_ball(q, x, R, I)

def orbit_ball(q, x, R, I):
    r = mid(R)
    i = mid(I)
    w = root((R[1] - r) ** 2 + (I[1] - i) ** 2) + 1
    cx = -2 * D + r
    cy = i
    a = cx
    b = cy
    w0 = w
    t = 2 * D + prod(q, x)[1]
    t0 = t
    if tail:
        h = x[1]
        a = 2 * D - 2 * r // 3
        b = -(2 * i) // 3
        w = (2 * w + 2) // 3 + 2 * ((h * h + D - 1) // D) + (h >> 16) + 7
        t = 2 * D + (2 * prod(q, x)[1] + 2) // 3 + 2 * ((h * h + D - 1) // D) + (h >> 16) + 2
        t0 = 2 * D
        cx = -2 * D
        cy = 0
        w0 = 2 * (h >> 16) + 3
    for k in range(42):
        z = root(a * a + b * b)
        if z - w > t:
            return True
        if w >= z or w > D or t > 200 * D:
            return False
        w = ((2 * z + 2 + w) * w >> 64) + w0 + 3
        a, b = ((a * a - b * b >> 64) + cx, (2 * a * b >> 64) + cy)
        t = (t * t + D - 1 >> 64) - t0
    return False

def test(p, q, X, dmax=42):
    a = X
    AA = q
    BB = neg(one)
    CC = one
    M = sub(q, p)
    U = sub(add(one, cp(q, 2)), p)
    if tail:
        R = 2 * X[1] + (D >> 16) + 2
        E = (-R, R)
        K = div(cp(one, 2), 3)
        AA = add(prod(AA, K), E)
        BB = add(neg(K), E)
        CC = add(K, E)
        M = add(prod(M, K), E)
    for j in range(dmax):
        fac = add(AA, M)
        S = prod(U, sq(BB))
        if prod(add(cp(one, 4), prod(a, fac)), CC)[1] < prod(a, S)[0]:
            return True
        if add(cp(sq(add(cp(one, 2), prod(a, M))), 1), prod(sq(a), prod(p, S)))[0] > sq(add(cp(one, 2), prod(a, AA)))[1]:
            return True
        d = div(one, 1 << 2 * j + 2) if not tail else (0, -(-D >> 2 * j + 18))
        AA = sub(add(AA, prod(div(a, 4), sq(AA))), prod(d, q))
        CC = sub(add(CC, prod(div(a, 4), add(prod(fac, CC), S))), d)
        BB = add(prod(BB, add(one, prod(div(a, 2), M))), d)
        M = add(add(M, prod(div(a, 4), sub(sq(M), prod(p, S)))), prod(d, sub(p, q)))
        a = cp(a, 4)
        if AA[1] > D << 24 or CC[1] > D << 32 or BB[1] > D << 32:
            break
    return False

def search(X, R, budget=100000):
    jobs = [((0, R), X, 0)]
    n = 0
    while jobs:
        p, x, k = jobs.pop()
        q = div(sub(nn(R), p), divisor)
        n += 1
        if disk(p, q, x) or (p[0] < D // 20 and test(p, q, x)):
            continue
        if n > budget or k > 40:
            raise ArithmeticError((n, k, p, q, x))
        if k % 2 == 0:
            jobs.extend(((a, x, k + 1) for a in halves(p)))
        if k % 2 == 1:
            jobs.extend(((p, a, k + 1) for a in halves(x)))
    return n

def testw(X, kind):
    jobs = [((D // 6 if not kind else 0, D), X, 0)]
    n = 0
    while jobs:
        p, x, k = jobs.pop()
        n += 1
        if orbit_ball(nn(0), x, prod(x, p if kind else one), prod(x, one if kind else p)):
            continue
        if n > 20000 or k > 36:
            raise ArithmeticError((n, k, p, x))
        if k % 2 == 0:
            jobs.extend(((a, x, k + 1) for a in halves(p)))
        if k % 2 == 1:
            jobs.extend(((p, a, k + 1) for a in halves(x)))
    return n
for divisor in (2, 4):
    R = D // 2 if divisor == 2 else 31 * D // 32
    total = 0
    tail = False
    if divisor == 2:
        total += search((D // 4, 3 * D), R)
    for n in range(2 if divisor == 2 else 8, 31, 2):
        total += search((D >> n + 2, D >> n), R)
    tail = True
    total += search((D >> 16, D >> 14), R)
    print('shape', divisor, total)
for kind in (0, 1):
    tail = False
    total = sum((testw((D >> n + 2, D >> n), kind) for n in range(3 if kind else 9, 31, 2)))
    tail = True
    total += testw((D >> 16, D >> 14), kind)
    print('wedge', kind, total)

def clear(p, q, h, depth):
    if q > p + 2 * h:
        return True
    z = p + h - D
    if (abs(z) + h) ** 2 + (q + 2 * h) ** 2 <= D * D // 16:
        return True
    if p + 2 * h > 5 * D // 4:
        R = (9 * D // 4 - p) ** 2 + (q + 2 * h) ** 2
        if R * (R + (p + 2 * h - 9 * D // 4) * D) <= q * q * D * D // 4:
            return True
    cx = p + h - 2 * D
    cy = q + h
    a = cx
    b = cy
    rad0 = rad = isqrt(2 * h * h) + 1
    g = rad0
    j = 0
    e = 0
    for i in range(depth):
        J = a * a + b * b
        if J > (2 * D + rad) ** 2:
            return True
        if rad >= D:
            return False
        e = ((2 * isqrt(J) + 2) * e + rad ** 2 >> 64) + 5
        g, j = ((2 * (a * g - b * j) >> 64) + rad0, 2 * (a * j + b * g) >> 64)
        rad = e + isqrt(g * g + j * j) + 1
        a, b = ((a * a - b * b >> 64) + cx, (2 * a * b >> 64) + cy)
    return False

def outer_bins(k, n, sub=4):
    R = D >> k
    boxes = [(R, 0), (R, R)]
    h = R // 2
    count = 0
    for i in range(n):
        live = [(p, q) for p, q in boxes if p < 3 * D // 2 and (not clear(p, q, h, 4 * k + 80))]
        count += len(boxes)
        if i + 1 < n:
            boxes = [(p + a * h, q + b * h) for p, q in live for a, b in ((0, 0), (0, 1), (1, 0), (1, 1))]
            h //= 2
    weights = [0] * sub
    mx = [0] * sub
    for p, q in live:
        j = (p - R) * sub // R
        mx[j] = max(mx[j], ((q + 2 * h) * 16 + p - 1) // p)
        weights[(p - R) * sub // R] += (64 * h * h * D + 25 * (p * p + q * q) - 1) // (25 * (p * p + q * q))
    return (count, mx, [(v * 1000 + R - 1) // R for v in weights])

def step(p, k, z):
    h = p[1]
    q = (h * h + D - 1) // D
    if z:
        q = min(q, (z * z + D - 1) // D)
    c = (p[0] - 2 * D, h - 2 * D)
    A = c
    B = one
    L2 = 2 * h + q
    for j in range(2 * k + 14):
        b = min(abs(B[0]), abs(B[1])) if B[0] * B[1] > 0 else 0
        l = max(0, A[0], -A[1])
        L = L2 - L2 * l * l // ((4 * D + L2) * D)
        if b > 0:
            q = min(q, (D * D * L + b * b - 1) // (b * b))
        else:
            break
        T = prod((0, q), sq(B))
        if T[1] > L2:
            T = (0, L2)
        A, B = (add(c, sub(sq(A), T)), add(one, cp(prod(A, B), 2)))
        if A[0] < -2 * D:
            A = (-2 * D, A[1])
        if A[1] > 2 * D:
            A = (A[0], 2 * D)
        if A[0] > A[1]:
            return 0
    return isqrt(q * D) + 1

def strip(p, k):
    z = 0
    for j in range(5):
        t = step(p, k, z)
        if not t:
            return 0
        if z and t >= z:
            return z
        z = t
    return z

def inner_bins(k, n, sub=4):
    r = D >> k
    h = r >> n
    b = [0] * sub
    for p in range(r, r * 2, h):
        y = strip((p, p + h), k)
        b[(p - r) * sub // r] += (2 * h * y * D + 3 * p * p - 1) // (3 * p * p)
    return [(v * 1000 + r - 1) // r for v in b]
weights = [[7, 12, 0, 0], [13, 32, 23, 9], [8, 6, 4, 3], [8, 4, 6, 44], [8, 7, 4, 4], [16, 11, 7, 30], [5, 8, 3, 4], [11, 5, 4, 132], [6, 6, 3, 4], [11, 6, 4, 76], [10, 9, 5, 5], [17, 10, 8, 51], [19, 15, 10, 9], [32, 20, 15, 50], [20, 17, 12, 9], [50, 31, 23, 49], [139, 95, 68, 50]]
qh = [[6, 9, 0, 0], [5, 11, 9, 7], [2, 2, 2, 1], [2, 1, 2, 5], [1, 1, 1, 1], [1, 1, 1, 3]]
for k in range(17):
    if k < 6:
        count, ratio, mass = outer_bins(k, 11)
        if ratio != qh[k]:
            raise ArithmeticError((k, ratio))
    else:
        mass = inner_bins(k, max(12, 6 + k // 2))
    if mass != weights[k]:
        raise ArithmeticError((k, mass))
    print('bins', k, mass)
D = 1 << 48
one = nn(D)

def table():
    w = [(0, D >> 16, 1008 * (D >> 16), 512)]
    for k, line in enumerate(weights):
        H = D >> k
        for i, x in enumerate(line):
            if x:
                w.append(((4 + i) * H // 4, (5 + i) * H // 4, x * H, 256 + qh[k][i] ** 2 if k < 6 else 512))
    return w[::-1]
W = table()

def early(z, Z, r, R, s, S):
    rr = (r, R)
    ss = (s, S)
    h = add(one, rr)
    x = sub(ss, h)
    V = sub(add(cp(one, 2), prod(rr, (z - 2 * D, Z - 2 * D))), ss)
    if V[1] < 0:
        return True
    V = (max(V[0], 0), V[1])
    t = h
    A = neg(x)
    B = neg(one)
    C = one
    fac = rr
    for j in range(4):
        p = add(t, A)
        q = prod(V, sq(B))
        P = prod(C, p)
        if P[1] < q[0]:
            return True
        A, B, C, t = (add(sub(sq(A), prod(ss, q)), prod(fac, x)), add(cp(prod(A, B), 2), fac), sub(add(P, q), fac), sub(sq(t), prod(fac, h)))
        fac = prod(sq(fac), rr)
    return False

def verifybox(z, Z, r, R, s, S):
    if s > R * Z // D + 2 * (D - r):
        return True
    if S + 2 * (D - r) < r * z // (2 * D):
        return True
    L = D + r
    H = D + R
    d = D * L * L - R * S * (4 * D - z)
    f = D * H * H - r * s * (4 * D - Z)
    d = max(d, D * (D - R) ** 2, D * r * r // 16)
    if f < d:
        return True
    if z > 2 * D and (z - 2 * D) * d > (4 * D - z) * D ** 3:
        return True
    if d <= 0 or f <= 0:
        return False
    if z >= D and s <= D and early(z, Z, r, R, s, S):
        return True
    if z >= 3 * D // 2 and 4 * r >= D:
        a = s - H
        b = S - L
        lo = min(a * D // r, a * D // R)
        hi = max(-(-b * D // r), -(-b * D // R))
        A = max(0, (r * z + 2 * D * (D - R) - S * D) * s // D)
        B = max(0, ((R * Z + 2 * D * (D - r) - s * D) * S + D - 1) // D)
        bot = isqrt(A) * D // R
        top = ((isqrt(B) + 1) * D + r - 1) // r
        cx = (lo + hi) // 2
        cy = (bot + top) // 2
        p = cx
        q = cy
        w = w0 = isqrt((hi - cx) ** 2 + (top - cy) ** 2) + 1
        t = tt = D + (D * D + r - 1) // r
        for j in range(7):
            norm = isqrt(p * p + q * q)
            if norm - w > t:
                return True
            if w >= norm or t > 1024 * D:
                break
            w = (2 * norm + 2 + w) * w // D + w0 + 3
            p, q = ((p * p - q * q) // D + cx, 2 * p * q // D + cy)
            t = (t * t + D - 1) // D - tt
    score = 3 * (4 * D - Z) * D ** 5 // (8 * H * H * f) + (4 * D - Z) * (32 * r * L + 3 * r * r) * (d + D * L * L) * D ** 5 // (256 * H ** 4 * f * f) + -D ** 7 // (8 * d * d)
    if score > 0:
        E = D - 3 * r * r * D // (8 * H * H) - (32 * r ** 3 * L + 3 * r ** 4) * D // (256 * H ** 4)
        score = score * D // E
    elif score < 0:
        score = score * 2
    for j, num, den in [(2, 3, 5), (3, 1, 3), (4, 1, 6), (5, 1, 14)]:
        if s > 0 and 16 * f <= j * j * r * r * D:
            score = max(score, num * D ** 4 // (den * S * R * R))
            break
    if Z <= 2 * D:
        g = D ** 3 - r * s * (2 * D - Z)
        H2 = 16 * D * D - r * r
    else:
        g = D ** 3 + r * s * max(0, z - 2 * D) - R * S * max(0, 2 * D - z)
        H2 = 16 * D * D - R * R
    g = max(g, D * r * r // 16)
    if g <= 0:
        return False
    score += (2 * D - Z) * D ** 5 // (g * H2)
    if score <= 0:
        return False
    for p, P, w, Q in W:
        b = Z - 2 * p
        if b <= 0:
            continue
        f = Q * r * r * P * P + 512 * r * (D - R) * P * D + 256 * (D - R) ** 2 * D * D
        g = ((D - R) * D + r * p) ** 2 + r * s * b * D
        if not f or not g:
            return False
        score += -w * b * Q * P * P * D ** 5 // (1000 * f * g)
        if score <= 0:
            return False
    return True

def runbox(z, Z, budget=400000):
    jobs = [(z, Z, 0, D, 0, 3 * D, 0)]
    n = 0
    while jobs:
        z, Z, r, R, s, S, k = jobs.pop()
        n += 1
        if verifybox(z, Z, r, R, s, S):
            continue
        if n > budget or k > 48:
            raise ArithmeticError((n, k, z, Z, r, R, s, S))
        if R - r >= Z - z and 2 * (R - r) >= S - s:
            m = (r + R) // 2
            jobs.extend([(z, Z, r, m, s, S, k + 1), (z, Z, m, R, s, S, k + 1)])
        elif S - s >= 2 * (Z - z):
            m = (s + S) // 2
            jobs.extend([(z, Z, r, R, s, m, k + 1), (z, Z, r, R, m, S, k + 1)])
        else:
            m = (z + Z) // 2
            jobs.extend([(z, m, r, R, s, S, k + 1), (m, Z, r, R, s, S, k + 1)])
    return n
for j in range(8, 0, -1):
    print('compact', j, runbox(D >> j, 2 * D >> j))
for j in range(4, 12):
    print('compact quarter', j, runbox(j * D // 4, (j + 1) * D // 4))
print('verified')
```
