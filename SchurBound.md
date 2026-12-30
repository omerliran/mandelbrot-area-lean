# A sharp displacement bound for the exterior parameter map

Informal proof, December 30, 2026, with an [integer certificate](check_schur_bound.py). Write $c=\Psi(e^{s+2\pi i u})$ in the closed upper half-plane, $s>0,\ 0\le u\le1/2$, with $\Psi=\Phi^{-1}$ the parameter exterior inverse. Reality and univalence give this choice of half-plane. We obtain the sharp global estimate with an explicit strict deficit,
$$
 |\Psi(w)-w|^2+|1+1/w|^2/100\le1,\qquad |w|>1 .
$$
The weaker Schur estimate already follows from
$$
            |c_*-e^{2\pi i u_*}|\le1                                \tag{1}
$$
on every cluster of pairs as $s\downarrow0$ by the maximum principle applied to $\Psi(w)-w$ including at infinity. The cluster points $c_*$ belong to $\partial M$. No local connectivity assumption is needed. The first part below proves (1) for sequences with $\Re c\le p_0$, where $p_0=-1.543689012692\ldots$ is the real root on the first separator.

## 1. A uniform angular rule for connectors

If $p\in M$, the normalized length of the entire projection onto parameter angles of $D(p,r)\setminus M$ is at most $\sqrt{er}$. This bound is for the **measure** of the projection. A connected connector in this disk therefore has angular diameter at most this amount in turns when it is small. Disconnected pieces need not have nearby labels.

Indeed apply the ordinary growth theorem to the normalized univalent $z\mapsto1/(\Psi(1/z)-p)$ in the unit disk. On the exterior $G(c)=\log|\Phi(c)|$ this gives
$$
 |c-p|\ge (|\Phi(c)|-1)^2/|\Phi(c)|\ge G(c)^2 .
$$
Let $\Delta(R)$ be the angular projection length in radians and $A(R)$ the integral of $|\Phi'/\Phi|^2$ with unnormalized area on $D(p,R)\setminus M$. In angle-height coordinates $A(R)\le\sqrt R\,\Delta(R)$. Every projected ray crosses the circle of radius $R$ about $p$ on its way from infinity, so
$$
 \Delta(R)^2\le2\pi R A'(R)
$$
for almost every $R$, by Cauchy–Schwarz on its exterior subarcs. Hence $A'(R)/A(R)^2\ge1/(2\pi R^2)$ where positive. Integrate to infinity to get $A(R)\le 2\pi R$. Now $\Delta(r)^2\log(R/r)\le2\pi A(R)$, and $R=er$ proves the assertion.

## 2. Vertical separators on the left

Use $P_0(c)=c$ and $P_{j+1}=P_j^2+c$. Choose a negative real $p$ such that $P_n(p)=\alpha$ is fixed with $L=-2\alpha\in[1.67,2]$. For $c=p+iy$ write $P_j(c)=P_j(p)+iy a_j-y^2 b_j$. Here
$$
 a_0=1,\quad b_0=0,\qquad
 a_{j+1}=1+2P_j(p)a_j-2y^2a_j b_j,\quad
 b_{j+1}=2P_j(p)b_j+a_j^2-y^2 b_j^2 .
$$
The [checker](check_schur_bound.py) verifies for each selected anchor and $0\le y\le2^{-56}$ that at time $n+18$,
$$
                |a_j|>100,\qquad 0<b_j<0.32a_j^2.                  \tag{2}
$$
Consequently every $0<y\le2^{-56}$ escapes. For the direct cone calculation write $P_j(c)=\alpha+X+iY$ after this time. We have
$$
 X'=-LX+X^2-Y^2,\qquad Y'=(-L+2X)Y+y .
$$
Take $\kappa=0.37$ if $L\le1.8$ and $0.32$ otherwise. While $|P_j|\le2$ the cone $-\kappa Y^2\le X\le0,\ |Y|\ge100y$ is invariant. Indeed $|Y'|\ge(L-0.01)|Y|$ and $\kappa(L-0.01)^2>1$, giving the lower $X'$ bound. For the upper bound it suffices to check $\kappa(L-X)\le1$. For $L>1.8$, $L-X=L/2+|\alpha+X|\le3$. For $L\le1.8$ use $L-X\le1.8+0.37$ if $Y^2\le1$, and $L-X\le0.9+\sqrt3$ otherwise. Thus the imaginary coordinate grows until escape.

The remainder of each vertical line $2^{-56}\le y\le4$ is covered by integer disks certifying escape and lifting the angles. For a box use a center $(X,Y)/S$ and radius $R/S$ enclosing $P_k(c)$. Put $U=\lfloor\sqrt{X^2+Y^2}\rfloor$. If $U-R\ge4S$ and $16R\le U$, the normalized angular label has the form
$$
              u\in (p-1,p+1)/2^{k+3}
$$
where $p$ modulo eight is the octant returned by the checker. Indeed the center lies within $0.41$ radians of that octant by testing the slope against $2/5$, and the disk costs at most $\arcsin(1/16)$. The tail from $P_k$ to the external angle at time $k$ costs at most $\arcsin(\sqrt{20}/16)$ by the product for the Böttcher coordinate, since $|c|\le\sqrt{20}$ and successive moduli are at least four and increasing. The sum is less than $\pi/4$. The angular congruence follows first near infinity and on every escaping branch by the normalized dynamical exterior coordinate at $P_k=\psi_c(\Phi(c)^{2^k})$. Equivalently use the product of single-valued small logarithm factors starting at this escaping iterate.

At the top point $y=4$ the lift is the one in the upper half-circle, starting with $k=0$. On each next connected box the previous endpoint forces the lift. Integer overlap and uniqueness of the two congruence intervals are both tested. For the remaining tiny line down to $y=0$ use (2) and §1 at $p$. An allowance $2^{-26}$ turns at each end is more than sufficient.

For any sufficiently small $s>0$, every crossing of $\Re c=p$ on the upper equipotential is therefore in the resulting angular interval $(a_p,b_p)$. Indeed the vertical line above $2^{-56}$ stays a positive Green distance from zero on compact pieces, and the Green height grows at infinity. Continuous motion in $u$ starts to the right of the separator and ends to the left. Thus crossing bounds give
$$
 \Re c\le p\Longrightarrow u>a_p,\qquad
 \Re c\ge p\Longrightarrow u<b_p .
$$
The argument does not require monotonicity of $\Re c$ along the equipotential.

## 3. The finite strips and the last tip

For consecutive descending separators $p>q$ a cluster arising through their strip satisfies $q\le x=\Re c_*\le p$ and $a_p\le u_*\le b_q$. Put $y=\Im c_*$. We use the already certified shape bounds in [Extremum §5, (14)](Extremum.md), namely $|y|\le2+x$ on $M$, improving to $|y|\le(2+x)/6$ when $2+x\le1/512$. The integer checks below give
$$
 2\cos(2\pi u_*)\le 2\cos(2\pi a_p)<q\le x<0,\qquad
 0\le y\le2+p<2\sin(2\pi b_q)\le2\sin(2\pi u_*).
$$
The checker verifies the stronger first margin $(-x)(x-2\cos(2\pi u_*))>\pi^2(1-2a_p)^2/100$ via the alternating cosine polynomial, and $b_{p_0}<21/50$. In particular they imply (1) by adding the two inequalities $x(x-2\cos(2\pi u_*))\le0$ and $y(y-2\sin(2\pi u_*))\le0$.

Beyond the last line $p+2<1/10000$. Thus $d=|c_*+2|<1/8192$ and $\Re(c_*+2)\ge0.98d$ by the sharper shape inequality. Put $\theta=\pi-2\pi u_*$. We show $\theta\le0.96\sqrt d$. In the notation of [TipMass §6, (11)](TipMass.md), the angular comparison with the tent map uses $\eta=1.01\sqrt d$. Indeed the argument of $\arccos$ in $A$ changes by at most $d/2$ when $f_{-2}$ is replaced by $f_{c_*}$, costing at most $2\arcsin(\sqrt d/2)\le\eta$. The comparison uses $12\eta<\pi/2$. Apply it first to the exterior sequence on the actual ray tails and pass to the limit in the inequalities, at every fixed iterate. It gives $\theta\le7\eta$ at time zero.

For the first six iterates let $\delta=c_*+2$, $Y_0=-c_*$, $Y_{j+1}=Y_j^2+c_*$ and $W_j=2-Y_j$. Then $W_0=\delta$ and $W_{j+1}=4W_j-\delta-W_j^2$. We have for $j\le6$
$$
 |W_j|\le4^j d,\qquad
 \left|\frac{W_j}{4^j}-\frac{2+4^{-j}}3\delta\right|
          \le 4^j d^2/12.
$$
For the induction sum $4^{-i-1}|W_i|^2$ over prior indices, and use $4^j d\le1/2$ to close the first bound. Since $A(Y_j)\le2\arcsin(\sqrt{|W_j|}/2)$, at $j=5,6$ this is at most $1.02\sqrt{0.71}\,2^j\sqrt d$. Here $|W_j|\le0.355$ and the bound follows, for example, by integrating $(1-t^2)^{-1/2}\le1+0.55t^2$ up to $0.30$. At $j=5$ the initial bound ensures $32\theta<\pi$, so the tent value is $32\theta$. We obtain $\theta\le(1.02\sqrt{0.71}+6.06/32)\sqrt d$. This ensures $64\theta<\pi$ at the next iterate. Thus
$$
 \theta\le(1.02\sqrt{0.71}+6.06/64)\sqrt d<0.96\sqrt d .
$$
It follows that $x+2\cos\theta\ge(0.98-0.96^2)d$, whereas $y(y-2\sin\theta)\le d^2$. Since $-x>1$, $d<1/8192$, the resulting deficit in (1) squared is greater than $\theta^2/100$ when $d>0$, with equality at the tip.

## 4. Exact checker for §§1–3

Running `python3 check_schur_bound.py` verifies 25 lines using 56,823 boxes. It uses fixed-point integers and rational comparisons. The root seeds are only starting values. Sign changes of $P_{n+1}-P_n$ and the fixed branch inequalities are verified with outward rounding. In the complex-disk update the extra three units cover both center roundings and the upper radius rounding.

## 5. The other side by two families of wakes

For (1) outside the preceding strips only $\Re c\ge p_0$ remains. Here a coarse finite argument works without a parameter ray continuity assumption. We use the following external results.

* The root of the $p/q$ satellite of a hyperbolic component of period $k$ is cut off by two parameter rays from the parent side, and the boundary rays separate the parent from the open subwake. For the angular width use [Schleicher, Internal Addresses, (1), p. 13](https://amj.math.stonybrook.edu/pdf-Springer-final/016-0042.pdf#page=13). The parent is either the main cardioid $k=1$ or the period-two disk $k=2$. Put $D=2^k$. Their parent wake widths are $1/(D-1)$, and the child widths are
$$
                       W_{k,q}=\frac{D-1}{D^q-1}.                    \tag{3}
$$
* [Levin, §5.1 (20), p. 12](https://arxiv.org/pdf/math/0702011#page=12) states the Yoccoz disk estimate throughout a limb. On adjoining its root use the closed disk. For a radial cluster $c$ whose angle is strictly inside the $p/q$ interval, the parameter rays of the child force $c$ into this limb or its root. Thus for some complex $v$ with $|v|\le1$,
$$
 \lambda=\exp(2\pi i p/q+h(1+v)),\qquad h=k(\log 2)/q,\qquad
 c=\begin{cases}
 \lambda/2-\lambda^2/4 & k=1,\\
 \lambda/4-1 & k=2 .
 \end{cases}                                                       \tag{4}
$$
The last formulas are the elementary fixed-point and two-cycle multiplier equations along the parent and throughout its wake. They hold at the root of every child by continuity. The same inclusion holds for sequences tending to an angle strictly in the interval, since all sufficiently late points are in the child wake.

For clarity, one can see the limb inclusion using [Levin, Proposition 2(a)](https://arxiv.org/pdf/math/0702011#page=12). Within $M$, the closed child wake meets the rest only at the attachment point. Its intersection with $M$ is connected, since collapsing all of $M$ outside the wake to the root gives a continuous retraction. This portion meets the closed parent only at the attachment point by the separating ray pair. After removal of any other attachment point, it remains connected to the parent through its own root. Thus the decomposition of the parent wake in that proposition leaves only the specified limb or its root. The separation and landing facts here use [Schleicher, Theorem 2.1](https://amj.math.stonybrook.edu/pdf-Springer-final/016-0042.pdf).

It suffices to check these intervals. For a fixed parent the child intervals are disjoint. Their order on the upper half-circle agrees with increasing $p/q$ in $(0,1/2)$, followed by the upper half of the real $1/2$ child. Indeed the attachment points are ordered by the boundary parametrizations in (4) with $\lambda=e^{2\pi i p/q}$. All are above the real axis for $0<p/q<1/2$. Connect each attachment point to infinity by either bounding ray. These arcs lie off the parent, and those in the upper half-plane preserve the order by noncrossing between the upper boundary of the parent and a high equipotential. No child can contain a sibling root, since each sibling root is on the parent boundary and distinct from the first root. The center child of internal angle $1/2$ has external angle interval $[1/3,2/3]$ for $k=1$ and $[2/5,3/5]$ for $k=2$, by (3) and conjugation symmetry.

The widths sum to the entire parent width. Indeed
$$
       \sum_{q\ge1}\frac{\varphi(q)}{D^q-1}=\frac D{(D-1)^2}
$$
by geometric expansion and $\sum_{j\mid n}\varphi(j)=n$. Remove $q=1$ and multiply by $D-1$. Consequently all but a null set of angles are accounted for. In the upper half use $k=1$ for $0<u<1/3$, and $k=2$ for $1/3<u<1/2$.

For $k=2,\ p/q=1/2$, (4) gives $x=\Re c<-1$ and $0\le y=\Im c\le\log 2$, since $|\lambda|\le4$ and the argument differs from $\pi$ by at most $\log 2$. On the side under consideration $x\ge p_0>-1.544$. By the first separator $2/5\le u\le21/50$. Hence
$$
  2\cos(2\pi u)\le -(1+\sqrt5)/2,\qquad
  2\sin(2\pi u)\ge2\sin(4\pi/25)>\log 2.
$$
These bounds imply $1-|c-e^{2\pi i u}|^2>1/25$.

## 6. Finite check of every other child

Use $N=32$. For each parent let $T=1/(D-1)$, $E=1/(D+1)$ be the width of the parent and of its $1/2$ child. List all reduced $p/q\in(0,1/2]$ with $q\le N$ in increasing order. The total width left in the upper part after removing the listed children is
$$
             X=(T-E)/2-\sum_{p/q<1/2,\ q\le N} W_{k,q} .
$$
At each step let $P$ be the left end $(1-T)/2$ of the parent plus the widths of all earlier listed children. The listed child $r=p/q<1/2$ has angles contained in $[P,P+W_{k,q}+X]$. All unlisted children between the preceding listed fraction $s$ (initially 0) and $r$ have angles in $[P,P+X]$, with (4) holding for internal arguments between $s$ and $r$ and $0\le h\le k\log 2/(N+1)$. This also covers the final gap before $1/2$.

In each case it suffices to check the two endpoints of the **enclosing** angular interval. For any $c$ in the closed upper half-plane the maximum of $|c-e^{2\pi i u}|$ along a subarc of the upper half-circle occurs at an endpoint, by the cosine formula. For each unlisted gap we use one rectangle in logarithmic coordinates, and for each listed child we subdivide the disk of $v$ in (4) by interval squares. The checker certifies either
$$
                    |c-e^{2\pi i u}|^2<24/25
$$
or $\Im c<0$ or escape by an actual iterate of $z^2+c$ of modulus greater than two. The last possibility removes the part of the primary $1/3$ disk which protrudes too far to the left. No lower estimate on harmonic measure or unknown features of the boundary enter the calculation.

The second part of the [checker](check_schur_bound.py) certifies 162 gaps per parent, and tests 2,899 and 227 squares meeting the interval disk test, respectively. It uses Machin's identity and $\log 2=2\operatorname{arctanh}(1/3)$ with absolute errors less than $10^{-16}$ from the 20-term series, then Taylor polynomials of degree 34 with error at most $55\cdot4^{35}/35!$ on the ranges used. The sine and cosine enclosures use derivative bound one about the interval midpoint.

## 7. The global bound and a half-plane version

Let $F(z)=\Psi(1/z)-1/z$, removable at $z=0$. It is bounded, by normalization at infinity and boundedness of the preimages of $1<|w|\le 2$. In the left strips and the tip range §3 gives
$$
         1-|c-e^{2\pi i u}|^2\ge |1+e^{2\pi i u}|^2/100 ,
$$
using $|1+e^{2\pi i u}|\le\pi-2\pi u$. On the other side §§5–6 give this for almost every label, uniformly in the choice of cluster point. Conjugate to cover the lower half-circle. Apply subharmonicity to $|F(z)|^2+|1+z|^2/100$ on expanding disks using the Poisson kernel. Boundedness and the almost-everywhere upper limit give
$$
                 |F(z)|^2+|1+z|^2/100\le1,\qquad |z|<1.
$$
This proves the estimate stated at the start. It is sharp in the constant one, since $\Psi(-e^s)\to-2$. Equivalently the half-plane constraint is
$$
      \Re\frac{\Phi(c)}c
      \ge\frac12+\frac{|\Phi(c)|^2-1+|1+1/\Phi(c)|^2/100}{2|c|^2}.
$$

In the return notation $x=-2/c$, $B(x)=-1/\Phi(c)$, $D(x)=2-x/B(x)$, the same constraint reads
$$
       \Re D(x)\le 1-\frac{|\Phi(c)|^2-1+|1+1/\Phi(c)|^2/100}{|c|^2}.
$$

The following alternate expression isolates the order-two vanishing at the tip. Put
$$
       H(z)=\frac{z(\Psi(1/z)+2)}{(1+z)^2} .
$$
Then $H(0)=1$. The [tip expansion (9)](TipMass.md) gives boundedness at $-1$ and limit $3/2$ there. On $|z|=1$ away from $-1$, use $1+F=(1+1/z)((1+z)H-1)$ to get
$$
     \frac{1-|F|^2}{|1+z|^2}
      =2\Re H-1-|(1+z)H-1|^2 .
$$
Apply the minimum principle to the bounded superharmonic function on the right, using its almost-everywhere boundary values. Thus throughout the disk
$$
                  2\Re H\ge 101/100+|(1+z)H-1|^2.
$$
See [the reciprocal area deformation](ReciprocalArea.md) for a consequence of the strict deficit. The estimates do not evaluate the area.
