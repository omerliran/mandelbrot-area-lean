# An area limit from the saddles of a real polynomial

Informal calculation, December 26. Put $dm=dA/\pi$ and $a=m(M)$. With $P_0(z)=z$, $P_{n+1}(z)=P_n(z)^2+z$, write
$$
 d=2^n,\qquad T=d^{10},\qquad H(z)=P_n(z)/T,\qquad F(z)=H'(z),\qquad
 U(z)=\tfrac12|z|^2-\Re H(z).
$$
For all sufficiently large $n$ the real polynomial $U$ has exactly one local minimum and $d$ saddle points. Denote the set of saddles by $S_n$. Then
$$
 \boxed{\displaystyle
 \frac{|M|}{\pi}=\lim_{n\to\infty}\sum_{b\in S_n}H(b)
 =\lim_{n\to\infty}\sum_{b\in S_n\setminus\mathbb R} H(b) .}
 \tag{1}
$$
Each sum is real. The critical equation $F(b)=\overline b$ gives $F(F(b))=b$, so the labels are algebraic. The last sum in (1) uses only those exact period-two orbits of $F$ whose two members are complex conjugates. The unfiltered sum over **all** exact period-two orbits, counting both points, tends to zero.

This approach uses neither the exceptional-area theorem nor the local connectivity result. It is related to the [fixed target argument](FixedTargetMoments.md) but places conjugation in the equation defining the points. Its unresolved step is the evaluation of a selected sum of critical values.

## A signed formula

First take any polynomial $F=H'$ of degree $m\ge3$. Put $G(z)=\overline z-F(z)$, and suppose all zeros of $G$ are regular as zeros of a map in two real variables. Let $\iota_b=\operatorname{sgn}(|F'(b)|^2-1)$, the index of $G$ at $b$. Then, for a sufficiently large disk $D$ centered at zero,
$$
 \int_D\frac{\overline z}{\overline z-F(z)}\,dm(z)
  =\sum_{G(b)=0}\iota_b H(b)-\sum_{F(b)=0} H(b),
 \tag{2}
$$
where ordinary polynomial zeros are counted with multiplicity. The simple singularities of the integrand are locally integrable.

Here is a sign check. On the disk with small neighborhoods of the zeros removed,
$$
 d\left(H\,\frac{dG}{G}\right)=\frac{F}{G}\,dz\wedge d\overline z
 =-2i\frac{F}{G}\,dA.
$$
Each small positively oriented circle gives $2\pi i\iota_b H(b)$ in the limit. On the outer circle $|z|=R$, $G=R^2/z-F(z)$. The integral of $H\,dG/G$ there, divided by $2\pi i$, is
$$
 \sum_{F(b)=0}H(b)-
 \frac1{2\pi i}\oint F(z)\log\!\left(1-\frac{R^2}{z F(z)}\right)dz
 =\sum_{F(b)=0}H(b)+R^2.
$$
This follows by integration by parts. The linear logarithm term alone contributes since the higher terms have zero residue at infinity. Combining the boundaries and adding the integral of 1 proves (2). For $m>3$ the integral over the whole plane converges absolutely and has the same value.

For $F=P_n'/T$, the real gradient of $U$ in complex notation is $\overline G$. The Hessian eigenvalues at a critical point are $1\pm |F'|$. Thus a saddle contributes with positive sign and a minimum with negative sign.

## Locating the critical points

Use the exterior map $\Phi$ and inverse $\Psi$ with leading coefficient 1, and put $h=\log|\Phi(z)|$ off $M$ and $h=0$ on $M$. Recall [the bound for the escape polynomial](FixedTargetMoments.md#outside-the-mandelbrot-set)
$$
 |P_j(\Psi(w))-w^{2^j}|\le3,\qquad |w|>1.
 \tag{3}
$$
In particular $|P_j(z)|\le4\exp(2^j h)$ everywhere. Expanding the parameter derivative by $P_{j+1}'=2P_jP_j'+1$ gives
$$
 |P_n'|\le 2d^3 e^{dh}.
$$
Consequently $|F|\le 2d^{-5}$ if $h\le 2(\log d)/d$. On $|z|\le1/8$ the derivative $F'$ also tends uniformly to zero by Cauchy's inequality on a slightly larger disk in $M$. Thus $z\mapsto\overline{F(z)}$ contracts this disk into itself, with a unique fixed point, a real minimum of $U$. There are no other zeros in the indicated inner region.

Use $w=e^u$, $\Re u=h>0$ and write
$$
 C(u)=\Psi(e^u),\qquad P_n(C(u))=e^{du}+E(u),\qquad |E|\le3.
$$
From (3) for $j=0$ and Cauchy's inequality,
$$
 |C'(u)|\le C_0(e^h+1/h),\qquad |E'(u)|\le C_0/h .
$$
For $h\ge2(\log d)/d$ we have
$$
 F(C(u))=\frac{d e^{du}+E'(u)}{T C'(u)}.
 \tag{4}
$$
This has no zeros there. For $h\ge16(\log d)/d$ its modulus exceeds $2|C(u)|$ for $n$ sufficiently large. Indeed the lower bound for the ratio is a positive absolute constant times $d^{-9}e^{(d-2)h}\min(h,1)$. For $|z|\ge8$, $e^h\ge|z|-3$ also supplies an integrable majorant $C_1|z|^{-3}$ for $|\overline z/G|$ for all sufficiently large $n$.

It remains to handle a thin band
$$
 2(\log d)/d\le h\le16(\log d)/d. \tag{5}
$$
About each $u_0$ in this band use $u=u_0+v/d$, $|v|<3$. Uniformly there on compact subdisks,
$$
 C(u)=C(u_0)+O(1/\log d),\qquad
 F(C(u))=K e^v(1+O(1/\log d)),\qquad
 K=\frac{d e^{d u_0}}{T C'(u_0)} .
 \tag{6}
$$
For the second estimate use (4) and distortion of $C$ on the disk of radius $\Re u_0/2$, where $C$ is univalent. That disk has radius at least $\log d$ in the variable $v$, hence $C'(u)/C'(u_0)=1+O(1/\log d)$. The estimates hold in $C^1$ on smaller subdisks by analyticity. At a zero with $v=0$, $|K|$ is bounded above and bounded away from zero because the exterior stays away from $z=0$. Thus the derivative in $v$ of the holomorphic term $F(C(u))$ dominates that of the reflected term $\overline{C(u)}$. All such zeros have index $+1$ and are saddles. On a large circle $G$ has winding number $d-1$, so the single index $-1$ at the minimum leaves exactly $d$ saddles.

## Integrability in the transition band

We have the stronger convergence
$$
 \frac{\overline z}{\overline z-F(z)}\longrightarrow \mathbf1_M
                 \quad\text{in }L^s(\mathbb C,dm)\quad(1\le s<2).
 \tag{7}
$$
Outside the band the bounds above give dominated convergence away from the small disk at the origin. On that disk, writing $b_*$ for the minimum, $|G(z)|\ge |z-b_*|/2$ by contraction. The quotient tends pointwise to 1 except possibly at zero. The translated singularity is uniformly integrable to every power less than 2, by first taking a slightly larger such power.

Partition (5) in the logarithmic plane into boxes of both side lengths between $1/(2d)$ and $1/d$, allowing trivial periodic identification of the vertical edges at a full turn. In (6) each normalized box lies in $|v|\le1$. The $L^s$ integrals of the quotients on the normalized boxes are bounded uniformly. To see this, take a sequence. If $|K|$ tends to zero or infinity, the quotients are bounded. Otherwise pass to a subsequence with $K\to K_0\ne0$ and $C(u_0)\to z_0\ne0$. The denominators converge in $C^1$ on $|v|\le2$ to $\overline{z_0}-K_0 e^v$ with only simple zeros. Near each such zero use a fixed small disk on which the derivative matrices of the approximating denominators are close to a single invertible matrix. This gives uniform lower Lipschitz bounds and an upper bound on the Jacobian of each inverse. Change variables and integrate $|y|^{-s}$ on a bounded disk. On the remaining compact part the denominators stay away from zero.

By the distortion bound for $C$, transfer to the parameter plane bounds the integral of the $s$-th power by a constant times the area of each image box. The total image area tends to zero since these boxes lie in $0<h\le16(\log d)/d$. This proves (7).

## Removing the unselected terms

All zeros of $F$ have $h<2(\log d)/d$ by (4). By (3), $|P_n|\le d^2+3$ there. Thus
$$
 \sum_{F(b)=0}|H(b)|=O(d^{-7}).
$$
The term from the minimum also tends to zero. Equations (2) and (7) now prove the first limit in (1).

On the real axis, $P_n''$ is positive for $x>1/4$ and for $x<-2$ by the recursion
$P_{j+1}''=2(P_j')^2+2P_jP_j''$ starting with $P_1''=2$. Every real saddle lies in one of these intervals because $[-2,1/4]\subset M$. It crosses $F(x)-x=0$ with positive derivative since $F'(x)>1$ there at a saddle. Thus there is at most one on either side and the signs toward infinity give both. At any saddle (4) gives
$$
 |H(b)|\le \frac{|b|\,|C'(u)|}{d}+\frac{|E'(u)|}{dT}+\frac{3}{T}
      =O(1/\log d).
$$
This proves the second limit.

For comparison the full holomorphic trace satisfies, with $m=d-1$,
$$
 \sum_{F^2(b)=b}H(b)=m\sum_{F(b)=0} H(b),\qquad
 \sum_{F(b)=b}H(b)=\sum_{F(b)=0}H(b).
 \tag{8}
$$
Here $F^2$ means composition. For $k=1,2$ apply the argument principle at infinity to $F^k-z$ and integrate by parts the contribution of $\log(1-z/F^k)$. It vanishes. The possible first term for $k=1$ is the polynomial $z$, and the higher terms are $O(z^{2-m})$, which have zero residue for $m\ge4$. For $k=2$ even the first term is $O(z^{m+1-m^2})$. Finally if $F(z)=a_m z^m(1+\beta/z+O(z^{-2}))$, then
$$
 F(z)\log\!\frac{F(F(z))}{a_m F(z)^m}=\beta+O(z^{-m}),
$$
where the denominator uses an ordinary power. This contribution also has zero residue, giving (8). There is no multiplicity complication for large $n$. A periodic orbit entering the inner region is the attracting real fixed point by contraction. In the outer region the lower bound for $|F(z)|/|z|$ tends to infinity uniformly. Since $|z|$ stays bounded away from zero, a point there maps outside the disk of radius 8, where it continues to escape. On a remaining periodic orbit $|F|$ stays bounded away from zero and infinity. Equation (6) then gives $|F'|\gg\log d$ along the orbit. Thus subtracting the two identities of (8) gives a sum over all exact period-two points of order $O(d^{-6})$.

## A small algebraic test

The filtering issue is present already at $n=2$. Set $T=4^{10}$ and $w=z+1/2$. Then
$$
 P_2=w^4-\tfrac12 w^2+w-\tfrac7{16},\qquad
 4w^3-w+1=T(\overline w-\tfrac12)
$$
is the critical equation. Write $w=x+iy$. For $y\ne0$ the equations give
$$
 y^2=3x^2+(T-1)/4,\qquad
 32x^3+(4T-2)x-1-T/2=0.
$$
There is a unique real value of $x$ and two opposite choices for $y$. The cubic is irreducible, as its reduction modulo 23 has no root. On this pair the sum of the polynomial values $P_2$ is
$$
 T^2/8+(2T+1)x^2+(3/2-T/4)x-1 .
$$
Thus the selected pair has an irrational sum of degree three. Real roots of the critical equation give a rational total by the power sums of an ordinary cubic with three real roots. In particular summing all the harmonic critical points already differs from an ordinary rational trace. This test places no arithmetic restriction on the limit.

The fixed sum over all period-two points loses the target by (8). The remaining task in this model is to compute the contribution from pairs interchanged by complex conjugation. No finite such evaluation is supplied here.
