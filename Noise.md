# A cyclic integral and the area at positive noise

Let $f_c(z)=z^2+c$, $dm=dA/\pi$, $M$ be the Mandelbrot set and $a=m(M)$. These are paper proofs. [A targeted Lean theorem](MandelbrotArea/NoiseCounterexample.lean) checks the obstruction in §6 to replacing the noise threshold by distance. The evaluation of $a$ in finite closed form remains open.

Write $R(c)$ for the largest $h\ge0$ for which a nonempty compact $S\subset\mathbb C$ satisfies
$$
                    f_c(S)+h\overline{\mathbb D}\subset S .
$$
We call $S$ a trap. A planar compact trap contains a minimal one by nested compactness. Thus this is the bifurcation radius in [Watanabe, Theorem 2.16 and Definition 2.17](https://arxiv.org/pdf/2206.06702#page=9), [ETDS](https://doi.org/10.1017/etds.2024.17). Below we give direct arguments for the properties we need.

At positive $h$ let $k_h$ be a smooth probability density for $dm$ supported on the closed disk of radius $h$, positive throughout its interior. Take $0<h\le1/4$ and use indices modulo $n$. Define the cyclic integral
$$
 Z_n(h)=\int_{\mathbb C^{n+1}}\prod_{j=0}^{n-1}
             k_h(z_{j+1}-z_j^2-c)\,dm^n(z)\,dm(c),\qquad n\ge3.
$$
The main conclusions are
$$
 \begin{aligned}
 Z_n(h)&=\sum_{p\mid n} p\,m\{R\ge h,\ \operatorname{per}=p\}+o_h(1),\\
 A(h)&:=m\{R\ge h\}=\lim_{N\to\infty}\frac1N\sum_{n=3}^N Z_n(h),\\
 a&=\lim_{h\downarrow0} A(h).
 \end{aligned}                                                     \tag{1}
$$
Here $\operatorname{per}$ is the least period of the finite attracting cycle. At fixed noise the first sum is periodic in $n$ and only $p\le h^{-2/3}$ occur. The density drops out. In contrast, for every fixed even $n\ge4$ the cyclic integral diverges as $h\downarrow0$. This limits the use of direct small-noise expansions to evaluate the [real-root limit](RealTrace.md).

The last line of (1) uses the [joint Lean result on the exceptional parameters](swarm/exceptional/ZeroExceptional.lean). The first two use no exceptional-set hypothesis. A [finite approximation](NoiseFinite.md) recovers $R$ uniformly with error $O(1/N)$. That estimate concerns radii. The area near $R=0$ needs separate control.

## 1. Traps and the attracting period

A trap at zero exists by taking a fixed point. All points of a trap stay bounded under $f_c$, hence lie in the filled Julia set $K_c$. This gives a common escape disk for fixed $c$, and a bound on $h$ since the trap contains a disk of radius $h$. Maximal $h$ is attained by taking a Hausdorff limit of traps inside that disk. Inclusion of parameter disks gives $|R(c)-R(b)|\le|c-b|$.

Suppose $h>0$ and $S$ is a trap. All the maps $f_b$ for $|b-c|\le h$ send $\operatorname{int} S$ into itself by openness. For a connected component $U$ of this interior, the union of these images of $U$ is connected and lies in a single successor component. Each successor contains an open disk of radius $h$. Thus only finitely many components occur as successors, and some chain $U_0,\ldots,U_{p-1}$ is recurrent, with distinct members in cyclic order.

For $|b-c|<h$ the image of $\overline U_i$ is compactly contained in $U_{i+1}$ by the positive margin. The closures in a recurrent chain are disjoint, since a point shared by two of them would have its $f_c$ image in two different successor components. The return map on $U_0$ has relatively compact image, so it has an attracting fixed point there and all iterates on $U_0$ tend to it. Indeed choose a relatively compact subdomain containing the image. Schwarz–Pick into that subdomain and strict comparison of hyperbolic densities on the compact image give a uniform contraction in the complete hyperbolic distance of $U_0$.

The immediate basins of a finite attracting cycle are simply connected. Each Jordan curve in one of them encloses only points converging to its cycle point under the return map, by uniform convergence on the curve and the maximum principle. Each map to the next immediate basin is proper and onto. A sequence tending to the boundary cannot have its images converging inside the next basin, since an open preimage neighborhood at a limit point would be in the attracting basin. If the cycle of basins contained no critical point, these proper maps would all be conformal isomorphisms by the covering theorem, inconsistent with attraction. Thus $0$ is in one of them, giving uniqueness of the finite attracting cycle and membership of the parameter in $M$.

In particular all positive-radius traps at $c$ contain the same cycle, and its period is exactly the chain length by disjointness. Conversely, for an attracting cycle a sufficiently small closed disk about one of its points is mapped strictly inside itself by the return. This persists for all sufficiently small perturbations of the finitely many letters. Take the union of the images of this disk by all allowed words of lengths $0$ through $p-1$ to obtain a trap. We have proved
$$
          R(c)>0\quad\Longleftrightarrow\quad
          f_c\text{ has a finite attracting cycle}.
$$

The largest possible radius is $1/4$, attained only at $c=0$. Put $s=\sqrt{m(S)}$. By multiplicity at most two and the Jacobian of squaring,
$$
        m(f_c(S))\ge 2\int_S|z|^2\,dm(z)\ge s^4 .
$$
The second inequality compares the moment with that of the centered disk of equal area. Brunn–Minkowski gives $s\ge s^2+h$. At $h=1/4$ the closed trap must contain the centered closed disk of radius $1/2$ by equality in the moment bound, and hence also that disk translated by $c$. The area forces $c=0$, where the first disk works.

## 2. Control by the immediate basins

Let $\xi_i$ be the attracting cycle, $V_i$ its immediate basins with $0\in V_0$, $\rho_i$ the conformal radius of $V_i$ at $\xi_i$ and $q$ the modulus of the multiplier. The following estimate gives a uniform decay bound in [Watanabe's Question 5.3](https://arxiv.org/pdf/2206.06702#page=26), including at all superattracting centers.
$$
 \boxed{\displaystyle
 \frac{1-q}{16}\le R(c)\sum_{i=0}^{p-1}\rho_i^{-1}\le 1-q,\qquad
 R(c)\le\frac{1-q}{(1+(p-1)2^{1/3})^{3/2}} .}                 \tag{2}
$$
Take Riemann maps $\phi_i:\mathbb D\to V_i$ sending zero to $\xi_i$ with derivative $\rho_i$. For $1\le i<p$ the transition is a rotation in these charts since $f_c:V_i\to V_{i+1}$ is a conformal isomorphism. Thus $\rho_{i+1}=|2\xi_i|\rho_i$. The transition $B$ out of $V_0$ fixes zero and satisfies $|B'(0)|=q$.

Start at $\xi_0$ and apply $kp$ independent letters from $D(c,h)$ with $h=R(c)$. The endpoint is in the recurrent component containing $\xi_0$ and hence in $V_0$ by §1. The derivative at zero perturbations in the letter entering $V_i$ in the last block has modulus $\rho_0/\rho_i$, with $\rho_p=\rho_0$. Each preceding block contributes the same list with an additional power of $q$. Vary all letters on one complex line with phases aligning the derivatives. Applying Schwarz's lemma after $\phi_0^{-1}$ gives
$$
               h(1+q+\cdots+q^{k-1})\sum_{i=0}^{p-1}1/\rho_i\le1.
$$
Send $k$ to infinity.

For $i\ne0$, $-V_i$ is a distinct preimage component of $V_{i+1}$, disjoint from every $V_j$. Otherwise their images force $j=i$, contradicting injectivity. The normalized area of $K_c$ is at most one by the [exterior area theorem](https://users.math.msu.edu/users/zhan/lecture.pdf#page=9) for the inverse Böttcher map. Here $c\in M$ so $K_c$ is connected, and the polynomial is monic so the normalization at infinity is one. Each $m(V_i)\ge\rho_i^2$ by integrating the squared derivative of $\phi_i$. Thus
$$
                  \rho_0^2+2\sum_{i=1}^{p-1}\rho_i^2\le1 .
$$
Hölder's inequality with weights $1,2,\ldots,2$ gives the period bound.

For the lower bound define $G(x)=x/(1+x)^2$ on $[0,1]$. Since $|\phi_i'(z)|\ge\rho_i G'(|z|)$ by [Koebe distortion](https://uregina.ca/~kozdron/LectureNotes/univalent.pdf#page=20), adding noise $h$ at normalized radius $x$ costs at most $h/\rho_i$ in $G$, as long as $G(x)+h/\rho_i<1/4$. Indeed the length of any straight physical segment is at least $\rho_i$ times the increase in $G$ along its lift up to any first exit. Passing through the boundary of $V_i$ would first cross every compact subdisk in the Riemann chart. By Schwarz–Pick for $B(z)/z$, the critical transition takes $|z|\le t=3-2\sqrt2$ to $|z|\le u=t(t+q)/(1+tq)$. Thus
$$
 G(t)-G(u)=\frac{(t-u)(1-tu)}{(1+t)^2(1+u)^2}
 \ge\frac{t(1-t)^2}{(1+t)^4}(1-q)=\frac{1-q}{16}.
$$
If $h\sum\rho_i^{-1}\le(1-q)/16$, start with the closed chart disk of radius $t$ in $V_0$. Use chart radii of cost $G(u)+h\sum_{j=1}^i\rho_j^{-1}$ in $V_i$ for $1\le i<p$. All radii have cost at most $G(t)<1/4$ and the full cycle returns to the initial disk. This proves (2), including $p=1$.

## 3. The Fourier integral

Abbreviate $k=k_h$. Define $\widehat k(p)=\int k(z)e^{-2i\Re(pz)}dm(z)$. For $n\ge3$ the cyclic integral
$$
 Z_n(h)=\int_{\mathbb C^{n+1}}\prod_{j=0}^{n-1} k(z_{j+1}-z_j^2-c)\,dm^n(z)\,dm(c),\qquad z_n=z_0,
$$
has the expression
$$
 Z_n(h)=2^{-n}\int_{\sum p_j=0}
 \exp\left(\frac i2\Re\sum_j p_{j-1}^2/p_j\right)
 \prod_j\frac{\widehat k(p_j)}{|p_j|}\,dm^{n-1}(p) .              \tag{3}
$$
Eliminate one coordinate, with no additional volume factor. To justify this exactly, introduce $e^{-\epsilon\sum |z_j|^2-\eta|c|^2}$, insert the Fourier inversion formula, and integrate $c$ and each $z_j$. Integration in $c$ gives $\eta^{-1}e^{-|\sum p|^2/\eta}$. For $p=p_j$ and $B=p_{j-1}$ the Gaussian integral in $z_j$ is
$$
 \frac1{\sqrt{\epsilon^2+4|p|^2}}
 \exp\left(\frac{-\epsilon|B|^2+2i\Re(\bar p B^2)}{\epsilon^2+4|p|^2}\right).
$$
For fixed $\epsilon>0$, the remaining factors are continuous bounded functions times Schwartz factors. The $\eta\downarrow0$ limit is therefore the hyperplane integral. Its absolute majorant independent of $\epsilon$ is integrable. Away from the origin simultaneous vanishing coordinates are independent on the hyperplane, and near the origin the singular degree $n$ is smaller than $2n-2$, with integrable angular singularities. At infinity use rapid decay. Monotone convergence on the original side and dominated convergence after Fourier transformation now give (3).

## 4. The limit in the cycle length

For $|c|>16$ the cyclic support forces $\sqrt{|c|}/2\le|z_j|\le2\sqrt{|c|}$ by bounding the largest entry first. The real Jacobian of the map from $z$ to the $n$ errors $z_{j+1}-z_j^2-c$ is $|1-\prod 2z_i|^2$, and the fiber multiplicity is at most $2^n$ by the fixed-point polynomial. Consequently the integral for fixed $c$ is at most $4(2/|c|)^n$. This part is integrable for $n\ge3$ and tends to zero in integral.

For $|c|\le16$ all cyclic configurations lie inside the closed disk $D$ of radius 12 by the same largest-entry estimate. On $D$ take
$$
 (Tf)(z)=\int_D k(w-z^2-c)f(w)\,dm(w).
$$
This is a compact contraction in the sup norm and Hilbert–Schmidt on $L^2$. Every generalized eigenvector of a nonzero eigenvalue is continuous, by the integral formula followed inductively along the Jordan chain. The peripheral eigenvalues are semisimple by the sup-norm contraction. The trace of $T^n$ is the fixed-$c$ cyclic integral by the Hilbert–Schmidt product trace identity, and is bounded uniformly in $n\ge2$ by $m(D)\|k\|_\infty$ via the substochastic kernel.

If $Tf=\lambda f$ with $|\lambda|=1$ and $f\ne0$, the maximum-modulus set of $f$ is a common trap. Equality in the triangle inequality at a maximum point $z$ implies that the whole noise disk at $f_c(z)$ lies in $D$ and $f=\lambda f(z)$ throughout it, by positivity and continuity. This trap contains the unique finite attracting cycle. Evaluation there is injective on each eigenspace, and $\lambda^p=1$.

Conversely, for a compact trap choose the recurrent chain $U_0,\ldots,U_{p-1}$ as in §1. All control maps send each $\overline U_i$ into $\overline U_{i+1}$. The closures are pairwise disjoint because $f_c(\overline U_i)\subset U_{i+1}$ and the open successors are distinct. For any $p$th root $\lambda$, take a continuous $f_0$ equal to $\lambda^i$ on $\overline U_i$ and average $N^{-1}\sum_{j<N}\lambda^{-j}T^j f_0$. These averages have a uniformly convergent subsequence by compactness of $T$ and boundedness of the preceding averages. A limit is an eigenfunction with those same values on the closures.

Writing $\Pi$ for the peripheral projection, the trace remainder is bounded by $\|T\|_{\rm HS}^2\|T^{n-2}(I-\Pi)\|$ and tends to zero by the spectral radius formula. Thus
$$
 Z_n(h)=\sum_{p\mid n}p\,m\{R\ge h,\ \mathrm{period}=p\}+o_h(1).
$$
The spectrum argument is pointwise in $c$. Passage to the integral over the disk is legitimate by the uniform trace bound and (2), which bounds all contributing periods at fixed positive $h$. Cesàro in $n$ now gives $A(h)$. As $h\downarrow0$ these sets increase to the attracting parameters by §1, proving (1) by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). No rate uniform in small noise follows.


## 5. What fails if the noise is removed first

Fix an even $n\ge4$. The fixed point $y(c)=(1-\sqrt{1-4c})/2$ is analytic about $c_*=-3/4$ and $2y(c_*)=-1$. With $\delta=c-c_*$ the coefficient of $v$ in $f_c^n(y+v)-y-v$ is
$$
                   (2y)^n-1=-n\delta+O_n(\delta^2).
$$
On $|v|=\alpha|\delta|$ for sufficiently small fixed $\alpha>0$ and $0<|\delta|<\epsilon_n$, the linear term thus dominates the terms of degree at least two by a margin $\ge b_n|\delta|^2$ with $b_n>0$.

Changing all $n$ letters by at most $h$ changes this polynomial by at most $C_n h$ on the same circle by bounded derivatives. If $K_n\sqrt h<|\delta|<\epsilon_n$ for $K_n$ large, Rouché gives a simple fixed point inside the circle for every such word. At this point the absolute value of the derivative of the return minus one is $O_n(|\delta|)$ by the same smooth dependence. Thus the change of variables from points to errors in §4 has an inverse Jacobian at least $b'_n/|\delta|^2$ on this branch. The density has total mass one in the error variables. Integrating in $c$ on the annulus gives
$$
                   Z_n(h)\ \ge\ c_n\log(1/h)-O_n(1),\qquad c_n>0.
$$
In particular substituting $h=0$ at fixed length loses the finite value in (1).

## 6. Can distance replace the threshold?

The two functions can differ even in the main cardioid. They also agree on an open set off the real axis. This addresses both parts of [Watanabe's Question 5.1](https://arxiv.org/pdf/2206.06702#page=25). Outside the main cardioid strict inequality holds whenever the distance is positive. On $\partial M$ both quantities are zero.

For a trap $K$ at $h>0$, suppose $b=c+hn$, $|n|=1$, has no finite attracting cycle. We prove that $b=1/4$. Use the common recurrent chain of §1. Take a sequence of parameters in the open disk approaching $b$. By compactness their attracting points in the first component have a subsequence converging to a point of $K$ fixed by $f_b^p$, with derivative of modulus at most one. The modulus must equal one by hypothesis.

If this point belongs to an interior component $U$, the return $F=f_b^p$ is an automorphism of $U$. One proof takes a subsequence of iterates for which the derivative at that fixed point approaches one. A normal limit maps $U$ into $U$ by Hurwitz and is tangent to the identity there. It must be the identity. Otherwise its first nonlinear Taylor coefficient would grow linearly under iteration, contradicting Cauchy's bounds on a fixed disk inside the bounded domain. A limit of the corresponding preceding iterates gives the inverse, again by Hurwitz. Consequently $F(\partial U)\subset\partial U$ by properness and continuity. Since $\partial U\subset\partial K$ and interiors map into interiors, all forward images of $\partial U$ remain in $\partial K$.

For any $x\in K$ such that $y=f_b(x)$ and $f_b(y)\in\partial K$, the inner disk at $y$ centered at $y-hn$ lies in $K$. Thus for all $\Re(\bar n v)<0$ and small $\epsilon>0$, $y+\epsilon v\in K$. The boundary condition forces

$$
 |hn-2\epsilon yv-\epsilon^2 v^2|
  =|f_b(y)-f_c(y+\epsilon v)|\ge h .
$$

Hence $\Re(\bar n y v)\le0$ for all those $v$, so $y$ is real and nonnegative. Applied to $\partial U$, this says $f_b(\partial U)\subset[0,\infty)$, impossible by the maximum principle for $\Im f_b$.

It follows that the limiting neutral orbit lies entirely on $\partial K$. Every one of its members is nonnegative by the same calculation. A cycle of the increasing map on these ordered points must be fixed, and neutrality forces the fixed point to be $1/2$, so $b=1/4$.

The open parameter disk consists of parameters with finite attracting cycles of a common period. Indeed on the recurrent chain the attracting cycle of each strict parameter has the chain period since its components are distinct, and there is only one finite attracting cycle. If $b=1/4$ is on the circle, points in the open disk sufficiently close to it along the radius are in the main cardioid. For this last statement one must exclude approach from the cusp slit. Since every open disk point is in $M$, one cannot have $n=-1$, which would produce real parameters greater than $1/4$. For $n\ne-1$, the fixed point $1/2-\sqrt{\epsilon n}$ of $f_{1/4-\epsilon n}$ has multiplier of modulus less than one for sufficiently small $\epsilon>0$, taking the square root with positive real part. The chain period is therefore one and $c$ is in the main cardioid. This also proves $R(c)\le\operatorname{dist}(c,\partial M)$ at interior parameters, with strict inequality outside the main cardioid, using a closest boundary point. Outside $M$, $R(c)=0$.

For instance at $c=-1/2$ the closest boundary point cannot be $1/4$, since the period-doubling contact $-3/4$ is closer. Hence strict inequality also occurs inside the cardioid.

For the counterexample fix $0<h\le1/32$ and $|n|=1$ with $\Re n\ge3/4$. Take $c=1/4-hn$ and let $b_0=1/2-n/4$. Writing $z=1/2+n(x-1)/4$ with $|x|=1$ and $d=1-\Re x$ gives

$$
 |f_c(z)-b_0|^2-(1/4-h)^2
 =\frac d{64}\{d-4\Re n+32h+16h\Re(nx)\}.
$$

The braces are at most $2-4\Re n+|1-n/2|<0$. Thus the closed disk of radius $1/4$ about $b_0$ is a trap and $R(c)=\operatorname{dist}(c,\partial M)=h$ by the cusp upper bound. One may take $n=(4+3i)/5$.

More generally the closed disk about $1/2-sn$ of radius $s\ge h$ works precisely when

$$
 h+2s^3+2s|hn-s^2|\le2s^2\Re n .
$$

This follows by the same expansion and maximizing the affine function of $x$ on the circle. In particular for any $m=\Re n>0$, taking $s=m/3$ gives equality of the bifurcation radius with the cusp distance for every $0<h\le 2m^3/(27+18m)$. This is an explicit sufficient region.

The [Lean file](MandelbrotArea/NoiseCounterexample.lean) proves `MandelbrotArea.Noise.threshold_counterexample` for $c=9/40-3i/160$. It proves that $c$ is nonreal and interior to $M$, that the distance to the frontier is $1/32$, that a common compact trap exists at this radius, and that the infimum of the nonnegative radii with no such trap cannot be smaller. It works with the trap definition and directly includes zero in the example. The identification with the stochastic definition, the general equality and the integral results above are paper arguments.

[Exact local thresholds](NoiseContacts.md) give additional tests on the negative real line and at the center of the period-two component. Determining all positive-noise superlevel areas, or evaluating their common endpoint in the allowed finite grammar, remains open.
