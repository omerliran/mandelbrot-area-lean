# Motion of the last edge and concentration of area

Informal proof, 29 December 2026. Use the polynomials and edge coefficients of [TwoSheets](TwoSheets.md) with $c(s)=(1-s^2)/4$, $b=1/4$, $dm=dA/\pi$ and $a=m(M)$. Let
$$
       R_m(s)=b-\frac{V(s)}{4W(s)},\qquad W=(U-V)/\delta_m .
$$
At a value $z=b+t\delta_m/4$ list the $L$ roots of $Y_t(s)=V(s)+t\delta_m W(s)$ and write $c_j(z)=c(s_j(z))$. These are the inverse branches of $R_m$ followed by $c(s)$. Omit the finite set of branch values in area integrals. We obtain two statements.

* As measures on the complex plane, tested on continuous functions of compact support,
$$
           \boxed{\displaystyle
         \sum_j |c_j'(z)|^2\,dm(z)\ \longrightarrow\
                    (2-\mathbf1_M(z))\,dm(z)+a\,\delta_b .}          \tag{1}
$$
Here $\delta_b$ is a unit point mass. Thus the mass missing over $M$ concentrates at the cusp.

* One can extract the same $a$ at a single prescribed edge without a maximization or an exceptional set of edge values. Define
$$
 F_m(c)=\begin{cases}
       \overline{c-b}-m^{-2}/(c-b)& |c-b|>1/m,\\
       0&|c-b|\le 1/m.
       \end{cases}
$$
Uniformly for complex $t$ with $c_1m\le|t|\le c_2m$ for fixed $0<c_1<c_2$, set $z=b+t\delta_m/4$. Then
$$
 \boxed{\displaystyle
        \lim_{m\to\infty}\sum_{|c_j(z)-b|>1/m}
                       F_m(c_j(z))\,(z-b)c_j'(z)=a .}               \tag{2}
$$
Only roots retained in (2) need be simple. We prove that they are for all large $m$ in the stated range. The choice $t=m$ is algebraic and the squared terminal edge is then asymptotic to three times its initial value by [TwoSheets (6), (12)](TwoSheets.md#4-bounds-for-the-ratio). Neither statement evaluates the mass in (1) independently.

## 1. The limiting measure

For $\Re s>0$ put $P=P_{m-1}(c(s))$,
$$
        A=H(s)-1,\qquad C=\frac{U(s)}{V(s)}-1
                     =A+\frac{H(s)s}{P+\alpha}.
$$
The last identity follows from [TwoSheets (4)](TwoSheets.md#1-the-ratio-in-the-right-half-plane). The polynomials $W$ and $V$ have no common root, since
$$
         \kappa(U(s)V(-s)-U(-s)V(s))=2s
$$
rules out every nonzero common root and $V(0)\ne0$. The two values of $R_m$ over $c$ are
$$
          R_m(-s)=b-\frac{\delta_m}{4A},\qquad
          R_m(s)=b-\frac{\delta_m}{4C}.                              \tag{3}
$$
For fixed $c$ off the slit, $\delta_m/A\to s^2$ by [TwoSheets (13)](TwoSheets.md#4-bounds-for-the-ratio). On the exterior of $M$, $P$ grows doubly exponentially so $C/A\to1$. On $M$, $|P|\le2$, $H\to1$ and $A\to0$ imply that $|C|$ is eventually bounded below by a positive constant depending on $c$, with poles allowed. Consequently
$$
                R_m(-s)\to c,\qquad R_m(s)\to
                    \begin{cases}b&c\in M,\\c&c\notin M.\end{cases}
$$

The Laurent estimate in [TwoSheets (13)](TwoSheets.md#4-bounds-for-the-ratio) implies $|R_m(\pm s)|\gtrsim |s|^2$ for $|s|\ge10$ and all large $m$. Thus the preimages of each fixed compact set are uniformly bounded. For a continuous test function $f$ with compact support, change variables on inverse branches, using $|dc/ds|^2=|s|^2/4$. We get
$$
       \int f(z)\sum_j|c'_j(z)|^2\,dm(z)
             =\int (f(R_m(s))+f(R_m(-s)))\,dm(c).
$$
Dominated convergence proves (1).

## 2. The logarithmic derivative in the edge variable

In the following estimates $t$ stays in the annulus of (2), and $R=|c-b|$. The polynomial
$$
         E_t(c)=4^{-L}Y_t(s)Y_t(-s)
$$
is monic of degree $L$ in $c$. Its roots are the $c_j$. They stay in a fixed disk by the same Laurent estimate. As meromorphic identities,
$$
 \frac{E_t}{E_0}=(1+tA)(1+tC),\qquad
 B_t:=t\frac{\partial_t E_t}{E_t}
                 =\frac{tA}{1+tA}+\frac{tC}{1+tC}.                 \tag{4}
$$
Fix $D$ large enough that $R<D$ contains all the roots and all of $M$. The key estimate is
$$
      \lim_{m\to\infty}\sup_t
           \int_{1/m<R<D}|B_t-\mathbf1_M|\,dm=0.                    \tag{5}
$$

On $1/(4m)\le R\le 2D$ off the slit, [TwoSheets (13)](TwoSheets.md#4-bounds-for-the-ratio) gives
$$
                |tA|+R|(tA)'|\lesssim m^{-1}
$$
where primes here differentiate in $c$. Factor the second denominator in (4) as
$$
      1+tC=(1+tA)\frac{P-T}{P+\alpha},\qquad
                T=-\alpha-\frac{tHs}{1+tA}.                         \tag{6}
$$
Since $|s|=2\sqrt R$, this gives
$$
        |T|\asymp m\sqrt R,\qquad |T'/T|\lesssim1/R.
$$
In particular $|T|\gtrsim\sqrt m$. All these bounds hold up to each bank of the slit. There $c\ge b+1/(4m)$, so $|P|\gg m^2$ for large $m$, by the real passage estimate in [TwoSheets §4](TwoSheets.md#4-bounds-for-the-ratio). Thus the slit itself has no roots in this range.

In the open right half plane $V(-s)$ does not vanish and $P+\alpha=4^{-L}U(-s)V(s)$. Clearing the factor in (6) thus gives
$$
            E_t=\frac{V(-s)}{U(-s)}(1+tA)^2(P-T) ,
$$
so zeros here are exactly those of $P-T$, with their multiplicities. This conclusion includes the points where the original ratio in (4) has a zero or pole in a constituent factor.

For each fixed point $c$ off the slit with $0<R<D$, (4) and (6) give $B_t\to\mathbf1_M$ uniformly in the allowed $t$, by boundedness or escape. Outside
$$
 \mathcal T_t=\{1/m\le R\le D,\quad |T|/2\le|P|\le2|T|\}
$$
in the annulus of (5), $B_t$ is bounded independently of $m,t$. Hence by dominated convergence along arbitrary sequences of $t$ we only need to bound the integral of $|B_t|$ in $\mathcal T_t$.

## 3. Uniform control at the moving poles

The transition region lies in a band
$$
                      C_0\sqrt m\le |P|\le C_1m                       \tag{7}
$$
for fixed positive constants. Its area tends to zero even with either constant relaxed by any fixed factor. Indeed the bands are uniformly bounded by escape at infinity, and every fixed point eventually leaves by boundedness or escape.

Use the logarithmic coordinate $w$, with $P(g(w))=\exp w$ on each lift. All critical values of $P$ have modulus at most two by [UnitLogs §1](UnitLogs.md#1-geometry-of-the-two-root-lists). In particular every lift is univalent on a disk of radius $c_0\log m$ around any lift coordinate in (7), for some small absolute $c_0>0$. To see injectivity despite the exponential, in the exterior uniformization for $P$ the lift corresponds to a fixed root of unity times $(\exp(w)/2)^{1/L}$ with the exponential taken **after** division of the logarithm by $L$. Its first period has length $2\pi L$.

Cover the logarithmic cylinder by disks of radius $1/4$ centered on the grid with real step $1/8$ and imaginary step $2\pi/64$. Take all lifts for disks meeting (7) and keep the lifted disks meeting $\mathcal T_t$. Enlarge these disks in the $w$ coordinate to radius one. On an enlarged disk, Koebe's quarter theorem on the much larger disks, using the omitted point $b\in M$, gives
$$
             \frac{|g'|}{|g-b|}\lesssim\frac1{\log m}.
$$
Hence $R(g)$ changes by a factor $1+O(1/\log m)$ there and stays within $[1/(4m),2D]$. The enlarged image avoids the slit since $|P|=O(m)$ there. Thus with a local logarithm,
$$
             h(w)=w-\log T(g(w)),\qquad h'(w)=1+O(1/\log m).
$$
This proves injectivity and uniform upper and lower Lipschitz bounds on the disk. Every zero of $P-T$ is simple there, by $P/T=\exp h$. This proves the simplicity in (2), including the cutoff circle.

Also (4) and (6) give
$$
        |B_t(g(w))|\lesssim 1+|1-\exp h(w)|^{-1}.
$$
The integral in the $w$ plane on the smaller disk is bounded by a uniform constant. The image under $h$ has bounded diameter and the reciprocal has only integrable simple poles spaced by $2\pi$ in the imaginary direction. Off fixed neighborhoods of the poles it is bounded. By Koebe distortion for $g$ the integral of $|B_t|$ in the smaller lifted image is therefore bounded by a constant times the area of the enlarged image.

The enlarged images have bounded overlap. Each $c$ specifies one point of the logarithmic cylinder and hence boundedly many enlarged disks. Over a given disk there is just one inverse label at each preimage. All enlarged images are contained in (7) with relaxed constants, so summation gives $o(1)$, uniformly in $t$. This proves (5).

## 4. Single-edge recovery and finite differences

At a retained root the residue of $B_t$ is
$$
           -t\,\frac{d c_j}{dt}=-(z-b)c_j'(z)
$$
by implicit differentiation. Apply Cauchy–Green to $B_tF_m$ in $1/m<R<D$ with small circles deleted about the poles. The outer integral vanishes since on that circle $F_m=(D^2-m^{-2})/(c-b)$ and $B_t=O(1/c)$ at infinity. The inner integral vanishes by $F_m=0$, even if there are simple poles on the circle, since $F_m$ is Lipschitz and their deleted arcs contribute zero in the limit. As $\partial_{\bar c}F_m=1$ in the annulus, we get
$$
       \sum_{R(c_j)>1/m}F_m(c_j)(z-b)c_j'(z)
                             =\int_{1/m<R<D} B_t\,dm .
$$
Equation (5) proves (2).

There is also an algebraic finite-difference version. Write $u_+=\max(u,0)$ for real $u$. For $0<r_1<r_2$ fixed and $z_k=b+r_k m\delta_m/4$,
$$
 \boxed{\displaystyle
  \lim_{m\to\infty}
   \frac{\sum_j (|c_j(z_2)-b|-1/m)_+^2
               -\sum_j (|c_j(z_1)-b|-1/m)_+^2}
              {2\log(r_2/r_1)}
          =a .}                                                     \tag{8}
$$
Indeed use $\widetilde F_m=\overline{c-b}(1-1/(mR))_+$, set to zero at $b$. It satisfies the same boundary conditions up to a constant on the outer circle and $\partial_{\bar c}\widetilde F_m=1-1/(2mR)$ on the annulus. This derivative is bounded there and tends pointwise to one. The conclusion (2) holds with this weight by the same argument and (5). For $t=mr$ the derivative of the sum in (8) with respect to $\log r$ is twice the real part of the new sum in (2). This is valid across the cutoff by continuous differentiability of the weight in (8) and simplicity on the circle. Multiple roots strictly inside contribute zero on an open neighborhood. Integrating the uniform limit proves (8).

For algebraic choices of $r_1,r_2$ the numerator in (8) is algebraic. The excision in (2) and (8) was chosen by distance to $b$. We have not assumed uniform control over individual root derivatives inside it. The identities still require an evaluation of a conjugate-weighted sum. In particular equality of bounded-degree matrix traces in the limit is insufficient.


## 5. Whole sums at real edges

For real $\lambda>0$, $t=m\lambda$ and $z=b+t\delta_m/4$, put
$$
       D_m(\lambda)=\sum_{j=1}^L\overline{c_j(z)-b}\,(z-b)c_j'(z).
$$
Now there is no cutoff. Ignore the finite set of nonsimple fibers at each depth. It is finite because $R_m$ is a nonconstant rational map and opposite roots cannot both occur, by the Wronskian in §1, except possibly at zero. The positive edges have no zero eigenvalue. We obtain
$$
 \begin{aligned}
 D_m(\lambda)&\longrightarrow a
                  &&\text{for almost every fixed }\lambda>0,\\
 \int D_m(\lambda_m+h_m u)\psi(u)\,du&\longrightarrow a
                  &&\text{if }h_m\downarrow0,\quad m^4 h_m\to\infty . \tag{9}
 \end{aligned}
$$
Here $\lambda_m$ is any sequence in a fixed compact subinterval of $(0,\infty)$ and $\psi$ is any fixed smooth compactly supported function on $\mathbb R$ with integral one.

First (5) holds with the cutoff $R>K/m^2$ for sufficiently large fixed $K$ depending on the edge interval. Indeed [TwoSheets §4](TwoSheets.md#4-bounds-for-the-ratio) allows the estimates in §2 with
$$
          |tA|+R|(tA)'|\lesssim1/K
                    \quad(R\ge K/(4m^2)).
$$
The real passage through the slit region occurs before $m/2$ for large $K$. The bounds for $T$ are unchanged with a lower bound $c_0\sqrt K$. In (7) use $C_0\sqrt K$ on the left. Choose $K$ so large the relaxed lower bound remains above two, so the enlarged bands still have area tending to zero. The inverse disks now have radii at least a constant times $\log K$. All estimates $O(1/\log m)$ in §3 become $O(1/\log K)$, made small once and for all. This proves the stronger (5). In particular the same substitution $1/m\mapsto K/m^2$ for the radius is valid throughout (2) and (8), replacing $m^{-2}$ in $F_m$ by $K^2/m^4$.

Cauchy–Green on the whole disk with weight $\overline{c-b}$ gives $D_m(\lambda)=\int_{R<D}B_t\,dm$ by the same outer boundary argument as in §4. On $R<K/m^2$ push normalized area forward under each of the two maps in $c$
$$
             \xi_\pm=-\frac{V(\pm s)}{m\delta_m W(\pm s)}
$$
and add the two measures to form $\mu_m$. Its mass is $2K^2/m^4$. Thus (4) gives for the omitted integral
$$
             \mathcal E_m(\lambda)
                =\lambda\int\frac{d\mu_m(w)}{\lambda-w}.              \tag{10}
$$
This Cauchy integral is locally absolutely integrable in real $\lambda$ at fixed $m$, even with the absolute value inside. On a compact interval the integral of $|\lambda-w|^{-1}$ is bounded by a constant times $1+\log^+(1/|\Im w|)$. In the $s$ coordinate the imaginary part of either nonconstant rational function is a nonzero real polynomial divided by a bounded polynomial on the disk. The log singularity is integrable by factoring the numerator along lines in a direction with constant nonzero leading coefficient and using the one-dimensional log bound for each root. In particular $\mu_m$ gives the real line zero mass.

The imaginary part of the Cauchy transform in (10) has $L^1$ norm bounded by $\pi\|\mu_m\|$ by the Poisson kernel integral. Its real part is $\pi$ times the normalized Hilbert transform of
$$
           p(x)=\int\frac{|\Im w|}{\pi |x-w|^2}\,d\mu_m(w).
$$
Indeed first restrict to $|\Im w|\ge\eta$ and use the conjugate Poisson kernel. Pass to the limit by local absolute integrability above, $L^1$ convergence of the Poisson densities, and the Hilbert transform weak $(1,1)$ theorem. Since $\|p\|_1=\|\mu_m\|$, on any fixed compact positive interval $I$ we obtain
$$
        |\{\lambda\in I:|\mathcal E_m(\lambda)|>r\}|
                      \le C_I K^2/(m^4r),\qquad r>0 .
$$
Summability for each fixed $r$ proves the first assertion of (9).

For the second, the Cauchy transform of $\psi(u)\,du$ is bounded off the real line by the same symmetric subtraction used in [TwoSheets §4](TwoSheets.md#4-bounds-for-the-ratio). The same is true with $u\psi(u)$ in place of $\psi$. Integrating (10) against the scaled smooth density therefore costs $O_{\psi,I}(K^2/(m^4 h_m))$. This proves (9). It leaves open full pointwise convergence for every prescribed real edge without truncation.

For comparison, at the original edge step $t=0$ to $t=1$ the [signed trace](EdgeAverage.md) has an explicit average over depths. The unit step does not yield the coefficient of the large-edge law (8).
