# A shrinking band for the area and a test on the negative Mellin axis

Informal proofs, 1 January 2027. Write $dm=dA/\pi$, $P_0(c)=c$, $P_{j+1}=P_j^2+c$, $d=2^n$, $G$ for the parameter Green function, $\Phi$ for the exterior map and $\Psi$ for its inverse,
$$
           \Psi(w)=w-\tfrac12+\sum_{k\ge1}b_k w^{-k},
           \qquad a=m(M)=1-\sum_{k\ge1}k b_k^2 .
$$
The [Laplace scales](ClockMellin.md) suggest the meromorphic family
$$
    B_{F,Q}(s)=\int_{\mathbb C}F(c)\overline{Q(c)}e^{-2sG(c)}dm(c)
$$
for polynomial tests $F,Q$, initially at large real part. Write $B=B_{1,1}$.

The identity $a-B(-d)=\int_M |P_n|^2 dm+o(1)$ is the first positive diagonal entry of [Sampling (1)](Sampling.md), where the signed resolvent is written $H(z)=a-B(-z)$. Here we give a polynomial test arriving directly at the area in **one** of the moving Mellin evaluations, and a prescribed shrinking interval of coefficients to compute its limit. The earlier [two high intervals](Sampling.md#7-a-signed-area-formula-using-only-two-high-intervals) use a fixed relative width or a sufficiently slow unspecified shrinkage. The new rule allows a prescribed width at the price of averaging, or of selecting a depth from a finite list. The limit remains to be evaluated in finite form.

## 1. Statement

Take $l=l_n<n$ with $l\to\infty$ and $n-l$ eventually divisible by every fixed positive integer. For example choose $n-l$ to be the largest factorial at most $n/2$. Set
$$
          Y_n=\frac{P_n-P_l}{c},\qquad
          A_h(F)=[w^{h-1}]F(\Psi(w))\Psi'(w).
$$
The first expression is a polynomial. The point $-d$ is regular for $B_{Y_n,Y_n}$ for all sufficiently large $n$ and
$$
              \boxed{\displaystyle
                   -4B_{Y_n,Y_n}(-d)\longrightarrow a.}              \tag{1}
$$

For an integer $1\le W\le d/2$ define
$$
    S_n(W)=4\sum_{m=1}^W
               \frac{A_{m-d}(Y_n)^2-A_{-m-d}(Y_n)^2}{m}.
$$
There is an absolute $C$ with
$$
 \boxed{\begin{aligned}
     S_n(d/2)&\to a,\\
    \sum_{n\ge2}\ \sup_{1\le W\le d/2}
         \frac{W}{d}|S_n(W)-S_n(d/2)|&\le C .                         \tag{2}
 \end{aligned}}
$$
In particular
$$
         \boxed{\displaystyle
          \frac1N\sum_{n=N}^{2N-1}
              \left| S_n(\lfloor 2^n/n\rfloor)-a\right|\to0.}        \tag{3}
$$
Thus the average of the rational numbers themselves tends to $a$. A single selection also works, for instance their lower median on the same block. Every computation uses a finite rational recurrence.

More generally take arbitrary widths $1\le W_n\le d/2$, put $\delta_n=W_n/d$ and suppose $\sum_n\delta_n=\infty$. The mean absolute error with weights $\delta_n$ tends to zero on initial segments. The same holds on any finite blocks with minimum index tending to infinity and total weight bounded below. Indeed on these blocks the contribution of the second line of (2) tends to zero even before dividing by the weight. For initial segments divide the bounded sum by the diverging weight. For (3) use $1/N\le 4\delta_n$ throughout the block for large $N$. Thus the width can also be reduced to $\lfloor 2^n/(n\log n)\rfloor$ with suitable blocks. No regularity of the rate of decay of exterior areas is assumed.

## 2. Moving the Mellin evaluation

The primitive of a polynomial $F$ composed with $\Psi$ has Laurent coefficient $A_h(F)/h$ at $h\ne0$, and $A_0(F)=0$. Positive indices are bounded by $1+\deg F$. The negative tail satisfies $\sum_{h<0}|A_h(F)|^2/|h|<\infty$ by integrating $|F(\Psi)\Psi'|^2$ over $1<|w|<2$. Green's formula applied to the primitives inside smooth equipotentials and angular integration on the exterior give
$$
 \begin{aligned}
       \int_M F\bar Q\,dm
              &=\sum_{h\ne0}\frac{A_h(F)\overline{A_h(Q)}}h,\\
       B_{F,Q}(s)&=\int_M F\bar Q\,dm+
                      \sum_{h\ne0}\frac{A_h(F)\overline{A_h(Q)}}{s-h}.
 \end{aligned}                                                        \tag{4}
$$
Indeed in the first line the contribution at radius $R>1$ has the extra factor $R^{2h}$. The bounded domains shrink to $M$ and the sums converge absolutely as $R\downarrow1$. In the second line evaluate first in the half-plane of absolute convergence. The series gives meromorphic continuation to the plane.

On $M$ one has $|Y_n|\le16$ by $|P_j|\le2$ and the maximum principle on $|c|\le1/4$. The two orbit points converge to each other on every attracting component by the divisibility assumption. By [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) it follows that
$$
        \int_M |Y_n|^2dm\to0,\qquad
          \int_M |Z_n|^2 dm\to a/4,\qquad Z_n=P_n Y_n+1/2.           \tag{5}
$$
The quadratic recurrence will fix the term $1/2$.

Put $e=2^l$, so $e\le d/2$. The exterior germ obeys
$$
 P_n(\Psi(w))=w^d-\frac{\Psi(w)}{2w^d}+O_n(w^{2-3d}).
$$
Indeed $P_{n+1}(\Psi(w))=w^{2d}+O_n(w^{1-2d})$ by the escape Laurent expansion, and $P_n^2=P_{n+1}-c$. Expand the root with leading coefficient one. Multiplication by $Y_n(\Psi)$ gives
$$
 Z_n(\Psi(w))=w^d Y_n(\Psi(w))+O_n(w^{e-d}).
$$
Here the leading correction $-(P_n-P_l)/(2w^d)$ cancels the added half. Consequently
$$
             A_m(Z_n)=A_{m-d}(Y_n)
                      \qquad(m>1+e-d).                              \tag{6}
$$
In particular $A_{-d}(Y_n)=0$ for $n\ge2$, as required for regularity. The equality holds throughout $|m|\le d/2$ for all sufficiently large $n$ since $n-l\to\infty$.

For $F_n=Y_n,Z_n$ the degree is at most $2d-1$, and their suprema on $M$ are uniformly bounded. Thus
$$
              \sum_{h\le 2d}\frac{|A_h(F_n)|^2}{d+|h|}=o(1).         \tag{7}
$$
Indeed $|F_n(\Psi(w))|\le C|w|^{2d}$ by the maximum principle on the exterior and the boundary cluster property of $\Psi$. Integrate $|F_n(\Psi)\Psi'|^2$ over $1<|w|<\exp(1/d)$. This costs at most a constant times $m\{0<G<1/d\}=o(1)$. The weight of the $h$th coefficient is $2\int_0^{1/d}e^{2hx}dx\gtrsim 1/(d+|h|)$.

The omitted part $|m|>d/2$ of the first line of (4) at $F=Q=Z_n$ costs $o(1)$ absolutely by (7). At $F=Q=Y_n$ and $s=-d$ in the second line use $m=h+d$. The omitted part has the same bound since $d+|h|\le5|m|$ there. Thus (5)–(6) give
$$
 \int_M |Z_n|^2dm=\tfrac14 S_n(d/2)+o(1),\qquad
 B_{Y_n,Y_n}(-d)=\int_M |Y_n|^2dm-\tfrac14 S_n(d/2)+o(1).
$$
This proves (1) and the first line of (2).

## 3. Disjoint annuli

For the second line of (2) we need just
$$
   \frac{W}{d}|S_n(W)-S_n(d/2)|
           \le\frac4d\sum_{|m|\le d/2}|A_{m-d}(Y_n)|^2
           \ \lesssim\ m\{1/d<G<2/d\}.                              \tag{8}
$$
To prove the second inequality, integrate $|Y_n(\Psi)\Psi'|^2$ over $\exp(1/d)<|w|<\exp(2/d)$. The polynomial is uniformly bounded there. For $-3d/2\le h\le-d/2$ the weight of $|A_h|^2$ is now at least $2e^{-6}/d$. The Green annuli on the right are pairwise disjoint and their union is bounded. This proves (2). Integrating all the way to $G=0$ at each level would have lost the summability.


## 4. The finite arithmetic

For $d/2\le k\le 3d/2$, substitution of $w=\Phi(c)$ in the Laurent residue gives
$$
  A_{-k}(Y_n)=[c^{-1}]Y_n(c)\Phi(c)^k
           =[c^{-1}]Y_n(c) P_{n+1}(c)^{k/(2d)} .                     \tag{9}
$$
Here and below the power at infinity has leading term $c^k$. In fact the expansion used in §2 at depth $n+1$ gives
$P_{n+1}(c)^{k/(2d)}=\Phi(c)^k(1+O_n(c^{1-4d}))$.
Since $Y_n$ has degree $d-1$, the omitted error after multiplication has highest exponent at most $k-3d<-1$ for $n\ge2$.

Write $F(x)=x^{2d}P_{n+1}(1/x)$ with constant one. For $u=k/(2d)$ define $r_i=[x^i]F(x)^u$. Then
$$
       r_0=1,\qquad
       r_i=\frac1i\sum_{j=1}^i ((u+1)j-i)F_j r_{i-j}.
$$
This follows from $F(F^u)'=uF'F^u$. In (9) sum $[c^i]Y_n\,r_{k+i+1}$ over $0\le i<d$. The [rational checks](check_negative_bands.py) compare adjacent truncations of (9), the shift (6) up to its first excluded coefficient, and the leading terms of the two bands for the [orbit derivative](OrbitBand.md). They make no numerical estimate of the limiting area.
