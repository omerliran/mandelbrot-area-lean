# A single exterior target and the two branches of the quadratic step

Informal proof, 1 January 2027. Write $dm=dA/\pi$, $P_0=c$, $P_{n+1}=P_n^2+c$, $B=P_n$, $d=2^n\ge2$ and $Q=P_{n+1}$. Let $a=m(M)$, $G$ the parameter Green function and $A(h)=m\{G\le h\}$.

For any complex target $z$ with $|z|>2$ put
$$
 \begin{aligned}
   I_n(z)&=\lim_{L\to\infty}\left(
         \int_{|c|<L}\frac{|B'(c)|^2}{|Q(c)-z|}\,dm(c)-2d^2\log L\right),\\
   J_n(z)&=\int_{\mathbb C}
         \left(\frac{|B(c)|^2}{|Q(c)-z|}-1\right)
                                 \frac{dm(c)}{|c-z|^2}.
 \end{aligned}
$$
The first limit exists, and the second integral converges absolutely. We obtain the finite-depth identity
$$
           \boxed{I_n(z)=d\log4-\log|B(z)|+\tfrac14 J_n(z).}          \tag{1}
$$
For **any** targets with $R=|z|\to\infty$ and $\log R/(2d)\to h<\infty$,
$$
       \boxed{\displaystyle
           4R^2(d\log4-\log|B(z)|-I_n(z))\longrightarrow A(h).}       \tag{2}
$$
Thus $z=n$ for $n\ge3$ suffices to recover $a$. There is no average over the target angle. The choice $h=0$ still requires evaluation of the order $R^{-2}$ correction to an integral over the whole parameter plane.

## 1. A logarithmic differential

All zeros of $Q-z$ are simple. In fact the sublevel $\{|Q|\le r\}$ is connected for $r>2$ since every component contains a zero and $M$ contains all zeros. The exterior power map at an intermediate level, as in [MellinGaps §1](MellinGaps.md#1-stokes-and-the-two-boundary-sums), gives regular fibers. The first integral has the stated logarithmic divergence since its integrand is $d^2/|c|^2+O_z(|c|^{-3})$ at infinity. For the second use
$$
    \left|1-\frac{|Q(c)-c|}{|Q(c)-z|}\right|
                      \le\frac{|c-z|}{|Q(c)-z|}.                   \tag{3}
$$
This gives integrable singularities at $z$ and the distinct inverse images of $z$, and convergence at infinity.

Choose either local branch $w^2=Q(c)-z$ away from the inverse images, and away also from $z$ define
$$
      U=\frac{B'}{w},\qquad V=\frac{B}{2(c-z)w},\qquad
      F=\log\left|\frac{w+B}{w-B}\right|.
$$
Each of the three changes sign when $w$ is replaced by $-w$. Since $(w+B)(w-B)=c-z$, differentiation gives $\partial_c F=U-V$. In particular
$$
         |U|^2-|V|^2=\Re\partial_{\bar c}(F(U+V)).
$$
The boundary form on the right is single-valued, with no branch cuts to integrate along.

Integrate over $|c|<L$ omitting $|c-z|\le\epsilon$ and small disks about the inverse images of $z$. At each inverse image $B\ne0$ and $F=O(|w|)$, so the small boundary integrals there vanish. At infinity use $w/B\to1$. The contribution of the outer circle with the factor $1/(2\pi i)$ is
$$
      (d+1/2)\big(\log4+(2d-1)\log L\big)+o(1).
$$
Indeed $F=2\log|w+B|-\log|c-z|$ and $U+V=(d+1/2)/c+O(c^{-2})$. At $c=z$ choose $w(z)=B(z)$, giving the inner contribution
$$
         -\tfrac12\big(\log4+2\log|B(z)|-\log\epsilon\big)+o(1).
$$
On the other hand the integral of $|V|^2$ on the punctured region after taking the branch radii to zero is
$$
       \tfrac14 J_n(z)+\tfrac12\log(L/\epsilon)+o(1).
$$
This follows by subtracting $1/(4|c-z|^2)$ and noting that the change of center of the outer disk costs $o(1)$. The integral of $|U|^2$ is $2d^2\log L+I_n(z)+o(1)$. Comparing constants proves (1).


## 2. Uniformity in the target angle

Write $D=2d$ and $R\le e^{HD}$. Outside a fixed sufficiently large disk $|c|\le C_H$ we have
$$
        |Q(c)|\ge2(|c|/2)^D\ge2R^2 e^D (|c|/C_H)^D .
$$
Thus the integral of the absolute value in $R^2 J_n$ on this exterior is $O_H(e^{-D})$ by (3), separating the unit disk about $z$ for the integrable kernel $1/|c-z|$. Inside the fixed disk $R^2/|c-z|^2\to1$ uniformly. The quotient $|B|^2/|Q-z|$ tends to zero when $G<h$ or $c\in M$, and to one for $G>h$. This uses $|B|^2=|Q-c|$ and the escape-rate limit outside $M$.

To justify integration, the quotient is uniformly bounded except possibly where $|Q/z-1|<1/2$. In $|v-1|<3/4$ the density of $(Q/z)_*dm$ is subharmonic for $R>8$, since it is a sum of squared moduli of derivatives of analytic inverse branches. Its supremum on the smaller disk is bounded by a constant times the area of $\{1/4<|Q/z|<7/4\}$. That area tends to zero by bounded convergence, since the annulus of parameters lies in a common disk and its indicator tends to zero outside at most the positive level $G=h$ of area zero. In the smaller disk the quotient is at most $C/|v-1|$, so its integral there tends to zero. This proves (2) by bounded convergence on the remaining part.

## 3. Relation to the positive disk integral

Let $Z_n(R)$ be the integral in [MellinGaps (12)](MellinGaps.md#6-summing-the-correction-in-elementary-functions). We have
$$
       \boxed{\displaystyle
          Z_n(R)=-\frac R\pi \int_{|z|>R}
                          \frac{J_n(z)}{\sqrt{|z|^2-R^2}}\,dm(z).}   \tag{4}
$$
Here $R\ge8$ suffices. In particular after angular integration (1) replaces $J_n$ in this formula by $4(I_n(z)-d\log(4/|z|))$ in the angular mean, since all zeros of $B$ are in $M$.

The angular factor inside $Z_n$ is closely related to the Green function of the half-Laplacian in the disk, see [Bucur, §3](https://arxiv.org/pdf/1502.06468#page=26). We give a direct calculation that also treats the exterior forcing. That exterior term is generally nonzero pointwise.

Absolute Fubini in (4) with (3) holds for $D>2$. To check it, on bounded $c,z$ the two singularities $z=c$ and $z=Q(c)$ cannot coincide when $|z|\ge R$. Each is integrable also against the boundary weight, using the local inverse coordinate for $Q$ near the second. For bounded $c$ and large $z$ the integrand with the weight is $O(|z|^{-3})$. For large $|c|$ put $T=|Q(c)|\ge4|c|$. The integral in $z$ is bounded by $C_R(1+\log T)/T$. Indeed $R<|z|<2R$ costs $O_R(1/T)$. On $2R<|z|<T/2$ it suffices to integrate $C/(T|z||z-c|)$, separating $|z|\le2|c|$ by rescaling by $|c|$. On $|z|\ge T/2$ rescale by $T$ and use $|z-c|\ge|z|/2$. The resulting bound is integrable in $c$.

### The elementary disk potential

For $t>0$ and $|b|=r$ put
$$
        H_t(r)=\int_{|v|<t}\frac{dm(v)}{|v-b|\sqrt{t^2-|v|^2}}
         =\begin{cases}\pi&r\le t,\\ 2\arcsin(t/r)&r>t.\end{cases}    \tag{5}
$$
Use polar coordinates centered at $b$. The inverse distance cancels the radial Jacobian. The integral on a complete chord of the reciprocal square root is $\pi$ by the arcsine primitive. Inside the disk pair opposite rays, outside it count the angle subtended by the disk. On the circle each inward ray also gives a full chord.

### The inside calculation

Scale the target by $R$, writing $s=c/R$, $q=Q(c)/R$. At fixed $c$ the inner integral on the right in (4), with its sign and prefactor, is
$$
    T(s,q)=\frac1\pi\int_{|u|>1}
      \left(1-\frac{|q-s|}{|q-u|}\right)
                          \frac{dm(u)}{|u-s|^2\sqrt{|u|^2-1}} .
$$
For $|s|<1$ substitute $u=(y+s)/(1+\bar s y)$ followed by $v=1/\bar y$. Set $\eta=(q-s)/(1-\bar s q)$. The two terms become
$$
         T(s,q)=\frac{H_1(|s|)-H_1(1/|\eta|)}
                               {\pi\sqrt{1-|s|^2}} .
$$
Indeed the measure after the first substitution excluding $1/\pi$ is
$$
        \frac{dm(y)}{\sqrt{1-|s|^2}|1+\bar s y|\,|y|^2\sqrt{|y|^2-1}},
$$
and the ratio in the second term is $|\eta||1+\bar s y|/|\eta-y|$. Values at exceptional points can be read by continuity or omitted on null sets. Thus $T=0$ for $|q|\ge1$, and for $|q|<1$ it is exactly the integrand of $Z_n(R)$ by (5).

### The outside calculation

If $|s|>1$ then also $|q|>1$. Put $b=1/\bar s$, $a'=1/\bar q$ and $\rho=|(a'-b)/(1-\bar b a')|$. Invert $u$ first, using $y=1/\bar u$, then substitute $y=(v+b)/(1+\bar b v)$. The first substitution gives
$$
   \frac{|b|^2}\pi\int_{|y|<1}
        \left(\frac1{|y|}-\frac{|a'-b|}{|b||y-a'|}\right)
                 \frac{dm(y)}{|y-b|^2\sqrt{1-|y|^2}}.
$$
After the second substitution this becomes
$$
    T(s,q)=\frac{|b|}{\pi\sqrt{1-|b|^2}}
      \int_{|v|<1}\left(\frac{|b|}{|v+b|}-\frac{\rho}{|v-\beta|}\right)
                    \frac{dm(v)}{|v|^2\sqrt{1-|v|^2}},
              \qquad \beta=\frac{a'-b}{1-\bar b a'} .
$$
The difference is $O(|v|)$ at zero and both marked points are nonzero. For $0<r<1$ the weight splits as
$$
     \frac1{r^2\sqrt{1-r^2}}=\frac1{\sqrt{1-r^2}}
                         +\int_r^1\frac{dt}{t^2\sqrt{t^2-r^2}} .
$$
Apply (5) after this split, keeping both terms together for Fubini. For $0<\epsilon<x<1$,
$$
    xH_1(x)+\int_\epsilon^1 xH_t(x)\frac{dt}{t^2}
                       =\pi+2\int_{\epsilon/x}^1\frac{\arcsin v}{v^2}dv .
$$
Thus subtracting at $x=|b|,\rho$ and letting $\epsilon\downarrow0$ gives $2\log(|b|/\rho)$. Consequently
$$
      T(s,q)=\frac{2}{\pi\sqrt{|s|^2-1}}
                          \log\left|\frac{q-1/\bar s}{q-s}\right|.
$$

On $|c|=r>R$, the logarithm is
$$
     \log\left|\frac{Q(c)-(R^2/r^2)c}{Q(c)-c}\right|.
$$
Its angular mean is zero because the ratio is holomorphic and nonvanishing in the closed exterior of that circle and has value one at infinity. Indeed $|Q(c)|>|c|$ there. The whole outside integral therefore vanishes. This proves (4). The exact cancellation uses holomorphic dependence on the parameter in the exterior. It does not evaluate the inside contribution, where the two disk images are compared.


## 4. Separating angular information at a fixed radius

There is a version that uses only bounded targets as the depth grows. Fix $|\xi|=1$ and $0<r<1/2$. For $|y|\le2$ and a complex variable $v$ in $|v|<1/2$ write
$$
          L_y(v)=(1-v\bar\xi y)(1-v\xi\bar y).
$$
The analytic square root is taken to be one at zero. Define
$$
 \begin{aligned}
    C_\xi(v)&=\int_M L_c(v)^{-1}\,dm,\\
    D_{n,\xi}(v)&=\int_M
            \frac{|P_n|^2}{L_c(v)\sqrt{L_{P_{n+1}}(v)}}\,dm .
 \end{aligned}
$$
These families are locally uniformly bounded since the two orbit polynomials are bounded by two on $M$. We have
$$
          r^{-2}J_n(\xi/r)
                =-C_\xi(r)+r D_{n,\xi}(r)+o(1),                    \tag{6}
$$
uniformly in $\xi$ and on compact subintervals of $0<r<1/2$. In particular the term coming from $M$ is exactly the displayed analytic expression before any averaging of the orbit.

To prove (6), the formula on $M$ is substitution. On bounded parameter disks outside $M$, $|Q|\to\infty$. In a fixed small neighborhood of $c=\xi/r$ this is uniform since the targets stay in a compact set outside the radius-two disk, and (3) makes the corresponding integral tend to zero uniformly. In the remainder the denominator $|c-z|^2$ is bounded below. For $Q$ in a small disk about $z$, the density argument in §2 applies with the disk now separated from the closed radius-two disk. The area of its inverse image tends to zero uniformly since those parameters lie outside $M$ but inside a common bounded sublevel of $|Q|$. Outside this target disk the quotient is bounded, so bounded convergence applies. The tails at large $|c|$ are uniformly negligible by escape.

Take Cesàro means in $n$. By [exceptional nullity](swarm/exceptional/ZeroExceptional.lean), almost every $c\in M$ has a limiting attracting orbit. Its cycle average gives the pointwise mean of each integrand in $D_{n,\xi}$. Thus by dominated convergence the means of $r^{-2}J_n(\xi/r)$ converge to the restriction of
$$
              H_\xi(v)=-C_\xi(v)+v D_\xi(v),
$$
where $D_\xi$ is that cycle integral. Equivalently one can use any common subsequential limit for the analytic interior terms at $\xi,-\xi$, without exceptional nullity. The even and odd parts under simultaneous reversal then satisfy
$$
 \boxed{\displaystyle
        C_\xi(v)=-\tfrac12\big(H_\xi(v)+H_{-\xi}(-v)\big),\qquad
        vD_\xi(v)=\tfrac12\big(H_\xi(v)-H_{-\xi}(-v)\big).}           \tag{7}
$$
Here the negative argument is analytic continuation of the germ of the **limiting** function, not evaluation of the original integral at a reversed target. The identity holds because $L_y(v)$ does not change if both $\xi$ and $v$ are negated. On the area side
$$
       C_\xi(v)=\sum_{p,q\ge0} v^{p+q}\bar\xi^p\xi^q
                               \int_M c^p\bar c^qdm .
$$
All mixed area moments therefore occur, separated by degree and angular frequency. The coefficients with unequal $p,q$ alone would miss a rotationally symmetric measure. The dynamical odd part encodes additional moments of the attracting cycles, and an independent relation is needed to infer the mass from it.

## 5. Recovering even the radial part from a single angular contrast

The actual starting point supplies a way around the radial ambiguity in §4. In fact only one scalar germ containing **no diagonal moments at all** is necessary. Take
$$
       D(v)= C_1(v)-\int_{|\xi|=1} C_\xi(v)\,d\omega(\xi)
          =\sum_{j\ge1}v^j
                  \sum_{\substack{p+q=j\\p\ne q}}\int_M c^p\bar c^q dm
$$
with $\omega$ uniform probability. At real $\tau>4$ form
$$
                 Y(\tau)=\frac1\tau D(1/\sqrt\tau).
$$
Continue this germ along the upper side of the real axis. Then
$$
     \boxed{\displaystyle
       a=\frac1{16}+\lim_{\delta\downarrow0}
                  \lim_{\epsilon\downarrow0}\frac1\pi
                 \int_{1/16+\delta}^4\Im Y(t+i\epsilon)\,dt .}       \tag{8}
$$
The same jump determines the radial distribution above the disk of radius $1/4$.

To see this, define the measure $\nu=(|c|^2)_*(\mathbf1_M dm)$. It has density between zero and one by polar coordinates and is supported on $[0,4]$. Then
$$
   Y(\tau)=\int_M
       \frac{dm(c)}{(\sqrt\tau-c)(\sqrt\tau-\bar c)}
                     -\int_{[0,4]}\frac{d\nu(x)}{\tau-x}.             \tag{9}
$$
The first term continues holomorphically through each compact real interval in $(1/16,\infty)$ and is real there. Indeed all positive real parameters $c>1/4$ escape, since their real critical orbit is increasing and has no fixed point. Thus the square roots on such an interval stay a positive distance from $M$ and $\bar M$. One can continue (9) just above the entire segment needed at any fixed $\delta$. The imaginary part of the second term, including the minus sign and $1/\pi$, is the Poisson kernel of $\nu$ at height $\epsilon$. Its integral converges to $\nu([1/16+\delta,4])$ since there are no endpoint atoms. Finally the disk $|c|\le1/4$ lies in $M$ by the invariant dynamical disk of radius $1/2$, giving exactly $1/16$. This proves (8).
