# An exact disk integral at the Gaussian doubling step

Informal proof, 1 January 2027. Write $B=P_n$, $Q=P_{n+1}=B^2+c$, $P_0=c$, $d=2^n$, $dm=dA/\pi$ and $a=m(M)$. Take $R\ge 8$ and $\Omega=\{|Q|<R\}$. The disk weight gives an exact first term and two lower order integrals,
$$
 \boxed{\begin{aligned}
    \frac{8R^2}\pi\left(
       \frac{\pi d}{2}-
          \int_\Omega\frac{|B'|^2}{\sqrt{R^2-|Q|^2}}\,dm\right)
      &=
      \int_\Omega (1-|c|^2/R^2)^{-3/2}dm\\
      &\quad-\frac{8R}\pi\int_\Omega\sum_{j\ge1}
                  \frac{\alpha_j |D_j|^2}{R^{2j}}\,dm,\\
         \alpha_j&=4^{-j}\binom{2j}j,\qquad
         D_j(c)=j\int_0^{B(c)}(z^2+c)^{j-1}dz .
 \end{aligned}}                                                     \tag{1}
$$
The second term contains exactly the polynomials in [the signed pole calculation](PointTest.md#5-a-signed-calculation-removes-half-the-factors). Here the entire identity is finite-depth. The positive sum inside the integral has an elementary integral kernel given below.

Let $W_n(R)$ denote the left side of (1). Then
$$
       \boxed{\displaystyle
            W_n(R_n)\to a\quad\text{if}\quad R_n\to\infty,\quad
                           \log R_n=o(d).}                          \tag{2}
$$
No motion of the individual points on attracting cycles is needed.

The disk integral is an Abel integral of the same measure whose Gaussian transform is the central row in [HeatSystem](HeatSystem.md). In fact with $U_n(R)=\int_{|Q|<R}|B'|^2(R^2-|Q|^2)^{-1/2}dm$ and $T_n$ as in [PointTest](PointTest.md), Tonelli gives
$$
        \int_0^\infty e^{-tv}U_n(\sqrt v)\,dv
                          =\sqrt{\pi/t}\,d\,T_n(t).
$$
The weight has one decisive property. When $B$ is differentiated, the entire leading integral in (1) becomes a residue computed from the degree alone. The correction still has the unweighted area as its first term in the limit.

## 1. Stokes and the two boundary sums

All zeros of $Q$ are in $M$ and $|Q|\le2$ on the connected set $M$. Every component of a polynomial sublevel contains a zero, and there is no bounded complementary component by the maximum principle. Thus for every level greater than two the lemniscate interior is a single simply connected domain. The exterior is uniformized by the corresponding root of $Q$, normalized at infinity. For instance the Green function there is $\log(|Q|/R)/(2d)$ by uniqueness, so a normalized Riemann map agrees in modulus with the root. One may start from an intermediate level to obtain regularity on the level $R$. Also $|c|<R/2$ on $\overline\Omega$. Indeed $|c|\ge2$ implies $|Q|\ge |c|(|c|-1)$ by escape.

Define
$$
      G_j(c)=\int_0^{B(c)}(z^2+c)^jdz,\qquad
        D_0=0,\qquad G_j'=Q^j B'+D_j .
$$
At each $j\ge0$, Green's formula gives
$$
 \int_\Omega |Q^j B'|^2dm
     =\Re\frac1{2\pi i}\int_{\partial\Omega}
                    \overline{G_j}(Q^j dB-D_j\,dc)
              +\int_\Omega |D_j|^2dm .                              \tag{3}
$$
Indeed expand $|G_j'-D_j|^2$ and use $\partial_{\bar c}(\overline{G_j}D_j)=\overline{G_j'}D_j$ for the cross term. The boundary is positively oriented.

Multiply by $\alpha_j R^{-2j}$ and sum. For $c\in\overline\Omega$,
$$
     |c+s^2 B^2|\le R(1+s^2)/2,\qquad 0\le s\le1,
$$
so $|G_j|\le C |B| R^j/(j+1)$ and $|D_j|\le C |B| R^{j-1}$ by integration on the segment. In particular the boundary series converge absolutely and uniformly, since $\alpha_j=O((1+j)^{-1/2})$. For the two nonnegative volume series use monotone convergence. The integral with the square-root singularity is finite by regularity of the boundary, hence the other series also has a finite integral.

On $\partial\Omega$ choose $\sqrt Q=B/\sqrt{1-c/Q}$, using the square root with positive real part in the denominator. The two sums are
$$
 \begin{aligned}
   S_1&=\sum_{j\ge0}\alpha_j R^{-2j}\overline{G_j}\,Q^j
                       =\frac\pi2\overline{\sqrt Q},\\
   S_2&=\sum_{j\ge1}\alpha_j R^{-2j}\overline{G_j}\,D_j
             =\frac{\pi R}{4c}
                    \left(\frac1{\sqrt{1-|c|^2/R^2}}-\sqrt{1-c/Q}\right).
 \end{aligned}                                                       \tag{4}
$$
For $S_1$ integrate $\bar B(1-Q(\bar c+s^2\bar B^2)/R^2)^{-1/2}$ for $0\le s\le1$. The radicand is $(1-s^2)(1-\bar c/\bar Q)$ and the integral of $(1-s^2)^{-1/2}$ is $\pi/2$.

For $S_2$ first fix $y=(\bar c+s^2\bar B^2)/R^2$, $0\le s<1$. The binomial series and a primitive give
$$
       \sum_{j\ge1}\alpha_j y^j D_j
         =\frac y2\int_0^B(1-y(c+z^2))^{-3/2}dz
         =\frac{yB}{2(1-yc)\sqrt{1-yQ}}.
$$
Multiply by $\bar B$ and integrate $s$. The identity $cy/(1-cy)=(1-cy)^{-1}-1$ reduces this to
$$
     \int_0^1\frac{ds}{(1-cy)\sqrt{1-s^2}}
                  =\frac{\pi}{2\sqrt{1-|c|^2/R^2}\sqrt{1-c/Q}} .
$$
Substitute $s=\sin\theta$, then $x=\tan\theta$, to integrate the reciprocal of $1-|c|^2/R^2+(1-c/Q)x^2$. Both coefficients have positive real part. This proves (4).

## 2. Taking the residues

Throughout the exterior $|c/Q|\le1/2$ by the maximum principle. Thus the first boundary form in (3) after summation is
$$
          S_1\,dB=\frac{\pi R}{2}
                     \sqrt{1-c/Q}\,\frac{B'}B\,dc.
$$
It is holomorphic there, since the zeros of $B$ are also in $M$. The coefficient at $c^{-1}$ is $\pi R d/2$. Similarly the integral of $\sqrt{1-c/Q}\,dc/c$ divided by $2\pi i$ gives one. For the remaining term of $S_2$ remove the simple pole at zero to get
$$
  \frac1{2\pi i}\int_{\partial\Omega}
             \frac{dc}{c\sqrt{1-|c|^2/R^2}}
       =1+\frac1{2R^2}\int_\Omega (1-|c|^2/R^2)^{-3/2}dm .
$$
Thus the two boundary forms together give $\pi R d/2$ minus $\pi/(8R)$ times the last area integral. Finally $\sum\alpha_j (|Q|/R)^{2j}=R/\sqrt{R^2-|Q|^2}$. Divide the summed (3) by $R$ and rearrange to obtain (1).

For a version of (1) with no infinite sums in the integrands, put $z_s=c+s^2B^2$, $v_{s,t}=z_s \bar z_t/R^2$. For $c\in\Omega$,
$$
    \sum_{j\ge1} \alpha_j |D_j|^2 R^{-2j}
       =\frac{|B|^2}{2R^2}
          \int_0^1\!\!\int_0^1
            \frac{1+v_{s,t}/2}{(1-v_{s,t})^{5/2}}\,ds\,dt .           \tag{5}
$$
Indeed differentiate $x\,d(1-x)^{-1/2}/dx$ once more, using $|v_{s,t}|<1$. The result is real by symmetry.

## 3. Proof of the limit

In fact if $R\to\infty$ and $\log R/(2d)\to h\in[0,\infty)$ then
$$
                W_n(R)\to m\{G\le h\}
$$
for the parameter Green function $G$. Here $n$ tends to infinity. Assume $\log R/(2d)\le H$ throughout. The sets $\Omega$ lie in a common disk since $|Q|\ge 2(|c|/2)^{2d}$ for $|c|\ge2$. Their indicators tend almost everywhere to the indicated sublevel indicator. Indeed on $M$ we have $|Q|\le2$, off $M$ one has $\log|Q|/(2d)\to G$, and each positive level has area zero. The first integral on the right in (1) therefore gives the stated limit.

For the last integral, one has the uniform bound
$$
       R\sum_{j\ge1}\alpha_j R^{-2j}|D_j|^2
                \le C \frac{|B|^2/R}{\sqrt{1-|Q|^2/R^2}}.           \tag{6}
$$
For $|Q|\le3R/4$, use $|z_s|\le3R/4$ in $D_j$. Otherwise $|c|\le(2/3)|Q|$, giving $|z_s|\le |Q|(2+s^2)/3$ and hence $|D_j|\le C |B|\,|Q|^{j-1}$ by integrating in $s$. Sum the binomial series. Also $|B|^2\le |Q|+|c|$. On $|Q|\le\sqrt R$ the resulting bound is $O_H(R^{-1/2})$ for large $R$.

For completeness put $y=\log|Q|$ on $|Q|>2$. On $\tfrac12\log R\le y\le\log R$ its area density is $O_H(1/\log R)$. Indeed write $Y$ for the normalized inverse in [PointTest](PointTest.md), $Q(Y(w))=w^{2d}$. If $b_j=[w^{-j}]Y(w)$, angular integration gives
$$
           \frac1d\left(e^{y/d}+
                       \sum_{j\ge1} j^2|b_j|^2 e^{-jy/d}\right).
$$
The first term including the prefactor is $O_H(1/d)$. The remaining part decreases and has bounded integral from $(\log R)/4$ to $\log R$ for large $R$ by the common disk bound. This gives the claimed density bound. Thus (6) costs at most
$$
       \frac{C_H}{\log R}
       \int_{-\infty}^0 \frac{e^s}{\sqrt{1-e^{2s}}}\,ds
         =O_H(1/\log R)
$$
on the outer part, using $|B|^2\le C_H |Q|$ there. This proves (2). In particular the signed error in replacing $W_n(R)$ by $m(\Omega)$ is $O_H(1/\log R)$. This bound concerns the replacement at the same depth and does not furnish a rate for $m(\Omega)\to a$.

## 4. Two consecutive depths at one ordinary Gaussian temperature

There is a direct rule with **two real samples**, no disk integral or temperature derivatives. We use two depths, outside the scope of the single-depth bound in [PointTest §7](PointTest.md#7-sample-counts-under-control-of-selected-terms). Put
$$
 \begin{aligned}
 S_n(t)&=\int |P_n'|^2 e^{-t|P_{n+1}|^2}dm=d T_n(t),\\
 E_n(t)&=S_n(t)-2S_{n-1}(t),\qquad L=\log(1/t).
 \end{aligned}
$$
Then
$$
   \boxed{\displaystyle \frac{8 E_n(t_n)}{\sqrt{\pi t_n}\,L_n}\to a
       \qquad(t_n\to0^+,\quad L_n=o(d)).}                            \tag{7}
$$
For example one can take $t_n=1/n$. There is no need for $dt_n$ to be small.

Write $A(h)=m\{G\le h\}$, with $A(0)=a$. The following stronger formula has an **absolute** error tending to zero. If $t=t_n\to0^+$ and $L/(4d)\to h\in[0,\infty)$ then
$$
 \boxed{\displaystyle
   \frac{8 E_n(t)}{\sqrt{\pi t}}
     =\int_L^{2L} A\left(\frac{s}{4d}\right)ds
         +\kappa\big(A(h)-2A(2h)\big)+o(1),
       \quad \kappa=2+\gamma+2\log2 .}                              \tag{8}
$$
Here $\gamma$ denotes Euler's constant. For $h>0$ the limit in (7) becomes $h^{-1}\int_h^{2h}A(v)dv$. At $h=0$, right continuity of $A$ proves (7). One must not replace the integral in (8) by $L a$ at the precision of the absolute error merely by continuity. Matching $(n,t)$ to $(n+1,t^2)$ doubles the entire integral. Consequently
$$
   \frac8{\sqrt\pi}\left(\frac{E_{n+1}(t^2)}t
                            -\frac{2E_n(t)}{\sqrt t}\right)
                         \to\kappa(2A(2h)-A(h)).                     \tag{9}
$$

### Fiber identity

Use $\Delta=\partial\bar\partial$ with normalized area and $F_t(z)=e^{-t|z|^2}$. Integrating by parts and changing variables gives
$$
     S_n(t)=\int \Delta F_t(z)\sum_{Q(x)=z}|z-x|\,dm(z).
$$
Indeed $|B'|^2=\Delta |B|^2$ and $|B(x)|^2=|z-x|$ on the fiber. The sums are over roots with multiplicities. Subtract twice the preceding identity. The roots of $Q(c)-z$ and two copies of the roots of $B(c)-z$ occur with opposite signs, so the count at infinity cancels. More precisely
$$
    E_n(t)=\frac14\int\!\!\int \frac{\Delta F_t(z)}{|z-c|}
            \log\left|\frac{Q(c)-z}{(B(c)-z)^2}\right|^2 dm(c)dm(z).
                                                                        \tag{10}
$$
In the $c$ variable the normalized distributional Laplacian of the logarithm is the signed sum of point masses just described. Transfer it to $|z-c|$, whose Laplacian is $1/(4|z-c|)$. For fixed $z$ and $d\ge2$ the logarithm decays as $O_z(|c|^{-d})$ by $Q=B^2+c$, sufficient with smooth cutoffs at infinity. One may replace $|z-c|$ by $\sqrt{|z-c|^2+\epsilon^2}$ first, using domination of the Laplacians by $C/|z-c|$. The local logarithmic singularities against this last kernel are integrable. The bounds below also justify absolute integrability against $|\Delta F_t|$.

### Removing the logarithmic term

Write $\delta=\sqrt t$, $q(s)=(s-1)e^{-s}$. With $z=w/\delta$, the weight in (10) becomes $\delta q(|w|^2)/|w-\delta c|$ against $dm(w)$, besides $1/4$. Put
$$
 \begin{aligned}
 K(b)&=\int \frac{q(|w|^2)}{|w-b|}dm(w),\\
 J(b,v)&=\int \frac{q(|w|^2)}{|w-b|}
                     \left(\log|w-v|^2-2\log^+|v|\right)dm(w).
 \end{aligned}
$$
The function $K$ is smooth with bounded first derivatives by translation onto the Gaussian factor. The integral for $J$ is uniformly bounded also with absolute values inside. Indeed the parenthesis is bounded in absolute value by $C+2\log^+|w|+2\log^-|w-v|$. Use Hölder with an exponent strictly between one and two for the inverse distance on its unit disk, and any finite power of the local logarithm. This also gives continuity by truncation. As $|v|\to\infty$ the same absolute integral is $O(1/|v|)$ uniformly in $b$, by using $C|w|/|v|$ on $|w|\le |v|/2$ and retaining half the Gaussian on the remainder. Finally
$$
             K(0)=-\sqrt\pi/2,\qquad J(0,0)=\sqrt\pi\,\kappa/2
$$
by taking the value and derivative of $(s-1)\Gamma(s)$ at $s=1/2$.

For $P=Q$ or $B$, write $p=\deg P$ and put
$$
          C_P=L+2\log^+|\delta P|-2pG.
$$
The Green terms cancel in $C_Q-2C_B$. After integration in $w$ we thus need the difference of the following quantities, with coefficients one and minus two,
$$
      \frac{2}{\sqrt\pi}\int
            \left[ K(\delta c) C_P + J(\delta c,\delta P)\right]dm(c).
$$
Their combination equals $8 E_n(t)/\sqrt{\pi t}$. On any fixed bounded region
$$
                  C_P=(L-2pG)_++O(1)
$$
by the uniform boundedness there of $\log^+|P|-pG$, obtained by telescoping $\log^+|z^2+c|-2\log^+|z|$. In fact the bounded error tends to zero almost everywhere. If $G<\lim L/(2p)$ or $c\in M$ then $\delta P\to0$ and the positive part is eventually exact. If $G>\lim L/(2p)$ then $|\delta P|\to\infty$, and $\log |P|-pG\to0$ by escape. Only positive equipotentials of area zero have been omitted.

The variation of $K$ on this region costs $O(\delta(L+1))=o(1)$. For large enough $r_0$ and $|c|\ge2r_0$, both polynomials satisfy $|\delta P|\ge 2(|c|/r_0)^p$ along the sequence and $C_P=O(|c|/|P|^2)$ by telescoping the escape corrections. Thus the bounds for $J$ and $K$ give integrable tails with integrals tending to zero. These estimates also justify the absolute version of (10) for the logarithmic difference, since the Green terms cancel before taking absolute values.

We obtain for each of the two quantities
$$
            -\int(L-2pG)_+dm+\kappa A(\lim L/(2p))+o(1).
$$
Subtract twice the expression for $B$ from that for $Q$. The two positive-part integrals combine to give
$$
       \int\left((2L-4dG)_+-(L-4dG)_+\right)dm
                      =\int_L^{2L} A(s/(4d))ds.
$$
This proves (8) and its consequences.

## 5. Scope

In (1) the exact degree term is elementary. The next boundary residue still involves the whole of $\Omega$. In (10) the leading terms in the two fiber traces cancel. What survives in (8) is still the measure of a Green sublevel. Thus neither cancellation evaluates the scalar without further input.

For example keep only the last two quadratic steps, replacing $P_{n-1}$ by $c^{d/2}$, then using $B=P_{n-1}^2+c$ and $Q=B^2+c$ afresh. Formula (10) is unchanged as an identity. In its logarithmic estimate $\log^+|P|-p\log^+|c|$ stays bounded on bounded sets, tends to zero off the closed unit disk, and the iterates stay bounded on that disk. The same proof of (7) now gives one. Hence the last two steps alone do not enforce the missing normalization. An argument determining $a$ would have to use more of the orbit than those two steps.

## 6. Summing the correction in elementary functions

The sum in (1) has a closed form at each point of the parameter plane. With
$$
       q=Q/R,\quad s=c/R,\quad
       \eta=\frac{q-s}{1-\bar s q},\quad x=|\eta|,\quad
       \Delta_s=1-|s|^2
$$
one has $0\le x<1$ on $\Omega$ and
$$
 \boxed{\displaystyle
  \frac{8R}\pi\sum_{j\ge1}\frac{\alpha_j |D_j|^2}{R^{2j}}
   =\frac{2}{\pi\Delta_s^{3/2}}\left(
        \arcsin x+\frac{x(1+2\Re(\bar s\eta)+|s|^2)}
                            {\sqrt{1-x^2}}\right).}                 \tag{11}
$$
The resulting positive primitive is
$$
       Z_n(R)=\frac2\pi\int_{\Omega}
                   \frac{\arccos x}{\sqrt{1-|c|^2/R^2}}\,dm(c).
$$
In particular
$$
       \boxed{\displaystyle
       W_n(R)=(1-R\partial_R)Z_n(R),\qquad
         Z_n(R_n)\to a \quad(R_n\to\infty,\ \log R_n=o(d)).}          \tag{12}
$$

### Calculation by a disk automorphism

Consider analytic functions $f$ on the disk with monomials $v^j$. Put
$$
        \mathcal T f=\int_0^{B/\sqrt R} f'(s+y^2)\,dy .
$$
For $f(v)=v^j$ this equals $R^{1/2-j} D_j$. We need the squared sum $\sum_j\alpha_j|\mathcal T(v^j)|^2$, which is the application of $\mathcal T$ and its conjugate to the two variables of $(1-v\bar w)^{-1/2}$. All paths stay on compact subsets of the unit disk in the arguments of the series. Differentiations and integrations are therefore legitimate pointwise.

Make the change
$$
       v=\frac{s+u}{1+\bar s u},\qquad w=\frac{s+z}{1+\bar s z}.
$$
Then
$$
 (1-v\bar w)^{-1/2}
     =\frac{\sqrt{1+\bar s u}\sqrt{1+s\bar z}}{\sqrt{\Delta_s}}
                       \sum_{j\ge0}\alpha_j u^j\bar z^j .
$$
Use the analytic roots taking value one when their second term vanishes. Under the change in the first variable, $v=s+y^2$ gives $y^2=\Delta_s u/(1+\bar s u)$, with $u$ going from zero to $\eta$. Thus $f'(v)dy=df(v)/(2y)$, and each first factor $\sqrt{1+\bar s u}\,u^j$ contributes
$$
 \frac1{2\sqrt{\Delta_s}}\int_0^\eta
         u^{-1/2}\left(j u^{j-1}+\bar s(j+1/2)u^j\right)du
   =\frac{\eta^{j-1/2}}{2\sqrt{\Delta_s}}
                 \left(\frac{2j}{2j-1}+\bar s\eta\right).
$$
The choice of square root is dictated by $y$ and cancels after taking squared moduli. At $\eta=0$ use continuity. This reduces (11) to summing
$$
           \sum_{j\ge0}\alpha_j x^{2j-1}
                      \left|\frac{2j}{2j-1}+\bar s\eta\right|^2 .
$$
The sum with the absolute square replaced by $1$ is $1/(x\sqrt{1-x^2})$. With $2j/(2j-1)$ it is $x/\sqrt{1-x^2}$ by the ratio of consecutive $\alpha_j$. With its square it is $x/\sqrt{1-x^2}+\arcsin x$ by integrating the binomial series. This proves (11).

### A radial primitive

At fixed $c$ where $x\ne0$ we have
$$
     -R\partial_R\log x
       =\frac{1-|s q|^2}{|1-\bar s q|^2}
       =\frac{1+2\Re(\bar s\eta)+|s|^2}{\Delta_s}.
$$
Indeed $x=R|Q-c|/|R^2-\bar c Q|$. Also $(1-R\partial_R)\Delta_s^{-1/2}=\Delta_s^{-3/2}$. Thus (1) and (11) give the derivative formula (12) pointwise inside the integral. The boundary value of $\arccos x$ is zero. To justify differentiating, extend the integrand by zero outside the domain. On compact intervals of $R>2$ use regular level coordinates in a collar of $|Q|=R$ and
$$
          1-x^2=\Delta_s(1-|q|^2)/|1-\bar s q|^2.
$$
The integrand vanishes at the boundary at least as a square root. Its derivative is locally bounded by a constant times $(R-|Q|)^{-1/2}$ on the inner side. The integrals of these derivatives over a collar of width $\epsilon$ cost $O(\sqrt\epsilon)$ locally uniformly in $R$, so differentiation follows by integration in $R$ and continuity of the derivative integral. At $Q=c$ the formula extends directly since $x=0$ for every admissible $R$.

Finally the integrand of $Z_n$ tends to one on $M$ and vanishes eventually off $M$ for the stated sequences. The common disk bound and $|c|/R\le1/2$ give domination. This proves (12). The elementary sum removes the internal series from (1). It leaves a spatial integral whose support still tends to the parameter set itself.
