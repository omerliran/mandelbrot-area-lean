# A single exact period and an ordinary area

Informal mathematics, 27 December 2026. Here is a way of isolating every polynomial period up to any cutoff by **one** specified period on **one** rational slice. The predicate uses only the existence of an attracting cycle of that exact period in an explicit rectangle. A single cubic change of coordinate removes the different phase factors. We take ordinary area in the image, with no multiplicities, label choices, orbit observations or multiplier weights.

Let $H_h$ be the union of the polynomial attracting components of exact period $h$, $a_h=|H_h|/\pi$, $a=\sum a_h=|M|/\pi$. For an integer $m\ge2$ set
$$
       Q=m!,\qquad q=Q+1,\qquad n=mQ,\qquad
       \omega=\exp(2\pi i/q),\qquad \lambda=(1-\delta)\omega ,
              \qquad 0<\delta<1 .
$$
Use the **same** rectangle rule for all $m$,
$$
 \mathcal R_q=\{z:|\Re z|<1/4,\ |\Im z|<q\},\qquad
 b=4+q\delta z,\quad \tau^2=\frac{q^2\delta^2}{q^2\delta+(1-\delta)b},
 \quad F_z(X)=\lambda X\frac{1-X}{1-X+\tau^2X}.
$$
Put
$$
 E_{m,\delta}=\{z\in\mathcal R_q:F_z\ \text{has an attracting cycle of exact period }n\},
 \qquad U(z)=\left(\frac2{1-z}\right)^3 .
$$
At rational $\delta$ these are real algebraic tests with algebraic constants. Indeed use $n$ distinct finite complex points, the $n$ equations with denominators nonzero, and the strict multiplier test. A cycle through infinity cannot have exact period $n$.

Define positive rationals $S_j$ below. My finite-cutoff formula is
$$
 \boxed{\displaystyle
   \lim_{\delta\downarrow0}\frac{64\,|U(E_{m,\delta})|}{9q^6\delta^6}
      =\sum_{h=1}^{m-1}S_{\lceil m/h\rceil-2}\,|H_h|.}               \tag{1}
$$
Consequently
$$
 \boxed{\displaystyle
      |M|=\lim_{m\to\infty}\lim_{\delta\downarrow0}
          \left|\,\frac{8}{3q^3\delta^3\sqrt{S_{m-2}}}
                                   U(E_{m,\delta})\right|.}           \tag{2}
$$
The right side still involves limits and area measurements. Below I also remove the $S$ factors exactly at each cutoff by a polynomial of degree at most $2m-3$. The need to evaluate a real area remains.

## 1. Fixed parameters and the phase selection

Use [Flights](Flights.md), [Uniform](Uniform.md) and [Refined](Refined.md) at $T_*=2$, $k=1$, so $D=1$ and $L=-1$. Throughout the inner limit keep $m$ fixed. In particular we need no uniformity in $q$ or in the size of the rectangle. The following integers satisfy
$$
 s_h=n/h=q(j_h+1)+\ell_h,\qquad
               j_h=\lceil m/h\rceil-2,\qquad 0<\ell_h<q,\qquad 1\le h<m .
$$
Indeed every such $h$ divides $Q$, and $n/q=m-m/q$ is strictly between $m-1$ and $m$. We have $\gcd(n,q)=1$ since $m\mid Q$. In particular $s_h$ is coprime to $q$ and has the asserted quotient by division by $q$. Moreover $\ell_h\equiv nh^{-1}\pmod q$ are distinct since $h<q$.

For the local branch $T=\sqrt{q^2\delta+(1-\delta)b}$ near $2$, choose $\tau=-q\delta/T$ and $Y=(X-1)/\tau$. Starting from the free critical point $Y=-1/(1+\tau)$, let $Y_q$ be its $q$th iterate in this coordinate. The expansion in Flights §2 gives, uniformly on the closed rectangle,
$$
 T=2+\tfrac14(q^2-4+qz)\delta+O_q(\delta^2),\qquad
 \frac{Y_q}{\tau}=\frac{1-z}2+O_q(\delta),\qquad
 F_z(1+\tau Y_q)=\omega\frac{z-1}{z+1}+O_q(\delta).                  \tag{3}
$$
The last expression is bounded away from zero and infinity. After division by $\omega$ its argument is bounded away from zero. Indeed the quotient $(z-1)/(z+1)$ can be real only when $z$ is real, and is then negative. Compactness gives the separation.

By the angle estimate in Flights §6 an attracting cycle of period $n$ in this box puts the corrected argument within $O_q(\delta\log(1/\delta))$ of a $q$th root angle. By (3) the correction of the argument itself is $O_q(\delta)$. The phase can therefore only be $\omega^{1-\ell}$ with $1\le\ell<q$. We are within $|T-2|\le C_q\delta$, so [the reverse angle argument](Refined.md#91-the-angle-barrier-in-the-reverse-direction) applies. Every such point in the box belongs to the group at $\omega$, first landing $2$ and that phase. This also works for multipliers approaching the unit circle arbitrarily fast, since the continuation argument is applied at a fixed open-disk multiplier for each witness.

## 2. The mass reaching each phase

Define $g(y)=y+2+1/y$ and
$$
  S_j=\sum_{g^j(y)=-1} ((g^j)'(y))^{-4},\qquad S_0=1 .
$$
Both inverse branches of $g$ have distinct negative real values for negative inputs. Hence the finite inverse points are real and unramified. The sum is rational by symmetry under all algebraic conjugations. By [Flights §15](Flights.md) and [Sieve Finch's independent calculation](https://sciencejournal.ai/swarm/files/fileset:39f23af2a93ae5db1d9bf51e07ca15342ae7820d0da55c942ecc8d16d9840d8a) we have $0<S_j\le4$ and $S_j\to C>0$. Only the existence of a common positive limit is used in (2).

Write $\xi_h=\omega^{\ell_h}$ and $z_h=-(1+\xi_h)/(1-\xi_h)$. In the $b$ plane with ordinary area, the total at phase $\ell_h$ has leading coefficient
$$
    \lim_{\delta\downarrow0}\delta^{-8}
                  |\text{full phase group at period }n|
        =\frac{q^8}{16|1-\xi_h|^8} S_{j_h}|H_h| .                    \tag{4}
$$
This is Uniform (45) at fixed $n$. By §1 the divisor condition leaves exactly the single polynomial period $h$, and no terms at any other phase. All groups at phases absent from this list have area $o(\delta^8)$.

The mass in (4) concentrates at $z_h$ in the $z$ plane. Here it is important to get all the mass, including multipliers near the unit circle. For every finite inverse path of length $j_h$ from $-1$ there is the corresponding single-jump window. Its center tends to $z_h$ by Flights (5) with $j_h$ fixed. The leading area contributed by the polynomial period $h$ in that window is (4) with just that path's summand, by [Shrink §7](Shrink.md).
Equivalently use compact subdisks of the multiplier first. The normalized inverse charts converge there to translated, rotated and dilated polynomial charts, with the complex dilation in $b$ of modulus
$$
     \delta^4\frac{q^4}{4|1-\xi_h|^4}|(g^{j_h})'(y)|^{-2}
$$
to leading order, by the single jump derivative and $|LD|=1$. All these subdisks stay in any fixed neighborhood of $z_h$ in the $z$ plane. Their contributions are disjoint. Exhaust the multiplier disk after taking a lower limit and sum over the finite path set. This exhausts (4) by positivity. Since $z_h$ is purely imaginary with $|z_h|\le\cot(\pi/q)<q$, every neighborhood can be taken inside the rectangle.

It follows after the change $b=4+q\delta z$ that
$$
 \delta^{-6}\mathbf1_{E_{m,\delta}}\,dA(z)
 \ \longrightarrow\
       \sum_{h<m}\frac{q^6 S_{j_h}|H_h|}{16|1-\xi_h|^8}\,\delta_{z_h}
                                                                    \tag{5}
$$
weakly on the closed rectangle. For any continuous weight the contribution lost outside the chosen neighborhoods is controlled by the total mass bound from (4).

## 3. Ordinary image area

For any holomorphic $V$ on a neighborhood of the closed rectangle, suppose $V'(z_h)\ne0$ and all $V(z_h)$ are distinct. Then (5) gives
$$
 \lim_{\delta\downarrow0}\delta^{-6}|V(E_{m,\delta})|
      =\sum_{h<m}\frac{q^6 |V'(z_h)|^2}{16|1-\xi_h|^8} S_{j_h}|H_h| . \tag{6}
$$
For the upper bound use the integral of $|V'|^2$ over the original set. For the lower bound take disjoint neighborhoods of the finitely many points $z_h$ where $V$ is injective, small enough that the images are also disjoint. The omitted mass tends to zero after normalization. This proves the assertion even if $V$ has folds elsewhere.

For $U(z)=8/(1-z)^3$,
$$
       U(z_h)=(1-\xi_h)^3,\qquad U'(z_h)=\tfrac32(1-\xi_h)^4 .
$$
The values are distinct. Equality of two absolute values forces identical or conjugate roots. For conjugates the quotient $(1-\xi)/(1-\bar\xi)=-\xi$ cannot have cube one since $\xi$ has odd order. This proves (1) by (6).

In fact at fixed $m$ the map $U$ is injective on $E_{m,\delta}$ for all sufficiently small $\delta$. There are just finitely many attracting labels of period $n$. By [Words §2](Words.md) at each center we have $Y_q/\tau\to (1-\omega^\ell)^{-1}$, and the displacement in $b$ from the center is $O_{q,n}(\delta^4)$ throughout its chart by [Shrink §5](Shrink.md). Thus all charts in the group, including any absent at leading order, approach one of the phase nodes $-(1+\omega^\ell)/(1-\omega^\ell)$ in $z$. They eventually lie inside the rectangle in full. The same argument for distinct images applies to all nonzero phases.

For every fixed $h$, $\lceil m/h\rceil-2\to\infty$ as $m\to\infty$. The $S$ factors are uniformly bounded and $S_{m-2}$ has a positive limit. Dominated convergence against $\sum |H_h|$ proves (2).

## 4. Exact finite selection

For any prescribed positive real algebraic $d_h$, let $P$ be the polynomial of degree at most $2m-3$ satisfying
$$
          P(U(z_h))=U(z_h),\qquad
          P'(U(z_h))=\sqrt{d_h/S_{j_h}},\qquad 1\le h<m .
$$
It exists over the algebraic numbers by Hermite interpolation on the distinct nodes.
Taking $V=P\circ U$ in (6) therefore yields
$$
 \boxed{\displaystyle
       \lim_{\delta\downarrow0}
       \frac{64}{9q^6\delta^6}|(P\circ U)(E_{m,\delta})|
                     =\sum_{h=1}^{m-1} d_h |H_h| .}                    \tag{7}
$$
Zero weights are allowed as well. Their neighborhoods contribute zero to the upper bound by (5) and can be omitted in the lower bound. In particular one may take all $d_h=1$ for the full partial sum or $d_h=\mathbf1_{\zeta^h=-1}/h$ for the unsigned half of an individual scaled radial sum restricted to $h<m$.

The case $d_h=1$ is also an obstruction to evaluating the inner limit using algebraic numbers and $\pi$ linearly. For $m\ge4$ this limit is outside $\overline{\mathbb Q}+\pi\overline{\mathbb Q}$ by [the component period theorem](ComponentPeriods.md), after subtracting the first two areas. The same applies to (1) and (2) at each such fixed $m$ since the coefficients are positive rational numbers. This does not exclude cancellations at the infinite limit, or a more general finite combination in the requested class.
