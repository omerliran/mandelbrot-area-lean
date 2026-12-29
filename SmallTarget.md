# A single small target for the dynamical derivative

Informal proof, 29 December 2026. Write $f_c(z)=z^2+c$, $Z_j(c)=f_c^j(0)$ and use the derivative in the starting point
$$
 A_n(c)=(f_c^n)'(c)=2^n\prod_{j=1}^n Z_j(c).
$$
It has degree $2^n-1$. Put $dm=dA/\pi$, $a=m(M)$, $\delta_n=(n+1)^{-3}$, and take
$$
   t=\delta_n e^{-L+i\theta},\qquad L\ge1,\qquad
   V_n(L)=\{c: |A_n(c)|<\delta_n e^{-L}\}.
$$
All the roots of $A_n=t$ are simple and attracting parameters. There are exactly $\lfloor n/p\rfloor$ in each component of period $p$. For every $n\ge2$ put
$$
   S_n(t)=\sum_{A_n(b)=t}\bar b\frac{t}{A_n'(b)},
$$
where the prime on $A_n$ is now the parameter derivative. There is an absolute $C$ such that
$$
    \boxed{\displaystyle
      |S_n(t)-m(V_n(L))|\le C\sqrt{1+L}\,e^{-L}.}                    \tag{1}
$$
There is no division by the degree or time, and no averaging over phases. For example, for $t_n=(n+1)^{-4}$ we have
$$
                  a=\lim_{n\to\infty} S_n(t_n).                     \tag{2}
$$
Each of these sums is real algebraic. The error in (1) only measures the comparison with the finite sublevel area. The convergence of the latter to $a$ still needs a limit.

In fact if $L=L_n\ge L_0>0$ with $L_n=o(n)$, including a fixed positive $L$, for arbitrary phases,
$$
       \frac{t}{t-A_n(c)}\ \longrightarrow\ \mathbf1_M(c)
             \quad\text{in }L^q(dm),\qquad 1\le q<2 .                \tag{3}
$$
Below we prove the finite estimates and the limiting statements separately. We also obtain a difference of two sums of squared root moduli. The remaining problem is to evaluate the conjugated pairing in finite form.

## 1. Disks over a small target

By the [cubic estimate](Cubic.md) proved in [Lean](MandelbrotArea/CubicOrbit.lean), $|A_n(c)|\ge\delta_n$ unless $c$ has an attracting cycle of period at most $n$. Thus
$$
  W_n=\{|A_n|<\delta_n\}
$$
is contained in the attracting locus. The zeros of $A_n$ are precisely the centers of periods $p\le n$, with multiplicities $\lfloor n/p\rfloor$. Indeed $Z_j$ is monic integral, $Z_j'\equiv1\bmod 2$ and hence its roots are simple, and a point with exact critical period $p$ returns exactly at multiples of $p$. We use the usual [uniqueness of the center in each component](Cubic.md#inside-an-attracting-component).

On every connected component $W$ of $W_n$ the map $A_n/\delta_n$ is proper onto the unit disk. Properness follows from the polynomial and the boundary modulus, and the image is open and closed there. In particular $W$ contains a center and lies in its attracting component. It is simply connected by the maximum principle applied inside every Jordan curve in $W$. Hence there is one such $W$ per attracting component of period at most $n$. With $k=\lfloor n/p\rfloor$, a conformal map $g:\mathbb D\to W$ can be chosen so that
$$
                   A_n(g(z))=\delta_n z^k.                         \tag{4}
$$
Map zero to the center. The proper disk map on the left after dividing by $\delta_n$ has a single zero of order $k$. Divide by $z^k$ and apply the maximum principle to the quotient and its reciprocal, using modulus tending uniformly to one at the rim. Rotate the disk to absorb the unimodular constant. This proves the claimed root count and simplicity for every $0<|t|<\delta_n$. We never require a bound for $g'$ at the rim.

## 2. Area in logarithmic coordinates

The following argument works on any bounded simply connected domain with (4). Write $g(z)=\sum_{j\ge0}a_j z^j$. Use coordinates
$$
             z^k=e^{-v+i\varphi},\qquad v>0 .
$$
Write $\nu(v,\varphi)$ for the density of the image of area on $W$ with respect to $dv\,d\varphi/(2\pi)$. Summing over the $k$ preimages gives
$$
 \begin{aligned}
 m(W)&=\sum_{j\ge1} j |a_j|^2,\\
 \nu(v,\varphi)&=\frac{2}{k}\sum_{j=1}^k
       \left|\sum_{\substack{l\ge1\\l\equiv j\bmod k}}
                 l a_l e^{(-v+i\varphi)l/k}\right|^2 .              \tag{5}
 \end{aligned}
$$
Indeed in polar coordinates on the source disk the radial area factor is $2e^{-2v/k}dv/k$. Averaging the derivative square over rotations by the $k$th roots of unity keeps exactly the pairs with congruent indices. Cauchy–Schwarz gives, for every fixed $v_0>0$,
$$
  \nu(v,\varphi)\le 2m(W)\sup_{0<x\le1}
          \sum_{q\ge0}(x+q)e^{-2v(x+q)}
       \le C_{v_0}\frac{m(W)}{v}\qquad(v\ge v_0).                   \tag{6}
$$
The $q=0$ term is at most $1/(2ev)$ and the rest decay exponentially. This bound is independent of the mapping degree.

Set $K_t=t/(t-A_n)$. In these coordinates it equals
$$
             \frac1{1-e^{L-v+i(\varphi-\theta)}} .
$$
For $1\le q<2$, the $q$th power of the absolute difference from $\mathbf1_{v>L}$ is integrable over the whole cylinder in $(v-L,\varphi)$. It has exponential tails and at worst an inverse distance to power $q$ at the origin after shifting the angle. On $v<L/2$ the difference is $O(e^{-L/2})$ for $L\ge1$. On $v\ge L/2$ use (6). Summing over the domains $W$, of total normalized area at most four, yields
$$
         \int_{W_n}|K_t-\mathbf1_{V_n(L)}|^q\,dm \le C_q/L .
$$
On $|c|\le 2$ outside $W_n$ the kernel is $O(e^{-L})$. On $|c|>2$ we have $|A_n|\ge 4|c|^2(|c|-1)$ for $n\ge2$ by the first two factors and monotone escape. Thus
$$
         \int_{\mathbb C}|K_t-\mathbf1_{V_n(L)}|^q\,dm
                         \le C_{q,L_0}/L \quad(L\ge L_0>0),        \tag{7}
$$
using (6) with $v_0=L_0/2$ and adjusted constants for $L<1$.

## 3. The signed error

By partial fractions or the Cauchy–Green formula,
$$
                 \int_{\mathbb C} K_t\,dm
                       =\sum_{A_n(b)=t}\bar b\frac{t}{A_n'(b)}
                       =S_n(t).                                    \tag{8}
$$
In fact the boundary integral of $\bar c K_t(c)$ vanishes at infinity and the clockwise circle at $b$ contributes minus $\bar b$ times the residue $-t/A_n'(b)$. For the signed integral the complement of $W_n$ costs $O(e^{-L})$ by the preceding bounds. We compute on each $W$.

Put $r=e^{-L/k}$. For $|z|<r$ expand $K_t(g(z))-1$ in positive powers of $e^{-i\theta}(z/r)^k$. For $|z|>r$ expand $K_t(g(z))$ in negative powers with an overall minus sign. For a given integer $h\ge1$, angular integration against $|g'|^2$ and then radial integration give the two contributions
$$
 \begin{aligned}
   & e^{-ih\theta} \sum_{j\ge1}j\,a_j\bar a_{j+hk}\, r^{2j+hk},\\
   &-e^{ih\theta} \sum_{j\ge1}(j+hk)a_{j+hk}\bar a_j\,r^{hk}(1-r^{2j}).
 \end{aligned}                                                      \tag{9}
$$
The residue calculation does not require matching individual roots to points at different targets.

To justify (9), finite geometric sums on either side are dominated by twice the modulus of their respective limits, integrable against $|g'|^2$ by §2. At each fixed $h$, the integrals of the absolute values of the surviving coefficient terms sum finitely. Indeed the first sum is bounded by $e^{-hL}m(W)$ by Cauchy–Schwarz. For the second use
$$
 \sqrt{1+hk/j}(1-e^{-2jL/k})\le \sqrt{1+2hL},
$$
since $(1-e^{-x})^2\le x$ for $x>0$. Thus the second bound is $e^{-hL}\sqrt{1+2hL}\,m(W)$. This also justifies integration to the outer rim by radial exhaustion. Sum over $h$ and $W$ to get (1).

For $J(P)=\sum_{P(b)=0}|b|^2$ with multiplicities and any positive $d$ we have
$$
 \frac{J(A_n-t)-J(A_n-e^{-d}t)}{2d}
   =\frac1d\int_L^{L+d} m(V_n(v))\,dv
        +O(\sqrt{1+L}\,e^{-L}) \qquad(L\ge1).                        \tag{10}
$$
Indeed differentiation of each simple root with respect to $\log|t|$ at fixed phase gives $t/A_n'(b)$. Apply (1) along the interval. The constant is independent of $d$. In particular $d=\log 2$ gives two real rational polynomials for the positive target in (2).

## 4. Limits

At every attracting parameter the critical orbit tends to the attracting cycle. Consequently $|A_n|$ tends to zero exponentially, by grouping the product into full periods. At a center it is eventually zero. At every exterior parameter it tends to infinity. These exhaust the plane up to a null set by [the joint exceptional theorem](swarm/exceptional/ZeroExceptional.lean). Thus for $L_n\ge L_0>0$ with $L_n=o(n)$ the kernels tend to $\mathbf1_M$ almost everywhere. For fixed $1\le q<2$ choose $q<q'<2$ and use (7) at $q'$ to obtain uniform integrability of the $q$th powers on the disk of radius two. The bound on its complement is integrable there at power $q$. This proves (3), hence (2) by (8). The same reasoning with the derivative of $J$ gives convergence to $a$ in (10) for any $d=d_n>0$ with $L_n+d_n=o(n)$, even if $L_n$ stays bounded. Indeed the convergence of (8) is uniform over the tested logarithmic interval by applying (3) to any sequence of points in it.

More generally take $L_n/n\to\alpha>0$. Then (7) and (8) give
$$
   \lim_n S_n(t)=
    \sum_{U}\sum_{j\ge1} j\,|u_{U,j}|^2\,e^{-2\alpha j p_U},         \tag{11}
$$
where $U$ ranges over attracting components of period $p_U$, and $u_{U,j}$ are the Taylor coefficients of the inverse multiplier chart on $U$. This chart differs from the finite map in (4). At any noncentral attracting parameter with multiplier $\mu$, grouping factors gives $\log|A_n|/n\to(\log|\mu|)/p_U$. Thus the indicator tends to that of $|\mu|<e^{-\alpha p_U}$ off the equality curves, which have area zero. Outside the attracting locus the sublevels are empty by the cubic bound, so this case does not require exceptional nullity. Apply the disk area formula in each chart and bounded convergence for the indicators. For example, the period-one and period-two charts $w/2-w^2/4$ and $-1+w/4$ contribute together $e^{-2\alpha}/4+3 e^{-4\alpha}/16$.

The same sublevel mechanism thus gives both the weighted and unweighted area. Only the interior cutoff and its signed error have been evaluated here. The mixed sum in (2) uses complex conjugates. The evaluation of its limit in the prescribed finite grammar remains open.
