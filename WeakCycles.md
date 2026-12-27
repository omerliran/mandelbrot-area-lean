# Simultaneous control of weak repelling cycles

This is an informal consequence of the [uniform multiplier sheets](MultiplierSheets.md). At a center $a_H$ of a hyperbolic component $H$, count each finite repelling orbit $X$ once, with multiplier $\lambda_X$ at its **least** period. For some absolute $\epsilon,\nu>0$,
$$
       W(a_H)=\sum_{X:\,1<|\lambda_X|<1+\epsilon}
                      \log\frac{2\epsilon}{|\lambda_X|-1},
       \qquad
       \boxed{\displaystyle \sum_H |H|\exp(\nu W(a_H))<\infty .}     \tag{1}
$$
The sum inside the exponential goes over *all periods*. In [CascadeTime](CascadeTime.md) this permits the use of a separate multiplier bound at each of many levels because their relevant periodic orbits are distinct.

## 1. Disks at all boundary scales

Use $\psi_U$ for the inverse multiplier chart with center $a_U$ and conformal radius $s_U=|\psi_U'(0)|$. We recall the needed consequences of [the sheet theorem](MultiplierSheets.md). There is a common $R>1$ on which the analytic charts have $|\psi_U(w)-a_U|\le C s_U$. We can decrease $R$ at any step while keeping it above one. Away from $w=1$ each is a sheet of the marked equations, and the converse gives a sheet through every exact marked solution at $1<|w|<R$. The center gap excludes a competing repelling cycle of the same least period in this collar at $a_U$.

On $|w|\le1$,
$$
                        |\psi_U'(w)|\asymp s_U |1-w|^{e_U},
                                \qquad e_U=0\ \text{or}\ 1.        \tag{2}
$$
Indeed, the derivative cannot vanish away from 1. A vanishing derivative would force zero derivative of the marked periodic point by differentiating its fixed point equation with multiplier $w\ne1$, contradicting the multiplier equation. At 1 the order of the map is at most two by interior univalence. A local order $k\ge3$ in analytic coordinates gives two preimages in an interior sector of angle strictly between $2\pi/k$ and $\pi$. Now normalize the charts by subtracting the center and dividing by the derivative at zero. Divide their derivatives by $(1-w)^{e_U}$ with the actual zero order. Cauchy bounds on a smaller disk and the maximum principle give a bounded normal family there. All members are zero free and equal to one at zero, so Hurwitz gives the uniform lower bound too.

The continuous extension sends the unit circle onto $\partial U$ by compactness and the interior inverse. For $u=\psi_U(v)$, $|v|=1$, and $0<r\le s_U$, choose $0<t\le1/2$ so
$$
                    s_U t (|1-v|+t)^{e_U}=c_0 r .
$$
For $c_0$ small, radial integration of (2) puts $\psi_U((1-t)v)$ within $r/2$ of $u$. Since $|1-(1-t)v|\asymp |1-v|+t$, quarter at $(1-t)v$ gives an open disk of radius $c r$ inside $U\cap B(u,r)$ with $c>0$ absolute, also at cusps.

## 2. The sum of logarithmic distances

Write $d_U(x)=\operatorname{dist}(x,\partial U)$. For each fixed $C_0>0$, the function
$$
                        F(x)=\sum_U\log^+\frac{C_0s_U}{d_U(x)}
$$
satisfies $\int_{|x|\le3} e^{bF(x)}\,dA(x)<\infty$ for some $b=b(C_0)>0$.

For each $U$ take all dyadic radii $d_U(x)\le r\le 2 C_0 s_U$. Their number times $\log 2$ bounds the corresponding term from above. The disk $B(x,2r)$ contains a boundary point and a disk of radius $\gtrsim_{C_0} r$ in $U$ by §1 with radius $\min(r,s_U)$. Thus only boundedly many components contribute at each scale.

Use nine nested systems of squares. At side length $2^j$, shift by $(-1)^j 2^j b$ with each coordinate of $b$ chosen from $0,1/3,2/3$. Nesting follows since consecutive shifts differ by a lattice vector of the smaller grid. For some system $B(x,2r)$ lies in one square of side $16r$, as the projected intervals of length $4r$ are shorter than the separation $16r/3$ of the grid boundaries. Ignore the null set of grid lines.

Call a square interior if contained in a single component. The chosen square is not interior because it contains a boundary point. Yet one descendant at a fixed depth $k=k(C_0)$ is interior by the disk just found. Mark all squares with these two properties. Their possible side lengths for the above contributions are bounded above, so start at finitely many top squares in each grid. In each residue of the generation modulo $k$, the area seeing at least $l$ marked squares is bounded by $C(1-4^{-k})^{l-1}$. Indeed take disjoint maximal first hits. From each one an interior descendant of relative area $4^{-k}$ is unavailable for any later hit in that residue. Repeat on the remaining descendants. A finite union over grids and residues gives an exponential tail for $F$.

For $x\in B(a_H,s_H/8)$ and $U\ne H$ we have $d_U(a_H)\ge s_H/4$ by disjointness and quarter. Thus $d_U(x)\le(3/2)d_U(a_H)$. Apply the integral bound with $3C_0/2$ on these disjoint disks. Since $|H|\asymp s_H^2$,
$$
           \sum_H |H|\exp\left(b'\sum_{U\ne H}
                       \log^+\frac{C_0s_U}{d_U(a_H)}\right)<\infty . \tag{3}
$$

## 3. From a multiplier to a boundary

Choose $\epsilon>0$ with $1+\epsilon<R$. At $a_H$ take an orbit as in (1). Continue the marking of this orbit in the multiplier variable to the attracting disk, avoiding 1. By the sheet theorem this gives a component $U$ of its least period and the chart germ $\psi_U$ with $\psi_U(\lambda_X)=a_H$. The center gap ensures $U\ne H$. The projection of each continued marking equals its chart along the entire path by analytic uniqueness, even if continuation around 1 permutes markings. A given pair $(U,\lambda_X)$ can occur for only one orbit, since the markings continue along one common path to the unique attracting cycle and then back by uniqueness up to cyclic shift.

The number of possible $\lambda_X$ per $U$ at this parameter is uniformly bounded. Otherwise normalize the maps as in §1 and pass to limits of the maps and the normalized target values, which are bounded whenever hit. The limit map has derivative one at zero, so the argument principle on an intermediate circle avoiding the limiting target gives a contradiction. Finally Cauchy and radial integration give $d_U(a_H)\le C s_U (|\lambda_X|-1)$. Use (3) with $C_0\ge2C\epsilon$ and reduce the exponent by the valence bound. This proves (1).
