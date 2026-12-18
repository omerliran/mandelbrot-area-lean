# Uniform spacing from four critical returns

Let $a$ be a center of period $p=n+1$ with complex multiplier derivative
$J$. Define
$$
 \mathcal D(p)=\{q>p:q\mid 2p\ \text{or}\ q\mid 3p\ \text{or}\ q\mid 4p\}.
$$
The possibilities are $2p,3p,4p,3p/2,4p/3$ when integral. A disk about
$a$ can contain **arbitrarily many centers of period $p$** in the
following estimate.

If $B(a,R)$ is free of centers of all periods less than $p$ and of
periods in $\mathcal D(p)$, then
$$
 \boxed{R|J|\le C,\qquad C=6\cdot65536\cdot1200^5.}
$$
The constant is deliberately coarse. The conclusion in
[FourthWitness](MandelbrotArea/FourthWitness.lean) is that every
center has a neighbor in one of the specified periods within
$(C+1)/|J|$. If only the period $2p$ is excluded in addition to the
shorter periods, and there are at most $m$ period-$p$ centers in the
disk, [DoublingGap](MandelbrotArea/DoublingGap.lean) gives the
alternative bound $R|J|\le 50688\cdot 2\pi(m+1)$.

## Connection to coverage

[FourthCoverage](MandelbrotArea/FourthCoverage.lean) proves that a
parameter $c$ without an attracting cycle satisfies [coverage](Towers.md)
if for some fixed $\delta>0$ the exclusion holds with $R=\delta|c-a|$
for centers of unbounded periods. It also allows a family of $N$ such
disks with $|c-a|^2\le L N R^2$ for every sufficiently large $N$,
where $L$ is fixed.

Conversely, failure of coverage implies that at every sufficiently late
cutoff $n$, each nearest center $a$ through period $n$ has a neighbor of
the indicated periods within $\delta |c-a|$. This holds for every fixed
$\delta>0$. This necessary condition does not rule out such failure
at an infinitely renormalizable parameter.

## A relation between three functions

The Lean namespace is `MandelbrotArea.Periods.Renorm.Visits.Punctures`.
Write $f_t(z)=z^2+t$, $v(t)=f_t^p(0)$ and
$M=(f_a^n)'(a)$, so $J=2M v'(a)$. Since earlier centers are absent,
there is a holomorphic moving root $g$ with $f_t^n(g(t))=0$ and $g(a)=a$.
Write $\sigma$ for the divided difference of $f_t^n$ at $t,g(t)$.
Then $v=(t-g)\sigma$ and $\sigma(a)=M$.

Let $R_k=f_t^{(k+1)p}(0)/v$ with removable values filled in.
The [polynomial recurrence](MandelbrotArea/RepeatQuotient.lean) gives
$R_0=1$ and $R_k(a)=1$ for all $k$. Put
$$
 T_j=1+v\sigma R_{j-1}^2 \quad (j=1,2,3).
$$
We have $(t-g)T_j=f_t^{jp+1}(0)-g(t)$. A zero of $T_j$ forces
$f_t^{(j+1)p}(0)=0$ with $v\ne0$. Hence $T_1,T_2,T_3,R_1,R_2$ have
no zeros in the disk. In the [two-period argument](MandelbrotArea/LimitedSlope.lean)
only $T_1$ is needed. It takes one exactly at the zeros of $v$.
A logarithm at $a$ omits some pair $\pm2\pi i k$ with $1\le k\le m+1$,
giving the stated derivative estimate by Schottky's inequality.

For the bound independent of $m$, put
$$
 F=T_3,\qquad G=(R_2/R_1)^2,\qquad H=T_2 G .
$$
These three holomorphic functions are nonzero, equal one at $a$, and
satisfy $F+G=1+H$. [ReturnJetGap](MandelbrotArea/ReturnJetGap.lean)
factors $R_2-R_1=v^2 B$ with $B(a)=2M^2$.
Consequently $G-1=v^2 B (R_2+R_1)/R_1^2$. This gives
$$
 F'(a)=J/2,\qquad G'(a)=0,\qquad G''(a)=2J^2,
 \qquad W(a):=(F'G''-F''G')(a)=J^3.
$$
See [JetRatio](MandelbrotArea/JetRatio.lean) and
[FourthGap](MandelbrotArea/FourthGap.lean).

## A local Wronskian bound

The following proof in `MandelbrotArea.Cartan` uses elementary complex
analysis. For context on holomorphic curves omitting hyperplanes, see
[Eremenko's survey](https://www.math.purdue.edu/~eremenko/dvi/ahl8.pdf#page=16)
and [Eremenko, Xu and Zhang](https://arxiv.org/abs/2609.23674).

Rescale to $B(0,2)$ and take logarithms $f,g,h$ of $F,G,H$ vanishing
at zero. If $|W(0)|<1$ there is nothing to prove. Otherwise
$\Delta=W/(FGH)$ has $|\Delta(0)|\ge1$.

1. **Common factor.** For any analytic $\Delta$ with this central bound,
   suppose $|\Delta|,|\exp(f)\Delta|\le B$ on $|w|=r\le1$.
   For $|z|<r$ and $0\le 2t\le r-|z|$,
   [CommonBound](MandelbrotArea/CommonBound.lean) gives
   $\exp(t\operatorname{Re}f(z))\le B$. Apply maximum modulus to
   $\Delta\exp(tA)$, where
   $$
   A(w)=f(z)+w\frac{f(w)-f(z)}{w-z}
       +\frac{\overline z w}{r^2-\overline z w}
        \big(f(w)+\overline{f(z)}\big).
   $$
   The removable value makes $A$ analytic, $A(0)=f(z)$, and on the
   circle $\operatorname{Re}A$ equals the Poisson kernel times
   $\operatorname{Re}f$. The weight $t$ puts the resulting factor
   in $[0,1]$. No zero exclusion on $\Delta$ away from zero is needed.
2. **Derivative bounds.** Choose $z$ maximizing
   $(1-|z|)^2 m(z)$ on $|z|\le1$ with
   $m=\max(1,\operatorname{Re} f,\operatorname{Re} g,\operatorname{Re} h)$.
   Put $d=1-|z|$, $x=d m(z)$. Then $dx\ge1$. On $|w|\le1-d/4$ all
   three real parts are at most $16x^2$. By Borel–Carathéodory and
   two Cauchy estimates, the first and second derivatives of all
   logarithms are bounded by $P=65536 x^5$ on $|w|\le1-d/2$.
   See [WeightedPeak](MandelbrotArea/WeightedPeak.lean) and
   [LogJet](MandelbrotArea/LogJet.lean).
3. **Cancellation.** We have $W(F,G)=W(H,G)=W(F,H)$ by the affine
   relation. Using logarithmic derivatives bounds
   $F\Delta,G\Delta,H\Delta$ by $4P^3$ and then $\Delta$ by $12P^3$.
   See [WronskianFactor](MandelbrotArea/WronskianFactor.lean).
   Step 1 with $r=1-d/2$ and $t=d/4$ now gives
   $x\le1+4\log(12P^3)$, whence $x\le1200$.
   [LandauScale](MandelbrotArea/LandauScale.lean) gives
   $|W(a)|(R/2)^3\le12(65536\cdot1200^5)^3$ in the original disk.
