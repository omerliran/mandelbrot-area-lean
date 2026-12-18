# Weighted gaps on real inverse orbits

Let $c$ be real and infinitely renormalizable. At a level of period
$q=n+1$ take the [marked real center](MandelbrotArea/PairedReal.lean)
$a>c$. Here $x_i(t)$ are the marks `mark q i t`, in **backward**
order. Start at $x_0=0$ and choose the prescribed real square roots

$$
 x_i(t)^2=x_{i-1}(t)-t,\qquad
 D_0(t)=1,\quad D_i(t)=2x_i(t)D_{i-1}(t).
$$

The two lists at $a$ and $c$ have matching signs. Also $x_n(a)=a$.
The namespace is `MandelbrotArea.Rigidity.Segment.Distances`.

## Pairwise comparisons from a single list

Write $S_i=|D_i|x_i^2$ and $G_{ij}^{\pm}=|D_iD_j|(x_i\pm x_j)^2$.
If $K\ge 1$ and $S_i(a)\le K S_i(c)$ for $0\le i\le n$, then

$$
 |D_i(a)|\le K |D_i(c)|,\qquad G_{ij}^{\pm}(a)\le K^2 G_{ij}^{\pm}(c)
 \quad(0\le i,j\le n).
$$

For $K=1$ the full list of pair comparisons is equivalent to the
single list, since $G_{i0}^{-}=S_i$. See [PairedControl](MandelbrotArea/PairedControl.lean)
and `one_iff` in [PairedReal](MandelbrotArea/PairedReal.lean).

Indeed $|D_i|^3=4S_i|D_{i-1}|^2$ for $i>0$. The quantities
$|D_i x_i|=\sqrt{|D_i|S_i}$ then obey the same comparison. For
$i,j>0$ let $r$ be the smaller of the two gaps and
$s=4|D_i x_i D_j x_j|$ the difference. Put $p=G_{i-1,j-1}^{-}$.
The [product identity](MandelbrotArea/PairedMagnitudes.lean)
$r(r+s)=sp$ determines $r\ge0$ for $s>0$. This solution increases
weakly with $p,s$ and scales linearly when both are scaled together.
The matching signs identify the smaller gap on each list.
[PairedComparison](MandelbrotArea/PairedComparison.lean) thus
propagates the bound without multiplying the constant at each step.

## The remaining signed sum

Let $H(t)=f_t^q(0)(f_t^n)'(t)$, where the prime on $f_t^n$ is a
spatial derivative. At $a$ the multiplier derivative equals $2H'(a)$.
[PairedWork](MandelbrotArea/PairedWork.lean) proves the exact identity

$$
 (a-c)H'(a)=D_n(a)^2(x_n(c)-c)+
 \underbrace{D_n(a)\sum_{j<n}D_j(a)(x_{j+1}(a)-x_{j+1}(c))^2}_{T}.
$$

The first term is at most $128K^2$ under the comparison above.
Consequently $T\le B$ gives a center of score at most
$4(128K^2+B)^2$. One sufficient upper bound for $T$ is

$$
 K^2\sum_{j<n}\max(D_n(c)D_j(c),0)(x_{j+1}(a)-x_{j+1}(c))^2 .
$$

[PairedCoverage](MandelbrotArea/PairedCoverage.lean) proves that fixed
$K\ge1$ and $B\ge0$ working at unbounded levels imply [coverage](Towers.md).
The comparison and the upper bound for $T$ remain hypotheses. The theorem
`failure` gives the resulting disjunction at every sufficiently late
level of any counterexample.
