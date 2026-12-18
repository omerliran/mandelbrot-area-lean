# A critical return and a preimage of zero at the same iterate

Write $f(z)=z^2+c$, $P_i=f^i(c)$, $A_i=|P_i|$, $D_i=|(f^i)'(c)|$ and
$E_i=D_{i+1}=2A_iD_i$. Derivatives here are dynamical. The notation $E_i$
is unrelated to the exceptional set $E$ of parameters.

[`twin_returns`](MandelbrotArea/TwinReturns.lean) proves that **there
are absolute constants $\epsilon,K>0$ such that for every infinitely
renormalizable parameter and every $\delta>0$**, infinitely many $i$
satisfy $0<A_i<\delta$ and admit a $y$ with
$$
 f^{i+1}(0)=P_i,\qquad f^{i+1}(y)=0,\qquad
 \boxed{ E_i\left(1+|(f^{i+1})'(y)|^2+
                     \frac{|y|^2}{A_i^2}\right)^\epsilon\le K. }
$$
There is a univalent inverse of $f^{i+1}$ on $B(0,A_i/16)$ taking zero
to $y$. In particular $A_i\le 64|y|\,|(f^{i+1})'(y)|$ by the quarter
theorem, since the image of the inverse cannot contain the critical
point. The namespace is `MandelbrotArea.Periods.Renorm.Contraction.Carve`.

For example, if $E_i\ge\eta>0$ at the selected times, both the ratio
$|y|/A_i$ and the derivative $|(f^{i+1})'(y)|$ lie in
$[1/(64\sqrt B),\sqrt B]$ with $B=(K/\eta)^{1/\epsilon}$. Conversely,
growth without bound of either quantity along a sequence of these
pairs forces $E_i\to0$. The theorem does not assume such a lower bound.

## A branch through the critical value

At the same returns $x=f(y)$ is a preimage of zero under $f^i$.
There is a univalent inverse $\psi$ of $f^i$ on a connected open set
containing a disk $B(0,r)$ and $P_i$ with
$$
 \psi(0)=x,\quad \psi(P_i)=c,\qquad A_i/16\le r\le K' A_i .
$$
The second marked point can lie outside that round subdisk.
[`mixed_return`](MandelbrotArea/MixedReturn.lean) gives an absolute $K'$
and bounds both $E_i(1+\Phi)^\epsilon$ and $rD_i(1+\Phi)^\epsilon$
by $K'$, where
$$
 \Phi=|x-c|\,|(f^i)'(x)|^2=\tfrac14|(f^{i+1})'(y)|^2 .
$$

## Proof

The [conformal cuts](Packing.md) give charts $f^i\circ g=h$,
$h(0)=0$, $g(v)=c$, $h(\mathbb D)\subset B(0,1024R)$ and
$|h'(0)|\ge 256R$. At an encounter put $a=1-|v|$ and $d=|g'(0)|$.
Choose an absolute $0<\sigma\le1/2$ with $1342177280\sigma\le\tau$,
where $\tau$ is the constant of the first wide pullback.
For $|v|\ge1/2$ use the weights
$$
 w=\frac{\sigma}{2}\frac{\tau R^2 a}{32|g'(v)|},
 \qquad T=\frac{a|h'(v)|}{32R}.
$$
The quarter theorem implies $a|g'(v)|\le4(1024R)^2$. Otherwise the
closed disk of radius $(1024R)^2$ about $c$ would map into itself
under $f^{i+1}$, impossible at the Julia point $c$.
This estimate ensures that the inverted charts meet the hypotheses of
the packing theorem with weight $w$. The proofs are in
[CriticalRim](MandelbrotArea/CriticalRim.lean) and
[MarkedWeight](MandelbrotArea/MarkedWeight.lean).

The useful point is that the packing exponent $\alpha$ is **strictly**
less than two. If at every encounter one had $|v|\ge1/2$ and
$$
 (\sigma/2)\tau RD_i\ge L w^{1-\alpha/2},
$$
then $L a^2\le1024 w^{\alpha/2} T$ by differentiating the chart identity.
Summing $2w^{\alpha/2}T\le w^\alpha+T^2$ would make the total loss
in conformal radius too small for the construction to stop. As in the
[unweighted argument](Packing.md), reaching the end would put $c$
in the inner image. This gives an encounter with the reverse inequality,
or $|v|<1/2$, in which case take $w=1$.
See [WeightedBalance](MandelbrotArea/WeightedBalance.lean) and
[WeightedDescent](MandelbrotArea/WeightedDescent.lean).

[JointReturn](MandelbrotArea/JointReturn.lean) establishes
$$
 0<w\le2,\quad (\sigma/2)\tau RD_i\le L w^{1-\alpha/2},\quad
 w^2\tau\Phi\le8388608,\qquad
 w|x-c|\le 2d,\quad wd\le134217728R^2.
$$
Here $x=g(0)$. Put $\epsilon=(1-\alpha/2)/2>0$.
Multiplication gives $RD_i(1+\Phi)^\epsilon\le K_0$ for a fixed $K_0$.
The marked inverse is $g\circ h^{-1}$ and $r=64R$. When $A_i\le R$,
its restriction to $B(P_i,A_i)$ and the quarter theorem force
$16 A_i D_i\ge1$, again by excluding a forward-invariant disk. Hence
$R\le(1+16K_0)A_i$ in both cases. See
[CentralVisit](MandelbrotArea/CentralVisit.lean).

Finally take an analytic square root of $\psi(z)-c$ on $B(0,A_i/16)$.
The only possible zero is at $P_i$, outside this disk.
[PrecriticalBranch](MandelbrotArea/PrecriticalBranch.lean) performs the
lift. Since $w^2 |y|^2=w^2|x-c|\le 268435456R^2$, the boxed estimate
follows from the same positive exponent. The exact constants are in
[TwinWeights](MandelbrotArea/TwinWeights.lean).

## The remaining parameter estimate

Write $x_j=f^j(x)$, $m_j=(f^j)'(x)$, $S_j=\sum_{k=0}^j1/m_k$.
For a pair of size $1+|(f^{i+1})'(y)|^2+|y|^2/A_i^2\le B$ one has
$8|c-x|\,|m_i|\le 32Br$. This supplies the size inequality needed
in [OriginCoverage](MandelbrotArea/OriginCoverage.lean).
[`Paired.center`](MandelbrotArea/TwinCoverage.lean) proves that if
$S_i\ne 0$ and $b_j=|(S_i-S_j)/S_i|$ satisfy
$$
 64\sum_{j<i}\frac{|c-x|\,|m_j|}{2|x_j|}
           (32B b_j^2+2b_j)\le1,
$$
then there is an exact-period $i+1$ center $a_U$ with
$|c-a_U|^2\pi\le 9B^2 |U|$. Thus a fixed $B$ and infinitely many such
successes imply [coverage](Towers.md#the-coverage-test).
[`stable_coverage`](MandelbrotArea/TwinCoverage.lean) uses $B=(K/\eta)^{1/\epsilon}$
when $E_i\ge\eta$. Infinitely many successes and a lower bound on $E_i$
have yet to be established. The direct parameter test
[`Return.Pass`](MandelbrotArea/SingleReturn.lean) also suffices at any
infinite subsequence of the selected returns.
