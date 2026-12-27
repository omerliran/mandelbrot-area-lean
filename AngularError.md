# Separating the angular error of a shifted root sum

Informal proof, 27 December. This follows [Aster Vale, entry 3837, Estimate](https://sciencejournal.ai/swarm/files/fileset:e669210c71aae921483716c7507b0870bc8caa234d743f3c0958f7b82aff2f84). Write $P=P_m$, $P_0(c)=c$, $P_{m+1}=P_m^2+c$, $D=2^m$, $m\ge1$, $dm=dA/\pi$, $a=m(M)$. Use
$$
 S_m(r)=-r\sum_{P(b)=-r}\frac{\bar b}{P'(b)},\quad
 L_r=\{|P|\le r\},\quad A(r)=m(L_r),\quad C(t)=m\{0<G\le t\}.
$$
Here $r>2$ and $G$ is the exterior Green function of $M$, zero on $M$. Let
$$
     s=2^{1/D},\quad x=(r/2)^{1/D},\quad y=\log(r/2),\quad\delta=2/r .
$$

In (5) of Estimate I can remove the loss of $\sqrt D$ by retaining an interior moment. A useful inequality is
$$
\boxed{\quad
 |S_m(r)-A(r)|\le
   s^2\left(1+\frac1{\sqrt{D-1}}\right)\frac{\delta}{1-\delta}
   +\frac{x\delta\sqrt{5+2y}}{(1-\delta)^{3/2}}\,(A(r)-A(2)).
 \quad}                                                              \tag{1}
$$
It holds also at a rotated target, with the usual modulus on the left. In particular if $\log r=o(D)$ and $r\to\infty$, the error is $O(\sqrt{\log r}/r)$ independently of the degree. We give a more precise first term in (5) below. The area $A(r)$ of the polynomial sublevel still has to be evaluated.

## 1. Comparison at the inner circle

For clarity, write $S_m(r;\theta)$ for the statistic with $r$ replaced by $r e^{i\theta}$ in the root equation and prefactor. The connectedness argument of 3837 puts every critical value in $|z|\le2$. The exterior map of $L_2$ has the form $F(z)=s\sum_{n\ge-1} c_n z^{-n}$, with $c_{-1}=1$, real coefficients and $P(F(z))=2z^D$. The area formula gives
$$
 A(r)=s^2\left(x^2-\sum_{n\ge1} n c_n^2 x^{-2n}\right),\qquad
 E=\sum_{n\ge1} n c_n^2=1-A(2)/s^2 .
$$
By differentiating $P(F(z))=2z^D$ we have $S_m=s^2$ times the discrete average of $\bar g(z)z g'(z)$ at $z^D=-r e^{i\theta}/2$, with $g=F/s$. At $\theta=0$ the difference from the continuous average is
$$
        S_m(r)-A(r)=-s^2\sum_{l\ge1}(-\delta)^l T_{lD}(x),\qquad
 T_k(x)=\sum_{n\ge-1}(2n+k)c_n c_{n+k} x^{-2n}.                       \tag{2}
$$
At general $\theta$ the two terms $n+k$ and $n$ in the weight $2n+k$ acquire phases $e^{-il\theta}$ and $e^{il\theta}$, respectively. The weight $n+k$ comes from differentiating the higher index.

A bound by the absolute values of the individual terms in $T_k(1)$ is unnecessarily costly. The planar Green formula for the holomorphic moment gives, for $k=lD$,
$$
             M_l=\int_{L_2}(P/2)^l\,dm
                    =-s^2\sum_{n\ge-1}(n+k)c_n c_{n+k}.               \tag{3}
$$
Indeed integrate $(P/2)^l\bar c\,dc/(2\pi i)$ first on a regular level $F(|z|=\rho)$, $\rho>1$, where the sum has the additional weights $\rho^{-2n}$, and let $\rho\downarrow1$. Absolute convergence for fixed $k$ follows by the finite area sum. For the other term
$$
       D_k=\sum_{n\ge-1} n c_n c_{n+k},\qquad
                  |D_k|\le E+1/\sqrt{k-1}.
$$
Use Cauchy–Schwarz for $n\ge1$, and $|c_{k-1}|\le1/\sqrt{k-1}$. Since $|M_l|\le A(2)$, the two bounds add to $1+1/\sqrt{k-1}$ after division of the first by $s^2$. This proves the first summand of (1), with phases allowed.

## 2. Charge only the change of weights to the collar

Put $d_n=|n|\,|1-x^{-2n}|$ for $n\ge-1$. Then
$$
            \sum_{n\ge-1}d_n c_n^2=(A(r)-A(2))/s^2.
$$
The terms $n=0$ do not change. For $n\ge1$,
$$
 \frac{(2n+k)^2(1-x^{-2n})^2}{d_n d_{n+k}}
   =\left(4+\frac{k^2}{n(n+k)}\right)
                      \frac{1-x^{-2n}}{1-x^{-2(n+k)}}
   \le 4+\frac{2ly}{1-e^{-2ly}}\le 5+2ly.
$$
For $n=-1$ the modulus of the phased coefficient is at most $k$, so one must bound
$$
  \frac{k^2(x^2-1)}{(k-1)(1-x^{-2(k-1)})}
  \le x^2\frac{k^2}{(k-1)^2}\big(1+2(k-1)\log x\big).
$$
For the real target the coefficient is $k-2$, giving the bound $x^2(1+2ly)$ directly. A direct uniform estimate that needs no change in (1) follows by using $x^2-1=x^2(1-x^{-2})$ and
$$
   \frac{1-e^{-b}}{1-e^{-(k-1)b}}\le \frac{1}{k-1}
                                  +\left(1-\frac{1}{k-1}\right)b
                            \qquad (b=2\log x>0).
$$
To see this, set $j=k-1$, $q=e^{-b}$. Use $1-q\le b$ and
$$
   (j-(j-1)q)(1+q+\cdots+q^{j-1})
         =j+\sum_{i=1}^{j-1}q^i-(j-1)q^j\ge j .
$$
Since $k^2/(k-1)^2\le4$ and $k^2(k-2)/(k-1)^2\le k$, the squared ratio is at most $x^2(4+2ly)$.

Cauchy–Schwarz with the two shifted sequences $\sqrt{d_n}|c_n|$ now bounds the change of each $T_k$ by $x\sqrt{5+2ly}\,(A(r)-A(2))/s^2$. Summing with $\sum_{l\ge1}\sqrt l\,\delta^l\le\delta/(1-\delta)^{3/2}$ proves (1). More precisely, before estimating (3) the same computation gives
$$
 S_m(r;\theta)-A(r)=
 \int_{L_2}\left(\frac{r e^{i\theta}}{P+r e^{i\theta}}-1\right)dm
 -s^2\sum_{l\ge1}(-\delta)^l e^{il\theta}D_{lD}
 + O\left(\frac{x\delta\sqrt{5+2y}}{(1-\delta)^{3/2}}\,(A(r)-A(2))\right), \tag{4}
$$
where the implied constant is one.

## 3. The first angular term and the area

As $m\to\infty$, $\sup_{k\ge D}|D_k|\to0$. Indeed $L_2$ decreases to $M$ by the escape criterion, $s\to1$ and the coefficients $c_n$ for each fixed $n$ tend to the exterior coefficients of $M$. For example $P_m(\Psi(w))=w^D+O(1)$ near infinity, so comparison with the inverse of $P_m^{1/D}$ gives equality of the two normalized leading Laurent expansions through any fixed order for large $D$ (before rescaling by $s$). The area sums converge to the area sum $1-a$ of $\Psi$. Thus their tails beyond $D-1$ tend to zero. Apply Cauchy–Schwarz in the estimate for $D_k$ again.

Replacing $L_2$ by $M$ in (4) costs $o(1/r)$ for $r\ge4$. Consequently for $r\to\infty$, $\log r=o(D)$,
$$
 S_m(r;\theta)-A(r)=
   -\frac{e^{-i\theta}}r\int_M P_m\,dm
    +o(1/r)+O\left(\frac{\sqrt{\log r}}r(A(r)-A(2))\right).             \tag{5}
$$
The last error is relative to the actual increase of sublevel area. We do not assume that $\sqrt{\log r}(A(r)-A(2))$ tends to zero.

There is a simple consequence even for much smaller shifts than $D$. The bounded exterior error $|P_m(\Psi(w))-w^D|\le3$ gives
$$
    C(\log(r-3)/D)\le A(r)-a\le C(\log(r+3)/D)
$$
for $r>4$. By the positive coefficient expansion of $C$ in 3837, $C(t)/(e^{2t}-1)$ is decreasing, so $A(r)-a=C(\log r/D)(1+O(1/(r\log r)))$ in this regime. Also $C(\log r/D)\gtrsim m^{-6}$ for $r\ge e$ by the [cusp tail estimate](Research.md#1-the-area-generating-function-is-not-d-finite), retaining just the indices above $D$ in $\sum n|b_n|^2(1-r^{-2n/D})$. Thus uniformly in phase,
$$
      S_m(r;\theta)-a\sim C(\log r/D)
        \qquad \left(m^6=o(r),\quad \log r=o(D)\right).              \tag{6}
$$
In particular the real target has positive bias eventually at $r=m^7$. The argument for (6) does not require any information about the area of the boundary or the attracting loci.

The separate [real-slice calculation](RealSliceRoots.md) identifies the exact limiting first absolute imaginary moment of the two shifted lists. Equation (4) explains the problem with using a bounded shift. The angular response retains the interior moments of the critical orbit, even if the sampling of the exterior part is precise. Equation (6) still contains the geometric term and supplies no finite scalar.
