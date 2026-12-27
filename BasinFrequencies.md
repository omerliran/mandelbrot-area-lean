# Infinitely many frequencies in the center root sums

Informal proof for review, 27 December 2026. The periodicity alternative in [SquarefreePairs](SquarefreePairs.md) can be decided by inverting the dynamical plane at zero. In particular the arithmetic tests there admit **unbounded discrepancies**, even when every root is simple.

Let $P_j=f_c^j(c)$, $f_c(z)=z^2+c$, and let $J$ sum the squared moduli of roots with multiplicity. Write $W$ for the second absolute moment of harmonic probability of $M$ from infinity, $dm=dA/\pi$, $a=m(M)$. For each attracting component $H$ let $m_H=m(H)$, $p=p_H$ its period, $\lambda$ its multiplier and $g_H$ its inverse multiplier. Put
$$
 T_n=\sum_{p_H\mid n}\int_0^1 |g_H(\exp(2\pi i t))|^2\,dt .
$$

**Claim.** Neither $J(P_{n-1})$ nor $T_n$ satisfies a nontrivial linear recurrence with polynomial coefficients in $n$, even eventually. More generally take any real $d_H$ with $|d_H|\le C m_H$ and set
$$
 X_n=\tfrac12\big(J(P_{n-1})-2^{n-1}W\big)+\sum_{p_H\mid n}d_H ,
 \qquad n\ge1.
$$
At **infinitely many** roots of unity $\zeta$,
$$
 \lim_{r\uparrow1}(1-r)\sum_{n\ge1} X_n(r\zeta)^n
   =\lim_{N\to\infty}\frac1N\sum_{n=1}^N X_n\zeta^n\ne0.               \tag{1}
$$
The limits exist at every root of unity. Take $d_H=0$ for the raw center statistic or $d_H=-\int_H\log|\lambda|\,dm$ for the boundary moments, by [the chart calculation](SquarefreePairs.md#1-why-use-the-boundary-second-moments).

In particular $V_n=2T_n-T_{n+1}$ cannot be eventually periodic. This eliminates one proposed route to a finite evaluation of the root limit. The value at the single frequency $1$ for the boundary choice is $-a\log 2$. The infinitely many other singularities do not rule out a closed form for **that value**.

## 1. The residue class averages

Exclude the centers in area integrals. Label the attracting cycle on $H$ by $y_j=\lim_{k\to\infty}f_c^{kp+j}(0)$ with subscripts modulo $p$. Its immediate basins $U_j$ have conformal radii $\rho_j$ at $y_j$. Write $s$ for the conformal radius of $U_0$ at zero. The immediate components are simply connected, the one containing zero maps with degree two and the other steps are isomorphisms, as in [CollisionRoots §2](CollisionRoots.md#2-a-quantitative-separation-at-a-parabolic-root). These radii are measurable. For instance locally on $H$ one can exhaust the immediate basin by connected pullbacks of a small trapping disk at the moving cycle point, or use stability of the hyperbolic map.

The chain rule for these radii, with the exceptional step determined by the full multiplier, gives
$$
 u_j=\log(\rho_{j+1}/\rho_j)=\log|2y_j|-\mathbf1_{p\mid j}\log|\lambda|,
 \qquad \sum_{j\bmod p}u_j=0.                                      \tag{2}
$$
Set $U_H(j)=\int_H u_j\,dm$ and $e_H=d_H+\int_H\log|\lambda|\,dm$. We use the uniform bounds
$$
 \int_H \big(-\log|\lambda|-\log(1-|\lambda|)\big)\,dm\le C_1m_H,
 \qquad U_H(j)\le C_2 m_H,\quad |e_H|\le C_3m_H.                   \tag{3}
$$
Indeed [uniform multiplier sheets](MultiplierSheets.md) give $|g_H'|\le C|g_H'(0)|$ on the unit disk by Cauchy on the common larger disk, and $|g_H'(0)|^2\le m_H$. Both radial functions are integrable there. Also $|y_j|\le2$, and finiteness for each $j$ follows from the upper bounds and zero sum.

For any fixed $b,L$ with $L>0$ the limiting average of $X_n$ over $n\equiv b\bmod L$, normalized by the number of such indices, is
$$
 -a\log 2+\sum_H \operatorname{Avg}_{n\equiv b\bmod L}
       \big(U_H(n)+e_H\mathbf1_{p_H\mid n}\big).                     \tag{4}
$$
Each average on the right is over a finite period. The absolute averages per component are bounded by $C_4 L m_H$ by (2) and (3).

To see (4), integrate $\log |P_{n-1}|-2^{n-1}G$ over a fixed centered disk of radius greater than two, with $G$ the Green function of $M$. This gives precisely the first term of $X_n$ by [circular integration](CollisionRoots.md#7-the-root-statistic-and-a-local-version). The positive parts are uniformly bounded. The means of the absolute values over $1\le n\le N$ are bounded in $L^2$ by [the centered product estimate](CollisionRoots.md#6-uniform-integrability) applied to $c\prod_{j<N}P_j$, since the sum of the negative parts is controlled by the positive parts and the absolute value of the sum. The fixed extra $\log |c|$ is square integrable. Restriction to a progression costs only a bounded factor. Outside $M$ the integrands tend to zero. On $H$ they approach $\log |y_n|$ phase by phase. Use [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) and uniform integrability. This proves (4) and also the Cesàro and Abel assertions about existence in (1).

## 2. Invert at the critical point

In a disk chart $\phi:\mathbb D\to U_0$ based at zero write $\phi(w)=y_0$, $t=|w|$. The return in this disk is an automorphism applied to the square, fixing $w$, so $|\lambda|=2t/(1+t^2)$ and $t\le|\lambda|$. Koebe growth and distortion give
$$
 \frac{s}{4}\le\frac{2|y_0|}{|\lambda|}\le\frac{2s}{(1-t)^2},
 \qquad \rho_0=(1-t^2)|\phi'(w)|\ge \frac{s(1-t)^2}{4}.
                                                                         \tag{5}
$$
Also $|y_j|\ge s/4$ for $j\ne0\bmod p$. In particular $u_j\ge\log(s/4)$ for every $j$ and $u_0\le\log s+\log2-2\log(1-|\lambda|)$.

For $j\ne0$ the maps $z\mapsto s/z$ carry the disjoint $U_j$ into the disk of radius four. Their new conformal radii at the marked points are $b_j=s\rho_j/|y_j|^2$. The area of a disk image under a conformal map is at least $\pi$ times the square of its conformal radius. Thus
$$
                    \sum_{j=1}^{p-1} b_j^2\le 16.
$$
Put $v_j=u_j-u_0-\tfrac12\log(\rho_j/\rho_0)$. We have $v_0=0$ and
$$
 v_j=-\tfrac12\log b_j+\log\frac{|\lambda|\sqrt{s\rho_0}}{|y_0|}
    \ \ge\ -\tfrac12\log b_j-\log2+3\log(1-|\lambda|) \qquad(j\ne0).
$$
Write $V_H(j)=\int_H v_j\,dm$. All these integrals exist by (2) since the log radius ratio is a finite sum of $u_i$. In particular $V_H(j)\ge-C_5m_H$. For **any** set $S$ of $N\ge2$ distinct phases including zero, Jensen on the other $N-1$ phases gives
$$
 \frac1N\sum_{j\in S} V_H(j)
  \ \ge\ \frac{N-1}{N}m_H
            \left(\tfrac14\log\frac{N-1}{16}-C_6\right).             \tag{6}
$$
The radius difference in $v_j$ is important. Disjointness alone would give little control over the distances $|y_j|$ if the basins were very small.

## 3. Consequences of finitely many frequencies

Suppose (1) were nonzero at just finitely many roots. Let $B$ be a common multiple of their orders. By finite Fourier inversion the left side of (4), as a function of $b$ for any $L$ divisible by $B$, is a single $B$-periodic function independent of $L$. In particular it is bounded below.

Take $b=0$ and let $L$ run through sufficiently large factorials. The per-component terms of (4) are bounded above by $C m_H$ uniformly in $L$. For each $H$ they eventually equal $U_H(0)+e_H$. Fatou applied after subtraction from the upper bounds gives $\sum_H |U_H(0)|<\infty$. By (3) and the upper bound for $u_0$ in (5) we get
$$
                 \sum_H\int_H |\log s|\,dm<\infty ,
$$
since $s\le2$. Now $u_j\ge\log(s/4)$ and (3) imply $\sum_H\max_j|U_H(j)|<\infty$. Thus
$$
                Q(n)=\sum_H\big(U_H(n)+e_H\mathbf1_{p_H\mid n}\big)
$$
converges uniformly. Taking factorial moduli again with $b=n$ arbitrary in (4) shows $Q$ is $B$-periodic, including at $n=0$. Its mean is $\sum_H e_H/p_H$.

For $n$ a positive multiple of $B$, $Q(n)=Q(0)$ and the sum of $Q(i)$ for $0\le i<n$ is $n$ times its mean. Hence
$$
 \begin{aligned}
 \sum_H \big(U_H(n)-U_H(0)\big)&=\sum_{p_H\nmid n}e_H,\\
 \sum_H\int_H\log(\rho_n/\rho_0)\,dm
       &=\sum_H e_H\left(n/p_H-\lceil n/p_H\rceil\right).
 \end{aligned}                                                       \tag{7}
$$
Only the bounded corrections $e_H$ occur on the right. In particular for a constant $C_7$ independent of $n$,
$$
              \sum_H V_H(n)\le C_7\sum_{p_H\nmid n}m_H
                      \qquad (B\mid n).                              \tag{8}
$$

## 4. A long group of phases

Choose a prime $r>B$ so large that the coefficient of $m_H$ in (6) is at least $C_7+1$ for all $N\ge r$. For large $h$ let $k$ be $h!$ with its full $r$-part removed. Then $B\mid k$. Average (8) over $n=k,2k,\ldots,Xk$ and let $X\to\infty$. The left side admits Fatou by $V_H(j)\ge-C_5m_H$. For each $H$ this average visits uniformly the subgroup of size $N=p_H/\gcd(p_H,k)$. On the right dominated convergence applies.

* If $r\mid p_H$, then $N\ge r$ and the average on the left contributes at least $(C_7+1)m_H$.
* If $p_H\mid k$, it contributes zero.
* The remaining periods are greater than $h$, contributing at worst $-C_5m_H$ each.

It follows that
$$
            \sum_{r\mid p_H}m_H\le (C_5+C_7)\sum_{p_H>h}m_H .
$$
The right side tends to zero. But there are components of period $r$, already from the simple roots of $P_{r-1}$ other than zero. This contradiction proves (1).

## 5. Consequences and scope

The means of the absolute values of $X_n$ are bounded by the estimates in §1, so the series is analytic in the open unit disk. Every nonzero limit in (1) forces a singularity at that point. A polynomial recurrence would give a linear differential equation with polynomial coefficients, by multiplying by powers of the variable and summing using the Euler operator. Such an equation has only finitely many possible finite singularities. Adding back the geometric term changes the function by a rational function and does not affect this contradiction.

For the boundary choice $T_n=2X_n+2^{n-1}W$. Thus $2T_n-T_{n+1}=4X_n-2X_{n+1}$ still has all the nonzero frequencies, multiplied by $4-2/\zeta$. This proves the unconditional failure of the three tests in [SquarefreePairs](SquarefreePairs.md) to bound the discrepancy. Likewise the product $B_m=c\prod_{j<m}P_j$ on the center side of [CollisionRoots](CollisionRoots.md) has a nonrecurrent root sum in this sense, by first differences.

This argument treats the **separate** center and boundary sums. It does not exclude cancellation in a difference with a second family of roots, nor a finite expression for the limiting area.
