# A sum of squares from paired period integrals

Informal proof, 29 December 2026. Use [the chords](Chords.md) for $0<t<\pi$ away from ties. Let $W=e^{2it}$, $d=2^{n+1}$, $m=d-1$, and put
$$
        R(z)=\prod_{l=0}^n(z^{2^{l+1}}-W).
$$
Its $2m$ roots are the endpoints of the $m$ paired chords. For each rank $l$, two endpoints are paired when their earlier signs $\operatorname{sgn}\sin(2^j\theta-t)$ agree for $0\le j<l$. Take $\sqrt R\sim z^m$ on $|z|>1$.

**There is a unique monic polynomial $P$ of degree $m$ with**
$$
       \int_{a_i}^{b_i} \frac{P(z)}{\sqrt{R(z)}}\,dz=0
                     \quad(1\le i\le m).                              \tag{1}
$$
We specify the arcs precisely below. The polynomial is odd. Counting its roots $u$ with multiplicity, set
$$
       C_n(t)=W-\sum_{P(u)=0}u^2 .
$$
Then $|C_n|\le2$. For almost every $t$,
$$
            C_n(t)=\Psi(W)+O_t(\eta_t^n),\qquad \eta_t<1,              \tag{2}
$$
and the average squared error over $N\le n\le2N$ and uniform $t$ is $O(\log^6(2N)/N)$. A sum giving $|M|/\pi$ follows in §5. The evaluation of that sum in finite form remains open.

## 1. Gaps and periods

Use the counterclockwise arcs **omitting the basepoint $1$**, which is never an endpoint for $0<t<\pi$, swapping $a_i,b_i$ as necessary. Take boundary values from the exterior. All singularities are integrable. By [Chords §1](Chords.md#1-the-loops), following each gap to its end, then jumping to its partner, partitions the oriented gaps into $d$ loops. Each sign word of length $n+1$ gives one loop. Each loop has total angular length $2\pi/d$. The graph with one edge per chord between the two incident loops is a tree. The arc of a chord omitting the basepoint comprises the gaps on its side away from the basepoint, namely the loops in the corresponding subtree. Thus (1) is equivalent to zero integral on every loop except possibly the loop at the basepoint, by subtracting child subtrees.

On the gaps let $\chi$ be the product of the $n+1$ signs. It is constant on each loop and flips across every endpoint. Let $D_+$ denote the specified exterior square root of $R$, and $D_-$ either square root of $R$ on the open disk. At the circle $D_+/D_-=\pm\chi$ with a single overall sign, since the ratio changes sign at each simple zero. Thus
$$
                \oint \chi(z) P(z)\,dz/D_+(z)=0
$$
by integration from the inside. This follows also by taking radii increasing to one and bounding the finitely many local factors by a constant times $|\theta-\theta_0|^{-1/2}$. This identity forces zero integral on the remaining loop. In particular the residue at infinity vanishes and either arc at every chord can be used. We henceforth work with zero integral on every loop.

## 2. Existence by mapping each loop into a line

Put $R_0=R(0)$, of modulus one. On the circle
$$
       \overline{R(z)}=\bar R_0 z^{-2m} R(z),\qquad
       \overline{D_+(z)}=\kappa\chi(z)z^{-m}D_+(z)
$$
for a constant $\kappa$ with $\kappa^2=\bar R_0$. Indeed local continuation across each simple zero flips the sign in the second formula. For a polynomial $H$ of degree at most $m+2$ use
$$
       H^\#(z)=z^{m+2}\overline{H(1/\bar z)},\qquad
       dY=\frac{H(z)}{z^2 D_+(z)}\,dz .
$$
Impose $H^\#=\kappa H$. This gives a real vector space of dimension $m+3$, since $\bar\kappa H^\#$ defines an antilinear involution. On each gap
$$
       \overline{zY'(z)}=\chi(z) zY'(z).
$$
Thus the differential along the circle is purely imaginary on $\chi=1$ and real on $\chi=-1$. Vanishing of its integral on each loop amounts to $d=m+1$ real linear conditions. The solution space has real dimension at least two.

On that space the period around the whole circle vanishes. The exterior primitive is single-valued, continuous on the closed exterior, and may be normalized as
$$
              Y(z)=\lambda z+\sum_{k\ge1}y_k z^{-k},
                \qquad \lambda=[z^{m+2}]H .
$$
It agrees at each pair, since the arc between them has zero integral. Each loop is mapped continuously into a line. It follows that
$$
       0=\frac1{2\pi i}\oint \overline{Y}\,dY
         =|\lambda|^2-\sum_{k\ge1}k|y_k|^2 .                          \tag{3}
$$
The first equality follows by integrating around each closed path on a line. For the second, the derivative is integrable and the primitive continuous, so Poisson smoothing gives convergence of the signed integrals by uniform convergence of functions and weak convergence with bounded variation of their derivative measures. The Fourier formula at positive smoothing then gives (3) by monotone convergence.

Consequently $\lambda=0$ implies $Y'=0$, hence $H=0$. The map to $\lambda$ is injective, hence bijective onto $\mathbb C$ by the dimension bound. Denote the solutions and their primitives by $H_\lambda,Y_\lambda$. Complexifying gives the full space of polynomial numerators of degree at most $m+2$ with all the loop periods zero. Indeed that space is stable under $H\mapsto\bar\kappa H^\#$ because on each loop this changes the angular differential to its conjugate times a constant sign. Decompose any such $H$ into its real and imaginary parts with respect to this involution.

The top and constant coefficients give coordinates on this complex space. On real solutions they are $\lambda,\bar\kappa\bar\lambda$, which give an invertible matrix at $\lambda=1,i$. Take
$$
               A=(Y_1-iY_i)/2,\qquad B=(Y_1+iY_i)/2 .
$$
The numerator for $A'$ has top coefficient one and constant zero. It also has zero linear coefficient, since every $H_\lambda$ has zero coefficient in degree $m+1$ by the vanishing residue at infinity and evenness of $R$, and the involution exchanges those two degrees. Thus
$$
                   A'(z)=P(z)/D_+(z)
$$
for the unique monic $P$ of (1). The permutation $z\mapsto-z$ preserves the loops as a collection, so $(-1)^m P(-z)$ is another such monic polynomial. Therefore $P$ is odd.

The numerator of $B'$ is the involution applied to $z^2P$. It has degree at most $m-1$, as $z^2P$ vanishes to order at least three. Hence $B'=O(z^{-3})$ at infinity. In particular the coefficient of $z^{-1}$ is the same in $A$ and $Y_1$. Writing it as $b$, expansion at infinity gives
$$
        -2b=W+2[z^{m-2}]P=W-\sum_{P(u)=0}u^2=C_n(t) .                 \tag{4}
$$
Use zero for the coefficient at a negative degree. The last identity uses the vanishing sum of the roots. By (3) this proves $|C_n|\le2$. In fact the same $b$ occurs for **every** common rotation of the lines with leading term fixed to $z$, since $Y_\lambda=\lambda A+\bar\lambda B$.

As a check at $n=0$ the only pair is a diameter, $R=z^2-W$, and $P=z$. The normalized primitive $A=\sqrt{z^2-W}$ has $b=-W/2$, giving $C_0=W$. See [Tips](Tips.md) for the location of all the polynomial zeros and a counting interpretation of (4).

## 3. A uniform oscillation estimate

Write $Y=Y_1$. Let $\delta$ be the shortest angular gap between consecutive endpoints, and let $D$ be the greatest number of gaps in a loop. Put
$$
                L=1+\log\left(\frac{2\pi}{d\delta}\right).
$$
Every gap has length at most $2\pi/d$ by the final rank alone. We claim
$$
       \sum_{\text{gaps }I}\operatorname{osc}_I(Y)^2\le C L,\qquad
       \sum_{\text{loops }U}\operatorname{osc}_U(Y)^2\le C D L .       \tag{5}
$$
Use coordinates $z=\exp(s+i\theta)$, $s\ge0$. On $0<s<1$ over one period the integral of the squared modulus of the complex derivative of $Y(\exp(s+i\theta))$ is bounded by an absolute constant by (3) and orthogonality of the powers.

Consider a gap of length $\ell$. A half disk of radius $r$ centered on the boundary line $s=0$ and avoiding the endpoints admits reflection across the line containing the values of $Y$ on its diameter. The squared oscillation on its concentric half disk of half the radius is at most a constant times the Dirichlet integral on the original half disk. Indeed after reflection the integral doubles. Rescale to unit radius and bound the derivative on the half-radius disk by its area mean-square estimate.

At an endpoint take a half disk of radius $\delta/4$. Here two perpendicular lines meet at the common image. Map a quadrant to the half disk by a scaled squaring in the local log coordinate. Reflect along both straight sides in the two image lines. These reflections commute, since the lines are perpendicular. The continued function is bounded near the center by continuity and extends holomorphically across it. Its energy on the full disk is four times that on the original half disk, by conformal invariance. The same estimate now controls oscillation at distances at most $\delta/16$ from the endpoint.

In each half gap cover distances from $\delta/16$ to $\ell/2$ in successive bands $[a,2a]$, stopping at the midpoint. Each band needs a bounded number of the interior estimates with $r=a/2$. Their larger half disks lie over the gap, at distances comparable to $a$ from its nearer endpoint. Thus the larger half disks have bounded overlap, including those on neighboring bands and the disks at the endpoints. A chain of at most $C(1+\log(\ell/\delta))$ estimates covers the whole gap. Cauchy–Schwarz and the energy bound give the first inequality of (5). For the second, join the gaps at their matched endpoints and apply Cauchy–Schwarz once more.

## 4. Recovering the first coefficient

At a good landing write $c=\Psi(W)$ and let $\psi$ be the dynamical exterior inverse for $z\mapsto z^2+c$. Use
$$
     \psi(z)=z+\sum_{k\ge1}a_k z^{-k},\quad a_1=-c/2,\quad
     Q(z)=z+\sum_{1\le k<d}a_k z^{-k},
$$
$$
       J_n=\frac{1+\sum_{1\le k<d}k^2|a_k|^2}{d},\qquad
       E_n=\sum_{R(v)=0}|Q(v)-\psi(v)|^2 .
$$
On the full circle the two exterior expansions give exactly
$$
                 \frac1{2\pi i}\oint Y\,dQ=b-a_1.
$$
On each loop $U$ choose one value $v_U$ of $Y$. The terms with $Y-v_U$ in the integral have total absolute value at most $C\sqrt{D L J_n}$ by (5), since
$$
       \sum_U\left(\int_U |dQ|\right)^2
          \le \frac{2\pi}{d}\int_0^{2\pi}|\partial_\theta Q|^2d\theta
          =4\pi^2 J_n .
$$
The constant terms group by chord. A chord between $U,V$ gives, up to sign,
$$
                 (v_U-v_V)\big(Q(a_i)-Q(b_i)\big).
$$
The first difference is at most $\operatorname{osc}_U(Y)+\operatorname{osc}_V(Y)$ by equality at the contact. Each loop occurs at most $D$ times. The squared second differences sum to at most $2E_n$, since $\psi$ agrees at the pairs by [LandingPairs](LandingPairs.md). Another application of (5) therefore yields
$$
           |C_n-c|^2\le C D L\big(J_n+D E_n\big).                    \tag{6}
$$

For almost every fixed $t$ we have $D\le n+1$ since there is at most one jump of any rank on each loop. Indeed $e^{id\theta}$ makes just one turn per loop and is constant across all endpoints of a single rank. We have $\delta\ge c_t/(d(n+1)^2)$ by [Chords §3](Chords.md#3-pointwise-convergence). The [landing estimate](LandingRegular.md) $\sum k^{1+2\epsilon}|a_k|^2<\infty$ for some $\epsilon\in(0,1/2)$ gives $J_n=O_t(d^{-2\epsilon})$. At rank $l$ the points form a uniform grid of size $v=2^{l+1}\le d$. In each residue class modulo $v$ the sum of $k^{-1-2\epsilon}$ over $k\ge d$ is $O_\epsilon(d^{-2\epsilon}/v)$. Discrete Parseval and Cauchy–Schwarz give a total squared tail over the grid of $O_t(d^{-2\epsilon})$. Thus $E_n=O_t((n+1)d^{-2\epsilon})$, proving (2).

## 5. Averaging and the area

Use normalized measure in $t\bmod\pi$. Both the pairing and (1) depend only on $W$, and finitely many ties at each depth can be omitted. On each open interval between ties the matrix entries in (1) are continuous by parametrizing each intervening gap separately and removing integrable square-root factors at its ends.

Outside a common set of measure $O(N^{-4})$ we have, for $N\le n\le2N$,
$$
        D+L\le C\log(2N),\qquad
        \sum_{n=N}^{2N} E_n\le C\log^3(2N).
$$
For $D$ use the repeated-sign estimate of [BinaryValues §3](BinaryValues.md#3-controlling-the-new-pairing), increasing the word length by one. For $L$ the gap estimate follows by excluding $\operatorname{dist}((2^j-1)t,\pi\mathbb Z)<N^{-6}$ at $1\le j\le2N$. For the sum of $E_n$ use [ChordRate §§7 and 8](ChordRate.md#7-sampling-a-finite-range-of-high-frequencies), specifically (17) after conjugation, and the bound on the number of frequency windows containing any given $k$. Also $\sum_{n\ge0}J_n\le C$ by the geometric sum $\sum_{d>k}1/d\le 2/k$ over dyadic $d$ and the exterior area theorem. Thus (6) and the uniform bounds on $C_n,c$ give
$$
       \frac1{N+1}\sum_{n=N}^{2N}\|C_n-\Psi(W)\|_2^2
                      \le C\,\frac{\log^6(2N)}N.                      \tag{7}
$$

For $K\ge2$, put $N=K^2$ and use the polynomial $P_{n,t}$ of (1) to set
$$
       v_{k,K}=\frac1{N+1}\sum_{n=N}^{2N}\int_0^\pi
              e^{2ikt}\sum_{P_{n,t}(u)=0}u^2\,\frac{dt}{\pi}.
$$
Then
$$
       \boxed{\displaystyle
       \frac{|M|}{\pi}=\lim_{K\to\infty}
                    \left(1-\sum_{k=1}^K k|v_{k,K}|^2\right).}        \tag{8}
$$
Indeed $W$ in (4) makes zero contribution at all these frequencies. For $\Psi(w)=w+b_0+\sum_{k\ge1}b_k w^{-k}$, Parseval, Jensen and (7) give $\sum_{k=1}^K k|v_{k,K}+b_k|^2\le C\log^6(2K)/K$. The exterior area theorem now gives (8). This bound compares (8) to the ordinary truncated area identity. It does not bound the remaining tail at that rate.
