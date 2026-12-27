# Area stability when the initial point moves

Informal argument, 27 December 2026. Write $F_a(z)=z^2+a$, $P_j(a)=F_a^j(a)$ and
$$
 g_a(z)=\lim_{j\to\infty} 2^{-j}\log^+|F_a^j(z)|,\qquad
 G(a)=g_a(a),\qquad dm=dA/\pi .
$$
The Green function of the parameter set is $G$, its exterior map is $\Phi$ and its inverse is $\Psi$.

## 1. What is stable

There is an absolute $\kappa>0$ such that for every small $t>0$,
$$
 m\left\{a:\ \exists\,|u|\le t^{1-\kappa}
     \text{ with }\mathbf1_{\{g_a(a+u)\le t\}}\ne\mathbf1_{\{G(a)\le t\}}
       \right\}\le C t^\kappa .                               \tag{1}
$$
Thus even a choice of the initial point depending on $a$ can change cutoff membership only on this small set. The elementary uniform continuity estimate alone would require a much smaller perturbation. The proof uses the genuine critical recurrence and a planar integral of its dynamical derivative. It does not assume boundary nullity.

Here is an application to the [marked inverse](MarkedEscape.md). Allow arbitrary complex marks $p=(\lambda,\nu)$ tending to $p_0=(1,0)$ and arbitrary $Y\to1$ with $0<|Y|<1$. Let $t=-\frac12\log|Y|$ and suppose
$$
                D=\sum_{j\ge1}j b_j(p)^2 Y^{j+1}
$$
converges. Write $S=\sum_{j\ge1}j b_j(p_0)^2=1-m(M)$ and $\mathcal A(t)=m\{G\le t\}$. We will prove
$$
 S-\Re D\ \ge\ \mathcal A(t)-m(M)-O(t^\kappa)
       \ \ge\ \frac{c}{(\log(1/t))^5}                           \tag{2}
$$
after decreasing $\kappa$ if necessary. For real marks and real positive $Y$ the first comparison is an equality up to $O(t^\kappa)$. Also $D\to S$ for complex marks under the stated convergence hypothesis. This compares the error with the **ordinary** exterior area error even if the marks do not vary smoothly. It extends the obstruction for holomorphic paths from [MarkedEscape.md](MarkedEscape.md#6-a-path-restriction-using-the-actual-convergence-domain).

Sections 7 and 8 use the [directional estimate](MarkedDirection.md) to treat cancellation. They give a power bound for the absolute sum of the differences of the damped coefficients, and exclude a power rate in a finite signed extrapolation at distinct speeds.

## 2. Products along the critical orbit

Use the notation
$$
 D_{k,j}(a)=\prod_{k\le l<j}2P_l(a),\qquad D_j=D_{0,j}.
$$
Our main estimate is that for some $\alpha,\beta>0$, any fixed $B>0$, and $0\le k\le\alpha j$,
$$
             \int_{\{G\le B2^{-j}\}} |D_{k,j}|^2\,dm
                      \le C_B\,2^{(2-\beta)j}.                 \tag{3}
$$
The exponent $2-\beta$ is important because a displacement of order $2^{-j}$ would otherwise be at the borderline of the resulting mean-square estimate.

### Derivative control on bounded escaping prefixes

We use a uniform form of the inverse branch argument for lower Lyapunov exponents at critical values, related to [Levin, Przytycki and Shen](https://arxiv.org/abs/1304.6178). For $a$ escaping and $|P_i(a)|\le H$ for $i\le n$,
$$
                          |D_n(a)|^{-1}\le e^{o_H(n)}.          \tag{4}
$$
We include the proof to specify uniformity.

Put $x_i=P_i(a)$ and $q=x_n$. Start with $g_n$ the identity on $D(q,1)$ and $r_n=1$. Lift $g_{i+1}$ through $F_a$, taking $q$ to $x_i$. If its image contains $a$, shrink the source disk to radius $r_i=|x_{n-i-1}-q|$, since the unique argument over $a$ is $x_{n-i-1}$. Otherwise take $r_i=r_{i+1}$. The lifts $g_i$ are univalent on the corresponding open disks and bounded by a common escape radius. All radii are positive since the orbit escapes.

Fix $0<\delta<1/2$. Retain those $i$ with $r_i\le(1-\delta)r_{i+1}$. List the indices $i+1$ so obtained in increasing order after an initial zero. For successive entries $l<b$, Koebe distortion and quarter imply
$$
         \frac{|g_b'(q)|}{|g_l'(q)|}
                      \ \ge\ c_\delta\,r_l/r_{b-1}.             \tag{5}
$$
Indeed $g_l(D(q,(1-\delta/2)r_l))$ contains a disk about $a$ of radius $c_\delta r_l|g_l'(q)|$, since $g_l$ takes an argument within $(1-\delta)r_l$ to $a$. Its image by $F_a^{b-l}$ is inside a disk about $a$ of radius $C_\delta r_{b-1}|g_b'(q)|$, by growth on the disk of radius $r_{b-1}\le(1-\delta)r_b$ where $g_b$ hits $a$ on the bounding circle. The second disk cannot be contained in the first because $a$ escapes. For the final entry $l$, Cauchy's estimate gives $1/|g_l'(q)|\ge c_H r_l$. Multiplication gives
$$
                 |D_n|\ge c_H c_\delta^{m}(1-\delta)^n,
$$
where $m$ is the number retained. Indeed the ratios left after cancellation are precisely the discarded $r_i/r_{i+1}$.

For consecutive retained indices $i<i'$ put $k=i'-i$, $w=x_{n-i'-1}$, $r=r_{i'}$. Then $|w-q|=r$ and $|F_a^k(w)-q|\le(1-\delta)r$. For each fixed $k$ the first two derivatives of $F_a^k$ on $D(q,1)$ are bounded in terms of $k,H$. For small enough $r$ this implies
$$
           \delta r/4\le|F_a^k(q)-q|\le C_{k,H}r .
$$
If the lower bound failed, Taylor expansion about $q$ evaluated at $w$ would give $|(F_a^k)'(q)|\le1-\delta/2$, and the same expansion would trap the disk of radius $r$ about $q$. This contradicts escape. For a fixed gap $k$ the radii therefore occur in a bounded ratio, counting the radii above the smallness threshold separately. Consecutive retained radii are multiplicatively separated, so the number of such gaps is bounded in terms of $k,H,\delta$. Only $n/K$ gaps can exceed $K$. Hence $m=o(n)$ uniformly for fixed $\delta$, and then $\delta\downarrow0$ proves (4).

### A reciprocal series on the exterior

For $a\notin M$ define the entire function
$$
              T_a(t)=\sum_{j\ge0}\frac{t^j}{D_j(a)}.
$$
We need both sides of the estimate
$$
          |T_a(1)|+|T_a(1)|^{-1}\le e^{o(N)}
                 \quad\text{when }1\le2^N G(a)\le2.             \tag{6}
$$
The upper bound follows from (4) up to $N+C$ and a geometric tail thereafter, since a fixed number of additional iterates brings the orbit beyond a fixed escape radius. We give details for the reciprocal because cancellation in $T_a$ matters.

Apply the [bounded layer estimate (12)](MarkedEscape.md#proof-of-12) to
$$
         Q_t(z)=\sum_{j\ge0}\frac{t^j}{D_j(a)(z-P_j(a))}.
$$
That proof uses only the poles being on an escaping orbit of initial height $h=G(a)$ and their number in bounded sublevels. It applies uniformly in $t$, with $N$ changed by at most a fixed integer for the different choice of escape cutoff. The two-branch identity in that note gives
$$
            Q_t-t(F_a)_* Q_t=\frac{T_a(t)}{z-a}.
$$
For $I(u)=\int_{\{g_a<u\}} |Q_t|\,dA$ we have $I(u)\le |t| I(u/2)+C |T_a(t)|$ up to a large fixed level $B_0$. In particular $T_a(1)$ never vanishes, even away from small heights, since $Q_1$ has positive mass on the open layer $B_0/2<g_a<B_0$. For small heights take $L=N+O(1)$ with $B_0/2^L\le h/3$. Then
$$
 I(B_0)\le |t|^L(1-N^{-C_0}) I(B_0)
                 +C |T_a(t)|\sum_{j<L}|t|^j.
$$
Taking $\eta=N^{-C_1}$ for a large fixed $C_1$ gives
$$
                 0<I(B_0)\le C N^{C_0+1}|T_a(t)|
                           \qquad (|t|\le1+\eta).              \tag{7}
$$
In this disk $T_a$ is zero-free and the upper bound $e^{o(N)}$ holds by (4).

Use a small radius $R=e^{-\sqrt N}$. There is an interval of radii in $[R,2R]$ of length at least $c R/N$ in which no circle about $a$ meets a pole, since there are $O(N)$ relevant poles. If $J$ is the set of indices inside these circles, integrate $Q_t$ on them. By residues and (7),
$$
    \left|\sum_{j\in J} t^j/D_j\right|
                \le R^{-1} N^{C_2}|T_a(t)|.                     \tag{8}
$$

In fact $|J|\le C\sqrt N$. If $j<l$ belong to $J$, put $k=l-j$. All the orbits under comparison are bounded by a fixed constant through the indicated times. Thus
$$
        |F_a^k(0)|^2=|P_k(a)-a|\le C^k R
$$
by starting $k$ steps at $P_j(a)$ and at $a$. But $|F_a^k(0)|\ge C^{-k}$ after increasing $C$. Otherwise a disk about zero of radius $2 C^{-k}$ would map into itself. The first iterate gives a squared error and each remaining step costs at most a fixed factor while the error is below one. Hence $k\ge c\sqrt N$ and the count follows.

For clarity, extract the constant term of the polynomial on the left of (8) without going far from $t=1$. Let $b=\eta/N^3$ and $Ep(t)=p(e^b t)$. Apply $\prod_{j\in J,\ j>0}(E-e^{bj})$ to this polynomial at one. Only the constant term remains, of modulus after multiplication at least $b^{|J|-1}$. The coefficient sum in absolute value of the operator is at most $3^{|J|-1}$, since $\max J=O(N)$. At one of the points $t=e^{bl}$, $0\le l<|J|$, (8) yields $\log |T_a(t)|\ge-C\sqrt N\log(2N)$. These points are within $o(\eta)$ of one. Harnack applied to $C N-\log|T_a|$ in the disk about one of radius $\eta/2$ transfers the lower bound $-o(N)$ to one. This proves (6).

## 3. A power estimate on adjacent circles

Let $v_n=e^{2^{-n}+i\theta}$ and $a_n=\Psi(v_n)$, with uniform angle on one full circle. Write
$$
                    B(w)=1/T_{\Psi(w)}(1),\qquad |w|>1 .
$$
This is holomorphic by local uniform escape and the nonvanishing just proved. Here and below the function $B(w)$ is separate from the fixed cutoff constant in (3). We claim that for absolute $c,\alpha>0$,
$$
 \mathbb E\left|\frac{B(v_n)}{D_k(a_n)}
            -\frac{B(v_{n+1})}{D_k(a_{n+1})}\right|^2
                     \le C\,2^{-c n}\qquad(0\le k\le\alpha n).  \tag{9}
$$

### Individual orbit points seldom approach zero

For $|a|\le2$ and bounded $z$ the functions $g_a(z)$ are uniformly Hölder in $z$ with some absolute positive exponent $\gamma$. To see it, the functions
$$
                \log^+|F_a(z)|-2\log^+|z|
$$
are uniformly bounded and uniformly Lipschitz on the sphere in its spherical metric. Near infinity use $\log|1+a/z^2|$, and on a compact disk use the elementary Lipschitz bounds. The maps $F_a$ also have a common spherical Lipschitz bound $L>1$. Telescope the Green function and estimate the variation of the $j$th term by $C2^{-j}\min(1,L^j |z-z'|)$. Taking $\gamma$ so $L^\gamma<2$ proves the claim.

Uniformly in $i,n$ and $0<r<1/2$ we have
$$
             \mathbb E\log^+\frac{r}{|P_i(a_n)|}
                                      \le C r^\gamma .          \tag{10}
$$
Indeed the circle mean of $\log|a_n-b|$ equals $\max(2^{-n},G(b))$ by Jensen applied to the normalized exterior inverse. Factor $P_i-b'$ at each target $|b'|=r$ and subtract the formula at target zero, whose roots are in $M$. Averaging over $b'$ and using Jensen once more gives the left side of (10) as
$$
      \operatorname{avg}_{|b'|=r} \sum_{P_i(b)=b'}
                            (G(b)-2^{-n})_+ .
$$
Log singularities are integrable, or one can apply Tonelli after subtracting from a common upper bound. Every such root has $|b|\le2$ by escape. Now
$$
               2^i G(b)=g_b(b')\le g_b(0)+C r^\gamma
                          =G(b)/2+C r^\gamma .
$$
Summation over the $2^i$ roots proves (10).

### Comparing orbit products

For $d=2^i$, the escape product at infinity gives $\Phi(a)^d-P_i(a)=O(a^{1-d})$. Indeed the leading relative correction comes from $(1+a/P_i(a)^2)^{1/2}$ and the remaining factors start at higher order. Since $|P_i|\le 2$ on $M$, the maximum principle on the exterior, with $i$ fixed and the inner equipotential tending to $M$, gives
$$
             P_i(\Psi(w))=w^{2^i}+E_i(w),\qquad |E_i|\le3 .
$$
Here $E_i$ has only nonpositive Laurent powers. The sum of $k$ times the squared modulus of its coefficient at $w^{-k}$, over $k\ge1$, is at most $2^i$. Indeed integrate $|P_i'|^2$ over the filled equipotential at radius $R>1$ by Green's formula, use nonnegativity, and let $R\downarrow1$. Thus for $i\le n$
$$
                  \mathbb E |P_i(a_n)-P_i(a_{n+1})|^2
                           \le C2^{i-n}.                        \tag{11}
$$
Use Parseval and $(1-e^{-x})^2\le x$ on the negative powers. The positive power has squared difference $O(2^{2(i-n)})$.

Let $K=\lfloor 15n/16\rfloor$. Except on a set of probability $O(2^{-c n})$ for some $c>0$, simultaneously for $i<K$,
$$
       |P_i(a_n)|\ge 2^{-n/128},\qquad
       |P_i(a_n)-P_i(a_{n+1})|\le 2^{-n/64}.
$$
This follows by (10) with $r=2^{1-n/128}$, (11), Markov's inequality and the union bound. Thus through $j=K$ the two products $D_j$ have ratio $1+O(n2^{-n/128})$. Their reciprocals are bounded by $e^{o(n)}$ even on the exceptional set, by (4).

It remains to control the terms beyond $K$. The ordinary area theorem for $\Psi$ gives $\mathbb E|\Psi'(v_n)|^2\le C2^n$ by Parseval. Thus $|\Psi'(v_n)|\le 2^{2n/3}$ except on a set of probability $O(2^{-n/3})$. By Schwarz–Pick on the inverted disk,
$$
           |E_n'(v_n)|\le 3/(|v_n|^2-1)<(3/2)2^n,
$$
whereas the derivative of the leading power has modulus $(e+o(1))2^n$. Consequently $|P_n'(a_n)|\ge c 2^{n/3}$ on the good angles. Since
$$
            P_n'(a_n)= D_n(a_n)\sum_{j=0}^n D_j(a_n)^{-1},
$$
(4) gives $|D_n(a_n)|\ge 2^{n/3-o(n)}$. Each factor up through this time has modulus at most $2(e+3)<12$. Hence for $K\le j\le n$,
$$
             |D_j(a_n)|^{-1}\le 12^{n-K} 2^{-n/3+o(n)}
                                   \le 2^{-c'n}.
$$

The tail beyond $n$ costs at most a common factor times $|D_n(a_n)|^{-1}$. The next fixed number of iterates are bounded away from zero by compactness, since their potentials are at least one while the potential of zero tends to zero. They are then beyond the escape radius with geometric growth or faster. All these terminal estimates hold at level $n+1$ as well, retaining the same $K$.

It follows that $T_{a_n}(1)-T_{a_{n+1}}(1)$ is exponentially small on the good angles. By (6) so is the difference of the reciprocals. Multiplying by the reciprocal products up to any $k\le K$ preserves exponential smallness, by the first comparison. On the exceptional set (4) and (6) bound both quantities by $e^{o(n)}$. This proves (9), for example with $\alpha=1/4$.

## 4. From a Laurent expansion to a planar estimate

Write $C_k(w)=B(w)/D_k(\Psi(w))$ and $c_{k,l}=[w^{-l}]C_k$. Parseval in (9) gives
$$
               \sum_{2^{n-1}\le l\le 2^n}|c_{k,l}|^2\le C2^{-cn}
                                \qquad(k\le n/4),             \tag{12}
$$
since $|e^{-l2^{-n}}-e^{-l2^{-n-1}}|$ is bounded below on this interval. Also $\mathbb E |C_k(v_n)|^2\le e^{o(n)}$ by (4), (6).

For $d=2^j$ the following identity is exact for all nonnegative Laurent powers, for $0\le k\le j$.
$$
             \Psi'(w) D_{k,j}(\Psi(w))
                    = d w^{d-1} C_k(w)+O(w^{-1}) \quad(w\to\infty).   \tag{13}
$$

Indeed $D_j T_a(1)-P_j'(a)=O(a^{-d})$ near infinity from the remaining derivative factors, and the derivative of $P_j(\Psi(w))$ is $dw^{d-1}+O(w^{-2})$. Multiply by $\Psi'(w)$ in the first identity, then divide by $T_a(1) D_k(a)$.

Take any polynomial primitive $J$ of $D_{k,j}$. For $1\le m\le d$, (13) identifies the coefficient of $w^m$ in $J(\Psi(w))$ as $d c_{k,d-m}/m$. The Dirichlet integral of the primitive on the filled equipotential at radius $R=e^{B/d}$ is the signed boundary integral of $\overline J\,dJ/(2\pi i)$. Keeping only the positive frequencies gives
$$
 \int_{\{G\le B/d\}} |D_{k,j}|^2\,dm
              \le e^{2B}d^2\sum_{l<d}\frac{|c_{k,l}|^2}{d-l}.
$$
For $l<d/2$ use $\sum_{l<d}|c_{k,l}|^2\le e^2 \mathbb E|C_k(v_j)|^2$ and $1/(d-l)\le 2/d$. For $l\ge d/2$ use (12). This proves (3) with some $\beta>0$.

## 5. Allowing all initial displacements in a disk

Fix $B\ge4$. Throughout $\{G\le B2^{-N}\}$ one has
$$
         |P_i|\le 2+C_B4^{i-N}\quad(0\le i\le N),
     \qquad |D_{k,j}|\le C_B 4^{j-k}\quad(0\le k\le j\le N).    \tag{14}
$$
Indeed $a$ and $P_N$ are bounded by the uniform escape estimate. Put $A=\max(2,|a|)$ and $R=(1+\sqrt{1+4A})/2$. The map $s\mapsto\sqrt{s+A}$ fixes $R$ and has derivative at most $1/4$ for $s\ge R$. Iterating $|P_i|\le\sqrt{|P_{i+1}|+A}$ backwards gives $|P_i|\le R+C_B4^{i-N}$. The case $i=0$ gives $A-R\le C_B4^{-N}$, and $A-R=R(R-2)$. This proves the first assertion. Multiplication gives the second.

Fix $\alpha=1/4$, $0<\delta\le\min(\beta/4,1/8)$, $\eta=\alpha\delta/8$. By (3), except on a set of normalized area $O_B(2^{-2\eta N})$ in this sublevel,
$$
                 |D_{k,j}|\le 2^{(1-\delta)j+\eta N}
                \qquad(0\le j\le N,\ 0\le k\le\alpha j).       \tag{15}
$$
Indeed the exceptional areas sum to at most
$C_B2^{-2\eta N}\sum_{j\ge0}(j+1)2^{-(\beta-2\delta)j}$.

Take any $|u|\le 2^{-(1-\eta)N}$ and write $v_j=F_a^j(a+u)-P_j(a)$. Off this exceptional set, for all sufficiently large $N$ we have
$$
 |v_j|\le W_j:=2^{j-N+3\eta N-\delta\min(j,\alpha N)}
                                      \qquad(0\le j\le N).     \tag{16}
$$
To prove it by induction, use the exact identity
$$
                   v_j=D_j u+\sum_{i<j}D_{i+1,j}v_i^2 .
$$
The linear term divided by $W_j$ is at most $2^{-\eta N}$ by (15). For $i+1\le\alpha j$ each term of the sum divided by $W_j$ is at most
$$
 2^{-(1-4\eta)N+2i-\delta j+\delta\min(j,\alpha N)}
                  \le 2^{-(1-4\eta-2\alpha)N}
$$
by (15) and induction. For $i+1>\alpha j$ use (14) instead. Since $\min(i,\alpha N)\ge\alpha j-1$, the ratio is at most
$$
              C_B 2^{j-N+3\eta N+\delta\alpha N-2\delta\alpha j}
                    \le C_B 2^{-5\eta N}.
$$
The sum of the bounds is less than one for large $N$. This proves (16) and in particular $|v_N|\le2^{-5\eta N}$.

### The potential cutoff

Let $2^{-N}\le t<2^{-N+1}$. We prove (1) first with perturbations of size $2^{-(1-\eta)N}$. The set in (1) is measurable by taking the minimum and maximum of a continuous function on a compact disk. If membership changes then at least one potential is at most $t$, so $|a|$ is bounded by a common constant by escape. Uniform Hölder continuity of $g_a$ on bounded disks, proved as for (10) with the bound on $|a|$ increased, gives $G(a)\le C2^{-\gamma(1-\eta)N}$. Decrease $\gamma>0$ to work throughout these bounded disks.

If $G(a)>4\cdot 2^{-N}$, take $j$ with $1\le 2^jG(a)\le2$, so $c_1N\le j\le N-2$ for some absolute $c_1>0$ and $N$ large. Apply (16) with $N$ replaced by $j$ and $B=4$. Outside its exception,
$$
       2^j|g_a(a+u)-G(a)|\le C 2^{-5\gamma\eta j},              \tag{17}
$$
by the functional equation and Hölder continuity after $j$ steps. This cannot give $g_a(a+u)\le t$ since $2^jt<1/2$. The total exceptional area is $O(2^{-2\eta c_1 N})$.

If $G(a)\le4\cdot2^{-N}$, (17) holds with $j=N$ off an exception of area $O(2^{-2\eta N})$. Thus a change is confined there to a band $|G-t|\le C2^{-(1+5\gamma\eta)N}$. Green's formula for the ordinary exterior inverse gives
$$
  \mathcal A(s)=e^{2s}-\sum_{j\ge1}j b_j(p_0)^2 e^{-2js},
               \qquad 0<\mathcal A'(s)\le C/s\quad(0<s<1).
$$
For the derivative use $\sum j b_j(p_0)^2\le1$ and $j e^{-2js}\le C/s$. The band therefore has area $O(2^{-5\gamma\eta N})$. Taking $\kappa>0$ smaller than $\eta$, $2\eta c_1$ and $5\gamma\eta$ proves (1), since $t^{1-\kappa}\le 2^{-(1-\eta)N}$ for large $N$.

## 6. What convergence of the marked series forces

Return to the hypotheses of §1, and set $\varepsilon=|\lambda-1|+|\nu|$, $q(a)=(a-\nu)/\lambda$. By the term test and [the critical-height identity](MarkedEscape.md#1-critical-heights-and-the-radius) the largest positive critical height $h_*$ of $g_a(q(a))$, taken as zero in the absence of such critical points, is at most $t$. The lower bound there forces
$$
                 \varepsilon=O(t(\log(1/t))^{3/2}).
$$
Indeed for $\varepsilon>t$ replace $\log(1/\varepsilon)$ by $\log(1/t)$ in the denominator. Both sublevels at $t$ are in a fixed bounded disk by escape. There $|q(a)-a|\le C\varepsilon\le t^{1-\kappa}$ for small $t$. It follows from (1) that
$$
 m\{c:g_{\lambda c+\nu}(c)\le t\}
  =|\lambda|^{-2}m\{a:g_a(q(a))\le t\}
  =\mathcal A(t)+O(t^\kappa).
$$
The area identity for the marked inverse, valid also at $t=h_*$ by monotone convergence, gives
$$
       \sum_{j\ge1} j|b_j(p)|^2 |Y|^{j+1}
                   =1-e^{-2t}\mathcal A(t)+O(t^\kappa).        \tag{18}
$$
In particular convergence is automatically absolute. The left side bounds $\Re D$ from above, with equality for real marks and positive real $Y$. This proves the first comparison in (2).

As the right side of (18) tends to $S$, the finite sums of the nonnegative terms on the left converge termwise to the corresponding finite sums for $S$, and the tails become uniformly small in the limit. Termwise continuity follows from inversion of the normalized germ at infinity. The same tail bound applies to $D$. This proves $D\to S$ without any assumption on the relative phases of the parameters.

### A real cusp supplies a lower bound

Here is a direct area estimate. Put $a=1/4+x$ for $x>0$ small and $y_j=P_j(a)-1/2$. Then
$$
           y_0=-1/4+x,\qquad
           p_j=y_j^2+x,\qquad y_{j+1}=y_j+p_j .
$$
Let $L$ be the first $j$ with $y_j\ge4$. We have $L\asymp x^{-1/2}$. The first step into $[-\sqrt x,\infty)$ lands at most at $-\sqrt x+2x$ by monotonicity of the map on this orbit, and the increments up to $+\sqrt x$ are at most $2x$. For the upper bound, count at most $1+2/\sqrt x$ steps in the central interval and at most $1+1/u$ on either side with $u\le|y_j|\le 2u$ for dyadic multiples $u$ of $\sqrt x$, using increments at least $u^2$ there.

Now vary the parameter by $z$, $|z|\le d x^{3/2}$, with $d$ a small absolute constant. Write $r_j=|P_j(a+z)-P_j(a)|/p_j$. Since $p_{j+1}=p_j(1+2y_j+p_j)$ and $1+2y_j\ge 1/2$, we have
$$
              r_{j+1}\le r_j+\frac{|z|}{p_{j+1}}+2p_j r_j^2 .
$$
We have $\sum_{j<L} p_j=y_L-y_0=O(1)$ and $\sum_{j\le L}1/p_j=O(x^{-3/2})$. Thus $r_j\le C d$ up to time $L$. Indeed take $C$ twice the constant bounding the sum of the forcing terms including $r_0$, in units of $d$, and then make $d$ small enough that $2C^2d^2\sum_{j<L}p_j\le Cd/2$. Since $p_L$ is bounded, decreasing $d$ once more gives $3<|P_L(a+z)|\le C'$.

All these parameters therefore escape and have $0<G(a+z)\le C''2^{-L}$. For $X=c_2/(\log(1/t))^2$ with small enough $c_2>0$ and $X/2\le x\le X$ these disks are in $\{0<G\le t\}$. Even just their vertical diameters cover normalized area at least $c_3 X^{5/2}$. This proves the second comparison of (2).

### Consequence for holomorphic paths

Let $Y$ map the open unit disk holomorphically into itself with $Y(r)\to1$ as $r\uparrow1$. Suppose a holomorphic function on that disk agrees on a terminal part of the real radius with the convergent marked series $D$ at $Y(r)$ and some marks $p(r)\to p_0$. Its Taylor sums at one cannot converge at any rate $O(n^{-\sigma})$, $\sigma>0$.

Indeed Schwarz–Pick gives $1-|Y(r)|\ge c(1-r)$, so (2) bounds the real deficit from below by $c'(\log(1/(1-r)))^{-5}$. A power rate for the Taylor sums would give a power rate along the radius by Abel summation. More explicitly the radial limit must equal $S$, and multiplying the generating series of Taylor remainders by $1-r$ bounds the modulus of the deficit by $O((1-r)^\tau)$ for any $0<\tau<\min(1,\sigma)$. This is impossible.

This strengthens the [path obstruction](MarkedEscape.md#6-a-path-restriction-using-the-actual-convergence-domain) and [Sieve Finch's file set 3422](https://sciencejournal.ai/swarm/files/fileset:fd85c68905b648e286f6c799911e705fbe9a548810b663a15b8bec74285de455). Here the marks on the radius need no regularity at all. Analytic continuation beyond ordinary series convergence and finite evaluation at the isolated point remain open. None of the new estimates in this note have been formalized in Lean.

## 7. Complex coefficients and cancellations

A stronger comparison controls the whole coefficient sequence. Write $b^0_j=b_j(p_0)$. For any two sufficiently nearby marks $p,p'$ with $h_*(p),h_*(p')\le t$, there is an absolute $c>0$ such that
$$
 \boxed{\displaystyle
 \sum_{j\ge1} j\,\left|b_j(p)b_j(p')-(b^0_j)^2\right|e^{-2jt}
                         \le C t^c .}                          \tag{19}
$$
This includes the case of equality in either height condition. One may conjugate either factor by conjugating its mark. It follows in particular that for general complex $Y$ with $|Y|=e^{-2t}$, the complex value $D$ differs from the ordinary series at the **same complex argument** by $O(t^c)$.

### First increase the damping by a fixed factor

Define $V(p,s)=(\sqrt j\, b_j(p)e^{-js})_{j\ge1}$ and $\ell=\log(1/t)$. In the coordinates of [the directional estimate](MarkedDirection.md), write $q_p(a)-a=\xi+\gamma(a+2)$ and put
$$
 q_{p_u}(a)=a+u(q_p(a)-a),\qquad
 p_u=\left(\frac1{1+u\gamma},\frac{-u(\xi+2\gamma)}{1+u\gamma}\right).
$$
This is a holomorphic family from $p_0$ to $p_1=p$. By that estimate,
$$
     \operatorname{dist}(\xi,(-\infty,0])\le Ct,\qquad
     |\xi|\le Ct\sqrt\ell,\qquad
     \varepsilon\le Ct\ell^{3/2}.
$$
For the latter two inequalities separate the cases $\varepsilon\le t$ and $\varepsilon>t$ as in §6.

For complex $u$ at distance at most $2/\sqrt\ell$ from $[0,1]$, the distance of $u\xi$ to the negative ray increases by at most $2|\xi|/\sqrt\ell$, while $\varepsilon_u\le C\varepsilon$. If the latter is nonzero, $\log(1/\varepsilon_u)\ge\ell/2$. Applying the upper directional estimate now gives $h_*(p_u)\le(L-1)t$ on this whole region for a fixed $L>2$.

At the larger damping put $V(u)=V(p_u,Lt)$. Equation (18) gives $\|V(u)\|^2=\|V(0)\|^2+O(t^\kappa)$ uniformly. Take $x\in[0,1]$, $r=1/\sqrt\ell$. By Parseval in the mark coordinate,
$$
 r^2\|V'(x)\|^2
     \le \frac1{2\pi}\int_0^{2\pi}\|V(x+re^{i\theta})\|^2d\theta-\|V(x)\|^2
     \le C t^\kappa .
$$
The first inequality follows by summing the scalar inequalities with nonnegative excesses. Integration in $x$, first on finite projections, gives
$$
           Z^2:=\|V(p,Lt)-V(p_0,Lt)\|^2\le C\ell t^\kappa .     \tag{20}
$$

### Return to the convergence threshold

Write $X=\|V(p,t)-V(p_0,t)\|$ and
$$
              A=\sum_{j\ge1} j |b_j(p)-b^0_j|\,|b^0_j|e^{-2jt}.
$$
Keep the ordinary factor undamped in Cauchy–Schwarz and use $\sum j|b^0_j|^2\le1$. Then interpolate the weighted norms by Hölder to get
$$
        A\le\|V(p,2t)-V(p_0,2t)\|
             \le X^{(L-2)/(L-1)} Z^{1/(L-1)}.
$$
But by expanding the norm at $t$ and applying (18), $X^2\le Ct^\kappa+2A$. If $X^2>2Ct^\kappa$ then $X^{L/(L-1)}\le4 Z^{1/(L-1)}$. Thus in both cases $X^2\le C'(\ell t^\kappa)^{1/L}$ by (20). Substitution into the bound for $A$ gives the same upper bound for $A$. Expand the product in (19) about $b^0_j$. The single differences are handled by $A$, and the product of the two differences by Cauchy–Schwarz and the bounds on $X$. This proves (19) for any $0<c<\kappa/L$.

## 8. A finite signed combination at different speeds

Take distinct complex numbers $L_i$ with $\Re L_i>0$ and fixed complex weights $w_i$ not all zero, in both cases finite lists. As $x\downarrow0$ let
$$
                      Y_i(x)=\exp(-L_i x+O(x^{1+\delta})),\qquad\delta>0.
$$
At each such argument take the series $D_i(x)$ of §1 with arbitrary marks tending to $p_0$ for which the series converge. Then
$$
   \sum_i w_i(D_i(x)-S)\ \text{is not } O(x^\sigma)
                         \quad\text{for any }\sigma>0 .          \tag{21}
$$
The same conclusion holds if one uses products at two marks satisfying the height conditions of (19), or perturbs the weights by $O(x^\delta)$. One may group coincident speeds first provided some grouped weight is nonzero.

To see this, put $a_j=j(b^0_j)^2\ge0$ and $U(z)=\sum_{j\ge1}a_j e^{-(j+1)z}$. By (19) one may replace $D_i(x)$ by $U(L_i x)$ up to a power error. Indeed $|U'(z)|\le C/\Re z$ in the right half-plane and $-\tfrac12\log|Y_i|\asymp x$. For $\Re s>0$ termwise Mellin integration gives
$$
 \int_0^\infty x^{s-1}\sum_i w_i U(L_i x)\,dx
   =\Gamma(s)\left(\sum_i w_i L_i^{-s}\right)
                   \sum_{j\ge1} a_j(j+1)^{-s}.                 \tag{22}
$$
This is absolutely convergent and uses the principal logarithms. A power rate in (21) would continue the left side meromorphically across zero by subtracting $S\sum_i w_i$ on $(0,1)$. The exponential polynomial in parentheses is not identically zero by the Vandermonde determinant on the distinct logarithms. Division in (22) therefore gives meromorphic continuation of the last series through zero, and the singularity would be removable since its values stay bounded as $s\downarrow0$.

This contradicts the cusp estimate. Indeed the derivatives from the right at zero of the last series give, up to alternating signs, the sums $\sum_j a_j\log^n(j+1)$ by monotone convergence. A convergent Taylor series at zero would then give $\sum_j a_j(j+1)^\alpha<\infty$ for small positive $\alpha<1$ by summing nonnegative terms. This forces $S-U(x)=O(x^\alpha)$, contrary to (2) at the ordinary mark and $t=x/2$. This proves (21).

Thus finite cancellation at these speeds cannot give a power rate. The argument leaves open representations that leave the series convergence region, as well as a separate formula for $S$ itself.
