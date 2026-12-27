# The thresholds at the negative tip are odd multiples of a common unit

Informal calculation, December 27. Use $dm=dA/\pi$, $a=m(M)$ and write $G$ for the exterior Green function extended by zero. In [CollisionDeterminant](CollisionDeterminant.md), the two [root sums](CollisionRoots.md) gave the profile
$$
   b(t)=m(M\setminus\Omega_t),\qquad
   \Omega_t=\{v_t>p_t\},\qquad v_t(c)=t|c|^2/2-G(c)
$$
where $p_t$ is the largest subharmonic minorant on the plane. Define
$$
   T(c)=\sup\{t>0:c\in\Omega_t\},\qquad
   S(c)=\sup_{y\ne c}\frac{G(y)}{|y-c|^2}\quad(c\in M).
$$
We use the extended nonnegative line, including zero as the supremum of the empty set. The sets $\Omega_t$ decrease with $t$. We know $S/6\le T\le 2S$ on $M$.

Take $\epsilon=2^{-n}$, $C=3\pi^2/8$ and
$$
           u=Cq^2\,4^{-j},\qquad q=1,3,5,\ldots,\qquad j\in\mathbb Z.
$$
For each fixed pair, [TipMass §§3–4](TipMass.md#3-the-centers-that-carry-the-mass) gives real centers $b_n=-2+\epsilon^2(u+o(1))$ of period $p=n+j+1$ and scales $\Delta_n\sim\epsilon^4 u4^{-j}$ with $\mathbf1_M(b_n+\Delta_n w)\to\mathbf1_M(w)$ in local $L^1$. Our first result is
$$
 \boxed{\qquad
         |c+2|^2 T(c)\longrightarrow\frac{\pi q}{4},\qquad
         |c+2|^2 S(c)\longrightarrow\frac{\pi q}{8},
         \qquad c=b_n+\Delta_n w                                     \qquad}       \tag{1}
$$
for every $w$ in an attracting component, uniformly on compact subsets there. In particular the factor two in $T\le2S$ is sharp.

For fixed $\tau>0$ put $\tau_*=\pi q/(4u^2)$. In the entire rescaled plane, including $w$ outside $M$,
$$
       \mathbf1_{\Omega_{\tau\epsilon^{-4}}}(b_n+\Delta_n w)
             \longrightarrow
              \begin{cases}
                 1&\tau<\tau_*,\\
                 0&\tau>\tau_*
              \end{cases}
     \quad\text{in local }L^1.                                                \tag{2}
$$
Below the threshold the whole of each compact set is eventually in the rescaled region. Above it the area of the region on each fixed compact set tends to zero faster than any power of $\epsilon$.

Here is the consequence for the scalar. Choose any $L>0$ avoiding all the displayed $u$ and put
$$
            A_n=\{L\epsilon^2<|c+2|<4L\epsilon^2\}.
$$
For every bounded continuous $\varphi$ on the nonnegative line, including the constant one,
$$
 \boxed{\displaystyle
  \lim_n\int_{M\cap A_n}\varphi(|c+2|^2T(c))\,\frac{dm(c)}{|c+2|^4}
        =\frac{a}{C^2}\sum_{q\ {\rm odd},\,q>0}
                          \frac{\varphi(\pi q/4)}{q^4}.}                       \tag{3}
$$
One may assign arbitrary bounded values to the integrand factor at infinite thresholds, since $M$ has full attracting area. The same formula holds with $2S$ in place of $T$. After normalization the law is explicit. It has probabilities $96/(\pi^4 q^4)$ and second moment $3/4$. The unnormalized mass is $2a/27$. In §5 we show the global error $t^2(a-b(t))$ has no finite limit, and evaluate all the Fourier coefficients of the relative contribution at the tip by Riemann zeta values. The total area remains unknown.

## 1. A local Green function calculation

Set $P_0(y)=y$, $P_{i+1}=P_i^2+y$, $f_y(z)=z^2+y$ and $g_y$ the dynamical Green function. We use the notation
$$
  d=\sqrt{2u/3},\qquad
  r_n=P_{p-1}'(b_n),\qquad J_n=(f_{b_n}^{p-1})'(b_n),\qquad
  \epsilon^2 r_n\to A,\qquad \epsilon^2 J_n\to B.
$$
By [TipMass (6)](TipMass.md#3-the-centers-that-carry-the-mass),
$$
        A^2=\frac{2\cdot4^j}{3u},\qquad B=3A/2,\qquad
        |B|=2^j/d,\qquad \Delta_n=1/(r_nJ_n).
$$
For complex $z$ write $\mathcal R(z)=|\Re\sqrt{-z}|$, independent of branch. If $y=-2+\epsilon^2(u+o(1))$, then locally uniformly in $v$,
$$
                \epsilon^{-1} g_y(\epsilon v)
                   \longrightarrow \frac12\mathcal R(d^2+v^2).       \tag{4}
$$

To see this, rescale the orbit starting with $y+\epsilon^2 v^2$. The limit after $n$ steps is
$$
                     2\cos\sqrt{2u/3+v^2}.
$$
Here is a proof with both variables. For $s,h$ near zero use $y=-2+4^{-n}s$ and $F_n(s,h)=f_y^n(y+4^{-n}h)$. These functions are uniformly bounded near zero by unrolling errors from the orbit $-2,2,\ldots$. In detail, for $b=4^{-n}(|s|+|h|)$ the errors satisfy $e_0\le b$ and $e_{i+1}\le4e_i+e_i^2+b$, so $e_i\le2\cdot4^i b$ for $i\le n$ by the estimate in [CollisionDeterminant §7](CollisionDeterminant.md#7-a-lower-bound-on-what-remains). For $n\ge1$ their constant terms are 2, their linear terms tend to $-2s/3-h$ by the derivative of the orbit, and
$$
          F_{n+1}(s,h)=F_n(s/4,h/4)^2-2+4^{-n-1}s .
$$
In each total degree $k>1$ this gives convergence by induction with linear factor $4^{1-k}$. The cosine above with $u,v^2$ replaced by $s,h$ has exactly the limiting recurrence and initial terms. Uniform boundedness gives convergence on a smaller polydisk and the recurrence extends this to all compact sets. Now $g_y$ converges uniformly to $g_{-2}$ by the ellipse comparison in [TipMass §6](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches), and $g_{-2}(2\cos\sqrt z)=\mathcal R(z)$. Use $f_y(\epsilon v)=y+\epsilon^2 v^2$ and divide by $2^{n+1}$ to get (4).

We will use two different bounds,
$$
      \mathcal R(d^2+v^2)\le |\Im v|,
               \qquad
      \mathcal R(d^2+v^2)\le\frac{|v|^2}{2d}.                       \tag{5}
$$
For the first, square both sides and use $|d^2+v^2|\le d^2+|v|^2$. For the second put $s^2=-d^2-v^2$, so $|v|^4=(d^2-|s|^2)^2+4d^2(\Re s)^2$. Also
$$
       \mathcal R(d^2+v^2)=|\Im(v^2)|/(2d)+O(|v|^4)\quad(v\to0).
$$

## 2. Uniform upper bound at every intermediate scale

Let $c=b_n+\Delta_n w$ with $w$ in any fixed compact set. Take $y$ with $l=|y-c|$ satisfying $l/\epsilon^4\to\infty$. We claim
$$
           \limsup\frac{\epsilon^4 G(y)}{l^2}\le
             H:=\frac{2^{-j} A^2}{4d}=\frac{\pi q}{8u^2}.            \tag{6}
$$
For $l/\epsilon^2$ bounded below, this follows from continuity at the tip and logarithmic growth at infinity. We may pass to subsequences with $l=o(\epsilon^2)$ and all scale ratios below having limits. Write
$$
     Y_k=f_y^{kp}(0),\qquad
     G(y)=2^{1-kp} g_y(Y_k),\qquad 2^{-p}=2^{-j-1}\epsilon .
$$
The two-variable convergence used in (4), now with $n+j$ in place of $n$, gives the Taylor estimate for $L'=|y-b_n|+|X|^2=o(\epsilon^2)$,
$$
      f_y^p(X)=r_n(y-b_n)+J_n X^2+O(\epsilon^{-4}(L')^2).            \tag{7}
$$
Indeed $f_y^p(X)=f_y^{p-1}(y+X^2)$ and the second derivatives in the two scaled arguments are uniformly bounded.

* If $l/\epsilon^3\to\infty$, (7) gives $Y_1=O(l/\epsilon^2)=o(1)$. By comparison with $g_{-2}$,
$$
           g_y(Z)\le |Z|/2+O(|Z|^2+\epsilon)\qquad(Z\to0).
$$
This follows by expanding the inverse cosine near zero. Thus $\epsilon^4G(y)/l^2=O(\epsilon^3/l+\epsilon^6/l^2)\to0$.

* If $(y-c)/\epsilon^3\to v\ne0$ finite, $Y_1/\epsilon\to Av$ by (7). Hence
$$
    \epsilon^{-2}G(c+\epsilon^3 v)
                 \longrightarrow 2^{-j-1}\mathcal R(d^2+A^2 v^2)     \tag{8}
$$
locally uniformly, including $v=0$ by (4). The second bound of (5) proves (6) here.

* If $l=o(\epsilon^3)$, put $x=l/\epsilon^4\to\infty$. Applying (7) twice gives
$$
           Y_1\sim A\epsilon^{-2}(y-c),\qquad
           Y_2\sim BA^2\epsilon^{-6}(y-c)^2.
$$
Indeed $|Y_1|^2\gg l$ with quotient tending to infinity, and $|Y_1|^2=o(\epsilon^2)$. Thus $|Y_2|\sim |B|A^2\epsilon^2 x^2=o(1)$. When $|Y_2|/\epsilon\to\infty$, the inverse cosine bound gives $\limsup g_y(Y_2)/|Y_2|\le1/2$. When that ratio $|Y_2|/\epsilon$ has a positive finite limit, (4) and the first estimate of (5) give the very same bound. Thus in these two cases
$$
      \limsup\frac{\epsilon^4G(y)}{l^2}
           \le 2^{-2j-2}|B|A^2=H.
$$
Finally if $|Y_2|/\epsilon\to0$, then $\epsilon x^2\to0$ and a third use of (7) yields $Y_3=O(\epsilon^2 x^4)=o(1)$. The inverse cosine bound gives
$$
        \frac{\epsilon^4 G(y)}{l^2}
              =O(x^{-2}+\epsilon x^2)=o(1).
$$
This proves (6) for every sequence under its hypotheses.

At the remaining scale, for $|y-b_n|\le R\epsilon^4$ with any fixed $R$,
$$
                G(y)=O_{R,k}(\epsilon^k)\qquad(k\ge1).               \tag{9}
$$
Indeed $Y_i=O_{R,i}(\epsilon^2)$ for each fixed $i$ by (7). Use $i=k$ in the formula for $G$.

## 3. A disk test that attains the factor two

For any holomorphic disk $f$ centered at $c$, holomorphic past the closed disk, the submean inequality gives
$$
     h_t(c):=v_t(c)-p_t(c)
          \ \ge\ \langle G(f)\rangle-G(c)-\frac t2\langle |f-c|^2\rangle ,
$$
where brackets denote the circle mean. For fixed $0<r<1$ set
$$
          F_r(z)=\frac{z}{\sqrt{1-rz}},\qquad
          f(z)=c+\epsilon^3\delta F_r(z).
$$
With $t=\tau\epsilon^{-4}$, divide by $\epsilon^2\delta^2$, take the lower limit as $n\to\infty$ and then as $\delta\downarrow0$. By (8), (9) and the expansion after (5), the result is bounded below by
$$
             H\langle |\Im(F_r^2)|\rangle
                      -\frac{\tau}{2}\langle |F_r|^2\rangle .
$$
The ratio of the two means tends to one as $r\uparrow1$. Indeed $\langle |F_r|^2\rangle$ diverges logarithmically, whereas
$$
        0\le |F_r|^2-|\Im(F_r^2)|\le |\Re(F_r^2)|
$$
has bounded mean. On the circle $F_r^2-1/(1-rz)$ is bounded uniformly for $r\ge1/2$ and $\Re(1/(1-rz))$ is positive of mean one. Thus for $\tau<2H$ choose $r$ sufficiently close to one, then $\delta$ small. For all sufficiently large $n$ we have $h_t(c)>0$ uniformly on every fixed compact set in $w$.

For $\tau>2H$ set
$$
      E_n(c)=\sup_y\big(G(y)-t|y-c|^2/2\big).
$$
Equations (6) and (9) imply $0\le E_n(c)\le C_k\epsilon^k$ for every $k$, uniformly on each such compact set. Indeed any positive values must have $|y-c|=O(\epsilon^4)$, since a sequence escaping this bound contradicts (6). The affine tangent plane to $t|\cdot|^2/2$ at $c$, translated down by $E_n(c)$, is an admissible minorant. Hence $0\le h_t(c)\le E_n(c)$. By [CollisionDeterminant (4)](CollisionDeterminant.md#1-the-region-seen-by-the-determinant)
$$
      \Delta(h_t+G)/(2\pi)=t\mathbf1_{\Omega_t}\,dm .
$$
Test with a smooth compactly supported cutoff in $w$, nonnegative and at least one on the compact set of interest. The integral of the absolute Laplacian of the cutoff in the $c$ plane is unchanged by scaling. Thus the rescaled area in question is at most $O_k(\epsilon^k/(t\Delta_n^2))$ for every $k$. This proves (2).

When $w$ lies in a fixed compact subset of the attracting locus, a whole disk of radius $\eta\epsilon^4$ about $c$ lies in $M$ for some $\eta>0$ and all sufficiently large $n$. This is the persistent trapping argument in [TipMass §4](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape), applied on finitely many neighborhoods. Thus for $\tau>2H$ the supremum $E_n(c)$ is exactly zero for large $n$, by applying (9) with $k>4$ on the remaining bounded annulus in the rescaled variable. Hence $S(c)\le t/2$, $T(c)\le t$ there. The lower assertion for $\tau<2H$ and $T(c)\le2S(c)$ now prove (1).

## 4. The resulting law and the residual area factor

For each odd $q>0$ there is exactly one integer $j$ with $L<Cq^2 4^{-j}<4L$. On the corresponding disk $|c-b_n|\le3\Delta_n$, the contribution to (3) tends to
$$
                 a\frac{u^2 16^{-j}}{u^4}\varphi(\pi q/4)
                      =\frac{a}{C^2q^4}\varphi(\pi q/4).
$$
Use the local area convergence in the introduction, (1) on the full area attracting locus, and bounded convergence on $|w|\le3$. Any finite set of these disks is disjoint for large $n$. By [TipMass (1)](TipMass.md), applied on this annulus with weight $|c+2|^{-4}$ after scaling, their limiting masses exhaust the total as we include all $q$. This proves (3). The stated normalization and second moment of the limiting law follow from the sums of the inverse fourth and second powers of the odd integers. We have not used convergence for an unbounded test.

In particular, for $\tau$ avoiding the countable set of $\tau_*$ in this annulus, the local contribution to $a-b(t)$ has limit
$$
 \lim_n\epsilon^{-8}m(M\cap A_n\cap\Omega_{\tau\epsilon^{-4}})
       = a\sum_{\substack{q>0\ {\rm odd}\\ \pi q>4\tau u^2}} u^2 16^{-j}.    \tag{10}
$$
This follows by the same exhaustion and (2). The right side has an explicit jump at each individual threshold since $16^j/q^3$ is distinct for distinct pairs by oddness. The unrestricted rescaled disk in (2) has an elementary area transition, while the root comparison in (10) includes only the part of that disk in $M$. Replacing one with the other loses exactly the factor we are seeking.

## 5. A global obstruction and closed values for the relative oscillation

Write $E(t)=a-b(t)$. There is **no** finite limit of $t^2E(t)$ at infinity. In particular the limiting function of the determinant ratio has no Taylor expansion through second order in $1/t$ at zero. To see this take a single $j,q$ and $0<\tau_1<\tau_*<\tau_2$. By nesting and (2),
$$
   \liminf_n 256^n\big(E(16^n\tau_1)-E(16^n\tau_2)\big)
                  \ \ge\ a u^2 16^{-j}.
$$
Indeed the whole contribution of this one disk survives in the difference. A finite limit $K$ would give $K(\tau_1^{-2}-\tau_2^{-2})$ on the left. Let both parameters approach $\tau_*$. More quantitatively the upper and lower limits of $t^2 E(t)$, if finite, must differ by at least $4a/(9\pi^2)$, by taking $q=1$ and using $\tau_*^2 u^2 16^{-j}=1/(6Cq^2)$.

There is a closed evaluation of each Fourier coefficient for the following relative statistic. Set $\alpha=\pi/(4C^2)$, take $t=16^n\tau$ and retain the band $1/R<4^n|c+2|<R$. For fixed $\tau>0$ avoiding $\alpha16^j/q^3$ for all $j,q$, let
$$
     W(\tau)=\lim_{R\to\infty}\lim_{n\to\infty}
        \frac{t^2}{a}m\{c\in M\cap\Omega_t:1/R<4^n|c+2|<R\}.
$$
Avoid band endpoints among the $u$. Exhaustion as in §4 and a geometric sum give
$$
  \begin{aligned}
    W(\tau)
       &=C^2\tau^2\sum_{q>0\ {\rm odd}}q^4
                  \sum_{j>\log_{16}(\tau q^3/\alpha)}256^{-j}\\
       &=\frac1{1530 C}\sum_{q>0\ {\rm odd}}
                       \frac{256^{\{\log_{16}(\tau q^3/\alpha)\}}}{q^2},
  \end{aligned}                                                                \tag{11}
$$
where braces mean fractional part. Use the second expression also at the exceptional parameters as a right-continuous convention. The sum is uniformly convergent. Thus for any $(\tau_n)$ tending to any $\tau>0$,
$$
               \liminf_n (16^n\tau_n)^2 E(16^n\tau_n)
                              \ge a W(\tau).
$$
Indeed take any finite set of disks for which the threshold is strictly higher than $\tau$, and apply (2) at a slightly higher fixed parameter. It follows by compactness of $[1,16]$ that $\liminf_{t\to\infty} t^2E(t)\ge a/4590$.

For $k\in\mathbb Z$ and $\omega=2\pi k/\log16$, direct integration in $x=\log_{16}\tau$ yields
$$
 \boxed{\displaystyle
   \int_0^1 W(16^x)e^{-2\pi i kx}\,dx
     =\frac{\alpha^{-i\omega}
              (1-2^{-2+3i\omega})\zeta(2-3i\omega)}
               {6C(\log256-2\pi i k)}.}                                  \tag{12}
$$
In fact the integral of $256^x e^{-2\pi i kx}$ on $[0,1]$ is $255/(\log256-2\pi i k)$ and the translation in (11) supplies the Dirichlet series over odd integers. No coefficient vanishes, since the absolute sum past $q=1$ is less than one. The mean is $1/(18\log256)$. These are finite expressions in the permitted operations. They evaluate the shape **relative to the total area**. For the actual mass in the growing bands each coefficient still carries the factor $a$. We have no estimate asserting that the bands account for the entire global error.
