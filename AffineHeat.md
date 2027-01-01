# Exact transport of the Laplace integral under an affine change

1 January 2027. Informal proof. Use $dm=dA/\pi$ and $P_0(c)=c,\ P_{n+1}(c)=P_n(c)^2+c$. Put $a=m(M)$, $N=2^{n+1}$ and
$$
 I_n(t)=\int_{\mathbb C}e^{-t|P_n(c)|^2}\,dm(c).
$$
There is a simple positive calculation of the preceding Laplace integral from the **unweighted** next fibers. For $n\ge0$ and $t>0$,
$$
 \boxed{\displaystyle I_n(t)=\int_{\mathbb C}\left(
       \sum_{P_{n+1}(c)=w} e^{-t|w-c|}-N e^{-t|w|}\right)dm(w).}        \tag{1}
$$
In particular the integral of the sum alone is $2N/t^2+I_n(t)$. All root sums count multiplicities. The individual summands on the right of (1) have no derivatives or critical-value factors. There is a second formula
$$
 I_{n+1}(t)=\int_{\mathbb C}\left(
       \sum_{P_n(c)^2=w} e^{-t|w+c|^2}-N e^{-t|w|^2}\right)dm(w).
                                                                        \tag{2}
$$
Both are special cases of a measure identity that also describes the terms produced by composing steps. The same identity leads to a [diffusion limit](SquareWalk.md) and a [curvature probability](ProjectiveArea.md). We identify the mass that still has to be evaluated.

## 1. The measure identity

Let $U,V$ be polynomials of degree $N$ with equal leading coefficients. Define
$$
 T_{U,V} f(w)=\frac1N\sum_{U(c)=w}f(V(c)).
$$
Its adjoint on measures transports an input by this random choice of root. Then
$$
 \boxed{\displaystyle T_{U,V}^*m=m+\frac1N V_*\big(|U'-V'|^2 m\big).}     \tag{3}
$$
This applies to all nonnegative Borel tests. For a bounded test of compact support the left integral is $N^{-1}\int f(V)|U'|^2\,dm$. Expand $U'=V'+(U'-V')$. The pure $V'$ term gives $m$ by change of variables. At regular values of $V$,
$$
      \sum_{V(c)=y}\frac{(U-V)'(c)}{V'(c)}=0.
$$
Indeed the numerator polynomial has degree at most $N-2$, so the partial fraction expansion of $(U-V)'/(V-y)$ has zero $1/c$ coefficient at infinity. This kills both cross terms after change of variables. Monotone approximation proves (3). In particular the excess is a positive measure. Take $U=P_{n+1},V=P_n^2$ and $f(w)=e^{-t|w|}$ to obtain (1). Exchanging the two polynomials and using $f(w)=e^{-t|w|^2}$ gives (2).

For $Y$ of degree $N>1$ let $Q_s(c)=Y(c)+sc$ and write $T_{s,t}=T_{Q_s,Q_t}$. Set $\mu_t=(Q_t)_*m$. Along a path $s_0,\ldots,s_k$ put $T_j=T_{s_{j-1},s_j}$ and $\delta_j=s_j-s_{j-1}$. Then
$$
 N\big((T_1\cdots T_k)^*m-m\big)
     =\sum_{j=1}^k|\delta_j|^2 (T_{j+1}\cdots T_k)^*\mu_{s_j}.           \tag{4}
$$
This is induction using (3). A product with no factors is the identity. These equations are local identities of Radon measures even if the total mass on the plane is infinite.

There is also a logarithmic reciprocity. For any $a,w$,
$$
 \sum_{Q_s(c)=w}\log|Q_t(c)-a|
     =\sum_{Q_t(c)=a}\log|Q_s(c)-w|.
$$
Exponentiation gives the absolute resultant divided by the common leading coefficient modulus to the power $N$. For $t\ne s$ the common product simplifies to
$$
   \frac{|t-s|^N}{|\operatorname{lc}(Y)|}
       \left|Q_s\left(\frac{a-w}{t-s}\right)-w\right|.
$$
This exact calibration sees only logarithmic tests. In particular it does not supply the squared distances in (2).

## 2. A uniform root limit including the small targets

For the rest of this note let
$$
        Y=Y_N=P_n^2/\Lambda_N,\qquad
        \Lambda_N\to+\infty,\qquad \log\Lambda_N=o(N).
$$
Write $G$ for the Green function of $M$ extended by zero and $\omega$ for harmonic measure at infinity. We will use the full-measure assertion for attracting components from [the exceptional set result](swarm/exceptional/ZeroExceptional.lean).

For any compact sets of $w,s$,
$$
  \nu_{N,s,w}=\frac1N\sum_{Q_s(c)=w}\delta_c
                     \longrightarrow\omega                            \tag{5}
$$
weakly, uniformly on those sets. In fact we may replace $\Lambda_N(w-sc)$ in the monic root equation by **any** varying affine polynomial with coefficients bounded by $\exp(o(N))$.

Here are the details. The roots stay in one disk by the escape inequality $|P_n(c)|\ge2(|c|/2)^{2^n}$ for $|c|\ge2$. Pass to a weakly converging subsequence. Its log potentials
$$
 U_N(c)=N^{-1}\log|P_n(c)^2+\Lambda_N(sc-w)|
$$
converge in $L^1_{\rm loc}$ to the potential $U$ of the limiting measure. This follows by truncating the negative logarithm at $-B$ and bounding the local $L^1$ error uniformly by integration on a disk of radius $e^{-B}$. The escape-rate formula gives locally uniform convergence of $U_N$ to $G$ outside $M$. The bound $U_N\le G+o(1)$ on compact sets follows from the uniform convergence of $2^{-n}\log^+ |P_n|$ to $G$. Thus $U\le G$ everywhere by subharmonicity and continuity of $G$.

If $U<0$ somewhere in $M$, there is a disk on which $U$ is bounded above by a negative constant. This disk lies inside $M$. On a smaller disk $U_N$ satisfies such a bound too, by the submean inequality on fixed-radius disks and local $L^1$ convergence. It follows that $P_n^2$ approaches an affine polynomial there with exponentially small error. The coefficients of the affine polynomials stay bounded since $|P_n|\le2$. Take a subdisk in an attracting component, pass to a convergent subsequence of coefficients and fix the residue of $n$ modulo the period $p$. At each parameter in this subdisk $P_{n+1}=P_n^2+c$ converges to a periodic point. Consequently some affine function $L(c)$ satisfies $f_c^p(L(c))=L(c)$ as a polynomial identity, where $f_c(z)=z^2+c$. This is impossible by degree, also for a constant $L$. Hence $U=G$ everywhere. Taking the distributional Laplacian identifies the weak limit and proves (5) by the sequence criterion.

## 3. The limiting excess

Use $m_M=\mathbf1_M m$, and denote the pushforward under multiplication by $s$ by $s_\#$. For bounded sequences $s_N\to s$,
$$
         \mu_{s_N}\longrightarrow s_\#m_M                            \tag{6}
$$
vaguely. Indeed $Q_{s_N}(c)\to sc$ on $M$ while $|Q_{s_N}(c)|\to\infty$ outside $M$. For bounded $s_N$ the preimages of a fixed compact set lie in a common compact set by escape. The assertion extends to continuous tests with a common bound $C(1+|w|)^{-3}$ and local uniform convergence, by the same escape estimate at infinity.

For (4) with a fixed finite path we get
$$
 N\big((T_1\cdots T_k)^*m-m\big)
      \longrightarrow
      \sum_{j=1}^k |\delta_j|^2
          (s_j)_\#m_M * (\delta_{j+1})_\#\omega *\cdots*
                              (\delta_k)_\#\omega .                   \tag{7}
$$
Indeed each transition adds $\delta_j c$ to $w$. A fixed number of transitions on a compact set converges on continuous tests to the corresponding independent additions by (5), iterating with locally uniform convergence. The tests stay compactly supported, uniformly at large $N$, since $|c|\le C(1+|w|)^{1/(N-1)}$ for all roots and bounded $s$. This latter bound follows at $|c|\ge4$ from
$$
    \frac4{\Lambda_N}(|c|/2)^N\le |w|+|s||c|.
$$
Equation (6) now gives (7).

Two examples are the path $1,0$, with limiting excess $a\delta_0$, and $1,0,1$, with limiting excess
$$
                          a\omega + m_M .
$$
In the former case the choice of $f(w)=e^{-|w|}$ gives $I_n(1/\Lambda_N)$, the left side of (1). Since $P_n$ is bounded on $M$ and escapes elsewhere, the integral tends to $a$. The physical steps (1) and (2) in scaled coordinates use $s=1/\Lambda_N$ and $0$ as endpoints. Dividing the excesses by the squared step size gives $I_n(1/\Lambda_N)$ and $I_{n+1}(1/\Lambda_N^2)$ on the two stated tests. Both tend to $a$ by the same dominance at infinity.

Every limiting excess in (7) has total mass $a\sum|\delta_j|^2$. The convergence is vague, so one cannot integrate the constant function before taking the limit. Measuring the density of $m_M$ near zero independently fixes its local normalization. To get the mass by (7) one still needs to integrate over the whole set or supply the size of the concentrated term.

## 4. Small degrees and a control

For $n=0$ the integral of the root sum alone in (1) is $4/t^2+1/t$. Indeed the two roots of $c^2+c=w$ are $-1/2\pm\sqrt{w+1/4}$. Pull back by $w=c^2+c$. The integrand becomes $e^{-t|c|^2}|2c+1|^2$, which gives this value by radial integration.

For $n=1$ the same integral is
$$
             \frac8{t^2}
             +\frac{\sqrt{\pi}}{2\sqrt t}
                    e^{-t/32}\mathcal I_0(t/32),                     \tag{8}
$$
where $\mathcal I_0(x)=\sum_{j\ge0}(x/2)^{2j}/(j!)^2$. Indeed set $z=(c+1/2)^2$ in $I_1(t)$ to obtain the measure $dm_z/(2|z|)$ with weight $e^{-t|z-1/4|^2}$. Along a line of angle $\theta$, the squared distance is $(r-\cos\theta/4)^2+\sin^2\theta/16$. Combining opposite rays and integrating the real Gaussian gives (8), since $\mathcal I_0$ is the angular mean of $e^{x\cos\theta}$ by its series.

The identity is sensitive to the choice of initial marks through the excess, while the reference integral is determined by the degree. See [the one-sign control](ProjectiveArea.md#3-a-control-with-one-changed-sign) for a different limiting area with the same total projective mass and all the late quadratic steps.
