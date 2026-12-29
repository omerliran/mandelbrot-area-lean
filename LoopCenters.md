# One constant on each sign loop

Informal proof, 29 December 2026. Use [Chords](Chords.md) at $0<t<\pi$ with $t/\pi$ irrational. Let $W=e^{2it}$, $d=2^{n+1}$. As a function of $z=e^{i\theta}$ a step function is to depend **only** on the $n+1$ signs
$$
              \operatorname{sgn}\sin(2^l\theta-t),\qquad 0\le l\le n .
$$
Thus the same constant applies to every gap in a loop. We use normalized circle measure, and write $f_k$ for the Fourier coefficient of $z^k$.

Determine $U=U_n$ by the $d$ linear conditions
$$
          U_0=0,\qquad U_k=\mathbf1_{\{k=1\}}\quad(1\le k<d),          \tag{1}
$$
where subscripts in (1) refer to Fourier coefficients. We show existence and uniqueness, a uniform bound $\|U_n\|_\infty\le\pi$, and, for almost every $t$,
$$
       \sup_{|z|=1}|U_n(z)-\psi_c(z)|\le C_t\eta_t^n,\qquad
                 c=\Psi(W),\quad 0<\eta_t<1.                         \tag{2}
$$
Here $\psi_c$ is the dynamical inverse exterior chart, and either incident value can be used at a jump. In particular
$$
                 \lim_n U_n(W)=\Psi(W).
$$
In [LogJumps](LogJumps.md) this value at finite depth is both an interpolation coefficient for prescribed logarithmic jumps and a covariance with an integer count. The convergence of these sums does not give a finite expression for the normalized area.

## 1. Two step functions giving a continuous curve

Every word gives one loop, of angular length $2\pi/d$. On that loop $z^d$ makes one positive turn, by [Chords §1](Chords.md#1-the-loops). Any step function of the word has opposite jumps at the two endpoints of each pair. If its Fourier coefficients at $1,\ldots,d-1$ vanish, the corresponding moments of its jump measure vanish. Invertibility of the paired difference matrix of powers $z^{-1},\ldots,z^{-(d-1)}$ from [Chords §2](Chords.md#2-a-stable-interpolation-problem) gives zero jump at each endpoint. Thus the function is constant. This proves that the map to the $d$ coefficients from 0 to $d-1$ is an isomorphism. The version with negative frequencies follows by conjugation.

Define another step function $V$ of the word, with mean zero and
$$
               V_{-j}=\frac{\mathbf1_{\{j=d-1\}}}{d-1}
                         \quad(1\le j<d).
$$
Both $U$ and $V$ are odd, by uniqueness and the symmetry extending a half turn, which changes just the first sign. We claim that
$$
                      H(z)=U(z)+z^d V(z)                             \tag{3}
$$
is continuous and matches at each pair. The measure $dU+z^d dV$ has opposite masses at paired endpoints, since $z^d$ is common to the two endpoints. Its coefficient at frequency $j$, $1\le j<d$, is proportional to
$$
                        j U_j+(j-d)V_{j-d}=0.
$$
Apply the same invertible matrix to conclude that the measure is zero. This proves continuity. The word on one side of an endpoint agrees with the word on the opposite side of its partner. This gives matching too.

In particular $H$ runs around a circle of center $U$ and radius $|V|$ on each loop. Differentiating gives $\partial_\theta H=i d z^d V$, or
$$
      U_k=(1-k/d)H_k,\qquad V_{k-d}=(k/d) H_k\qquad(k\in\mathbb Z).
                                                                        \tag{4}
$$
Also $H_0=H_d=0$, using the two mean conditions, and $H_1=d/(d-1)$.

## 2. A maximum principle

Write $\Lambda$ for the Fourier multiplier $|k|$. In distributions we have
$$
             \tfrac12(\Lambda U+z^d\Lambda V)=z.                      \tag{5}
$$
Indeed its multiplier on $H_k$ is $\tfrac12(|k|(1-k/d)+|k-d|k/d)$. This vanishes outside $0<k<d$ and equals $k(1-k/d)$ inside that interval. Use (1) and (4).

Take a phase $\xi$ other than the finitely many values of $z^d$ at the endpoints. Set $G=U+\xi V$. Choose a word at which $|G|$ is maximal and take the point $z=e^{i\theta}$ on that loop with $z^d=\xi$. By (5),
$$
       z=\frac1{8\pi}\int_0^{2\pi}
                \frac{G(z)-G(e^{ix})}{\sin^2((\theta-x)/2)}\,dx .    \tag{6}
$$
Here the numerator vanishes in a neighborhood of the singular point. For any step function the kernel formula for $\Lambda$ holds off the jumps. For instance, subtract its Poisson average at radius $r$ from its value, divide by $1-r$, and take $r\uparrow1$. This gives $\Lambda$ in distributions and the displayed formula for $\Lambda/2$ locally uniformly off the jumps.

Rotate both sides so that $G(z)$ is nonnegative real. In the real part on the right pair $x$ with $x+\pi$. The two numerators are nonnegative and sum to $2|G(z)|$ by oddness. The smaller kernel integrated over any interval of length $\pi$ is
$$
         \int_0^\pi\frac{dx}{\max(\cos^2(x/2),\sin^2(x/2))}=4 .
$$
Thus $1\ge |G(z)|/\pi$. Vary $\xi$ and use continuity in the phase to get
$$
                      |U|+|V|\le\pi
$$
on every word. This estimate does not require any minimum gap.

## 3. A comparison in Fourier coefficients

Recall the form from [Chords §2](Chords.md#2-a-stable-interpolation-problem)
$$
        \mathcal B_d(f)=\sum_{k\in\mathbb Z} w_k |f_k|^2,\qquad
                       w_k=\frac{k(k-d)}d .
$$
For a continuous matched $H^1$ function $f$, this form is the sum of the corresponding integrals on the loops. At a jump the values agree and the loop has frequencies in $d\mathbb Z$, using the angular length along the loop. Thus it is nonnegative. Equation (3) has only frequencies $0,d$ on each loop. Both have weight zero, so polarization gives the exact equality
$$
                     \mathcal B_d(H-f)=\mathcal B_d(f).                \tag{7}
$$

At a good $t$ write $\psi=\psi_c=z+\sum_{k\ge1}b_k z^{-k}$ and take
$$
       Q=z+\sum_{1\le k<d} b_k z^{-k},\qquad
       J_n=d^{-1}\|\partial_\theta Q\|_2^2 .
$$
By [LandingRegular](LandingRegular.md) we can fix $0<\epsilon<1/2$ with $\sum k^{1+2\epsilon}|b_k|^2<\infty$. This gives $J_n=O_t(d^{-2\epsilon})$ and $\|Q-\psi\|_\infty=O_t(d^{-\epsilon})$.

There exists a correction $T$ so $f=Q+T$ is matched and
$$
              A_T=d\|T\|_2^2+d^{-1}\|\partial_\theta T\|_2^2
                         \le C_t(n+1)^3 d^{-2\epsilon}.               \tag{8}
$$
Indeed $\psi$ matches by [LandingPairs](LandingPairs.md). The sum of squared errors of $Q$ from $\psi$ over all the endpoints is $O_t((n+1)d^{-2\epsilon})$. At each rank, the endpoints form one grid of size $v\le d$. For each residue modulo $v$ the sum of $k^{-1-2\epsilon}$ over that residue at $k\ge d$ is at most $C_\epsilon d^{-2\epsilon}/v$. Apply discrete Parseval and Cauchy–Schwarz. Use disjoint linear tents to restore the values at the endpoints, with half-width $c_t/(d(n+1)^2)$ by the minimum gap estimate of [Chords §3](Chords.md#3-pointwise-convergence), choosing $c_t$ sufficiently small. This gives (8).

The area theorem gives $\mathcal B_d(Q)\le J_n$, and $\sum |w_k||T_k|^2\le C A_T$. For the mixed term in $\mathcal B_d(f)$, Cauchy–Schwarz gives the bound
$$
         \|\partial_\theta Q\|_2
               \big(\|T\|_2+d^{-1}\|\partial_\theta T\|_2\big)
                    \le C\sqrt{J_n A_T}.
$$
In (7) the part on $1\le k<d$ on the left has magnitude at most $C(d^{-2}+A_T)$, since there $H-Q$ has just the mode $z/(d-1)$. Therefore
$$
          \sum_{k<0\text{ or }k>d} w_k |H_k-Q_k|^2
                         \le C(J_n+A_T+d^{-2}).
$$

The sum of $1/w_k$ over precisely those two ranges is $2\sum_{j=1}^d 1/j$ by partial fractions. Since $H-Q$ has no modes $0,d$, we get
$$
   \|H-Q\|_\infty
       \le \frac1{d-1}+C\sqrt{\log(2d)(J_n+A_T+d^{-2})}.
$$
This step keeps the weight $w_k$ even just above $d$, where $k^2/d$ would be too large.

The bound and (8) give $\|H-\psi\|_\infty\le C_t\eta_t^n$ for some $\eta_t<1$. Each loop has at most $n+1$ jumps since $z^d$ takes a single value at each rank and makes exactly one turn on each loop. As $\psi$ agrees at the jumps and is Hölder on the circle, its oscillation over the loop is exponentially small in $n$, with a possible enlargement of $\eta_t$. Alternatively apply the dyadic oscillation bound of LandingRegular to each of its gaps. Its values along that loop are therefore exponentially close to the center of the circle traced by $H$, since the whole circle is traced. This proves (2).

Finally $\psi_c(W)=c$ by [LandingPairs](LandingPairs.md). The maximum principle in §2 gives convergence in each finite $L^p$ in $t$ by dominated convergence. No uniform rate in $t$ follows from the pointwise constants.

## 4. All fixed positive modes

For $1\le j<d$ let $U_n^{(j)}$ be the step with mean zero and Fourier coefficients $\mathbf1_{k=j}$ at $1\le k<d$. Then
$$
     |U_n^{(j)}|\le4j,\qquad
     U_n^{(j)}(\xi)=F_{j,c}(\psi_c(\xi))+O_{t,j}(\eta_{t,j}^n)
                           \quad(|\xi|=1),                           \tag{9}
$$
where $F_{j,c}$ is the monic dynamical Faber polynomial, the estimate is uniform in $\xi$ for fixed $j$ and almost every $t$, and $\eta_{t,j}<1$.

For the proof take the companion step with the one nonzero prescribed negative coefficient at $-(d-j)$ equal to $j/(d-j)$. The same argument gives (3) and (4), with $H_j=d/(d-j)$. The right side of (5) becomes $jz^j$. In (6) use just the lower bound 1 on the kernel and the vanishing mean, without oddness. This gives $|G|\le4j$.

For (7)–(8) use the truncation of $F_{j,c}(\psi_c(z))=z^j+\sum_{k\ge1}b_{j,k}z^{-k}$. It has the same matches, and the sum $\sum k^{1+2\epsilon}|b_{j,k}|^2$ is finite, for instance by the dyadic bound of LandingRegular applied to the polynomial on a bounded disk. The required area inequality is $\sum k|b_{j,k}|^2\le j$. Indeed integrate the signed area of this expansion on $|z|=r>1$. It is nonnegative by changing variables through $\psi_c$ and integrating $|F_{j,c}'|^2$ on the enclosed region. Then let $r\downarrow1$.
Thus the same upper bound on $\mathcal B_d(Q)$ holds with $j^2$ in place of $1$ in the derivative norm. The middle coefficient error before correcting is $j/(d-j)=O_j(d^{-1})$, and the rest of the comparison applies unchanged for fixed $j$.
