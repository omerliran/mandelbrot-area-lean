# Prescribed jumps of the logarithmic derivative

Informal proof, 29 December 2026. We use the pairs of [Chords](Chords.md), the sign loops and the step functions of [LoopCenters](LoopCenters.md). Set $W=e^{2it}$, $d=2^{n+1}$. Use irrational $t/\pi$ and, for the limiting maps, take a good angle with $c=\Psi(W)$ and $\psi=\psi_c$.

For each pair $(a,b)$ write $\ell\in(0,2\pi)$ for the counterclockwise angular length from $a$ to $b$. Let $L=\log\psi'$ on the open exterior, with $L(\infty)=0$. Then
$$
          \lim_{r\downarrow1}\big(L(rb)-L(ra)\big)=i(\pi-\ell).       \tag{1}
$$
This is an equality of complex numbers, with no multiple of $2\pi i$ left unspecified. Individual boundary values of $L$ are not assumed.

Form the unique polynomial in inverse powers $L_n(z)=\sum_{k=1}^{d-1}h_{n,k} z^{-k}$ solving
$$
                       L_n(b)-L_n(a)=i(\pi-\ell)                     \tag{2}
$$
on all pairs through rank $n$. All right sides are dyadic rational multiples of $i\pi$. We will prove local uniform convergence to $L$ on $|z|>1$ and the exact finite identity
$$
            2h_{n+1,2}=U_n(W)
                 =i\pi\operatorname{Cov}\left(\sum_i u_i,N_W\right)
                 \longrightarrow c .                                \tag{3}
$$
Here the $u_i$ are the endpoints sampled with the Vandermonde weights in Chords at depth $n$, and $N_W$ counts how many were selected on the open counterclockwise semicircle from $-W$ to $W$. Covariance is bilinear.

## 1. The radial calculation

Put $G(z)=\log(z/\psi(z))$, normalized to vanish at infinity. The logarithms exist since $\psi$ is univalent with no zero in the exterior. From $\psi(z^2)=\psi(z)^2+c$,
$$
                    L(z)=G(z)+L(z^2).
$$
The function $G$ is even by oddness of $\psi$ and the normalization at infinity.

Suppose $a,b$ are paired at rank $l$. We have $a^{2^l},b^{2^l}$ opposite, so their $L$ values at equal radii agree by oddness of $\psi$. For $0\le j<l$ the points $a^{2^j},b^{2^j}$ are paired and lie in the same open semicircle cut by $\pm e^{it}$. Their common $\psi$ value ([LandingPairs](LandingPairs.md)) is nonzero. Indeed it reaches zero at a positive iterate. If it were already zero, zero would be periodic and superattracting, impossible for a boundary point of the filled set.

On the shorter arc joining these points the limiting change of the argument of $\psi$ is zero. Here is a way to fix the branch. The ray $\psi(r e^{it})$, $1<r<\infty$, extends from zero to infinity and is simple by univalence. Its closure misses the common nonzero boundary value. After removing the closed ray, a single branch of $\log y$ exists because the index of any closed curve there is the same about zero and infinity. For every radius greater than one the image of the shorter arc misses the ray by injectivity. Thus the difference of the two logarithms on that branch tends to zero.

Consequently the limit of the difference of $G$ at the two radial points, in the order $b$ minus $a$, is $i$ times the principal signed angle from $a^{2^j}$ to $b^{2^j}$. Set $x=\ell/(2\pi)$. Summing these signed angles divided by $2\pi$ gives
$$
   \sum_{j=0}^{l-1}\left(2^jx-\left\lfloor 2^jx+\tfrac12\right\rfloor\right)
       =(2^l-1)x-\lfloor2^l x\rfloor=\tfrac12-x .
$$
We used $\lfloor y+1/2\rfloor=\lfloor2y\rfloor-\lfloor y\rfloor$, and $2^l x$ is a half integer. This proves (1), including $l=0$.

## 2. Cutting the circle at one point

Fix a unit point $\xi$ which is not an endpoint. For each pair order $a,b$ so the counterclockwise arc omits $\xi$. Write $\ell_\xi$ for its length. Let $T_n^\xi$ in powers $z^{-1},\ldots,z^{-(d-1)}$ be determined by
$$
             T_n^\xi(b)-T_n^\xi(a)=i\ell_\xi .
$$
Both this system and (2) are invertible by [Chords §2](Chords.md#2-a-stable-interpolation-problem). With $U_n^{(j)}$ from [LoopCenters §4](LoopCenters.md#4-all-fixed-positive-modes) one gets
$$
          T_n^\xi(z)=\sum_{j=1}^{d-1}\frac{U_n^{(j)}(\xi)}{j} z^{-j}.
                                                                         \tag{4}
$$
In fact, if $v_i$ is the jump of $U_n^{(j)}$ at the first endpoint of each such arc, then the jump at the second is $-v_i$. Integrating $U_n^{(j)}\,dT_n^\xi$ gives $i\sum v_i\ell_{\xi,i}$ by integration by parts. The mean-zero condition makes this $-2\pi i\,U_n^{(j)}(\xi)$. On the other hand it is $-2\pi i j$ times the $z^{-j}$ coefficient by the prescribed Fourier coefficients of the step.

By the same uniqueness in (2), $L_n$ is even, since rotation by $\pi$ permutes pairs and preserves (2). A pair of length $\ell_W$ omitting $W$ lifts to a pair in each semicircle cut by $\pm e^{it}$ of length $\ell_W/2$. These lifts and the diameter account for all pairs at depth $n+1$. Thus
$$
      L_0=0,\qquad
      L_{n+1}(z)=L_n(z^2)+\tfrac12 T_n^W(z^2) .                       \tag{5}
$$
Indeed the right side has the prescribed jump on every lift, and evenness gives the required zero jump on the diameter. Taking the second coefficient gives the first equality in (3).

## 3. All coefficients at once

By (4) and the bound $|U_n^{(j)}|\le4j$, $|T_n^\xi(z)|\le4/(|z|-1)$ across all the choices. Equation (9) of LoopCenters and the Faber expansion give, for almost every $t$,
$$
          T_n^\xi(z)\longrightarrow
             \sum_{j\ge1}\frac{F_{j,c}(\psi(\xi))}{jz^j}
               =\log\frac{z}{\psi(z)-\psi(\xi)}
                   \qquad(|z|>1),                                   \tag{6}
$$
uniformly in the mark $\xi$ and locally uniformly in $z$. At a tied mark one can take the limit from either side.
For completeness the coefficient polynomials of the logarithm in (6) are the Faber polynomials by substituting $\psi(v)$ for the mark value. The difference from $\log(z/(z-v))$ is a logarithm of a divided difference with only strictly negative powers of $v$ in each nonconstant coefficient at infinity. This gives the defining principal parts. The normalized logarithm in (6) exists throughout the exterior by univalence and the boundary condition.

For $\xi=W$ the limiting logarithm at $z^2$ is exactly $2G(z)$ by $\psi(W)=c$ and $\psi(z^2)-c=\psi(z)^2$. Iterating (5) and using the convergent majorant $\sum_{h\ge1}2/(|z|^{2^h}-1)$ yields
$$
                     L_n(z)\longrightarrow\sum_{j\ge0}G(z^{2^j})
                                  =L(z).
$$
This proves convergence without assuming that an arbitrary holomorphic function with the jumps (1) is uniquely determined by them.

## 4. A count on one semicircle

For each pair choose one endpoint $u_i$ with probability proportional to $|\Delta(u)|$ over the whole configuration, where $\Delta$ denotes the Vandermonde product. Write $S=\sum_i u_i$ and let $\phi_\xi(u)=\arg(u/\xi)$ in $(0,2\pi)$. We first show
$$
              U_n(\xi)=i\operatorname{Cov}\left(S,
                                      \sum_i\phi_\xi(u_i)\right).     \tag{7}
$$

Form the matrix $M(s)$ of paired differences, first endpoint minus second, of
$$
                    e^{s\phi_\xi(u)}u^{-k},\qquad 1\le k<d .
$$
By the [common-phase expansion](Chords.md), the determinant weights the original choices by the additional factor $\exp(s\sum_i\phi_\xi(u_i))$. The common phase statement also holds with inverse endpoints by conjugation. Differentiate the determinant after multiplying each of the functions by $1+xu$, at $x=0$, and divide by $\det M(s)$. This computes the tilted expectation of $S$.

Every differentiated column except the first duplicates the preceding column. The first gives the differences of $e^{s\phi_\xi(u)}$, which vanish at $s=0$. Differentiating in $s$ there yields
$$
        \operatorname{Cov}\left(S,\sum_i\phi_\xi(u_i)\right)
          =e_1^{\mathsf T}M(0)^{-1}
                        \big(\phi_\xi(a_i)-\phi_\xi(b_i)\big)_i.
$$
Multiplying the right side by $i$ gives the first coefficient of $T_n^\xi$ by definition. This proves (7).

Let $N_\xi$ count choices on the counterclockwise semicircle from $-\xi$ to $\xi$, with both ends off the grid of endpoints. Then
$$
       \sum_i\phi_{-\xi}(u_i)-\sum_i\phi_\xi(u_i)
                    =\pi(d-1-2N_\xi).
$$
Since $U_n(-\xi)=-U_n(\xi)$, subtraction in (7) gives (3) at $\xi=W$. A pair entirely on either side of the diameter contributes a constant to the count and may be omitted from it. Such pairs still affect the joint law. Any two chords crossing the diameter are nested when their endpoint orders on the two semicircles are compared, by noncrossing.

For the area write $r_n(t)=\operatorname{Cov}(S,N_W)$, with $W=e^{2it}$. The exterior area theorem gives
$$
      \frac{|M|}{\pi}
         =1-\pi^2\lim_{K\to\infty}\lim_{n\to\infty}
             \sum_{k=1}^K k
                \left|\int_0^\pi e^{2ikt}r_n(t)\frac{dt}{\pi}\right|^2 .
$$
Indeed $|r_n|\le1$ by LoopCenters and (3), so dominated convergence applies at each fixed $K$. The prescribed jumps determine the limiting value. A finite evaluation of the angular covariance sum is still missing.

[Exact checks](check_log_jumps.py) in the field of 32nd roots of unity verify the two-mode interpolation at each frequency, the coefficient recursion when both sets of chords lie on the grid, and (7) and the semicircle version by enumerating all choices. The script uses $t=\pi/4,\pi/2,3\pi/4$ at depths zero through two.
