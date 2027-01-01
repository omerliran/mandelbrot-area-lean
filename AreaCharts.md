# Full sets with the same tip limits and different areas

1 January 2027. Informal. The [first scale test](TipTransfer.md#5-varying-the-scale-without-changing-the-exterior-map) kept the entire exterior map by removing holes. Here we keep fullness instead. Given any finite order at infinity and any finite list of exterior points with finite derivative orders, we construct a real interval of **full continua** $K$ with the following properties.

* The sets have capacity one, real trace $[-2,1/4]$ and the same leading correction $\sigma$ at $-2$ as the Mandelbrot set $M$.
* Their normalized exterior maps agree with that of $M$ through the prescribed orders, including the values at the prescribed points. We can also keep neighborhoods of any finite list of centers inside the sets.
* The microscopic and macroscopic area limits in [TipMass](TipMass.md) hold with $K$ and its own area on both sides, using the **original** affine charts. Hence the [transfer between harmonic measure and area](TipTransfer.md) applies with the same exterior input $\sigma$ and the new area as its coefficient.
* The areas vary strictly. With $m$ denoting area divided by $\pi$, the formula is
$$
                    m(K_\tau)=m(M)-\tau^2 E,\qquad E>0,
                     \qquad 0\le\tau\le\tau_0 .                      \tag{1}
$$

The construction uses an explicit small Lipschitz perturbation whose nonholomorphic part is supported in the interior copies up to their limit points. It does not preserve the whole critical orbit condition. The tests here give no obstruction to using the entire exterior map with fullness, since those two data uniquely specify the set.

## 1. Charts for the perturbation

Use $dm=dA/\pi$. For $h_n=4^{-n}$, $T=3\pi^2/8$, $j\in\mathbb Z$, and $q\ge1$ odd, let
$$
            t_{j,q}=Tq^2 4^{-j},\qquad
            S_{n,j,q}(w)=b_{n,j,q}+\Delta_{n,j,q} w
$$
be the charts from [TipMass (6)](TipMass.md#3-the-centers-that-carry-the-mass), with $q=2l+1$. For each fixed $j,q$, $b+2\sim h_n t_{j,q}$ and $\Delta\sim h_n^2 t_{j,q}4^{-j}$ with $\Delta$ real positive.

Use just the representative $j=j(q)$ with $T/2<t_{j,q}<2T$. Such an index exists uniquely because neither endpoint is possible for $q^2 4^{-j}$. Every fixed $j,q$ occurs in this labeling by shifting $n$ to $n+j-j(q)$. This keeps $n+j$ fixed, the rescaled centers correspond by uniqueness of the simple root, and the definition of $\Delta$ then gives the identical chart.

At level $n$ keep odd $q\le Q_n$ with $Q_n\le n$ tending to infinity sufficiently slowly. Start at a sufficiently large $n_0$. There is a common constant $C$ such that
$$
  0<\Delta_i\le C h_n^2/q^2,\qquad
  B_i=D(b_i,h_n^{3/2})
$$
for each selected chart $i=(n,q)$, and the disks with the same centers and **ten** times the indicated radii are disjoint and contained in
$$
             (T/2)h_n<|z+2|<2T h_n .
$$
Indeed this works eventually for each fixed finite list by distinctness of the limiting positions and $t_{j(q),q}4^{-j(q)}=t_{j(q),q}^2/(Tq^2)\le 4T/q^2$, so a diagonal choice suffices. The open annuli at different levels are disjoint. The disks $S_i(D(0,3))$ lie well inside $B_i$.

One further fact follows from the attracting case in [TipMass §4](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape). Every compact subset of the attracting locus is mapped by these charts into the attracting locus of $M$ for sufficiently large levels. For a fixed label the trapping inclusions persist on an open parameter neighborhood, so finitely many neighborhoods cover the compact set. Use an increasing compact exhaustion with interiors covering the entire attracting locus and choose $Q_n$ still more slowly so the assertion holds for the first $k$ compact sets eventually for every $k$.

## 2. A linear construction

Choose a thin closed annulus $D_0$ centered at zero inside the main cardioid, avoiding the given finite list of centers. Take $n_0$ large enough that all first-level disks are in a small disk about $-2$ disjoint from $D_0$ and the listed centers. Let $g_0(z)$ be a real linear combination of distinct powers $z^{-j}$, $j\ge1$, multiplied by one fixed smooth radial cutoff which is zero inside the inner circle of $D_0$ and one outside its outer circle. Take more powers than the finite number of real linear constraints in §3. Write $g_N=g_0$ for $0\le N<n_0$.

Choose a nondecreasing integer function $0\le l(n)<n$ tending to infinity slowly enough for the following construction. Set
$$
 g_N(z)=g_0(z)+
          \sum_{n_0\le n\le N}\ \sum_{i=(n,q)}
              \Delta_i\, g_{l(n)}((z-b_i)/\Delta_i).                 \tag{2}
$$
We require $\omega_N=\bar\partial g_N$ to have support in a compact subset of the attracting locus. Indeed set $D_N=D_0$ initially for $N<n_0$ and then inductively use
$$
                D_N=D_{N-1}\ \cup\!
                       \bigcup_{i=(N,q)} S_i(D_{l(N)}).
$$
Take $n_0$ large enough for $D_0$, and increase $l$ by at most one when every future selected chart sends the next already constructed $D_{l+1}$ into the attracting locus. One can require $l(n)+1<n$ when attempting an increase. Each fixed step is eventually possible by the exhaustion in §1. Thus every $D_N$ is compact in that locus, and the choice works independently of the coefficients of $g_0$.

Since $D_N\subset M\subset\overline{D(0,2)}$, the copied sources at each outer level are in disjoint disks, also disjoint from $D_0$. Thus $\|\omega_N\|_\infty\le\|\omega_0\|_\infty$ by induction. They stabilize pointwise, since each outer disk in (2) uses a fixed finite construction. Write $\omega$ for the limit, supported in $M$. A single chart at level $n$ contributes $O(h_n^4)$ to the $L^1(dm)$ norm. Thus convergence holds in every finite $L^p$. By the Cauchy formula
$$
     g_N(z)=\int\frac{\omega_N(u)}{z-u}\,dm(u)
       \ \longrightarrow\ g(z)=\int\frac{\omega(u)}{z-u}\,dm(u)       \tag{3}
$$
uniformly on the plane by Hölder with $p>2$ on the bounded support. Each $g_N$ is smooth and decays at infinity, so the formula follows by integration by parts or the Cauchy–Pompeiu formula. We have $\bar\partial g=\omega$. Moreover the first derivatives converge in $L^2$. For the smooth differences the norms of $\partial$ and $\bar\partial$ are equal by integration by parts, using decay $O(|z|^{-1})$ and derivative decay $O(|z|^{-2})$. This also gives
$$
               \int_{\mathbb C}|\partial g|^2\,dm
                 =\int_{\mathbb C}|\omega|^2\,dm.                    \tag{4}
$$

## 3. The constraints

Impose the homogeneous real linear conditions
$$
 \begin{aligned}
   &\int\frac{\omega(u)}{(-2-u)^j}\,dm(u)=0\qquad(j=1,2,3),\\
   &g(1/4)=0,\qquad \Re\int_M\partial g\,dm=0,                         \tag{5}
 \end{aligned}
$$
together with vanishing of $g$ through the prescribed Laurent and Taylor orders at infinity and the finitely many exterior points. For complex equations take both real and imaginary parts. All are defined. For instance the shell of index $n$ contributes in absolute value $O(n h_n^{4-j})$ to the first line. If needed we can also impose $g=0$ at the finitely many centers. The construction is linear in the initial coefficients, so choose a nonzero coefficient vector satisfying all the conditions.

Then $g$ cannot be identically zero on the exterior. The contribution of all the copied terms is holomorphic outside a small common closed disk about $-2$. The base term outside $D_0$ is a nonzero rational function whose only pole is at zero. If their sum vanished near infinity, continuing this rational expression towards zero would contradict that pole. In particular
$$
                          E=\int_{\mathbb C\setminus M}
                                             |\partial g|^2\,dm>0 .
$$

## 4. Controlling derivatives under repeated copying

We show that the $g_N$ are uniformly Lipschitz. The first line of (5) is important here because the number of nested copies need not be bounded.

Outside all first-level $B_i$ used for $g_N$, the derivative of the copied term for $i=(n,q)$ is $O(h_n^4/h_n^3)=O(h_n)$ by (3), since its source has radius $O(h_n^2)$ about $b_i$. The sum of these bounds is finite, and $g_0$ has bounded derivative.

For $z\in B_i$ with $i=(n,q)$ used for $g_N$, omit that single term from (2) and call the rest $R_{N,i}$. It is holomorphic on $B_i$. We claim
$$
              \sup_{B_i}|R_{N,i}'|\ \le\ C(n+1)^2 h_n .             \tag{6}
$$
First evaluate the derivative of the remainder at $-2$ by the convergent kernel integrals. The full moment in (5) is zero. Omitting $i$ and the levels above $N$ costs
$$
                  O(h_n^2)+O\left(\sum_{k>N}k h_k^2\right).
$$
To compare with its value at $z$, split the other levels by their distance scale $h_k$.

* For $h_k>C_0 h_n$ with a sufficiently large fixed $C_0$, the change of the derivative kernel is $O(h_n/h_k^3)$ on each contributing support. The integral costs $O(k h_n h_k)$ per level. The base term costs $O(h_n)$.
* For $h_k<h_n/C_0$ both kernels are $O(h_k^{-2})$ and the summed cost is $O((n+1)h_n^2)$.
* At the bounded number of comparable levels, the other source disks have distance at least a constant times $h_n^{3/2}$ from $B_i$ by §1. The cost is $O((n+1)h_n)$.

This proves (6). Within $B_i$ the derivative of the omitted term is simply the derivative of $g_{l(n)}$ at the rescaled point. Iterate the estimate until there is no enclosing disk at the current step. The encountered levels strictly decrease as $l(n)<n$. Therefore the total cost beyond the uniform terminal bound is at most $C\sum_{n\ge n_0}(n+1)^2 h_n<\infty$. This proves the uniform Lipschitz bound and gives the same bound for $g$.

We also need the values of the background field. Write $R_i$ for $g$ with just chart $i$ omitted, so
$$
         R_i(z)=g(z)-\Delta_i g_{l(n)}((z-b_i)/\Delta_i).
$$
Then
$$
                     \sup_{B_i}|R_i|=o(h_n^2).                       \tag{7}
$$

Indeed subtract the quadratic expansion of the Cauchy kernel about $-2$. Its three moments cost $O(h_n^3)$ after omitting $i$, by (5). The remainder in absolute value is
$$
                     \frac{|z+2|^3}{|u+2|^3 |z-u|}.
$$
For $z\in B_i$, the large levels in distance scale contribute $O((n+1)^2 h_n^3)$ by summing $O(k h_n^3)$ per level and the base term. The small levels contribute $O((n+1) h_n^3)$ by summing $O(k h_n^2 h_k)$. The other comparable disks contribute $O((n+1)h_n^{5/2})$ by separation. This proves (7). With the omitted term restored it contributes at most $O(h_n^2)$ by (3) and uniform boundedness. For points outside all $B_i$ the same estimate for comparable disks uses the distance to their centers. Consequently
$$
 \begin{aligned}
 &g(z)=O(|z+2|^2) &&\text{near }-2,\\
 &g(z)=O\left(|z+2|^3(1+|\log|z+2||)^2\right)
                             &&\text{if }\Re(z+2)<0\text{ near }-2 .
 \end{aligned}                                                        \tag{8}
$$
For the second bound, comparable disks have distance at least a constant times $|z+2|$ since their centers are on the opposite real ray.

## 5. Area and the two limits

Let $F(z)=z+\tau g(z)$ with $0\le\tau\le\tau_0$ and $\tau_0$ times the Lipschitz bound less than $1/2$. This is an orientation-preserving bi-Lipschitz homeomorphism of the plane by contraction inversion. It is conformal outside $M$, real under conjugation, and fixes the real endpoints by (5). Hence $K_\tau=F(M)$ is a full continuum with the same real trace. Its inverse exterior map is $F\circ\Psi$, so the capacity remains one. The exterior constraints in §3 also give the requested derivatives of the direct map by local inversion. The formula for the area is now exact by the change of variables theorem, (4) and (5),
$$
 \begin{aligned}
  m(K_\tau)-m(M)
    &=2\tau\Re\int_M\partial g\,dm
                 +\tau^2\int_M(|\partial g|^2-|\omega|^2)\,dm\\
    &=-\tau^2\int_{\mathbb C\setminus M}|\partial g|^2\,dm .
 \end{aligned}
$$

With $\epsilon=2^{-n}$, on a small fixed complex neighborhood of any small positive $t$, [TipTransfer §1](TipTransfer.md#1-the-first-exterior-correction) gives
$$
               C(\epsilon t)+2\sim-\tfrac32\epsilon^2 t^2,\qquad
                          C(v)=\Psi(-e^v).
$$
The second bound of (8) implies
$$
        \frac1{F(C(\epsilon t))+2}-\frac1{C(\epsilon t)+2}
                                  =O((n+1)^2\epsilon^2)
$$
there. Thus the same correction (3) of that proof holds and the same inversion gives precisely $\sigma$ for the deformed set.

Next fix $j,q$ and take the corresponding sequence of charts $S_i$ from §1. On every fixed compact set of $w$, $S_i(w)$ lies in $B_i$ for large $n$ and $\Delta_i\asymp_{j,q} h_n^2$. By (7) and $l(n)\to\infty$,
$$
        S_i^{-1}F S_i(w)= w+\tau g_{l(n)}(w)+o(1)
                            \longrightarrow F(w).
$$
The convergence is locally uniform and the maps are uniformly bi-Lipschitz. Thus from $\mathbf1_{S_i^{-1}M}\to\mathbf1_M$ locally in $L^1$ in [TipMass (7)](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape) we get
$$
              \mathbf1_{S_i^{-1}K_\tau}\longrightarrow\mathbf1_{K_\tau}
                                   \qquad\text{locally in }L^1 .
$$
Indeed the image of the local symmetric difference has area bounded by a constant times its original area. The images of $M$ itself converge in measure to $F(M)$ by uniform inverse convergence on compact sets and nullity of $\partial M$ from [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). This last step also follows by approximation by continuous tests under the uniform distortion bounds.

Finally in every fixed annulus of the coordinate $(z+2)/h_n$, the preimages under $F$ lie in a slightly enlarged annulus by (8). For any $\eta>0$, finitely many windows $S_{n,j,q}(D(0,R))$ cover $M$ in this enlarged annulus except for area at most $\eta h_n^4$ for large $n$, by [TipMass §§2–5](TipMass.md#5-the-limit-at-the-tip). Their images lie in the same charts with larger fixed radii by the local uniform convergence just proved. The area missed is $O(\eta h_n^4)$ by Lipschitz continuity. In each such window with radius chosen to enclose $K_\tau$ in the model variable, the microscopic limit gives mass $\Delta_i^2(m(K_\tau)+o(1))$. The original limiting positions are unchanged and the windows in any fixed finite family are disjoint eventually. This proves the upper bound in the next formula by letting $\eta\to0$ and the lower bound by arbitrary finite families of windows. Near zero the fourth-power area estimate persists by bi-Lipschitz continuity. Thus vaguely
$$
 h_n^{-4}m\{z\in K_\tau:(z+2)/h_n\in\cdot\}
        \longrightarrow m(K_\tau)\sum_{j,q}t_{j,q}^2\,16^{-j}
                                                   \delta_{t_{j,q}} .
$$
The negative-direction Cauchy estimates in TipTransfer follow by the first bound of (8) since $M$ lies in $\Re(z+2)\ge0$ and $K_\tau$ has the same real trace. This finishes the verification of the two laws.

## 6. Which dynamics exclude these examples?

Keeping **all** the true centers with fullness and capacity one forces the original set. Every neighborhood of every boundary point of $M$ contains a center. Otherwise choose a smaller disk there avoiding zero and a branch of $\sqrt{-c}$. The iterates $P_j(c)=f_c^j(c)$ would omit $0,\sqrt{-c},-\sqrt{-c}$ throughout the disk. Divide by $\sqrt{-c}$ and use Montel's theorem. A normal subsequence is impossible since it must tend to infinity on the open exterior part but stays bounded at the boundary point.

Thus a compact set retaining every center contains $\partial M$, and fullness implies that it contains $M$. If it is a full continuum of capacity one, compose its inverse exterior map with $\Phi$. This gives an exterior disk self-map fixing infinity with derivative one there. Schwarz's lemma forces equality, hence the continuum is $M$.

The same argument applies to any prescribed dense list of boundary points. For the examples (1) with $\tau>0$ it follows that some true centers are missing, regardless of the finite list preserved. Restoring the entire critical orbit condition distinguishes the correct set. This rigidity argument gives no finite evaluation of its area.

## 7. Matching arbitrarily many orders at the tip

One can in addition make the perturbation invisible through any prescribed finite order along the negative exterior ray. Fix an integer $D\ge1$. In §2 take just powers $z^{-j}$ with $j\ge D$ and impose more moment conditions as follows. All the $g_N$ start at order at least $D$ at infinity, by induction. The uniform bound of §2 on a fixed circle gives $|g_N(z)|\le C_D |z|^{-D}$ outside a larger disk, uniformly in $N$. Put
$$
            \gamma_i(z)=\Delta_i g_{l(n)}((z-b_i)/\Delta_i).
$$
Outside $B_i$ the bound for its $k$th derivative by Cauchy's estimate is
$$
             C_{D,k}\,\Delta_i^{D+1}|z-b_i|^{-D-k}.                  \tag{9}
$$
Thus the sum over one shell at $-2$ is $O(h_n^{D+2-k})$, since $\sum_q\Delta_i^{D+1}=O(h_n^{2D+2})$ by §1.

Add the finite linear constraints
$$
             g_0^{(k)}(-2)+\sum_i\gamma_i^{(k)}(-2)=0,
                         \qquad 0\le k\le D+1 .
$$
They are well defined by (9), grouping by chart. They do not require $g$ to have ordinary higher derivatives at $-2$. Choose more seed powers than the enlarged number of conditions. On each closed sector away from the positive ray at the tip we get, for $\delta=z+2$,
$$
              g(z)=O\left(|\delta|^{D+2}(1+|\log|\delta||)\right).    \tag{10}
$$
Indeed for $h_n>C_0|\delta|$ the remainder after Taylor degree $D+1$ costs $O(|\delta|^{D+2})$ per shell by (9). For $h_n\le C_0|\delta|$ the sum of the Taylor polynomials costs $O(|\delta|^{D+2})$ by the geometric series for each order, and the actual terms cost
$$
        O\left(|\delta|^{-D}
                      \sum_{h_n\le C_0|\delta|} h_n^{2D+2}\right)
           =O(|\delta|^{D+2}).
$$
This last bound uses the angular separation. The other parts of the proof remain unchanged.

### The first logarithmic coefficient

Let $d\ge D$ be the smallest exponent with nonzero seed coefficient $a_d$. Let $c_N$ be the coefficient of $z^{-d}$ at infinity for $g_N$. By (2),
$$
             c_N=a_d+\sum_{n\le N,q}\Delta_i^{d+1} c_{l(n)}.
$$
It converges by uniform exterior convergence to the corresponding coefficient $c_\infty$ of $g$, which is nonzero since all terms have the sign of $a_d$.

Let $P$ be the sum of the regular Taylor polynomials through order $d+1$ at $-2$, well defined by using $d$ instead of $D$ in (9). On the same sectors,
$$
 \lim_{\delta\to0}
   \frac{g(-2+\delta)-P(\delta)}
        {\delta^{d+2}\log(1/|\delta|)}
    =\frac{(-1)^d}{\log 4}\binom{2d+1}{d+2}
       \frac{(1-2^{-2d-2})\zeta(2d+2)}{T^{d+1}}\,c_\infty .          \tag{11}
$$
Indeed, in one shell the coefficient at order $d+2$ is
$$
    (-1)^d\binom{2d+1}{d+2}c_{l(n)}
                  \sum_q\left(\frac{\Delta_i}{(b_i+2)^2}\right)^{d+1}
                     +O(h_n)
$$
by expanding $c_{l(n)}\Delta_i^{d+1}(z-b_i)^{-d}$. The uniform Laurent remainder costs $O(\sum_q\Delta_i^{d+2} h_n^{-2d-3})=O(h_n)$. Each ratio tends to $1/(Tq^2)$ and is bounded by $C/q^2$, giving the odd zeta sum by domination. For $h_n>C_0|\delta|$ expand one order further than in (10). The sum of the new remainders costs $O(|\delta|^{d+3}\sum h_n^{-1})=O(|\delta|^{d+2})$ over these levels. The other levels still cost $O(|\delta|^{d+2})$ after subtracting their degree $d+1$ polynomials. Taking the Cesàro average of the displayed coefficients gives (11). Thus the matching can hold to any fixed finite order, with a later logarithmic term that records the first nonzero Laurent coefficient.
