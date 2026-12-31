# Multiplier derivatives for a periodic sequence of quadratic maps

Informal proof, 31 December 2026. Fix $p\ge1$ and use $p$ independent complex parameters with subscripts modulo $p$,
$$
                       x_{j+1}=x_j^2+c_{j+1}.
$$
A cycle in this note is a tuple $(x_0,\ldots,x_{p-1})$ satisfying these equations, with the phases labeled. Its multiplier is $\Lambda=\prod_j 2x_j$. Let $\mathcal U_p$ be the open set where there are $p$ distinct attracting tuples.

**Result.** On each connected component the ordered multipliers map biholomorphically onto the unit polydisk. Label a tuple by the phase $j$ in which it attracts the critical value $c_j$. Each label is used once. The components preserved by cyclic permutation correspond bijectively to the ordinary quadratic attracting components of **exact** period $p$.

On the diagonal $\mathbf c=(c,\ldots,c)$ choose the tuple with label zero. Put
$$
            L_j=\partial_{c_j}\Lambda,\qquad
            M(t)=\sum_{j=0}^{p-1}L_j t^j
$$
with the partials taken before diagonal restriction. Then
$$
          \boxed{\displaystyle M(\tau)\ne0\qquad(\tau^p=1).}        \tag{1}
$$
These same factors give all the unit poles of the marked series in [StartDisk](StartDisk.md). Requiring the polynomial $M$ to be zero-free throughout the disk fails even for exact period five. We give an [integer certificate](check_wave_zero.py) below.

## 1. Properness and labels

In each phase the return is a polynomial of degree $2^p$. Every attracting fixed point of this polynomial has a critical point in its immediate basin. For instance the restriction to that basin is proper onto itself, and the basin is simply connected by the maximum principle on Jordan curves applied to the iterates minus the fixed point. Without a critical point the restriction would be a disk automorphism with an attracting fixed point. Thus at some step the corresponding immediate basin in the phase cycle contains zero. The image of that point is the critical value in the next phase and belongs to the corresponding immediate basin. Two distinct tuples cannot share a point in the same phase. There are just $p$ phase critical points, so the count $p$ is maximal and gives the stated labels. Membership in a given attracting basin persists locally by finite entry into small trapping disks, so the labeling is locally constant under continuation.

All $|c_j|\le2$, since a critical value of maximum modulus $R>2$ would start an orbit growing from $R$ by $|z|\mapsto |z|^2-R$. Thus all tuple coordinates also have modulus at most two. For multipliers in a compact subset of the polydisk take converging subsequences of all parameters and tuples. Each limit remains attracting. Distinct tuples stay distinct by simplicity of the limiting fixed points. The labels persist. This proves properness on each component since a ball about the limit lies in that component.

## 2. The Jacobian

For one tuple put $L_j=\partial_{c_j}\Lambda$, $d_i=2x_i$. Then
$$
 (1-\Lambda)L_j=
 \sum_{k=0}^{p-1}2\left(\prod_{l\ne j+k}d_l\right)
                    \prod_{0\le i<k}d_{j+i},\qquad
          L_j-d_j L_{j+1}=2\prod_{l\ne j}d_l.                      \tag{2}
$$
Indeed $\partial_{c_j}x_j=1/(1-\Lambda)$ and the next $p-1$ derivatives follow by the chain rule. Apply the product rule and then subtract the two shifted sums. At most one coordinate can be zero, since otherwise two critical phases would be used by one tuple. If $x_j=0$ then $L_j\ne0$.

In phase $j$ form
$$
             q_j(z)=\frac{\Lambda}{(z-x_j)^2}+\frac{L_j}{z-x_j}.
$$
Let $\mathcal L_j$ push forward by $f(z)=z^2+c_{j+1}$, summing $q(z)/(2z)^2$ over both preimages of $w$. Then
$$
       \mathcal L_j q_j=q_{j+1}-\frac{L_{j+1}}{w-c_{j+1}}.          \tag{3}
$$
For $x_j\ne0$ use (2), the simple fraction pushforward in [StartDisk §4](StartDisk.md#4-the-unit-circle) and its derivative in $x_j$. For $x_j=0$ both sides vanish.

A linear dependence of multiplier gradients would give a nontrivial linear combination $Q_j$ of the corresponding $q_j$ with $\mathcal L_j Q_j=Q_{j+1}$. Choose disjoint small closed disks around the attracting points in each phase, mapping strictly inside their successors. This is possible since on each tuple $\prod |d_i|<1$. Increase all the derivative moduli slightly keeping the product below one, choose positive radii with successive ratios strictly larger than the original moduli, then scale all radii down together. Let $\Omega_j$ be $|z|<5$ with these disks removed. The preimage of $\Omega_{j+1}$ is inside $\Omega_j$ and misses the annulus $4<|z|<5$. The integrals of $|Q_j|$ on $\Omega_j$ are finite. The area formula gives
$$
         \int_{\Omega_{j+1}} |Q_{j+1}|
                   \le\int_{f^{-1}(\Omega_{j+1})}|Q_j|
                   \le\int_{\Omega_j}|Q_j| .
$$
Equality is necessary by cyclicity, forcing all $Q_j$ to vanish by the missed annulus. The poles of different tuples are distinct, and each tuple gives either a nonzero double pole or a nonzero simple pole at a zero coordinate. This proves independence.

A proper local biholomorphism onto a connected polydisk target has open and closed image and is a covering, hence is one-to-one on each component. Rotation of the phase labels intertwines parameter and multiplier rotations. A component fixed by rotation has a unique center (all multipliers zero), necessarily on the diagonal. Its fixed locus maps biholomorphically onto the diagonal disk. Conversely a diagonal parameter in $\mathcal U_p$ gives $p$ attracting fixed points of $f_c^p$. A quadratic has at most one attracting cycle, so this is exactly the condition of an attracting cycle of least period $p$. Each connected ordinary component therefore belongs to one of the rotation-fixed components, and exhausts its diagonal disk. On the diagonal the Jacobian is circulant. Its Fourier eigenvalues, up to ordering by the rotation convention, are $M(\tau)$ for $\tau^p=1$. This proves (1).

## 3. Counting the components, including symmetry

In fact the set of components, with its cyclic action, is isomorphic as a finite set with action to
$$
 \left\{(u_0,\ldots,u_{p-1})\in\mathbb F_{2^p}^p:
         u_0=0,\ u_j\text{ pairwise distinct}\right\},\qquad
      (\sigma u)_j=(u_{j+1}-u_1)^2 .                               \tag{4}
$$
Thus the total number is
$$
                    \prod_{j=1}^{p-1}(2^p-j).
$$
The labeling depends on the reduction chosen below. We use it only to compute the action on the finite set.

For the proof first impose that every phase zero returns to itself after $p$ steps, allowing them to share tuples. There are $p$ equations. The equation starting in phase $j$ has just one highest-degree term $c_{j+1}^{2^{p-1}}$. There is no intersection at infinity and the total intersection multiplicity is $2^{p(p-1)}$ by Bézout. Every coordinate is an algebraic integer since the equations reduce monomials to a finite generating set over $\mathbb Z$ by total degree. The Jacobian modulo two is a permutation matrix by the last addition in each equation. Thus all solutions are simple. Fix one prime over two in a common number field containing all the solutions. Distinct solutions have distinct reductions. Indeed if two reduce to the same point, the matrix of polynomial divided differences obtained by changing one coordinate at a time reduces to the invertible Jacobian, so their difference is zero.

In the residue field the return at phase zero is $x\mapsto x^{2^p}$ since it fixes zero. The tuple containing the critical point in phase $j$ has a phase-zero coordinate $u_j$ in $\mathbb F_{2^p}$. Here $u_0=0$ and for now repetitions are allowed. The transition from phase zero to phase $j$ is $x\mapsto (x-u_j)^{2^j}$. Hence
$$
                    c_j=(u_j-u_{j-1})^{2^j},\qquad 1\le j\le p
$$
in the residue field, with $u_p=u_0$, $c_p=c_0$. The number of possible vectors with $u_0=0$ is exactly $2^{p(p-1)}$, and the displayed formula shows injectivity, so all occur. Two tuples coincide after reduction exactly when they coincide before, because the polynomial for phase-zero fixed points reduces to $x^{2^p}-x$ with all roots simple. Thus the centers with $p$ distinct tuples correspond to the distinct entries in (4). Each tuple is then superattracting. Conversely every center of $\mathcal U_p$ gives such a solution since each multiplier vanishes and each tuple uses its own critical point. Rotation to the next phase transforms the list by applying $x\mapsto (x-u_1)^2$ and advancing the indices, proving (4).

For example when $p\ge2$ the fixed vectors can be written $u_j=\alpha^{2^j}-\alpha$, with $\alpha\in\mathbb F_{2^p}$ of exact degree $p$, modulo $\alpha\mapsto\alpha+1$. Indeed solve $\alpha^2-\alpha=u_1$ in an algebraic closure, then use the fixed-vector relation and $u_p=u_0$. The number is therefore $\tfrac12\sum_{d\mid p}\mu(p/d)2^d$, where $\mu$ is the Möbius function. For $p=1$ the single vector gives the main cardioid.

More generally let $k\mid p$, $q=2^k$, $r=p/k$ and $W=\sum_{d\mid r}\mu(r/d)q^d$. Then
$$
       \#\operatorname{Fix}(\sigma^k)
                       =\frac1q\prod_{j=0}^{k-1}(W-jr).              \tag{4a}
$$
Indeed $u_{i+k}^q-u_k^q=u_i$ for a fixed vector. Translate all entries by a solution of $\alpha^q-\alpha=-u_k^q$ so the new list satisfies $v_{i+k}^q=v_i$. All $q$ choices of translation are in $\mathbb F_{2^p}$ by iterating this identity $r$ times. Conversely subtracting $v_0$ recovers the fixed vector. Hence choose $k$ initial entries successively from the $W$ elements of exact degree $r$ over $\mathbb F_q$, each time avoiding the full Frobenius orbits of those already chosen. Divide by $q$. For any other rotation power use its greatest common divisor with $p$.

## 4. Unit poles and the multiplier

Return to the diagonal at an ordinary noncentral attracting parameter of least period $p$. Let $a=x_0$ be the limiting phase from $c$ under $F=f_c^p$, $\lambda=\Lambda$ and $\chi$ a Koenigs coordinate with $\chi F=\lambda\chi$, pulled back along the return in the basin of $a$. Then for $\tau^p=1$,
$$
  \boxed{\displaystyle
     \left.(1-t^p) S^s(t,c)\right|_{t=\tau}
                =\frac{M(\tau)}{\lambda}
                              \frac{\chi(s)}{\chi'(s)}.}            \tag{5}
$$
Here $s$ is the initial value in that basin, avoiding critical hits, and $S^s$ uses the spatial derivatives as in [StartDisk](StartDisk.md). In the normalization of [SignedCount §1](SignedCount.md#1-the-coefficients-at-the-moving-poles), $\chi(c)=\lambda$ and $\chi^{-1}=\psi_1$ on the chosen branch. Thus at $s=c$ the answer is $M(\tau)\psi_1'(\lambda)$. At $\tau=1$ the multiplier factor is $\lambda'(c)$.

Write
$$
       P(t,s)=\sum_{i=0}^{p-1}\frac{t^i}{(f_c^i)'(s)},\qquad
         S^s=P(t,s)+\frac{t^p}{F'(s)}S^{F(s)} .
$$
Near $a$ the expression on the left of (5) is holomorphic in $s$ after meromorphic continuation in $t$. Indeed as in [OrbitPhase §3](OrbitPhase.md#3-a-uniform-logarithmic-limit), the formula $1/(F^k)'(s)=\lambda^{-k}\chi'(F^k(s))/\chi'(s)$ and Taylor expansion in $\lambda^k\chi(s)$ give a term proportional to $\lambda^{-k}$, a constant, and an $O(|\lambda|^k)$ remainder locally uniformly. This applies after multiplying by the inverse derivative of any of the next $p-1$ iterates as well.

Call that left side $H(s)$. At $s=a$ we have $S^a=P(t,a)/(1-t^p/\lambda)$, regular at $\tau$, hence $H(a)=0$. The recurrence gives $H(F(s))=F'(s)H(s)$. In the linearizing coordinate this says $\chi'H$ scales by $\lambda$ when its argument $\chi$ does. Its Taylor expansion gives $H(s)=H'(a)\chi(s)/\chi'(s)$ locally, then by pullback wherever stipulated.

Now vary the $j$th input by $\epsilon \tau^j$ and denote the variation at fixed $s$ by a dot. The end input has weight $\tau^p=1$, so
$$
    P(\tau,s)=1+\frac{\dot F(s)-1}{F'(s)},\qquad
    S^a(\tau,c)=1-\dot a,\qquad
    \dot a=\frac{\dot F(a)}{1-\lambda}.
$$
Differentiate the recurrence for $S^s$ in $s$ at $a$. The term involving the same derivative on the right moves to the left with factor $1-t^p$. Evaluating at $\tau$ now gives
$$
    H'(a)=\partial_s P(\tau,a)
            -\frac{F''(a)}{\lambda^2} S^a(\tau,c)
       =\frac{\dot F'(a)+F''(a)\dot a}{\lambda}
       =\frac{M(\tau)}{\lambda},
$$
as claimed. In particular the poles proved in OrbitPhase are measured by the eigenvalues of the full multiplier Jacobian.

## 5. The polynomial can vanish between the tested frequencies

At the rational parameter
$$
                       c=(356787+328516i)/10^6
$$
there is an attracting cycle of exact period five. For every choice of its phase zero the polynomial $M(t)$ has a zero in $|t|<1$. Thus (1) cannot be extended to the entire disk even by choosing a different starting phase.

The [integer certificate](check_wave_zero.py) uses closed disks. A triple $(x,y,r)$ denotes the disk of center $(x+iy)/S$ and radius $r/S$ where $S=10^{30}$. In each product, the two rounded coordinates cost less than $2/S$ together. The rest of the error bound is the triangle inequality, with Euclidean lengths enclosed by integer square roots.

The script verifies that $f_c^5$ sends the closed disk of radius $10^{-16}$ centered at
$$
       0.210698088398000807750359905262+
      0.380099053129137016124488357209i
$$
strictly inside itself with derivative of modulus below $9999/10000$. Its first image is disjoint from it, so the attracting point has exact period five. Apply (2) on the five orbit disks to form $V=(1-\lambda)M$. The five test points $t_j$ are the integer pairs in the script divided by $10^{10}$. For each cyclically indexed polynomial the script verifies
$$
 |t_j|+10^{-7}<1,\qquad |V(t_j)|<10^{-9},\qquad
 |V'(t_j)|>1/3,\qquad \max_{|t|\le1}|V''(t)|<200 .
$$
On the circle of radius $10^{-7}$ centered at $t_j$ the linear term dominates the constant and the remainder together. Rouché proves the claim.

## 6. Which part of the cyclic action carries the area?

Let $a_p$ be the area divided by $\pi$ of attracting components of exact period $p$. Take the direct sum of the Hardy spaces on the multiplier polydisks over **all** components of $\mathcal U_p$, with monomials orthonormal. Let $U$ act by cyclic rotation of components and variables, $N$ multiply each monomial by its total degree, and $G_s$ multiply on each summand by the bounded function
$$
    g(s\mathbf v),\qquad
    g(\mathbf v)=\frac1p\sum_j c_j(\mathbf v),\qquad 0<s<1 .
$$
Here $c_j(\mathbf v)$ are the coordinates of that inverse multiplier chart. Then
$$
    \boxed{\displaystyle a_p=p\lim_{s\uparrow1}\lim_{r\uparrow1}
        \operatorname{Tr}\big(U r^N(G_s^*G_s-G_s G_s^*)\big).}      \tag{6}
$$
This uses rotation itself. With only the count of fixed components the right side cannot yet be evaluated.

In fact, summands moved by rotation have zero diagonal contribution. On a fixed summand let $g(\mathbf v)=\sum_{\alpha} A_\alpha \mathbf v^\alpha$. It is invariant under variable rotation. For $r<1$, $r^N$ is trace class, and $U r^N G_s=G_{rs} U r^N$. By cyclicity the trace in (6) is therefore the trace of
$$
                     U r^N G_s^*(G_s-G_{rs}).
$$
In the monomial expansion, a pair $(\alpha,\beta)$ contributes only if $|\alpha|=|\beta|=k$, and the input exponent $\gamma$ satisfies $\gamma+\beta-\alpha=\sigma^{-1}\gamma$. Here $\sigma$ permutes exponent slots cyclically. This fixes all differences of the entries of $\gamma$, leaving precisely one nonnegative solution with minimum entry zero. The others are its translates by a nonnegative multiple of the all-ones vector. Denoting the minimal total degree by $l$, the contribution is
$$
                   \bar A_\alpha A_\beta s^{2k}
                         \frac{(1-r^k)r^l}{1-r^p}.
$$

The fraction is bounded by $k$ and tends to $k/p$. Absolute summability follows from $s<1$, the uniform bound on the analytic functions and the polynomial number of monomials of degree $k$ at fixed $p$. The limit, multiplied by $p$, is
$$
                      \sum_{k\ge1} k s^{2k}
                        \left|\sum_{|\alpha|=k} A_\alpha\right|^2 .
$$
The inner sum is exactly the coefficient in the ordinary one-parameter inverse multiplier chart. Letting $s$ increase to one and summing the fixed components proves (6) by area change of variables.

Equations (1) and (4) describe the full derivative and the number of sheets, respectively. Equation (6) explains where an independent evaluation would still be required. Once the rotation has selected the ordinary components, every pair of coefficients of the same total degree survives. This calculation leaves the original mixed terms in the area.
