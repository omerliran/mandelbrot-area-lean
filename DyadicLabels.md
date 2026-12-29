# Reading the dyadic angle from a root

Informal proof, 29 December 2026. Let $f(z)=z^2+c$, $P_i=f^i(c)$, $m\ge1$, $D=2^m$ and $e(t)=\exp(2\pi i t)$. Given **one** root
$$
               P_m+P_{m-1}=0,\qquad \Re P_{m-1}<-1/2,
$$
we have $c=\Psi(e(j/D))$ for a unique odd $0<j<D$ by [DyadicGrid §2](DyadicGrid.md#2-every-root-on-the-chosen-side-occurs), with $m=1$ giving $c=-2$. The following algorithm recovers $j$ with $O(m^2)$ real arithmetic operations, comparisons and real square roots. The cost excludes generating the roots and is not a bit complexity bound. No exterior coordinate evaluation enters the algorithm.

Write $\beta=P_m=-P_{m-1}$, so $f(\beta)=\beta$, $\Re\beta>1/2$ and $\beta=(1+\sqrt{1-4c})/2$ with the positive real part of the square root. We have $|c|,|\beta|\le2$. The only real primitive root is $-2$ by distinctness and conjugation.

## 1. A common inverse path

Take one of the following half planes $Q$.

* For $\Re c\le1/8$, take $\Re w>1/4$.
* For $\Re c>0$, one can use $\Im w\cdot\Im c<0$.

On the overlap both choices work. In both cases $h(w)=\sqrt{w-c}$ with positive real part is univalent, takes $Q$ into itself and fixes $\beta\in Q$. In the first case use $\Re h(w)>\sqrt{1/8}$. In the second case $\Im\beta$ has sign opposite to $\Im c$ since $c=\beta-\beta^2$.

The positive dynamical ray $\psi_c(t)$, $t>1$, lies in $Q$. At infinity use $\psi_c(t)=t-c/(2t)+O_c(t^{-3})$, and descend by the functional equation and continuity. Indeed if the ray is in $Q$ from $t_0$ onwards, then $\psi_c(t)=h(\psi_c(t^2))$ for $t\ge\sqrt{t_0}$ by the sign at infinity. Thus
$$
                U=h^m(Q)
$$
contains that entire ray and $\beta$. All points of $U$ stay in $Q$ for at least their first $m$ positions, including position zero. No critical value of $f^m$ belongs to $U$. Each such value is $P_i$, $0\le i<m$, which hits $-\beta\notin Q$ in $m-1-i$ steps. Therefore $f^m$ has disjoint inverse branches on this simply connected domain. Use the branch $g$ with $g(\beta)=c$.

We claim that
$$
              g(\psi_c(t))=\psi_c(e(j/D)t^{1/D})\qquad(t>1).
                                                                  \tag{1}
$$
Here is a direct verification of the label. Near $(c,\beta)$ let $g_a(y)$ be the local inverse of $f_a^m$ through $g_c(\beta)=c$. Recall $Y(a,s)$ from [DyadicGrid §1](DyadicGrid.md#1-the-positive-ray-as-a-function-of-the-parameter). Its convergence to $\beta(a)$ as $s\downarrow0$ is locally uniform. Pick small $s_0>0$ and a neighborhood of $c$ such that $g_a(Y(a,s))$ is defined there for $0<s\le s_0$. For $a=\Psi(e(j/D)\exp(\delta/D))$ and $0<\delta<s_0$ sufficiently small, $f_a^m(a)=Y(a,\delta)$ and $a$ is on this local inverse branch by its convergence to $c$. For $\delta\le s\le s_0$ the inverse
$$
                      \psi_a(e(j/D)\exp(s/D))
$$
is ordinary, above critical height. It too starts at $a$ and maps to $Y(a,s)$ by $f_a^m$, so it remains on the local branch. Let $\delta\downarrow0$ at $s=s_0$ and use joint holomorphy near this positive height. This proves (1) first at $t=\exp(s_0)$ and hence along the whole ray by uniqueness of lifts.

Consequently $z(w)=g(h^m(w))$ is an inverse of $f^{2m}$ on $Q$ with $z(\beta)=c$. It has asymptotic label
$$
             z(w)\sim e(j/D)\,w^{1/D^2}                             \tag{2}
$$
at infinity in $Q$, using the principal power. The label is constant on $Q$ outside a large disk by connectedness and the monic leading term. Test it on $w=\psi_c(t)$ using (1).

## 2. A lower bound on the distance to the edge

We have $\operatorname{dist}(\beta,\partial Q)\ge 1/(4m)$. This is immediate in the first half plane. For the second write $\beta=A+iB$, $A>1/2$. First observe that
$$
           |c-1/4|=|\beta-1/2|^2>1/(4m^2).
$$
Otherwise set $\delta=|c-1/4|$. The errors $e_i=|P_i(c)-P_i(1/4)|$ satisfy $e_{i+1}\le e_i+e_i^2+\delta$ since $0<P_i(1/4)<1/2$. Induction gives $e_i\le2(i+1)\delta\le\sqrt\delta$ for $0\le i<m$, contradicting $\Re P_{m-1}<-1/2$.

Also $|1-\beta|\ge1/2$. The fixed point $\alpha=1-\beta$ is distinct from the finite forward orbit of $c$ since that orbit ends at $\beta$. Every iterate has an inverse fixing $\alpha$ on a single disk centered there avoiding this finite orbit, which contains all the critical values. These inverses are uniformly bounded by escape at infinity. Their derivatives at $\alpha$ are $(2\alpha)^{-n}$ and are uniformly bounded by Cauchy's estimate. This proves the claim.

For $1/2<A\le1$ we get $B^2\ge (A-1/2)(3/2-A)\ge(A-1/2)^2$, so $B^2>1/(8m^2)$. For $A\ge1$, $\Re c>0$ gives $B^2>A(A-1)\ge(A-1)^2$, hence $B^2\ge1/8$. This proves the distance bound.

## 3. Continuing every inverse with one sign rule

Let $T=64+\beta$. Move $w$ from $\beta$ to $T$ along the straight segment, in $1024m$ equal steps. At the beginning the list $(z_0,\ldots,z_{2m})$ is $P_0,\ldots,P_m$ followed by $m$ copies of $\beta$. Along the segment the entries are $z_i(w)=f^i(z(w))$, so $z_{2m}(w)=w$. For $i<2m$ they are univalent and nonvanishing on $Q$, because $f^{2m-i}(z_i(w))=w$ and zero would violate the derivative identity.

On any disk of radius $d$ centered at $w$ where an entry $Z$ is nonvanishing and univalent we have
$$
                      |Z'(w)/Z(w)|\le 4/d                           \tag{3}
$$
by Koebe's quarter theorem. Thus a step of length at most $d/4$ with this disk available at each point changes its continuous argument by at most one radian. The first segment has $d=1/(4m)$ available throughout. To update a list of inverse depth $l$ for one step, first set $z_l^{\rm new}$ to the new base point. In descending order use
$$
       (z_i^{\rm new})^2=z_{i+1}^{\rm new}-c,\qquad
                \Re(z_i^{\rm new}\overline{z_i^{\rm old}})>0 .       \tag{4}
$$
This chooses exactly one square root, the correct one. Equivalently multiply the old entry by the principal square root of $(z_{i+1}^{\rm new}-c)/(z_i^{\rm old})^2$. This normalized input avoids the negative real axis.

## 4. Removing one digit

At the base $T$ label each inverse of $f^l$ by $0\le a<2^l$ according to the leading term $e(a/2^l)w^{1/2^l}$ on continuing outwards in the right-hand sector around $T$. All critical values have modulus at most two, so this makes sense. Initially $l=2m$ and $a=Dj$ by (2).

Let $u=\sqrt{T-c}$ with positive real part. The entry $z_{l-1}$ is $(-1)^a u$ by the asymptotic label. Record the parity from its real part. If $l=1$ stop. Otherwise drop $z_l$ and transport the remaining inverse of depth $l-1$ back to $T$ by (4), along the path in the indicated order
$$
 \begin{array}{ll}
             u,\ 8,\ 64,\ T                   & (a\ \text{even}),\\
            -u,\ -8,\ 8i,\ 8,\ 64,\ T          & (a\ \text{odd}).
 \end{array}                                                         \tag{5}
$$
Here $|u-8|\le4/8$ and the paths have modulus greater than five. The disks of radius three along them admit nonvanishing univalent inverse entries since all critical values are in the radius-two disk. The step count is bounded by an absolute constant. For example use one step to $\pm8$, sixteen on each diagonal, eighty from $8$ to $64$ and four from $64$ to $T$.

The new label is $\lfloor a/2\rfloor$. To see this deform $8$ to $R\ge8$ and $64$ to $R^2$ everywhere, with $T=R^2+\beta$ and $u=\sqrt{T-c}$. The paths stay outside all critical values and the discrete label assignment is unchanged. As $R\to\infty$ use the monic leading powers. In the odd case the argument of the new base starts near $+\pi$ and goes down to zero via the upper half plane, even when $-u$ starts just below the real axis. In the even case its net change tends to zero. Thus the initial factor $e(a/2^l)$ is multiplied in the limit by $\exp(-i\pi(a\bmod 2)/2^{l-1})$. This proves the digit rule.

Read the $2m$ bits starting with the least significant. The first $m$ are zero, the remaining $m$ give $j$. The first segment and all the digit steps together cost $O(m^2)$ operations.

The [finite checks](check_dyadic_labels.py) use complex ball arithmetic to certify every sign through $m=5$. For $m\le3$ they also read the label independently after reaching $T$. Move to $64$, then increase the positive base by factors $9/8$, keeping (4) with the available radius $w-2$. Stop beyond $(16D^2)^{D^2}$. Then the first entry has modulus greater than $8D^2$ since $|f(z)|+2\le (|z|+2)^2$. At all later points each forward step starting from this entry has argument correction $|\arg(1+c/z^2)|\le4/|z|^2$. The total correction after dividing back by the corresponding powers of two is at most $4/(8D^2)^2$. Thus the closest of the $D^2$ directions is already the asymptotic one.

## 5. Which angle data matter?

A fixed finite collection of angular translations and doubling relations cannot specify the signed sum by itself. Fix $h$ and an odd positive integer $u>1$ congruent to one modulo $2^h$. At every level relabel $x_j$ by $x_{uj}$ with indices modulo $D$. This preserves conjugation, angle doubling between levels, the lists, the first $h$ levels pointwise and all translations by multiples of $2^{-h}$ turns.

Yet the relabeled consecutive polygon has block mean tending to $u|M|/\pi$. Reindexing gives step $2u$. Telescoping the $u$ differences, then using Cauchy–Schwarz on the differences of the left endpoints, bounds the error against $u$ times the true polygon by
$$
             C_u\sum_{j\ \mathrm{odd}}|x_{j+2}-x_j|^2 .
$$
This tends to zero in block mean by [DyadicGrid (14)](DyadicGrid.md#6-consecutive-polygons-and-a-single-depth-sum). The order test here distinguishes the true single traversal. The limiting sum over the growing lists still has no finite evaluation in this argument.
