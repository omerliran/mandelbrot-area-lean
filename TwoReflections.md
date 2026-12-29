# Which roots are fixed by the two angle indices?

Informal, 29 December 2026. Use [GridReflection](GridReflection.md) with $d=2^{n+1}\ge4$, $N=d-1$, $h=\pi/d$, $\omega=e^{ih}$. Let $a,b$ be two grid indices in $\{0,\ldots,N\}$. Write $A_a=-U_a J$, $U_a=I-2P_a$ as in (1) there and $p_a=(A_a)_{11}$. Consider
$$
       D_{a,b}(z)=\det(I-A_a z^K A_b^* z^K),\qquad
       K=\operatorname{diag}(1,\ldots,N).
$$
Every root is on the unit circle. A specified fraction of the roots comes in complete regular polygons. In an extreme case with only one negative direction in the second system, all but $2d$ of $d(d-1)$ roots can be dropped. This gives exact finite sampling for the first coefficient. The residual roots are still essential.

## 1. Two frequencies and two reflections

The constant coefficient of $D$ is one, its degree is $dN$ by the top determinant and it has no roots in $|z|<1$ by strict contraction. The inverse product is a strict contraction for $|z|>1$, proving the claim on roots. Moreover
$$
      [z^2]D_{a,b}=-p_a\overline{p_b},\qquad
      \sum_{D_{a,b}(\lambda)=0}\lambda^{-2}=2p_a\overline{p_b}.        \tag{1}
$$
Indeed the quadratic term in the log is the quadratic term of $-\operatorname{Tr}(A_a z^K A_b^* z^K)$, and the linear term vanishes. Count all roots with multiplicity.

Write $y=z^d$. The determinant can also be taken on
$$
                I-y U_a z^{-K} U_b z^K .                              \tag{2}
$$
At $y=1$ the product of the two reflections has eigenvalue $1$ on the common positive subspace and the common negative subspace. The sum of the two dimensions is at least $|N-a-b|$. At $y=-1$ the two opposite-sign intersections have total dimension at least $|a-b|$, with eigenvalue $-1$. Nullity at any nonzero point gives at least that order of vanishing by multilinearity in a fixed basis adapted to the kernel. Therefore
$$
 \boxed{\begin{aligned}
     D_{a,b}(z)&=(1-y)^{|N-a-b|}(1+y)^{|a-b|} R_{a,b}(z),\\
     \deg R_{a,b}&=2d\min(a,b,N-a,N-b).
 \end{aligned}}                                                      \tag{3}
$$
All roots of $R$ lie on the unit circle. The discarded roots contribute exactly zero in (1).

## 2. The probe with index one

Put $s_j=\sin(jh)$,
$$
       Z=\sum_{\substack{1\le j<d\\j\ {\rm odd}}}s_j^{-1},\qquad
       v_j=\frac{\omega^{-j}\mathbf1_{\{j\ {\rm odd}\}}}{\sqrt{Zs_j}} .
$$
Only the rank-zero chord from index $1$ to $1+d$ has odd endpoints in the system $b=1$. Consequently $P_1=vv^*$ and $p_1=-2\omega^{-2}/(Z s_1)$. For $0<a<N$,
$$
 \boxed{\quad R_{a,1}(z)=1+z^{2d}+2z^d f_a(z),\qquad
               f_a(z)=v^* z^K U_a z^{-K} v .\quad}                    \tag{4}
$$
Indeed, applying the rank-one determinant identity in (2), divide by $\det(I-y U_a)=(1-y)^{N-a}(1+y)^a$. The ratio is
$$
   1+2y\, v^*z^K(I-yU_a)^{-1}U_a z^{-K}v
            =1+\frac{2y(f_a(z)+y)}{1-y^2}.
$$
The formula for $f_a$ also applies to $a=0,N$. On the circle $f_a$ is real of modulus at most one. It is a Laurent polynomial on even frequencies $-(d-2),\ldots,d-2$, so sampling at $\omega^j$, $0\le j<d$, gives its outermost coefficient without aliasing:
$$
    \frac{\omega^2 p_a}{Zs_1}
       =[z^{2-d}] f_a
       =\frac1d\sum_{j=0}^{d-1}(-1)^j\omega^{-2j} f_a(\omega^j).
                                                                         \tag{5}
$$
Here $[z^{2-d}]f_a=\bar v_1(U_a)_{1,d-1}v_{d-1}$ by direct multiplication. This particular sampling identity uses the rank-one **determinant**. It does not assert exact quadrature of a rational inverse.

## 3. An undirected network for every separation

On each parity class of vertices modulo $2d$ put the same complete graph on $d$ vertices, labeling $2r+\epsilon$ by $r$. Its Laplacian is $L=F S F^*$ with the Fourier matrix $F$ of GridReflection §3. Equivalently the conductance at displacement $m\ne0\bmod d$ is
$$
             \frac{\sin h}{d(\cos h-\cos(2mh))} .
$$
Indeed the off-diagonal Fourier sum of $\sin(jh)$ is $1/(2d)$ times the sum of $\cot((1+2m)h/2)$ and $\cot((1-2m)h/2)$. The constant direction is in the kernel. Fuse the vertices of each rounded pair in their own graph. Allow any number of fusions by transitivity. Parallel conductances add.

For $1\le l<d$ let $R_l(r)$ be the effective resistance between the classes of $r,r+2l$ in the corresponding fused graph, zero if the classes agree. These are ordinary scalar resistances, with the same positive conductances for every index $a$. Set
$$
                 H_l=\sum_{k=1}^{d-1} \frac{|1-\omega^{2lk}|^2}{s_k}.
$$
Then for **every** $l$,
$$
 \boxed{\begin{aligned}
       \sum_{r=0}^{2d-1} R_l(r)&=H_l,\\
       p_a&=\frac{\sin h}{(1-\omega^{2l})^2}
                  \sum_{r=0}^{2d-1} \omega^{-2r}R_l(r).
 \end{aligned}}                                                        \tag{6}
$$
In particular $p_a=(\sin h/2)\sum_{r=0}^{d-1}\omega^{-2r} R_{d/2}(r)$.

To see the projection in this calculation, write $P_{\rm odd}=P_a$, $P_{\rm even}=I-P_a$ and use the column
$$
            w(r)_k=\omega^{-rk}(1-\omega^{-2lk})/\sqrt{s_k}.
$$
If $\epsilon$ is the parity of $r$, we have
$$
              d R_l(r)=\|(I-P_\epsilon)w(r)\|^2 .                    \tag{7}
$$
Indeed a unit injection and withdrawal gives a mean-zero vector $b$ on the original graph. The resistance after fusion is the minimum of
$$
                 (b+B^*c)^*L^+(b+B^*c),
$$
where $B$ has one difference row for each fusion on this parity and $L^+=F S^{-1} F^*$. At the minimum the voltage $L^+(b+B^*c)$ is constant on each class by the normal equations. Summing the currents over each class eliminates $B^*c$ and gives exactly the fused network equations. Conversely the objective is the voltage drop of the minimizing flow at the minimum. In Fourier coordinates multiply by $\sqrt d$ and the common unitary phase $\omega^{-\epsilon K}$. The vector becomes $w(r)$ and the correction space is the range of $P_\epsilon$. This proves (7).

Now $U_a=(-1)^r(2P_\epsilon-I)$, so
$$
         w(r)^* U_a w(r)=(-1)^r(H_l-2d R_l(r)).
$$
Summing after multiplying by $(-1)^r$ gives zero on the left since $|j-k|<d$. This proves the first identity of (6). Multiplying further by $\omega^{-2r}$ and averaging selects $j-k=2-d$ on the left. The only entry is $(U_a)_{1,d-1}=-p_a$. Its factor is $(1-\omega^{2l})^2/s_1$, proving the second identity. The case $l=d/2$ uses $R_{d/2}(r+d)=R_{d/2}(r)$ and $w(r)=2\sqrt Z\,\omega^{-(r-1)K}v$, giving (5) in resistance form.

The shortest and longest separations illustrate the distinction between the total resistance and its first angular moment. At $l=1$, $H_1=4\cot(h/2)$ and the modulus of the moment is $4\sin(h)|p_a|$. At $l=d/2$, $H_{d/2}=4Z$ and the modulus is $4|p_a|/\sin h$. In both cases the total has no dependence on the angle while the moment retains that dependence.
