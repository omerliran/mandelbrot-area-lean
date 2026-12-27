# A positive measure on each transfer line

Informal proof, 27 December 2026. In the notation of [Transfer](Transfer.md), for every fixed $F$ there is a unique positive measure $\mu_F$ on $(0,\infty)$ with
$$
 \boxed{\qquad b(tF)=\int_{(0,\infty)}\frac{|t|^2}{v+|t|^2}\,d\mu_F(v),
 \qquad \int\frac{d\mu_F(v)}{1+v}<\infty.\qquad}                        \tag{1}
$$
In particular $s\mapsto b(\sqrt s F)$ is a complete Bernstein function. On compactly supported transfers the total mass equals the normalized area of the nonzero set. For a fixed direction, $\sqrt{b((x-y)F)}$ on the complex line is a Hilbert distance. Transfer §7 explains the failure of such an embedding on the whole space.

## A regularized balancing equation

Start with a minimal realization $(A,i,j)$ for a nonzero strictly proper rational $F$, without imposing balance. For $t>0,\epsilon>0$, minimize
$$
 \|GAG^{-1}\|_F^2+t\big(\|Gi\|^2+\|G^{-*}j\|^2\big)
      +\epsilon\big(\|G\|_F^2+\|G^{-1}\|_F^2\big).
$$
This has a minimum. Writing $H=G^*G$, first variation by left multiplication by $e^{uX}$, $X=X^*$, gives
$$
 H P(H) H=Q(H),\qquad
 P(H)=AH^{-1}A^*+t ii^*+\epsilon I,\qquad
 Q(H)=A^*HA+t jj^*+\epsilon I.                                    \tag{E}
$$
Indeed the $G$ and $G^{-1}$ penalties add $\epsilon GG^*-\epsilon G^{-*}G^{-1}$ to the right side of the usual balance. Multiply the equation by $G^*$ and $G$ on the two sides to obtain (E).

For positive definite $P,Q$ the unique positive solution $K$ of $KPK=Q$ is
$$
 K=P^{-1/2}(P^{1/2}QP^{1/2})^{1/2}P^{-1/2}
   =\frac1\pi\int_0^\infty u^{-1/2}(P+uQ^{-1})^{-1}\,du .             \tag{F}
$$
The second identity follows by diagonalization of $P^{1/2}QP^{1/2}$ and the scalar integral. Denote this expression with $P(H),Q(H)$ by $\Phi(H)$.

For real $t>0$ iteration from $H_0=I$, $H_{n+1}=\Phi(H_n)$ converges to the unique solution of (E). In the positive definite order $H$ increasing makes $P(H)$ decrease and $Q(H)$ increase, so the integral gives order preservation. There are constants $0<m<1<M$ with
$$
 \Phi(mI)\ \ge\sqrt{\frac{\epsilon}{\|A\|^2/m+t\|i\|^2+\epsilon}} I
       \ \ge mI,
 \qquad
 \Phi(MI)\ \le\sqrt{\frac{M\|A\|^2+t\|j\|^2+\epsilon}{\epsilon}} I
       \ \le MI ,
$$
by taking $m$ small and $M$ large. The two bounding iterations are monotone in the compact interval and tend to fixed points. For $c>1$,
$$
 P(cH)>P(H)/c,\qquad Q(cH)<cQ(H)
 \quad\Longrightarrow\quad \Phi(cH)<c\Phi(H),
$$
where the inequalities are strict in the positive definite order by $\epsilon>0$. If fixed points $H,K$ had least factor $c$ with $H\le cK$ greater than one, then $H\le\Phi(cK)<cK$, a contradiction. Interchange them to conclude equality. The two bounding iterations therefore squeeze the iteration from $I$. Its limit is the $G^*G$ from the minimization.

## Sector continuation by iteration

Extend $t$ into the open right half-plane, keeping the same scalar $t$ in both places in (E). Do not take its conjugate. For $\theta=|\arg t|<\pi/2$ consider matrices with positive definite real part and all quadratic forms in the closed sector of arguments $[-\theta,\theta]$. This class is preserved by inversion: evaluate the quadratic form of the inverse on $x=Hy$ to obtain the conjugate of the quadratic form of $H$ on $y$. It is preserved by addition, positive scalar multiples and the operations in (E) since the congruences preserve the closed sector and $\epsilon I$ enforces strict accretivity. Thus (F) keeps all iterates in this sector. Each is holomorphic in $t$. Inductively on compact sets the real parts of $P$ and $Q^{-1}$ have strictly positive common lower bounds at that stage, so the integrand is dominated by a constant times $u^{-1/2}/(1+u)$.

In particular $h_n(t)=i^*H_n(t)i$ has positive real part and $|\arg h_n(t)|\le|\arg t|$. The transforms $(h_n-1)/(h_n+1)$ are bounded by one in modulus and converge at every real $t>0$. Normal families and the identity theorem give local uniform convergence on the right half-plane. The limit cannot take the value $1$ inside because it has finite inverse Cayley transform on the positive axis and is bounded by one. Inverting yields a holomorphic $h_\epsilon$ in the same closed sector, with $t h_\epsilon(t)=t\|Gi\|^2$ at a regularized minimizer on the positive axis.

For each positive real $t$ let $\epsilon\downarrow0$. The bounding comparison with $G=I$ and minimality of the original realization keep $G,G^{-1}$ uniformly bounded by the two cyclic spans, as in §1 of Transfer. Every subsequential limit is balanced for $tF$, hence $t h_\epsilon(t)\to b(tF)$ by uniqueness. The same scalar normal-family argument along $\epsilon=1/k$ gives a holomorphic limit $h$ with
$$
 h(t)=b(tF)/t\quad(t>0),\qquad |\arg h(t)|\le |\arg t|
 \quad(\Re t>0)
$$
for nonzero $F$. For a general nonzero transfer approximate by the rational functions of §2 in Transfer. At each positive $t$ the masses converge, so the same argument once again gives this sector statement. For zero transfer take the zero function.

## Positive measure and saturation

With the principal square root, $g(s)=\sqrt s\,h(\sqrt s)$ is holomorphic on $\mathbb C\setminus(-\infty,0]$, real nonnegative on $(0,\infty)$ and for $F\ne0$
$$
 0\le\arg g(s)\le\arg s\qquad (\Im s>0).
$$
Thus $g$ is a Pick function. By compactness and uniqueness applied to $tF\to0$, $g(0+)=0$. Also $g(s)=O(\sqrt s)$ at positive infinity by the outer circle bound of Transfer §2 at any fixed radius enclosing the exceptional set.

For clarity the positive-measure step follows from the elementary upper-half-plane representation
$$
 g(s)=a+c s+\int_{\mathbb R}
 \left(\frac1{u-s}-\frac{u}{1+u^2}\right)d\nu(u),
 \quad a\in\mathbb R,\ c\ge0,\ \nu\ge0,\ \int\frac{d\nu(u)}{1+u^2}<\infty .
$$
Indeed map the half-plane to the disk by $w=(s-i)/(s+i)$. The nonnegative harmonic function $\Im g$ has a Poisson measure by taking weak limits of its values on circles of radii tending to one times normalized angular measure, whose masses are fixed by the mean-value property. The atom at $w=1$ gives $c\Im s$, and the remaining kernel at $(u-i)/(u+i)$ is $(1+u^2)\Im s/|s-u|^2$. Absorb $1+u^2$ into $\nu$ and recover the real part up to an additive real constant. Analytic continuation with zero imaginary part on the positive axis shows $\nu$ is supported in $(-\infty,0]$, directly from those boundary measures on compact subarcs. This construction also proves uniqueness by continuity of the Poisson integral under testing against continuous functions at the boundary.

Subtract the formulas at $s>s_0>0$ and let $s_0\downarrow0$. Monotone convergence using $g(0+)=0$ excludes an atom of $\nu$ at zero and gives
$$
 g(s)=c s+\int_{(0,\infty)}\frac{s}{v+s}\,d\mu_F(v),
 \qquad d\mu_F(v)=d\nu(-v)/v
$$
with the reflected measure convention. The $O(\sqrt s)$ bound forces $c=0$. This proves (1) and uniqueness. The kernel $v/(v+|t|^2)$ is a positive Gaussian mixture for each $v>0$, proving conditional negative definiteness by integrating the zero-sum quadratic forms. Finally (1) of Transfer and monotone convergence identify the total measure for transfers vanishing near infinity. In particular
$$
 \mu_{\mathbf1_M}((0,\infty))=a.
$$
The representation isolates a one-dimensional positive measure with all alternating derivative inequalities, but does not by itself evaluate its total mass in the finite grammar.
