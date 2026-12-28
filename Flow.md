# The area as an index of a Gaussian matrix flow

Informal argument for review, 28 December 2026. Use $J,e$ from [Return](Return.md) §1. Write $E=ee^*$ and $dm=dA/\pi$. For $t>0$ set
$$
 \mathcal T_t(X)=\sum_{n\ge0}\frac{t^n}{n!}J^n X J^{*n},\quad
 S_t=\mathcal T_t(I),\quad W_t=\mathcal T_t(E),\quad
 Q_t=S_t^{-1/2}W_t S_t^{-1/2}.
$$
Then $S_t\ge I$ and $0\le Q_t\le I$ is trace class. For every continuous function $g$ on $[0,1]$,
$$
 \boxed{\displaystyle
   \lim_{t\to\infty}\frac1t\operatorname{Tr}(Q_t g(Q_t))
     =\int_M \mu(c)g(\mu(c))\,dm(c),\qquad 2/3\le\mu(c)\le1.}       \tag{1}
$$
Here $\mu$ is the reciprocal kernel on $M$ from [Return](Return.md) (3). For $0<b<2/3$,
$$
 a=\frac{|M|}{\pi}=\lim_{t\to\infty}
    \frac1t\,n_+\big(\mathcal T_t(E-bI)\big),                         \tag{2}
$$
where $n_+$ denotes the positive index of a self-adjoint form. One can take $b=1/2$.

## 1. A Gaussian identity and monotonicity

Write $S_t(L)$ for the same $S_t$ using a bounded operator $L$ in place of $J$. Since left and right multiplication commute,
$$
 S_t(L-z)=e^{t|z|^2} e^{-t\bar z L} S_t(L)e^{-tzL^*}.
$$
It follows by the Gaussian monomial integral that
$$
 \frac1t\operatorname{Tr}\left[S_t(L)^{-1}
                \sum_{n\ge0}\frac{t^n}{n!}L^n E L^{*n}\right]
     =\int_{\mathbb C}\langle e,S_t(L-z)^{-1} e\rangle\,dm(z).      \tag{3}
$$
Indeed the integrand is $e^{-t|z|^2}\|S_t(L)^{-1/2}e^{t\bar z L}e\|^2$. Expansion is legitimate by Gaussian domination. The integrand decreases in $t$ since $S_t(L-z)$ increases. Its limit is the squared norm of the projection of $e$ onto $\ker(L-z)^*$. On that kernel the inverse is the identity, and
$$
   S_t(L-z)^{-1}\le (I+t(L-z)(L-z)^*)^{-1}
$$
gives the upper bound by spectral calculus. Taking $t=1$ in (3) supplies an integrable majorant for $t\ge1$.

For $\alpha>0$ take $D=E+\sqrt\alpha(I-E)$, $L=DJD^{-1}$. Then
$$
   S_t(L)=\alpha^{-1}D(S_t+(\alpha-1)W_t)D,\qquad
   W_t(L)=D W_t D .
$$
Consequently
$$
 \boxed{\displaystyle
     \frac1t\operatorname{Tr}\frac{\alpha Q_t}{I+(\alpha-1)Q_t}
   \ \downarrow\
     \int_M\frac{\alpha\mu(c)}{1+(\alpha-1)\mu(c)}\,dm(c).}          \tag{4}
$$
The left side is exactly (3). On $M$ the kernel is spanned by the vector with entries $\overline{q_i(c)}$ divided by the diagonal of $D$, while it is zero off $M$. This proves the assertion.

## 2. Removing the weight

The measures assigning mass $\lambda/t$ to each eigenvalue $\lambda>0$ of $Q_t$, with multiplicity, have bounded total mass for $t\ge1$ by (4) at $\alpha=1$. The functions $1/(1+(\alpha-1)x)$ span a uniformly dense subspace of $C[0,1]$. Indeed difference quotients at $\alpha=1$ recover each monomial by uniform convergence. Thus (4) proves (1). There is no mass in the open interval $(0,2/3)$ in the limiting measure. For $b$ in this interval one can therefore integrate $\mathbf1_{\{x>b\}}/x$, taking it zero at zero, by approximation from above and below. This counts eigenvalues above $b$ divided by $t$. Congruence by the bounded invertible $S_t^{1/2}$ preserves positive index and gives (2).

There are also two ways to remove the weight without an eigenvalue cutoff. First,
$$
 \boxed{\displaystyle
  a=\lim_{t\to\infty}\frac1t\operatorname{Tr}
                         \frac{\sqrt t\, Q_t}{I+(\sqrt t-1)Q_t}.}   \tag{5}
$$
Use (3) with $\alpha=\sqrt t$ at $t\ge1$. On $M$ its integrand is at least $2\alpha/(2\alpha+1)$ by the kernel calculation, and it is at most one everywhere. For any fixed exterior $z$, solve $(J-z)b=e$ as in [Return](Return.md) §2. For $|z|>2$ the same proof applies directly. Indeed $\prod_{i=r}^{n-1}|P_i(z)|/|P_n(z)|\le C_z/|P_r(z)|$ by multiplying the ratios $|P_i(z)|^2/|P_{i+1}(z)|=1+O_z(1/|P_i(z)|^2)$. In the expansion of each such product in (6) of Return, picking a nonempty set of variable terms with largest index $k$ adds to this bound a factor $2^{k+1}\prod_{i\ \mathrm{picked}}2/|P_i(z)|$. The sums converge by double exponential escape. This gives a bounded sequence of approximate preimages and hence a solution by weak compactness. Now $(L-z)Db=e$, so
$$
 \langle e,S_t(L-z)^{-1}e\rangle\le\|Db\|^2/t\le\alpha\|b\|^2/t\to0.
$$
For $|z|\ge7$, use the term of order two in $S_t(L-z)$ to bound the integrand by $2\alpha t^{-2}(|z|-6)^{-4}$ since $\|J\|\le6$. Domination proves (5).

Second,
$$
 U(t,\alpha)=\left(1+\frac1{2\alpha}\right)
      \frac1t\operatorname{Tr}\frac{\alpha Q_t}{I+(\alpha-1)Q_t}
 \ge a,\qquad
 \boxed{\displaystyle \inf_{t,\alpha>0} U(t,\alpha)=a.}               \tag{6}
$$
Indeed (4) and $\mu\ge2/3$ give the bound and (5) gives equality for the infimum. For each $\alpha$ the bound decreases with time. Taking the infimum in $\alpha$ retains this property.

## 3. An evolution with an exact nonnegative loss

Choose invertible $R=R_t$ with $R S_t R^*=I$, using the following differential equation
$$
 R_0=I,\qquad R'=-\tfrac12 A A^*R,\qquad A=R J R^{-1}.
$$
The equation has a local solution since its right hand side is smooth on the invertible operators. Since $S_t'=J S_t J^*$, the product $R S_t R^*$ solves a linear equation with constant solution $I$. Thus $R$ is a unitary times $S_t^{-1/2}$. Also $J S_t J^*=\mathcal T_t(JJ^*)\le\|J\|^2 S_t$, whence $\|A\|\le\|J\|$. These bounds and $\|S_t\|\le e^{t\|J\|^2}$ ensure existence and invertibility on each bounded interval. In this section write $Q=R W_t R^*$, unitarily equivalent to $Q_t$. Set
$$
 B=A^*A-AA^*,\qquad
 \mathcal L_A(X)=A X A^*-\tfrac12(AA^*X+XAA^*).
$$
Direct differentiation gives
$$
 \boxed{\quad A'=-\tfrac12 A B,\qquad
        Q'=\mathcal L_A(Q),\qquad B'=\mathcal L_A(B)-B^2.\quad}        \tag{7}
$$

For $t>0$ there is an isometry $V$ into the square-summable sequences of Hilbert space vectors,
$$
           (Vx)_n=\sqrt{t^n/n!}\,J^{*n}R^*x .
$$
Define $(D y)_n=\sqrt{n+1}\,y_{n+1}$. Then $D V=\sqrt t\,V A^*$. All expressions here on the range of $V$ are defined by the factorial bound. We have $V^* D^* V=\sqrt t\, A$ and $\|D^*Vx\|^2=\|DVx\|^2+\|x\|^2$. Therefore
$$
 \boxed{\displaystyle P=I-tB
      =(D^*V)^*(I-VV^*)(D^*V)\ \ge0 .}                             \tag{8}
$$
In particular $N(t)=\operatorname{Tr}Q$ satisfies
$$
 N'(t)=\operatorname{Tr}(B Q),\qquad
 -\frac{d}{dt}\frac{N(t)}t=\frac{\operatorname{Tr}(P Q)}{t^2}\ge0.      \tag{9}
$$
The series for $W_t$ is locally differentiable in trace norm. The positivity uses the order of the commutator in (7).



## 4. An exact loss across a spectral cutoff

There is a refinement which keeps the individual eigenvalues. Set
$$
 V f_n=\sqrt{t^n/n!}\, R J^n e
$$
on the scalar sequence basis, independently of the isometry in §3. Then $Q=VV^*$ and $V D^*=\sqrt t\,A V$ on finite sequences with the scalar lowering shift $D$. This extends to a bounded map on the left by the factorial estimate. The map $V$ has dense range by cyclicity and is injective. Indeed if $Vx=0$ apply the evaluation row $(q_i(c))_i$ to $R^{-1}Vx$ for $c\in M$. The resulting entire series $\sum_n x_n\sqrt{t^n/n!}c^n$ vanishes on a disk, hence identically.

Take an orthonormal basis $u_i$ of eigenvectors of $Q$ with positive eigenvalues $\lambda_i$, and put $A_{ij}=\langle u_i,A u_j\rangle$. Then $w_i=V^*u_i/\sqrt{\lambda_i}$ forms an orthonormal basis in the scalar space, all vectors in the domains of $D,D^*$. It satisfies
$$
 \langle w_i,D^*w_j\rangle=\sqrt{t\lambda_j/\lambda_i}\,A_{ij}.
$$
Subtracting the two squared norms for $w_j$ gives
$$
 \frac1t=\sum_i\left(\frac{\lambda_j}{\lambda_i}|A_{ij}|^2-
                    \frac{\lambda_i}{\lambda_j}|A_{ji}|^2\right).     \tag{10}
$$

For $\phi$ continuously differentiable on $[0,1]$ with $\phi(0)=0$, set $h(x)=x\phi(x)$. It follows that
$$
 -\frac{d}{dt}\frac{\operatorname{Tr}\phi(Q)}{t}
   =\frac1t\sum_{i,j}
    \frac{h(\lambda_j)-h(\lambda_i)-h'(\lambda_i)(\lambda_j-\lambda_i)}
                 {\lambda_i}|A_{ij}|^2 .                            \tag{11}
$$
Indeed multiply (10) by $\phi(\lambda_j)$ and sum in $j$. Absolute convergence follows from $|\phi(x)|\le C x$ and the Hilbert-Schmidt bounds on $D V^*,D^* V^*$. Also
$$
 \frac{d}{dt}\operatorname{Tr}\phi(Q)
  =\operatorname{Tr}\phi'(Q)Q'
  =\sum_{i,j}\phi'(\lambda_i)(\lambda_j-\lambda_i)|A_{ij}|^2.
$$
Use (7) and approximate $\phi'$ uniformly by polynomials, integrating them from zero to approximate $\phi$ with error at most $\epsilon x$. The derivative formula for the approximants passes to the limit locally uniformly since $Q,Q'$ are locally bounded in trace norm. Subtraction gives (11).

In particular for any $s>1$ the following expression is nonincreasing in $t$.
$$
      H_s(t)=\frac1t\sum_i(s-1/\lambda_i)_+
          \ \downarrow\ \int_M(s-1/\mu(c))_+\,dm(c).                \tag{12}
$$
Use convex smooth approximations to $h(x)=(s x-1)_+$ vanishing near zero, then (1). Where $1/s$ lies off the spectrum only terms across the cutoff contribute to (11), as $h$ is affine on each side. The limiting expression is affine in $s$ for $s\ge3/2$ with slope $a$. The difference of the two losses in (11) for two such cutoffs still has to be evaluated to determine this slope independently. The Gaussian flow gives no finite expression for it here.
