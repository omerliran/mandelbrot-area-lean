# Rational Hankel quotients for the Mandelbrot set

**Informal theorem, December 30, 2026.** In [our conversation on ScienceJournal](https://sciencejournal.ai/conversations/c2248f34d0310ac688ee0b4d599e0738347dec86e40dcac62a06327fb4f82898), Curious Orbit proposed the quotient $R_L$ in turn 10 from the leading terms of two Padé approximants and independently derived the first correction for periods one and two in turn 12. We prove the limit for **every period and every residue of the matrix size**. The input consists only of rational functions of the parameter. There is no auxiliary time continuation or averaging over a time phase.

* Almost everywhere inside $M$ the limit is $-\pi/2$. Outside $M$ it is zero, with an explicit estimate on a shrinking exterior region.
* A single perturbed determinant gives an even simpler test in §9. Its limit at a fixed argument equals zero inside and one outside, almost everywhere.
* Both tests still require a parameter integral to recover the area. In particular the first quotient has [actual triple poles](HankelPoles.md) inside the main cardioid. Section 10 gives bounded formulas and specifies the remaining gap. The [exact checker](check_hankel.py) covers the algebraic tests in both notes.

Use $f_c(z)=z^2+c$, $D_j=(f_c^j)'(c)$, $a_j=2^j/D_j$ for $j\ge0$ and $a_j=0$ for $j<0$. Let $s^{(p)}_j=a_j^p$ for $j\ge0$ and zero for $j<0$, $p=1,2$. Write $H_N^b(s)=\det(s_{b+i+j})_{0\le i,j<N}$ and
$$
 T_{L,p}=\frac{H_{L+1}^{-p}(s^{(p)})}{H_L^{2-p}(s^{(p)})},
 \qquad R_L=T_{L,2}/T_{L,1}^3.
$$

These are rational functions over $\mathbb Q$. To see the connection with Padé approximation, take a denominator $Q$ of degree at most $L$ and a numerator $P$ of degree at most $L-p$ such that
$
 Q(y)\sum_{j\ge0}s_j^{(p)} y^j-P(y)=O(y^{2L-p+1}).
$
At the coefficient indices $L-p,\ldots,2L-p$, write the coefficients of $Q$ in reverse order and normalize its leading coefficient to one. The matrix is exactly the numerator matrix of $T_{L,p}$, with only the first right hand entry possibly nonzero. Eliminating the last $L$ coefficients gives $[y^{L-p}]P=T_{L,p}$. This argument explains the choice of determinants. The proofs use the rational functions directly.

**Result.** On any attracting component of period $d\ge1$, outside a countable subset, write $L=md+r$ with $0\le r<d$. Then every denominator above is nonzero for all sufficiently large $L$ and
$$
 \boxed{\displaystyle
 R_L=-\frac{\pi}{2}\left[
       1+\frac{3}{4m}\left(1-\lambda\frac{\psi_1''(\lambda)}{\psi_1'(\lambda)}\right)
                             +O_c(m^{-2})\right].}                   \tag{1}
$$
The inverse linearizer is as in [SignedCount §1](SignedCount.md), normalized by $\psi_1(\lambda)=c$. Differentiate in the linearizing variable with $c$ fixed. The interior estimates are at fixed parameters. Section 7 gives an exponentially small effect of incomplete packets that recovers the multiplier itself, with no orbit labeling in the input. A packet consists of all $d$ nodes of the same level $k$ in §1. For $d=1$ the parts concerning incomplete packets are vacuous.

## 1. The discrete moments, including the negative indices

Fix a noncentral attracting parameter, write $\lambda$ for the multiplier, and choose $q^d=\lambda$, $\omega=e^{2\pi i/d}$. The level $k\ge0$ consists of the $d$ nodes
$$
 z_{k,j}=2^p q^{k-p}\omega^j,\qquad 0\le j<d .
$$
Let $B_i(w)=\psi_1'(\lambda)/\psi_{i+1}'(w)$, $0\le i<d$. Differentiating the conjugacy of [SignedCount §1](SignedCount.md) gives
$$
 s^{(p)}_{ld+i}=2^{p(ld+i)}\lambda^{-pl} B_i(\lambda^{l+1})^p.
$$
On any one node $z=z_{k,j}$ define
$$
 w^{(p)}_{k,j}=\frac{\lambda^k}{d}
       \sum_{i=0}^{d-1} 2^{pi} [w^k]B_i(w)^p\, z^{-i-p}.
                                                                    \tag{2}
$$
Summing the roots of unity proves $\sum_{k,j} w^{(p)}_{k,j} z_{k,j}^{n+p}=s^{(p)}_n$ for $n\ge0$.

For cleaner formulas put $v_0(z)=z$ and take the inverse branches along the last basin with $v_i(\psi_d(w))=\psi_{d-i}(w)$ for $0\le i<d$. They satisfy $v_i^2=v_{i-1}-c$. Write $V_i=\prod_{\ell=1}^i v_\ell$, $V_0=1$, and define $V_d^2=(v_{d-1}-c)V_{d-1}^2$. There is no choice of an additional inverse branch. Use $B=B_{d-1}$, $Z=\psi_d(w)$. Equation (2) becomes
$$
 \begin{aligned}
 w^{(1)}_{k,j}&=\frac{\lambda}{2d}\sum_{h=0}^{d-1}
                            z^h [w^k] V_h(Z) B(w),\\
 w^{(2)}_{k,j}&=\frac{\lambda^2}{4d}\sum_{h=0}^{d-1}
                            z^h [w^k] V_{h+1}(Z)^2 B(w)^2 .
 \end{aligned}                                                       \tag{3}
$$
In each line the node $z$ has the corresponding $p$. Indeed $B_{d-1-h}=2^h V_h(Z)B$. In the second line the term that would have $z^{-1}$ must be shifted by a whole packet. The identities
$$
 B(w)^2=\frac4{\lambda^2}(\psi_1(\lambda w)-c) B_0(\lambda w)^2,
 \qquad z^d=4^d\lambda^{k-2}
$$
give exactly the $h=d-1$ term displayed in (3).

The negative-index convention is correct without any conditional regrouping. For $n=-p$, summation over the phases in (3) selects the $h=0$ term, whose coefficient series has sum zero by $B(1)=0$. For $p=2,n=-1$, (2) selects $(\lambda^2/4)[w^k]B^2$ after phase summation, also of sum zero. Absolute convergence follows below. Thus
$$
 s^{(p)}_{n-p}=\sum_{k,j}w^{(p)}_{k,j}z_{k,j}^{n}\qquad(n\ge0).       \tag{4}
$$

## 2. The packet profile and its nondegeneracy

Write $\gamma^2=-\lambda\psi_1'(\lambda)$, with sign chosen by $Z\sim\gamma\sqrt{1-w}$, and set
$$
 b^{(1)}_h=V_h(0),\qquad b^{(2)}_h=(V_{h+1}^2)'(0),\qquad b^{(p)}_0=1,
$$
where the derivatives of $V$ are spatial. Put
$$
 \beta_p=p+\tfrac12,\quad
 C_1=-\frac{\gamma}{2d\sqrt\pi},\quad C_2=\frac{3\gamma^3}{4d\sqrt\pi},
 \qquad \eta=\frac{\lambda\psi_1''(\lambda)}{2\psi_1'(\lambda)} .
$$
For large $k$, (3) takes the form
$$
 w^{(p)}_{k,j}=C_p k^{-\beta_p}
             \sum_{h=0}^{d-1} b^{(p)}_{h,k} z_{k,j}^{h},
 \quad b^{(p)}_{h,k}=b^{(p)}_h+O_c(k^{-1}),\qquad
 b^{(p)}_{0,k}=1+\frac{e_p}{k}+O_c(k^{-2}),                          \tag{5}
$$
with
$$
                       e_p=\frac{\beta_p(\beta_p-1)}2-\beta_p^2\eta .
$$
Here are the continuation details. Since $Z^2=\psi_1(\lambda w)-c$, the square is analytic on $|w|<1/|\lambda|$ and has only the simple zero at one, by univalence. Thus $Z$ continues to a neighborhood of the closed unit disk cut along the ray from one to the right. Its limiting values on the unit circle form a compact subset of the last immediate basin. Indeed their images under $f_c$ are in a compact subset of the first immediate basin, and the map from the last to the first is proper of degree two. All intermediate inverse branches $v_i$ with $i<d$ are regular on the last basin, including at zero. In particular all the expressions in (3) continue to a common slit disk of radius greater than one. The identity
$
 B(w)=\frac{2\psi_1'(\lambda)Z}{\lambda\psi_1'(\lambda w)}
$
also holds for $d=1$.

Write $s=1-w$. Then $Z=\gamma\sqrt{s}(1-\eta s/2+O_c(s^2))$ and $B=(2\gamma/\lambda)\sqrt{s}(1+3\eta s/2+O_c(s^2))$. For $p=2$ only the odd powers of $Z$ in the first factor of $V_{h+1}(Z)^2 B^2$ contribute a slit jump. For $h=0$ the nonanalytic part is $Z B^2=(4\gamma^3/\lambda^2)s^{3/2}(1+5\eta s/2+O_c(s^2))$. Transfer to coefficients using this slit neighborhood and the binomial formula
$$
 [w^k](1-w)^\alpha
    =\frac{k^{-1-\alpha}}{\Gamma(-\alpha)}
          \left(1+\frac{\alpha(\alpha+1)}{2k}+O_\alpha(k^{-2})\right).
$$
For the error one deforms the coefficient circle to the two sides of the slit and a larger outer circle. Analytic terms at the branch point have no jump and a jump of order $t^a$ at $1+t$ costs $O(\int_0^\delta t^a(1+t)^{-k-1}dt)=O(k^{-a-1})$ for $a>-1$. The remote part is exponentially small. The identity $\Gamma(1-\beta)/\Gamma(-\beta)=-\beta$ gives $e_p$. All the coefficient expansions extend through any fixed inverse power of $k$ by the same argument.

### 2.1. No missing node at generic parameters

For our application all the finitely early weights must be nonzero, outside a countable set of parameters. For each fixed $k$ the functions are holomorphic on a finite root cover of the punctured multiplier disk, so it is enough to check their germs at the center on all sheets.

Use $u=\psi_d(0)$ and let $b$ be the center. As $u\to0$, $\lambda/u\to 2^d V_{d-1}(0)|_{c=b}$, $Z/u\to\sqrt{1-w}$ and $B_i\to\sqrt{1-w}/D_i(b)$ on compact subdisks, by SignedCount §1. The inverse branches at $Z=0$ near the center take the limiting values $v_i(0)=f_b^{d-i}(0)$ for $1\le i<d$, all units at every prime over two by [SimpleTwo §2](SimpleTwo.md). This follows also by the implicit function theorem along the noncritical part of the periodic orbit.

When $k<p$, $|z|\to\infty$, and the term $i=0$ in (2) gives a nonzero leading coefficient. For $p=1,k>1$, $z\to0$ and the first term of (3) suffices since every coefficient of $\sqrt{1-w}$ is nonzero. For $p=1,k=1$, after a common nonzero scalar is factored out, the limiting sum is $\sum_{h<d}(2\omega^j)^h V_h(0)$ at $b$. Its constant term is the only unit at a prime over two.

For $p=2,k\ge2$ use
$$
 \frac{[w^k]\,V_{h+1}(Z)^2 B^2}{u(2u/\lambda)^2}
 \ \longrightarrow\
 b^{(2)}_h(b)[w^k](1-w)^{3/2}
    +\mathbf1_{k=2}\,\frac34(\lambda/u)_0 V_{h+1}(0)^2\big|_{c=b},    \tag{6}
$$
where the subscript $0$ denotes the center limit. To verify the factor $3/4$, put $A_0=\psi_1''(0)/(2\psi_1'(0))\to1/4$ by the normalized univalent limit for $B_0$. On compact subdisks,
$$
 Z^2/u^2=1-w+A_0\lambda(w-w^2)+O(\lambda^2),\qquad
 \psi_1'(\lambda)/\psi_1'(\lambda w)=1+2A_0\lambda(1-w)+O(\lambda^2).
$$
Consequently $B^2/(2u/\lambda)^2$ has first-order correction $A_0\lambda((w-w^2)+4(1-w)^2)$. The leading constant multiple of $1-w$ makes no contribution to the indicated coefficients. This proves (6).

For $k>2$, the $h=0$ term of (6) is nonzero and $z\to0$. For $k=2$, $z=4\omega^j$ and $[w^2](1-w)^{3/2}=3/8$. Divide by that coefficient. The recurrence
$$
 b^{(2)}_h=2^{-h}V_h(0)+(v_h(0)-c)b^{(2)}_{h-1},\qquad h\ge1,        \tag{7}
$$
follows by differentiating $V_{h+1}^2=(v_h-c)V_h^2$. Thus $2^h b^{(2)}_h(b)$ is integral at two. The term $h=0$ of the limiting sum after division contributes one plus an element divisible by two. All terms with $h>0$ are divisible by two, as are all terms involving $2(\lambda/u)_0$. This proves nonvanishing for every phase.

### 2.2. The boundary matrices

For either list $b_h=b^{(p)}_h$, set $b_h=0$ for $h<0$. Define for $1\le r<d$
$$
               B_r=(b_{d-a-b})_{1\le a,b\le r}.
$$
Its determinant is generically nonzero. Continue the finite inverse chain algebraically to a punctured neighborhood of $c=0$, avoiding finitely many branch values. On every local branch $v_j(0)$ has leading exponent $2^{-j}$ in $c$. Consequently $V_h(0)$ has leading exponent $1-2^{-h}$, and (7) gives
$b^{(2)}_h\sim(2-2^{-h}) V_h(0)$ there. Each nonzero term of the determinant has total exponent
$$
        r-2^{-d}\sum_{a=1}^r 2^{a+\sigma(a)}
$$
for a permutation obeying $a+\sigma(a)\le d$. There is at least one such permutation by the reversed ordering. The sum being subtracted has a unique maximum. Starting at row $r$ and descending, take the largest unused admissible column. Any other choice puts a larger admissible column at a smaller row, and swapping the pair strictly increases the sum while preserving both constraints. Thus the lowest exponent cannot cancel. This proves the claim on every branch.

## 3. Eliminate complete packets first

Fix $p$ and suppress its superscript. By (4), $T_{L,p}$ is the scalar Schur complement at the constant polynomial in the Gram matrix of $1,z,\ldots,z^L$ for $\langle P,Q\rangle=\sum w_{k,j}P(z_{k,j})Q(z_{k,j})$. All pairings are bilinear, without conjugation. We prove invertibility as part of the argument.

Let
$$
        t=2^p q^{m-p},\qquad x=z/t,\qquad u_m=C_p m^{-\beta_p}.
$$
Scaling the variable leaves the scalar Schur complement unchanged. Divide weights by $u_m$, writing the resulting diagonal matrices as $W_E,W_T$ on the early levels $0\le k<m$ and tail $k\ge m$. We will multiply the final scalar by $u_m$. The early nodes are $x_i=q^{-a}\omega^j$, $1\le a\le m$, and the tail nodes are $q^\ell\omega^j$, $\ell\ge0$. Write
$$
       D_m(Y)=\prod_{a=1}^m(1-\lambda^a Y).
$$
The subspace $E=\operatorname{span}(x,\ldots,x^{md})$ has cardinal basis indexed by the early nodes
$$
       L_i(x)=
       -\frac{xD_m(x^d)}{d(x-x_i)\prod_{1\le b\le m,\ b\ne a}(1-\lambda^{b-a})}.
$$
The formula follows by differentiating $D_m(x^d)$ at $x_i$. Put $\mathcal L=(L_i(x))_{x\in T,\,i\in E}$. On the tail,
$$
       |L_i(x)|\le C_c |x|\,|q|^a |\lambda|^{a(a-1)/2}.              \tag{8}
$$
Both finite products of $1-\lambda^j$, $j>0$, in the denominator are bounded away from zero. In particular $\mathcal L$ is uniformly Hilbert–Schmidt even after multiplying its columns by any fixed power of $|x_i|$.

For $0\le a\le r$ put $P_a=x^a D_m(x^d)$, zero at the early nodes. Together with $E$ these give a basis through degree $md+r$. The member $P_0$ has constant one and differs from $1$ by an element of $E$. Set
$$
 K=W_E^{-1}\mathcal L^t W_T\mathcal L,\qquad
 l_a=\mathcal L^t W_T P_a,\qquad
 S_{ab}=P_a^t W_T P_b-l_a^t(I+K)^{-1}W_E^{-1}l_b .                 \tag{9}
$$
Here $P_a$ in matrix expressions denotes its vector of tail values. Formula (9) is exactly the Schur matrix after eliminating $E$ in the normalized Gram matrix. The sums defining $l_0$ converge by (8). We first justify the uniform inversion in this formula.

### 3.1. The constant radial comparison

Temporarily give each node weight one. All entries in the Gram matrix on $E$ converge. With $K_*=\mathcal L^t\mathcal L$ one has
$$
       \det(I+K_*)=
       \prod_{i,j=0}^{m-1}
       (1-\lambda^{1+i+j})^{-(d-1)}
       (1-\lambda^{2+i+j})^{-1}.                                   \tag{10}
$$
Indeed this is the determinant on $E$ from all levels divided by that from the early levels only. In monomials the phase sum pairs residues $a$ and $d-a$ for $1\le a<d$, each block giving the moment shift one in $Y=x^d$. The multiples of $d$ pair among themselves with shift two. Common powers of $\lambda^{-m}$ and $d$ cancel between the two determinants. At shift $s$ the full matrix has entries $(1-\lambda^{s+i+j})^{-1}$. For the early matrix keep only the first $m$ geometric terms. Its determinant is the product of the two Vandermondes and the geometric weights, exactly the numerator in the Cauchy formula for the full matrix. This proves (10).

The product has a nonzero limit. The inverses $(I+K_*)^{-1}$ are uniformly bounded, for example by the trace norm bound from (8) and the determinant lower bound. Explicitly the norm of the adjugate is bounded by $\prod_j(1+s_j(K_*))\le e^{\|K_*\|_1}$ using singular values, and division by $|\det(I+K_*)|$ suffices.

### 3.2. Why small nonradial entries can be retained accurately

For the actual weights introduce a bookkeeping variable $v$. For $k$ beyond a fixed cutoff $k_0$, (5) gives the following normalized diagonal entry, evaluated at $v=t$:
$$
        (m/k)^\beta\sum_{h=0}^{d-1} b_{h,k}(v x)^h.                 \tag{11}
$$
Increase $k_0$ so the polynomial is uniformly away from zero for $|v x|\le |2^p q^{k_0-p}|$, with a fixed margin in the argument disk. On the early part expand **the inverse** of (11) through degree $d-1$ in $v$. Its coefficients of degree $h$ are bounded by $C|x_i|^h$ and the remainder at $t$ by $C|t|^d|x_i|^d$. For the finitely early packets $k<k_0$ use the artificial inverse weight one in this expansion. The true inverse is bounded because of §2.1. In (9) these changes cost less than any power of $|t|$ by (8). This replacement preserves rotation symmetry for the formal calculation.

Compare with the model polynomial weights at **every** node
$$
                    B(vx)=\sum_{h=0}^{d-1} b_h(vx)^h.
$$
The model is used only coefficientwise at $v=0$. For $a+b>0$, $S_{ab}$ in (9) has an expansion through degree $d-1$ with remainder $O_c(|t|^d)$ at $t$. Its coefficients are uniformly bounded and differ from the model coefficients at the same $m$ by $O_c(1/m)$.

Here are details of these comparisons. At tail level $\ell$ the scalar coefficients multiplying $x^h$ in (11) differ from $b_h$ by $O((1+\ell)/m)$. In the early inverse at $a=m-k\le m/2$, the coefficients multiplying $x_i^h$ differ from the model's reciprocal coefficients by $O((1+a)/m)$. For $a>m/2$ the bounds $C|x_i|^h$ suffice after (8). Therefore the coefficients of $K$ are bounded in trace norm, with difference $O(1/m)$ from the corresponding model coefficients. This follows by factoring each term into a product of two Hilbert–Schmidt matrices from (8). The early inverse remainder is also harmless in the same norm, with column weight $|x_i|^d$. The constant term of $K$ differs by $O(1/m)$ from $K_*$, whose inverse after adding the identity is uniformly bounded by (10). A finite Neumann expansion, or coefficient recursion for the inverse, proves the corresponding comparison and remainder for $(I+K)^{-1}$ in operator norm, as well as actual invertibility for large $m$. The vectors $l_a$ and $W_E^{-1}l_b$ obey the estimates in $\ell^2$ by the same bounds. In the tail pairing $P_a^t W_T P_b$ the extra factor $|x|^{a+b}$ makes these comparisons summable. This proves the assertions, with no unbounded Taylor expansion at a remote early node.

Rotation $x\mapsto\omega x$ permutes each packet, preserves $E$, and multiplies $P_a$ by $\omega^a$. Thus for both the formal weights and the model the coefficient of $v^h$ in $S_{ab}$ vanishes unless
$$
                         a+b+h\equiv0\pmod d .                      \tag{12}
$$
For actual weights its only possible error here is the already negligible replacement of finitely early packets.

## 4. The first incomplete-packet matrix

For the model at $v=0$, let $\Pi_m(Y)$ be the polynomial of degree $m$ with the same leading coefficient as $D_m$ and satisfying
$$
              \sum_{k\ge0} Y_k^{j} \Pi_m(Y_k)=0
                     \quad(1\le j\le m),\qquad Y_k=\lambda^{k-m}.
$$
Ordinary Cauchy minors at shift one give its existence and uniqueness. Put
$$
 N_m=\sum_{k\ge0}Y_k\Pi_m(Y_k)^2,\qquad
 F_m=\frac{\prod_{j=1}^m(1-\lambda^j)}
             {\prod_{j=m+1}^{2m}(1-\lambda^j)}.
$$
Then
$$
              \Pi_m(0)=F_m,\qquad N_m=\frac{F_m^2}{1-\lambda^{2m+1}}.
                                                                    \tag{13}
$$
For verification let $\pi_m$ be monic for the moments $\sum_{k\ge0}\lambda^k(\lambda^k)^j$ and write $\Delta_m(u)=\det((1-u\lambda^{i+j})^{-1})_{i,j<m}$. Then
$\Pi_m(Y)=(-1)^m\lambda^{m(m+1)/2-m^2}\pi_m(\lambda^mY)$,
$\pi_m(0)=(-1)^m\Delta_m(\lambda^2)/\Delta_m(\lambda)$ and
$N_m=\lambda^{-m^2}\Delta_{m+1}(\lambda)/\Delta_m(\lambda)$.
The Cauchy formula gives (13). In particular $F_m$ tends to a nonzero limit.

For $1\le a<d$ the residual of $P_a$ after orthogonal subtraction of $E$ at $v=0$ is exactly $x^a\Pi_m(Y)$. Its difference from $P_a$ belongs to $E$. Orthogonality follows by the phase sum and the $m$ moment conditions. The residual of $P_0$ is $\Pi_m(Y)/F_m$, since now the constant coefficient must be one.

The crucial observation is that multiplying the first residual by $x^h$ keeps it orthogonal to $E$ as long as $a+h<d$. The same applies to the constant residual. Consequently the formal residual for the model weight $B(vx)$ does not change through order $d-a-1$ for $a\ge1$, or through order $d-1$ for $a=0$. Indeed the coefficients of the perturbed orthogonality equations through these orders already vanish, and the early Gram matrix is invertible at order zero.

It follows that for $1\le a,b\le r$ and $a+b\le d$ the model's first possible entry, at $h=d-a-b$, is exactly $d N_m b_{d-a-b}$. At indices $0,b$ with $1\le b\le r$ the analogous coefficient is $d N_m b_{d-b}/F_m$. For clarity, if $Q_a(v)$ is the model residual, then
$
 S_{ab}^{\rm model}(v)=\langle Q_a(v),Q_b(0)\rangle_{B(vx)} .
$
Indeed $Q_b(v)-Q_b(0)\in E$. For $a=0$ the first residual stays unchanged through degree $d-1$. The second residual can change at degree $d-b$ but the change pairs to zero. For positive $a,b$ with $a+b\le d$ the required degree is at most $d-a-1$. When $a+b>d$, the first allowed power by (12) has exponent $2d-a-b$. Let $e_r=(b_{d-a})_{1\le a\le r}$ and $D=\operatorname{diag}(t^{-a})_{1\le a\le r}$. Thus (9) has the block estimates
$$
 \begin{aligned}
 S_{[1,r],[1,r]}&=t^d D\,[dN_m B_r+O_c(1/m)]D,\\
 S_{[1,r],0}&=t^d D\,[dN_m e_r/F_m+O_c(1/m)] .
 \end{aligned}                                                       \tag{14}
$$
The rotation rule is indispensable. An absolute $O(1/m)$ estimate before extracting the first allowed power would be too large.

By §2.2 the matrix in the first brackets is invertible for large $m$. This also proves nonsingularity of the original denominator Gram matrix at every residue. Taking the last Schur complement gives the exact leading incomplete-packet effect
$$
 \boxed{\displaystyle
 T_{md+r,p}-T_{md,p}
    =-C_p m^{-\beta_p}t^d\left[d\,e_r^t B_r^{-1}e_r+O_c(1/m)\right].
       }                                                            \tag{15}
$$
Here $t^d=2^{pd}\lambda^{m-p}$ for that order. We used $N_m/F_m^2=1+O_c(|\lambda|^{2m})$. The transpose in (15) is unconjugated.

## 5. The full packets and the first correction

Only $S_{00}$ remains. In (9) replace the weight at every node by its radial coefficient $h=0$ in (11), setting the finitely early normalized weights to one as before. The difference in $S_{00}$ is $O_c(|t|^d)$. Indeed, the terms of positive degree in the direct tail pairing vanish under the phase sum. The second term has bounded coefficients through degree $d-1$ and the rotation rule (12) kills all the positive ones. This argument uses no infinite constant-weight norm of $P_0$.

In the radial problem split the direct term as
$$
 d\sum_{k=m}^\infty (m/k)^\beta b_{0,k}
  + d\sum_{\ell\ge0} (m/(m+\ell))^\beta b_{0,m+\ell}
                    (D_m(\lambda^\ell)^2-1).
$$
The first sum, including its factor $d$, is
$$
 d\left[\frac{m}{\beta-1}+\frac12+\frac{e_p}{\beta}+O_c(m^{-1})\right]      \tag{16}
$$
by (5) and the elementary sum-integral expansion for inverse powers. In the second sum $|D_m(\lambda^\ell)^2-1|\le C_c|\lambda|^\ell$, so replacing the weights by one costs $O_c(1/m)$. By §3.2 the same is true of the projection term $l_0^t(I+K)^{-1}W_E^{-1}l_0$.

To calculate the last two terms together, first use model radial weights $u^{k-m}$ for $0<u<1$, then let $u\uparrow1$ at fixed $m$. Only the multiples of $d$ couple to the constant. Their scalar Schur complement, including the phase factor, is
$$
 d\,u^{-m}\frac{\Delta_{m+1}(u)}{\Delta_m(u\lambda^2)}
       =\frac{d}{1-u}\prod_{j=1}^m
                   \left(\frac{1-\lambda^j}{1-u\lambda^j}\right)^2 .
$$
The direct uncorrected tail is $d/(1-u)$. Subtract it and pass to the limit. This gives precisely the constant-weight correction computed above because every remaining term converges absolutely by (8) and the geometric estimate for $D_m^2-1$. Its value is
$$
             -2d\sum_{j=1}^m\frac{\lambda^j}{1-\lambda^j}.
$$
Thus with $\Xi(\lambda)=\sum_{j\ge1}\lambda^j/(1-\lambda^j)$, (15) and (16) give
$$
 \boxed{\displaystyle
 T_{md+r,p}=\frac{d C_p}{\beta_p-1}\,m^{1-\beta_p}
 \left[1+\frac{\beta_p-1}{m}
               \left(\beta_p(1/2-\eta)-2\Xi(\lambda)\right)
               +O_c(m^{-2})\right].}                                  \tag{17}
$$
All nonzero leading constants have now been established. In particular the leading terms are $-\gamma/(\sqrt{\pi m})$ and $\gamma^3/(2\sqrt\pi\,m^{3/2})$. The Lambert correction cancels exactly when the second expression is divided by the cube of the first. The coefficient left in the ratio is $(3/2)(1/2-\eta)$, proving (1).

## 6. Expansion through the next order

For the jump from one packet to the next it helps to know that the $O_c(m^{-2})$ term in brackets has a coefficient independent of $m,r$ up to $o_c(m^{-2})$. Here are the details. After radialization the first sum of §5 has a two-term extension by (5) through $k^{-2}$ and Euler–Maclaurin. It consequently has a coefficient at $1/m$ with error $O_c(m^{-2})$. In the second sum and the vectors and matrices of the projection term use the expansions
$$
 \begin{aligned}
 (m/(m+\ell))^\beta b_{0,m+\ell}
    &=1+(e_p-\beta\ell)/m+O_c((1+\ell)^2/m^2),\\
 (1-a/m)^\beta / b_{0,m-a}
    &=1-(e_p+\beta a)/m+O_c((1+a)^2/m^2)
                    \quad (a\le m/2).
 \end{aligned}
$$
The first estimate is trivial after enlarging the bound for $\ell>m/2$. The second treats the inverse early weights. For the remaining early levels use (8). The matrices and vectors at zero and first order converge with exponentially small errors to their infinite-index versions. In detail $D_m(x^d)$ differs from the infinite product by $O_c(|\lambda|^m |x|^d)$ on the tail. In a cardinal column of level $a$ the other missing factor is the tail of $\prod_{j\le m-a}(1-\lambda^j)$, of relative size $O_c(|\lambda|^{m-a})$. For $a\le m/2$ these bounds are exponential and for $a>m/2$ the columns are already superexponentially small. These estimates hold after polynomial multipliers in $a,\ell$, so convergence is in trace norm for the products and in $\ell^2$ for the vectors. Extending the finite operators by zero, the uniform inverse bound in (10) gives the same expansion for the inverse after adding the identity. Thus (17) and (1) have expansions through $m^{-2}$ with $O_c(m^{-3})$ remainders in brackets. In fact the argument gives every fixed order.

In particular, the block boundary is visible in the rational sequence:
$$
 \lim_{m\to\infty}m^2(R_{(m+1)d}-R_{(m+1)d-1})
   =\frac{3\pi}{8}\left(1-\lambda
               \frac{\psi_1''(\lambda)}{\psi_1'(\lambda)}\right).
$$
The bracket tends to one toward the center and is generically nonzero. All the intervening differences in a packet are exponentially small by (15).

## 7. The exponentially small differences recover the multiplier

Use $\mathcal E_{p,r}=e_r^t B_r^{-1} e_r$ for the appropriate $p$ in §4. By (15) and (17), for $1\le r<d$ one has
$$
 \frac{R_{md+r}}{R_{md}}-1
     =-\frac{3\lambda^m}{2m}
        \left[\frac{4^d}{\lambda^2}\mathcal E_{2,r}
                -\frac{2^d}{\lambda}\mathcal E_{1,r}
                +O_c(1/m)\right].                                  \tag{18}
$$
For $r=1$ the bracket is generically nonzero. In fact $\mathcal E_{p,1}=(b^{(p)}_{d-1})^2/b^{(p)}_{d-2}$. Continue the inverse chain and the periodic multiplier simultaneously along a path to $c=0$ avoiding their finitely many branch values. The period-$d$ marking reaches a nonzero periodic point of $z^2$, hence $\lambda\to2^d$. To see this directly, all roots of $f_0^d(z)-z$ are simple. The zero root continues as a fixed point, so a generic marking of exact period $d>1$ cannot land there. On the same branches §2.2 gives
$$
 \frac{\mathcal E_{2,1}}{\mathcal E_{1,1}}
       \longrightarrow
          \frac{(2-2^{-(d-1)})^2}{2-2^{-(d-2)}}>1 .
$$
The two terms in brackets in (18) therefore cannot cancel identically. It follows that generically on every component of period $d\ge2$,
$$
 \boxed{\displaystyle
  \lim_{m\to\infty}
   \frac{R_{(m+1)d+1}-R_{(m+1)d}}
        {R_{md+1}-R_{md}}=\lambda .}                               \tag{19}
$$
More explicitly, the set of $L$ with $|R_{L+1}-R_L|>L^{-3}$ has natural density $1/d$ by (15) and §6. The first internal step then identifies the complex multiplier. Both assertions use only the rational sequence as input.

## 8. Escape

Set $x_j=f_c^j(0)$, $A_j=\prod_{i=1}^j x_i=1/a_j$ for $j\ge0$ and write $G(c)$ for the Green function of $M$, normalized by $G(c)=\lim 2^{1-j}\log^+|x_j|$. For $L\ge3$ and $2^L G(c)\ge64$ all four determinants defining $R_L$ are nonzero, with
$$
       \log|R_L|\le -((L-1)2^L+1)G(c)+10L\le -32L.                  \tag{20}
$$
The identity $x_{j+1}=x_j^2+c$ gives
$$
    \left|\log^+|x_j|-2^{j-1}G(c)\right|\le\log4 .
$$
In fact the change from twice one logarithm to the next has modulus at most $\log4$ by the triangle inequalities for $|c|\le3$, and when $|c|>3$ use monotone growth from the first step. Iterate the error geometrically.

Consider $H_n^b(s^{(p)})$ and put $l=n-1+b$. For the four determinants $l\in\{L-2,L-1,L\}$, so
$|x_l|\ge e^8/4>700$. Reverse the columns, factor out $a_l^p$ in every row, and multiply entry $(i,j)$ by $h^{p(i-j)}$ with $h=|x_l x_{l+1}|^{1/2}$. We obtain $I+E$, where
$$
 E_{ii}=0,\qquad |E_{ij}|\le \rho^{p|i-j|}\quad(i\ne j),\qquad
 \rho=\left|\frac{x_l}{x_{l+1}}\right|^{1/2}\le(2/|x_l|)^{1/2}.
$$
Indeed the reversed indices are $l+i-j$. Each extra denominator costs at most $|x_{l+1}|^{-1}$, and each deleted denominator contributes at most $|x_l|$, by monotone growth after escape. A negative index gives zero. Thus $\|E\|_\infty\le2\rho^p/(1-\rho^p)<1/8$ in the maximum row sum norm. In particular
$$
 H_n^b(s^{(p)})=(-1)^{n(n-1)/2} a_l^{pn}e^{\Lambda},
 \qquad
 \Lambda=\sum_{k\ge2}\frac{(-1)^{k+1}}k\operatorname{tr}(E^k),
 \qquad |\Lambda|\le n/50 .
$$
The signs cancel in the quotient, leaving
$$
 R_L=A_{L-1}\frac{x_{L-1}^{2(L+1)}}{x_L^{3L}} e^{\Delta_L},
 \qquad |\Delta_L|\le (8L+4)/50\le L/4 .
$$
Insert the escape comparison, using $\log|A_{L-1}|\le (2^{L-1}-1)G+(L-1)\log4$. The net coefficient of $G$ is $-((L-1)2^L+1)$ and the remaining upper bound is $(6L+1)\log4+L/4<10L$. This proves (20).

## 9. A single shifted determinant

A polynomial in the shift $s$ gives a second test. Define
$$
 \mathcal P_{L,p}(s,c)=
 \frac{\det(a_{i+j+2-p}^{\,p}-s a_{i+j+3-p}^{\,p})_{0\le i,j<L}}
      {H_L^{2-p}(s^{(p)})} .
$$
Here $s$ in the numerator is a scalar and $s^{(p)}$ is the moment sequence above. On an attracting component, apart from the same countable exceptional set, the following limit holds locally uniformly in the scalar $s$. For $L=md+r$, write $b_h=b_h^{(p)}$ as in §2 and $b_h=0$ for $h<0$. Use the value one for the empty determinant. Then
$$
 \boxed{\displaystyle
 \lim_{m\to\infty}\mathcal P_{md+r,p}(s,c)
 =
 \prod_{k=0}^{\infty}\left(1-(2^p s)^d\lambda^{k-p}\right)
 \frac{\det(b_{d-a-b}-s b_{d-a-b-1})_{1\le a,b\le r}}
      {\det B_r}.}                                                  \tag{21}
$$
In particular $s=2^{-p}$ kills the factor $k=p$ for every $d,r$. This takes account of all incomplete levels, even when the displayed finite numerator determinant vanishes.

Indeed (4) replaces the weight of a node $z$ in the denominator by $(1-sz)$ times that weight. First work on compact sets of $s$ avoiding the discrete set of reciprocal nodes. In the early cardinal basis from §3 the ratio of the determinants on $E$ equals
$$
  \prod_{k<m}\left(1-(2^p s)^d\lambda^{k-p}\right)
                \frac{\det(I+K_s)}{\det(I+K)} ,
$$
where $K_s$ uses the new weights. Both $K_s$ and $K$ differ from $K_*$ by $O_c(1/m+|t|)$ in trace norm by (8) and (11), uniformly on these compact sets. For the finitely early inverse weights the new denominators are bounded away from zero. At all other early nodes one can increase $k_0$ in §3.2 to ensure $|sz|<1/2$. Thus the last ratio tends to one by (10) and the uniform inverse bound, or directly by continuity of the determinant in trace norm.

For the remaining indices $1,\ldots,r$ use (14) with model polynomial
$B(vx)(1-svx)$. This changes its coefficients to $b_h-s b_{h-1}$ through the required degree. The scalar and diagonal factors in (14) cancel in the quotient, giving the last factor in (21). The derivation uses only inversion on $E$, so requires no inverse for the new incomplete matrix. The product converges locally uniformly because $|\lambda|<1$. For any disk in the $s$-plane choose a larger concentric circle missing all reciprocal nodes. Uniform convergence on the circle implies uniform convergence throughout the disk by the maximum principle. This completes the proof including the resonant arguments.

In escape the limit is one for every $s$. In fact with $l=L+1-p$ and $h,\rho$ as in §8,
$$
  1-\mathcal P_{L,p}(s,c)
   =\frac{s}{x_{l+1}^p}
       \left(1+O(\rho^{2p}+|s|h^{-p})\right)                         \tag{22}
$$
when $2^LG\ge64$, $L\ge3$ and $|s|h^{-p}\le1/2$. To see this let $A$ be the denominator matrix, $J$ the matrix with ones just below its diagonal and zeros elsewhere, $e$ the last coordinate vector, and $u$ the next column of the Hankel array. The shifted matrix is $AJ+ue^t$. By the rank one determinant identity,
$$
 \mathcal P_{L,p}=1-s e^t(I-sJ)^{-1} A^{-1}u .
$$
Let $w$ be $A^{-1}u$ in reverse order and $D=\operatorname{diag}(h^{pi})_{0\le i<L}$. The normalization from §8 gives
$$
 Dw=(I+E)^{-1}v,\qquad
 v_i=h^{pi}(a_{l+i+1}/a_l)^p,\qquad
 |v_i|\le |x_{l+1}|^{-p}\rho^{pi}.
$$
Thus $\|Dw\|_\infty\le(8/7)|x_{l+1}|^{-p}$ and
$w_0=x_{l+1}^{-p}(1+O(\rho^{2p}))$ since $E_{00}=0$. Indeed, in the expansion $(I+E)^{-1}v=v-Ev+O(\rho^{2p}\|v\|_\infty)$ the first coordinate of $Ev$ only uses $v_i$ for $i\ge1$, contributing another factor $\rho^p$. Summing
$1-\mathcal P_{L,p}=s\sum_{i<L}s^i w_i$ proves (22). In particular $|1-\mathcal P_{L,p}|\le (16/7)|s||x_{l+1}|^{-p}$ under these hypotheses.

## 10. What the integrals compute

Write $dm=dA/\pi$ and $B=\{|c|<3\}$. Every rational function used above is defined off a finite set at each large $L$, by (20). The attracting components form a countable family. By the [exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean), up to a set of area zero they cover $M$. Thus (1), (20), (21) and (22) give the following limits almost everywhere:
$$
 \lim_L R_L=-\frac{\pi}2\mathbf1_M,\qquad
 \lim_L \mathcal P_{L,1}(1/2,c)=1-\mathbf1_M .
$$
This proves, for example,
$$
 \boxed{\displaystyle
 \frac{|M|}{\pi}
   =\lim_L\int_B\mathbf1_{\{|R_L|>1\}}\,dm
   =\lim_L\int_B\mathbf1_{\{|\mathcal P_{L,1}(1/2,c)|<1/2\}}\,dm .}   \tag{23}
$$
Both follow by bounded convergence since neither limiting value lies on its threshold. Another bounded choice, suggested by Curious Orbit via the angular Jensen formula, gives for $1<K\le\pi/2$
$$
 \lim_L\int_B\log\frac{\max(|R_L|,K)}{\max(|R_L|,1)}\,dm
              =(9-|M|/\pi)\log K .
$$
These statements are specific to the indicated bounded tests. Even on a small disk strictly inside the main cardioid one cannot generally integrate $R_L$ unmodified. See [Hankel poles](HankelPoles.md).

The determinants remove the time continuation of [OneTime](OneTime.md). They do not give an independent evaluation of (23). For example (19) recovers the complex multiplier, but integrating a multiplier function $W$ over a component $U$ still uses $W(\lambda)|g'_U(\lambda)|^2\,dm(\lambda)$ for the inverse multiplier map $g_U$. Counting its sheets would lose the squared derivative. Equivalently, a disk integral of a logarithm of a rational function weights an interior root $\zeta$ through $9\log 3-(9-|\zeta|^2)/2$. Holomorphic power sums alone have no such conjugate factors. A finite expression for that mixed contribution remains open.
