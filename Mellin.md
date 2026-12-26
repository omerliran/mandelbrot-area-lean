# A zeta residue formula and the mean square that gives the area

This is an informal calculation. It uses the [area theorem](Research.md) and leads to an ordinary Riemann zeta value at each pole of the first vertical line. I also give a test for sufficiency. The mean square changes for other conformal maps even when they preserve the pole data and an arbitrarily long initial segment of the exterior coefficients, and agree to all orders along the real ray. To evaluate the area this way one still has to determine the regular part using the dynamics.

## 1. The two quantities

Use the [negative real access](Heat.md) and reflect the target across zero. Write
$$
 X(w)=-\Psi(-w)=w+a_0+\sum_{m\ge1}a_m w^{-m},
 \qquad a_m=(-1)^{m+1}b_m\quad(m\ge1).
$$
Here $\Psi$ maps the exterior unit disk conformally onto the complement of $M$ with leading term $w$. On the positive real axis define
$$
 V(t)=e^t-\frac{d}{dt}X(e^t),\qquad
 Z(s)=\frac1{\Gamma(s)}\int_0^\infty V(t)t^{s-1}\,dt .
$$
For $\Re s>1$ we have $Z(s)=\sum_{m\ge1}m a_m/m^s$. The area theorem gives $\sum m|a_m|^2<\infty$, which justifies absolute integration by Cauchy–Schwarz there. The integral itself initially works for $\Re s>0$.

The area question concerns the mean
$$
 \boxed{\quad 1-\frac{|M|}{\pi}=F(1)
   =\lim_{T\to\infty}\frac1{2T}\int_{-T}^T |Z(1/2+i\tau)|^2\,d\tau .\quad} \tag{1}
$$
This is an ordinary mean with no summability convention at the boundary. Its proof is in Sections 2 and 3.

There is a meromorphic continuation to $\Re s>-5$. The only poles there are simple and lie at $s_k=-3+2\pi i k/\log 2$ for $k\in\mathbb Z$. I get
$$
 \boxed{\quad \operatorname{Res}_{s=s_k} Z(s)=
 -\frac{9}{2\log 2}(s_k-1)s_k(s_k+1)\zeta(s_k+2).\quad} \tag{2}
$$
In particular the real residue is $-9/\log 2$. Section 4 derives these values directly from the critical recurrence. Section 5 evaluates the mean square of the normalized residues and explains the difference between the two means.

## 2. A local bound at the tip

Here is the local input to (1). In the open right half-plane, uniformly as $v\to0$,
$$
 X(e^v)=2+O(|v|).
 \tag{3}
$$
We give the details since a bound along the positive radius alone would leave a gap in the mean-square argument.

Write $f_c(z)=z^2+c$ and use the inverse dynamical Böttcher map $B_c(r,\theta)$ at potential $r>G_c(0)$ and angle $\theta$, in radians. Its image has Green height $r$. It conjugates $f_c$ to doubling of both variables. At $c=-2$ this map is $2\cosh(r+i\theta)$. We use the usual escape-coordinate properties, including joint continuity at positive admissible heights and $\Psi(w)=B_c(\log|w|,\arg w)$ for $c=\Psi(w)$. See the [Böttcher map construction](https://github.com/girving/ray/blob/75d38a904591d9ae222c5ee99952815ef07b60d9/README.md#L19-L39) and the [coordinate conventions](AtOne.md#landing-and-the-green-measure-on-every-connected-fiber) for the reciprocal variable.

We first prove uniform convergence
$$
 \sup_{G_c(0)<r\le1,\,\theta}
 |B_c(r,\theta)-B_{-2}(r,\theta)|\to0\qquad(c\to-2). \tag{4}
$$
If this fails choose a small fixed discrepancy $\epsilon\in(0,1)$ achieved for $c_j\to-2$. Take the first height $r_j$ with this maximal angular discrepancy as the height decreases from 1, and a witnessing angle $\theta_j$ convergent along a subsequence. We can take a smaller $\epsilon$ than the witnessed errors so the first height is admissible. By positive-height convergence $r_j\to0$. Take $R_j\downarrow0$ sufficiently slowly that $R_j>r_j$ and the discrepancy there tends to zero. The ray segments of heights $[r_j,R_j]$ at $\theta_j$ have a Hausdorff subsequential limit $E$ inside $K_{-2}=[-2,2]$, by boundedness of these sublevels and continuity of the Green function. This connected set has diameter at least $\epsilon$. For each fixed $l$, its $l$-th forward image has diameter at most $2\epsilon$ by the first-height choice applied to the doubled segment, whose upper height is eventually less than 1. This is impossible. Every nontrivial interval in $[-2,2]$ eventually maps onto the whole interval under $f_{-2}$ by the cosine formula.

For $c=\Psi(-e^v)$ sufficiently near $-2$, (4) puts the values $P_j(c)=f_c^j(c)$ near 2 for $1\le j\le J$, with $J$ maximal such that $2^J |v|\le\eta$ for a fixed sufficiently small $\eta$. The nearby fixed point $\beta(c)=(1+\sqrt{1-4c})/2$ satisfies
$$
 P_{j+1}(c)-\beta(c)=(P_j(c)+\beta(c))(P_j(c)-\beta(c)).
$$
Each first factor has modulus at least 3. The parameter derivative of $P_1-\beta$ at $-2$ is $-8/3$. Thus $|c+2|\le C 3^{-J}\le C'|v|^{\log_2 3}$ while $c$ is in that neighborhood. The real ray lands at $-2$ by real symmetry and $[-2,1/4]\subset M\subset\{|c|\le2\}$. Connectedness of a small half-disk in $v$ removes the neighborhood condition, since the estimate excludes a first exit through its boundary. This proves (3) with room to spare.

Extend $V$ holomorphically to $\Re v>0$ by the same formula. The area change of variables on a small half-disk, using univalence of $X(e^v)$ there, now gives
$$
 \int_{0<x<h,\ |y|<h}|V(x+iy)|^2\,dx\,dy=O(h^2). \tag{5}
$$
Cauchy's estimate in a disk of radius $t/2$ gives boundedness of $V(t)$ at zero. At infinity it decays exponentially.

## 3. Proof of the mean

Take a smooth dyadic partition of the positive integers with pieces $\chi(m/N)$ supported on $1/2\le m/N\le2$ for $N=1,2,4,\ldots$, with a finite adjustment at the first block if necessary. Let
$$
 D_N(s)=\sum_m\chi(m/N)\,m a_m m^{-s}.
$$
First we show the block series represents $Z$ all the way down to $\Re s>0$. Write $s=\sigma+i\tau$. Fourier inversion against $V(1/N+iy)$ on $[-\pi,\pi]$ uses the kernel
$$
 B_N(y)=\sum_m\chi(m/N)e^{m/N}m^{-s}e^{imy}.
$$
On compact subsets of $\Re s>0$ repeated summation by parts gives $|B_N(y)|\le C_L N^{1-\sigma}(1+N|y|)^{-L}$. For $1/N\le h\le\pi$, the disk submean estimate at radius $1/(2N)$ and (5) give
$$
 \int_{|y|\le h}|V(1/N+iy)|^2dy\le C N h^2.
$$
For non-small $h$ use periodicity and the finite area integral over one strip, also immediate from $\sum m |a_m|^2<\infty$. Apply Cauchy–Schwarz in the ranges $|y|\le1/N$ and $|y|\asymp 2^j/N$. The resulting bound on $D_N$ is $O(N^{-\sigma})$, locally uniform, by taking $L>2$. This proves the claim by analytic continuation.

Let $\|f\|_T^2=(2T)^{-1}\int_{-T}^T|f(\tau)|^2\,d\tau$ for $T\ge1$. For coefficients supported on $m\asymp N$,
$$
 \left\|\sum_m v_m m^{-i\tau}\right\|_T^2
 \le C(1+N/T)\sum_m |v_m|^2. \tag{6}
$$
Indeed majorize the averaging weight by a Gaussian of scale $T$. Its Fourier transform gives a matrix dominated by $C\exp(-cT^2(m-l)^2/N^2)$ whose row sums satisfy the claimed bound. The same proof works on the full interval $1\le m\le2N$.

For $N\ge C_0 T$ take $h=(T/N)^{3/4}$, with $C_0$ a sufficiently large constant. Use the Fourier representation on $\sigma=1/2$ and split the input $V(1/N+iy)$ at $|y|=h$. For the near part the sum of squares of the new coefficients is at most $C h^2$, by Parseval and the slice bound. Its squared mean is at most $C (T/N)^{1/2}$ by (6).

For the far part the kernel satisfies
$$
 |B_N(y)|\le C_L\sqrt N (N|y|)^{-L}\qquad (h\le |y|\le\pi,\ |\tau|\le T).
$$
To see the uniformity, apply Poisson summation after rescaling $m=Nx$. The phases are $N(y+2\pi l)x-\tau\log x$ on $[1/2,2]$. Their first derivatives have magnitude at least $N|y+2\pi l|/2$ by the choice of $C_0$, and all fixed higher derivatives are $O(T)$. Integrate by parts $L$ times and sum over $l$. The full slice norm of $V$ is $O(\sqrt N)$, so the far contribution is $O(N(Nh)^{-8})=O(1/N)$. Consequently the sum over $N\ge A T$ tends to zero in mean norm uniformly in $T\ge1$ as $A\to\infty$.

Fix $A$ first. The blocks between a fixed cutoff $N_0$ and $AT$ have mean norm bounded by $C_A(\sum_{m\ge N_0/2}m|a_m|^2)^{1/2}$, using (6) on the whole range and bounded overlap. Finally distinct fixed frequencies $\log m$ are orthogonal in the limit $T\to\infty$. Taking the finite cutoff large and then removing the uniform high-frequency error proves (1).

## 4. Where the Riemann zeta values enter

Set $D(t)=X(e^t)-2>0$, $h=2\cosh t-2$, and $c=-2-D(t)$. For $i\ge1$ write
$$
 v_i=2\cosh(2^i t),\quad y_i=P_i(c),\quad \Delta_i=y_i-v_i.
$$
Use $v_0=-2\cosh t$, $y_0=c$, $\Delta_0=h-D$. Then
$$
 \Delta_{i+1}=2v_i\Delta_i+\Delta_i^2-D.
$$
For fixed $t>0$ we have $\Delta_i\to0$. Indeed $P_i(\Psi(w))-w^{2^i}$ is $O(w^{1-2^i})$ at infinity by the exterior escape expansion, and its product with $w^{2^i-1}$ is bounded by 3 on the whole exterior by the maximum principle. Also $y_i>2$ for $i\ge1$ by real escape and $y_1=2+3D+D^2$. Iterating backwards via $\Delta_i=(\Delta_{i+1}+D)/(y_i+v_i)$ gives $0\le\Delta_i\le D/3$ for $i\ge1$.

Put
$$
 b_j(t)=\frac{\sinh t}{2^j\sinh(2^j t)},\quad
 A(t)=\sum_{j\ge1} b_j(t),\quad N(t)=\sum_{j\ge1}b_j(t)\Delta_{j-1}^2 .
$$
Here the $b_j(t)$ are weights, distinct from the Laurent coefficients $b_j$. Since $2v_0 b_1=-1$ and $2v_j b_{j+1}=b_j$ for $j\ge1$, telescoping gives the exact identity
$$
 D(t)(1-A(t))=h-N(t). \tag{7}
$$

We need the error two powers beyond the leading asymptotic. Write $B(x)=x/\sinh x$ and $U(t)=\sum_{j\ge1}4^{-j}B(2^j t)$, so $A(t)=(\sinh t/t) U(t)$. As $t\downarrow0$, set $L=1+|\log t|$. Splitting at $2^j t=1$ gives $A=1/3+O(t^2 L)$. We have $A\le1/3$, $D\le3h/2$ by (7), then $N=O(t^4)$ and $D=3t^2/2+O(t^4 L)$.

In fact $N=t^4/12+O(t^6 L^2)$. For $i\ge1$ let $e_i=1/3-\Delta_i/D$. This is nonnegative, at most $1/3$, and
$$
 e_i\le e_{i+1}/4+C4^i t^2\qquad(2^i t\le1)
$$
by the backward recurrence and $y_i+v_i=4+O(4^i t^2)$. Thus $e_i\le C4^i t^2 L$ up to this cutoff. Also $\Delta_0/D=-1/3+O(t^2 L)$. On summing the differences of squares against $b_j(t)\le4^{-j}$, using $|x^2-y^2|\le |x-y|(|x|+|y|)$ on these bounded ratios, we obtain $N/D^2=A/9+O(t^2 L^2)$. This proves the claim.

The order-four term of $h$ therefore cancels. Expanding (7) gives
$$
 D(t)=\frac32t^2+\frac94t^2\left(U(t)-\frac13\right)
           +\frac18 t^4+O(t^6 L^2). \tag{8}
$$
For $\Re z>0$ the Mellin transform of $U$ is
$$
 \int_0^\infty t^{z-1}U(t)\,dt
 =\frac{2\Gamma(z+1)(1-2^{-z-1})\zeta(z+1)}{2^{z+2}-1}.
$$
This follows by expanding $1/\sinh x$ in the odd exponentials, integrating and summing the geometric scales.

In the defining integral for $Z$ split at $t=1$. Integrate the $-D'(t)$ term by parts at the lower end, starting with $\Re s>1$. Its contribution up to a boundary term is $(s-1)\int_0^1 t^{s-2}D(t)\,dt/\Gamma(s)$. Insert (8). All polynomial terms and the Taylor terms of $e^t$ give removable singularities at nonpositive integers by the zeros of $1/\Gamma$. The upper tail of the transform of $U$ gives an entire function by exponential decay, and the error integral converges for $\Re s>-5$. Thus on this half-plane the difference of $Z(s)$ and
$$
 C(s)=\frac92(s-1)s(s+1)\,
        \frac{(1-2^{-s-2})\zeta(s+2)}{2^{s+3}-1} \tag{9}
$$
is holomorphic. The apparent zeta pole at $-1$ in (9) is removable. Evaluating the residues gives (2), including at $-3$. The [zeta functional equation](https://dlmf.nist.gov/25.4.E2) and the absolutely convergent Euler product at real part 2 ensure none of them vanishes.

## 5. A computable mean square and the uncomputed one

Write $\tau_k=2\pi k/\log2$ and $\chi(z)=2(2\pi)^{z-1}\sin(\pi z/2)\Gamma(1-z)$. Normalize the residues by setting
$$
 R_k=\frac{-2\log 2\ \operatorname{Res}_{s=s_k}Z(s)}
 {9(s_k-1)s_k(s_k+1)\chi(s_k+2)}=\zeta(2-i\tau_k).
$$
Then
$$
 \lim_{N\to\infty}\frac1{2N+1}\sum_{k=-N}^N |R_k|^2
 =\sum_{m/n\in2^{\mathbb Z}}\frac1{m^2 n^2}
 =\frac53\zeta(4)=\frac{\pi^4}{54}.
$$
The sum is over positive integers. Absolute convergence lets us average the phases before summing. The surviving ratios give the diagonal and two geometric tails.

The last mean uses the residues on $\Re s=-3$. Formula (1) uses the full function on $\Re s=1/2$. In fact $|C(1/2+i\tau)|\asymp |\tau|^3$ for large $|\tau|$ because the zeta factor is bounded above and away from zero there. Its mean square diverges. The holomorphic remainder has to cancel this growth. Discarding it cannot yield (1).

## 6. Even agreement of all pole data can leave different areas

Here is a stronger test than changing an entire term of a Dirichlet series arbitrarily. The comparison maps are normalized exterior conformal bijections of compact connected sets. They keep the boundary identifications of $X$ and can keep any prescribed finite number of its initial coefficients. The difference of their transforms and $Z$ extends to an entire function vanishing at every nonpositive integer. Their areas vary over an interval.

### Small interior disks

Work in the reflected parameter plane $K=-M$. There are real $x_j=2-1/t_j$ tending to 2 with $t_{j+1}/t_j\ge2$, $\log t_j=O(j)$, and disks centered at $x_j$ in $K$ whose radii are at least $c t_j^{-B}$ for fixed $c,B>0$.

For a proof, use the positive fixed point of $x\mapsto R_1(x)=g_x^n(0)$ from [the integral construction](Heat.md#1-the-integral), where $g_x(u)=\sqrt{x+u}$. On $7/4\le x\le2$ its derivative is at most $1/(2\sqrt{7/4}-1)<1$. Also $R_1(2)=2\cos(\pi/2^{n+1})$. Thus for large $n$ the fixed point $x(n)$ belongs to this interval, $2-x(n)\asymp4^{-n}$ and $P_n(-x(n))=0$. The critical orbit there is periodic with period dividing $n+1$. A disk of radius at least $c_0 5^{-2n}$ is inside the reflected locus. Indeed start with $|z|\le r$ and perturb the parameter by at most $r^2$. After one step the discrepancy from the unperturbed critical orbit is at most $2r^2$. At each later step it is at most five times the preceding discrepancy plus $r^2$ while the discrepancy stays below one. Taking $r=5^{-n}/10$ keeps it below $r$ through the return. Thus the perturbed return maps the disk into itself. Taking a subsequence with a fixed sufficiently large stride in $n$ gives the claimed disks, which may be shrunk to be disjoint.

### A flat holomorphic change outside the set

Form the entire product
$$
 P(z)=\prod_{j\ge1}(1-z/t_j),\qquad w_j=\frac1{P'(t_j)} .
$$
There is a constant $C$ such that $|w_j|\le C t_j 2^{-j(j-1)/2}$. For earlier factors extract $t_j/t_i$ and bound the remaining product below by $\prod_{l\ge1}(1-2^{-l})>0$. The same lower bound applies to later factors. This bound works for every finite product up to an index at least $j$. Partial fractions of the reciprocal finite product, first at infinity and then at zero, give in the limit
$$
 \sum_j w_j t_j^k=0\quad(k=0,1,\ldots),\qquad
 \sum_j w_j/t_j=-1.
$$
The bound just proved and $\log t_j=O(j)$ justify dominated convergence for every fixed moment.

Fix any integer $L\ge0$. Outside those disks let
$$
 f(z)=\sum_j\frac{w_j t_j^L}{z-x_j}.
$$
Extend each summand smoothly inside its disk by multiplying it by a radial cutoff equal to zero in the inner half and one near and outside the boundary. Use rescalings of one smooth cutoff. Derivatives of each fixed order then cost only a fixed power of $t_j$ besides the factor $|w_j|$. Consequently the sum is globally smooth with bounded derivatives, respects conjugation and is holomorphic outside $K$.

At $2$ the function and all its derivatives vanish by the moment identities. Indeed the $k$-th complex derivative there involves $\sum w_j t_j^{L+k+1}$ and every antiholomorphic derivative vanishes termwise. At infinity the coefficient of $z^{-k-1}$ is $\sum w_j t_j^L(2-1/t_j)^k$. This vanishes for $0\le k\le L$ and is $(-1)^{L+2}$ at $k=L+1$. In particular $f$ is nonzero.

### Consequences for the attempted evaluation

For small real $\epsilon$, $T_\epsilon(z)=z+\epsilon f(z)$ is a bi-Lipschitz homeomorphism, by the bounded derivative and the contraction theorem for its inverse. It is conformal off $K$. Thus $X_\epsilon=T_\epsilon\circ X$ is the exterior map of $T_\epsilon K$ with the same leading term. It preserves equality of all landing points as a relation on the external angles. By choosing $L$ we preserve any prescribed initial coefficients. By (3) and flatness, $X_\epsilon(e^t)-X(e^t)$ and its first derivative decay faster than every power of $t$ as $t\downarrow0$, and they decay exponentially at infinity. Therefore $Z_\epsilon-Z$ is an entire function times $1/\Gamma(s)$. Every polar part of every available meromorphic continuation agrees. So do the values of the regular differences at all nonpositive integers, namely zero.

But if $f(X(w))=\sum_{m\ge1}q_m w^{-m}$, the normalized area is
$$
 1-\sum_{m\ge1}m|a_m+\epsilon q_m|^2 .
$$
The coefficient of $\epsilon^2$ is strictly negative since $f$ is nonzero and the sum is finite by the area theorem applied at zero and at a small nonzero $\epsilon$. The mean-square proof uses only the local bound and the area theorem after Section 2, so the same mean formula applies to these comparison maps.

This test keeps the real asymptotics to all orders and the angular identifications. It does change the critical recurrence. The missing evaluation would have to use further information about the actual map, such as a global identity that fixes the holomorphic remainder in (9).

## 7. How much coefficient arithmetic can be kept?

One can also keep the exact [power-of-two prefix denominators](Research.md#2-grouping-terms-at-powers-of-two) and almost all low binary digits of each scaled integer coefficient. Specifically, there are uncountably many distinct areas among comparison maps as in Section 6 for which
$$
 2^{D_m}(\widetilde a_m-a_m)\in\mathbb Z,\qquad
 D_m=\lceil 100\log_2(m+1)\rceil,\qquad m\ge1 . \tag{10}
$$
The changes vanish for any desired finite prefix. The constant 100 is only for convenience. The proof uses one of the existing dynamical derivative estimates in an auxiliary role.

### Rational corrections with polynomial cost

Let $l\ge1$, let $r$ be its bit length, and write $l=\sum_{j\in J}2^j$. Make the polynomial $Q_l(z)=\pm\prod_{j\in J}P_j(-z)$ monic. I claim there is an absolute $a>0$ with
$$
 |Q_l(z)|\ge a(l+1)^{-8}\quad (z\notin K).
$$
To see this put $c=-z$. Every escaping orbit satisfies $|P_j(c)|\ge b=5^{-r}/10$ for $0\le j<r$. Otherwise $|c|\le2$ and every earlier point has modulus at most 2. Following a disk of radius $2b$ around 0 for $j+1$ steps would give an image in the disk of radius $b+5^j(2b)^2<2b$. The induction uses the squared error in the first step, then a factor at most 5, as in Section 6. This would trap the critical orbit.

If no $|P_j|<1$ before $r$, we are done. Otherwise let $i$ be the last such index. Then $|P_j|\le2$ up to $i$ and $|P_{i+1}|\le3$. The orbit from $c$ is free of trapping disks since it escapes. Apply the [uniform derivative bound](MandelbrotArea/TraceLooseGlobal.lean#L120) with starting value $c$, clearance $b$, rate 2 and time $i+1$. This gives
$$
 b^2\le C\,4^{i+1}\prod_{j=0}^i |P_j(c)|.
$$
Deleting factors from this product costs at most $2^r$, and any factors included later have modulus at least 1. Thus $|Q_l|\ge c_1 200^{-r}$, which suffices since $2^r\le2(l+1)$ and $200<2^8$.

Use a smooth radial cutoff of $1/Q_l$, equal to the reciprocal above the displayed threshold and zero below half of it. Call the globally defined function $U_l$. It commutes with conjugation, is holomorphic off $K$ and satisfies
$$
 \|U_l\|_{C^1}\le C(l+1)^{24}. \tag{11}
$$
Here are bounds for the transition region as well as the exterior. Wherever $|Q_l|\ge a(l+1)^{-8}/2$, each selected factor with modulus below 1 has modulus at least $c_2(l+1)^{-9}$. Indeed, if all orbit entries through $r-1$ have modulus at most 2, divide the product bound by $2^r$. If any exceeds 2 then the orbit escapes and the previous clearance bound applies.

Up to and including the first exit above 3, $|P_j'|\le7^j$ by the recurrence. After the exit, $|P_j|\ge\max(3,|c|)$ and $|P_{j+1}|\ge 2|P_j|^2/3$. Hence $|P_{j+1}'/P_{j+1}|\le 3|P_j'/P_j|+1$. These estimates give $|Q_l'/Q_l|\le C(l+1)^{13}$ by summing the selected terms, since $7^r\le 8^r$. Differentiating the scaled cutoff and the reciprocal proves (11).

Take $f$ from Section 6 with $L=0$, whose leading term is $z^{-2}$. For $m\ge3$ the change $f_m=f U_{m-2}$ starts with $z^{-m}$ with coefficient 1, costs at most $C m^{24}$ in $C^1$ and keeps the common flat factor $f$.

### Choosing the coefficients

Starting at a sufficiently large index, use
$$
 T(z)=z+\sum_m \epsilon_m f_m(z).
$$
The new coefficient of $w^{-m}$ in $T(X(w))$ changes by exactly $\epsilon_m$ at step $m$. Future changes do not touch it. At ordinary steps choose the nearest value on the lattice in (10), costing $|\epsilon_m|\le(m+1)^{-100}$. At a sparse sequence of branching steps, with next index $m^{12}$ after $m$, also allow the two choices on that same lattice displaced from the nearest one by $\pm h_m$, where $m^{-30}\le h_m\le2m^{-30}$. The initial index can be chosen so large that all maps are uniformly close to the identity in derivative, by (11). The series divided by the common factor, meaning $\sum\epsilon_m U_{m-2}$, converges in $C^1$ too. This preserves the flatness and the estimates for the entire Mellin difference in Section 6. On compact subsets of the exterior the convergence is locally uniform, so the Laurent coefficient calculation passes to the limit.

At a branching step the three normalized areas have a second difference of magnitude at least $2m h_m^2$ by the area theorem, since the changing Laurent series starts with $w^{-m}$. Two of the areas therefore differ by at least $m^{-59}$. Keep these two. The effect on area of all later ordinary steps is $O(m^{-75})$ and of all later extra choices is $O(m^{-72})$. Indeed area of the image of $K$ is the integral over $K$ of the real Jacobian, which is Lipschitz in the derivative over the bounded range used here. Sum (11) times the step sizes. Thus an initial index large enough separates the eventual areas for every pair of branches at their first differing choice.

Finally $2\cdot4^m a_m$ is integral, with odd value for $m=2^k-1$, by [Binary.lean](MandelbrotArea/Binary.lean). For all changed indices $D_m\le 2m$ by the choice of the initial index. Hence these integer and parity statements persist. The new partial area through $m=2^k-1$ has the same exact reduced denominator $4\cdot16^m$ because its last term gives the only odd numerator on that denominator.

The finite grammar is countable. Consequently even these arithmetic and analytic constraints together do not force every example into that grammar. The full quadratic coefficient recursion remains essential to distinguish the actual series in this comparison. Existence of a finite expression for that series remains open.
