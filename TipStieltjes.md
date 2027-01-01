# A differential obstruction for the radial area transform

Informal proof, 1 January 2027. Use $dm=dA/\pi$, $a=m(M)$ and the radial pushforward $\nu=(|c|^2)_*(\mathbf1_M dm)$. Put
$$
                 S(z)=\int \frac{d\nu(t)}{z-t}\qquad (z>4).
$$
We use [the scaling law at the negative tip](TipMass.md) and the tangency there from [Extremum (8)](Extremum.md#3-a-parabolic-envelope-for-nearby-competitors). In particular the input on the area of the limiting copies there uses the [joint exceptional nullity proof](swarm/exceptional/ZeroExceptional.lean). The arguments here are informal.

**Result.** $S$ satisfies no nonzero polynomial differential equation with coefficients meromorphic at $4$, even a nonlinear equation of arbitrarily high finite order. The same conclusion holds after adding any function holomorphic at $4$. In particular the [angular contrast](DiskTrace.md#5-recovering-even-the-radial-part-from-a-single-angular-contrast) $D$ satisfies no such equation at $1/2$, and neither transform is differentially algebraic over the rational functions.

The conclusion is about whole germs. It does not rule out a finite evaluation of the total mass. Our proof uses two successive rescalings. The first gives a countable measure with a dense set of atoms. The second varies their positions by choosing the low binary digits of the center of rescaling. It gives enough distinct profiles to exclude even nonlinear relations between the derivatives.

## 1. The first rescaling

Write $T=3\pi^2/8$, $h_n=4^{-n}$. The input from [TipMass (1)](TipMass.md) is
$$
 h_n^{-4} m\{c\in M:(c+2)/h_n\in\cdot\}
     \longrightarrow
    a\sum_{\substack{j\in\mathbb Z\\ q\ge1\ \mathrm{odd}}}
              (Tq^2 4^{-j})^2\,16^{-j}\delta_{Tq^2 4^{-j}}
$$
vaguely in the plane. On $M$ one has $4-|c|^2\sim 4|c+2|$ near $-2$, and $-2$ is the only point of modulus two. Consequently the rescaled distributions of $(4-|c|^2)/(4Th_n)$ converge vaguely with the same normalization. The new atom positions are $(q2^{-j})^2$. Indeed on bounded rescaled sets the map is $\Re((c+2)/h_n)/T+O(h_n)$, and the inverse image in $M$ of a bounded rescaled radial interval is in a bounded rescaled disk.

For integers $p\ge5$, define on the slit plane $\mathbb C\setminus(-\infty,0]$
$$
      F_p(s)=\sum_{\substack{j\in\mathbb Z\\ q\ge1\ \mathrm{odd}}}
           \frac{2^{-4j} (q2^{-j})^4}{(s+(q2^{-j})^2)^p}.
$$
The factor $(q2^{-j})^4$ in the numerator is important. With $\lambda_n=4T h_n$, we have locally uniformly on this plane
$$
    \lambda_n^{p-4} S^{(p-1)}(4+\lambda_n s)
       \longrightarrow
       \frac{aT^2}{(4T)^4}(-1)^{p-1}(p-1)!\,F_p(s).                 \tag{1}
$$
Indeed the rescaled measures have mass $O(b^4)$ on $[0,b]$ uniformly by the tip bound $m(M\cap B(-2,r))=O(r^4)$ and compactness away from $-2$. Thus the integral on $[b,\infty)$ against the rescaled kernel is $O_p(b^{4-p})$ on each compact set for large $b$, by summing on doubling intervals. This justifies (1), normal convergence, and all further differentiations.

Assume a differential relation for $S$. Then its fourth derivative satisfies one as well. For clarity, in a relation of minimal order choose minimal positive degree in the last derivative. Its partial derivative with respect to that last variable cannot vanish at the given germs by minimality. Differentiate to express the next derivative rationally over the preceding ones. All further derivatives belong to the same field of finite transcendence degree over the meromorphic coefficient field, proving the assertion for the fourth derivative. The same reasoning applies to $S$ plus a holomorphic summand, which disappears in (1).

Collect the terms of a nonzero polynomial relation among the derivatives of orders $p-1\ge4$ by monomial. A coefficient of order $b$ at $4$ contributes a leading factor $\mathrm{const}\cdot \lambda_n^b s^b$ with nonzero constant. A monomial with powers $e_p$ contributes the additional exponent $-\sum_p(p-4)e_p$ in (1). Divide by the smallest combined power of $\lambda_n$ and pass to the limit. The resulting polynomial in the $F_p$ has distinct formal monomials with nonzero coefficients in $\mathbb C(s)$, since $a>0$. It vanishes first on the positive ray and then on the slit plane. Thus it suffices to prove the following independence result.

## 2. Rescaling near a negative argument

We show that $F_5,F_6,\ldots$ are algebraically independent over $\mathbb C(s)$. Suppose there is a nonzero relation and clear denominators. Fix a real $x_0>0$ with eventually periodic binary expansion using both digits infinitely often, sufficiently small that $x_0<1/2$, and such that the nonzero polynomial coefficients do not vanish at $-x_0^2$. There are only finitely many exclusions.

An admissible binary sequence $\beta=(\beta_0,\beta_1,\ldots)$ has $\beta_0=0$ and is eventually alternating. Put $b_k=\sum_{j=0}^{k}\beta_j 2^j$. For every such sequence choose positive even integers $m_n$ with
$$
       m_n 2^{-n}\to x_0,\quad
       m_n\bmod 2^{k+1}=b_k\text{ eventually for each }k,
       \qquad
       \operatorname{dist}(m_n,2^k(2\mathbb Z+1))
                      \ge c_\beta\,2^k\quad (k\ge K_\beta).                \tag{2}
$$
Start with $\lfloor2^n x_0\rfloor$ and replace the lowest $\lfloor n/2\rfloor$ digits by the indicated digits of $\beta$. The resulting finite strings up to the highest one have uniformly bounded lengths of runs of identical digits, including across the join. To approach an odd multiple of $2^k$ with relative distance less than $2^{-b}$ requires either $b$ consecutive zeros or $b$ consecutive ones immediately below the $k$th digit for $b\le k$. We impose no distance bound at the finitely many small indices, where exact coincidence is possible. Above the top digit use the same run bound at the top or $m_n<2^{k-1}$. This gives (2) for all sufficiently large $n$.

Set $\epsilon=2^{-n}$, $x_n=\epsilon m_n$, $s_n=-x_n^2+2i x_n\epsilon$. Then
$$
       (2x_n)^p\epsilon^{p-4}F_p(s_n)\to x_0^4 W_p(\beta),             \tag{3}
$$
where the two sums below run over **all signed odd integers** $q$,
$$
 \begin{aligned}
 W_p(\beta)
   &=\sum_{\ell\ge0}2^{-4\ell}
                \sum_{q\ {\rm odd}}(i+q2^{-\ell})^{-p}\\
   &\quad+\sum_{k\ge1}2^{4k}
                \sum_{q\ {\rm odd}}(i+2^k q-b_k)^{-p}.              \tag{4}
 \end{aligned}
$$

For the proof retain only terms with $x_0/2<y=q2^{-j}<3x_0/2$ in $F_p$ initially. The rest are bounded before scaling by comparison with $F_p(1)$ and disappear. With $\ell=j-n$ the scaled summand on this interval is
$$
       2^{-4\ell} y^4
          \left(i+\frac{y+x_n}{2x_n}(q2^{-\ell}-m_n)\right)^{-p}.
$$
For each $\ell\ge0$ translate $q$ by $2^\ell m_n$, which is even, so the limiting grid consists of all signed odd integers times $2^{-\ell}$. Its absolute sum costs $O(2^\ell)$ before multiplication by $2^{-4\ell}$, by comparison with the integral of $(1+|u|)^{-p}$. For $\ell=-k<0$ translate the odd integers by the even quotient $(m_n-(m_n\bmod 2^{k+1}))/2^k$. On this grid (2) bounds the sum after multiplication by $O_\beta(2^{(4-p)k})$ for $k\ge K_\beta$. Each smaller fixed grid is bounded because of the imaginary part. Every fixed translated point eventually belongs to the retained interval, with $y\to x_0$. These bounds justify the limit on each grid and then the entire sum in (3).

Give the formal variable for $F_p$ weight $p-4$. Retain the terms of highest weight of the presumed relation by multiplying its evaluation at $s_n$ by the corresponding power of $\epsilon$. Formula (3) gives a nonzero complex polynomial in the formal coordinates $W_p$ vanishing for **all** admissible $\beta$. The coefficients are evaluated at $-x_0^2$ and the coordinates rescaled by nonzero constants independent of $\beta$.

## 3. Varying a distant digit

We now rule out such a polynomial. For a fixed $P\ge5$, take a nonzero polynomial in $W_5,\ldots,W_P$ of minimal total degree vanishing on all the vectors in (4). Let $p$ be the smallest index on which the polynomial depends. Fix an arbitrary admissible $\beta$. We will find other admissible sequences $\tilde\beta$ approaching $\beta$ along which the change of coordinate $p$ dominates all later coordinates.

For large $L$ keep the digits below $L$. Put zeros at positions $L$ through $L+b-1$ for a fixed integer $b\ge2$ to be chosen, then put one at $k_*=L+b$ and alternate starting with zero just above it. For each fixed $r\ge5$,
$$
 \begin{aligned}
   W_r(\tilde\beta)-W_r(\beta)&=O_{\beta,b,r}(2^{-(r-4)L}),\\
   |W_p(\tilde\beta)-W_p(\beta)|&\ge c_{\beta,p} 2^{-(p-4)L}
                              \quad(b\text{ chosen large enough}). \tag{5}
 \end{aligned}
$$
Indeed $B=b_{L-1}$ satisfies $2^L/4\le B\le 3\cdot2^L/4$ for large $L$ by eventual alternation. The entire original tail from $L$ is $O_{\beta,r}(2^{-(r-4)L})$. In the changed tail, for $L\le k<k_*$ the residues are $B$, hence at distance at least $2^k/4$ from the odd lattice. At $k=k_*+1$ the scaled residue lies between $1/2$ and $3/4$. Above this, the three highest digits alternate and keep the scaled residue a fixed distance from all odd integers. Thus the changed tail except for $k_*$ costs $O_r(2^{-(r-4)L})$ independently of $b$.

At $k_*$ all but $q=1$ again obey the same bound. The remaining term is
$$
                 2^{4(L+b)}(i-B)^{-r}.
$$
Its modulus is bounded above and below by fixed positive multiples of $2^{4b}2^{-(r-4)L}$. Taking $b$ sufficiently large for $r=p$ establishes both assertions of (5).

Subtract the polynomial values at the two vectors and divide by the change in coordinate $p$. The ratios of every later change to this one tend to zero by (5), and the full change tends to zero. It follows that the partial derivative in coordinate $p$ vanishes at the original vector. This works for every admissible $\beta$. That derivative is a nonzero polynomial of smaller total degree, a contradiction. This proves the claimed algebraic independence for any finite collection of the $F_p$. The proof of §1 now establishes the differential obstruction for $S$.

## 4. Consequence for angular separation

In [DiskTrace (9)](DiskTrace.md#5-recovering-even-the-radial-part-from-a-single-angular-contrast) the transform $\tau^{-1}D(1/\sqrt\tau)$ differs from $-S(\tau)$ by a function holomorphic near $\tau=4$. The substitution is biholomorphic there, and its derivative and the scaling factor are nonzero. A nonzero differential relation for $D$ over meromorphic germs at $1/2$ would induce one for this transform over meromorphic germs at $4$ by the invertible triangular change of jets, which is impossible.

The result rules out finite linear differential systems with meromorphic coefficients at the indicated point, and also the wider class of algebraic differential equations there. Nothing here excludes a formula specializing at just one point. In particular the rescaled limit (1) contains $a$ as a common nonzero factor, and the proof uses no specific value of that factor.

## 5. Real gamma and zeta as coefficient functions

The same conclusion holds over any Hardy field of real analytic germs in $x=z-4\downarrow0$ containing the variable and the real constants, and over its complexification. Here we need a field of germs closed under differentiation whose nonzero elements are eventually nonzero. In particular every ratio has an extended real limit, since its derivative has eventually constant sign or vanishes identically.

Only the first rescaling needs modification. As before first obtain a relation among derivatives of orders $p-1\ge4$, now in the fraction field of analytic germs on right-hand intervals. For each nonzero coefficient $a_e(x)$ indexed by a monomial with exponents $e=(e_p)$ put
$$
            w_e=\sum_p (p-4)e_p,\qquad b_e(x)=x^{-w_e}a_e(x).
$$
Among the nonzero real and imaginary parts of the $b_e$ take one, $b_*$, eventually largest in absolute value. Pairwise ratios have limits and their comparisons are eventually fixed. Then $b_e/b_*$ tend to complex constants, at least one nonzero. At $x=\lambda_n s$ with $s>0$ divide by $b_*(x)$. By (1) the coefficient ratios are now multiplied by $s^{w_e}$ and nonzero constants independent of $s$. This again gives a nonzero polynomial relation over $\mathbb C(s)$, which we have excluded. No continuation of the coefficient functions to the other side of $4$ is required.

For example take real analytic germs definable with parameters in a fixed o-minimal expansion of the real field. These form such a field. Derivatives are definable by the limit formula, and a definable zero set in one real variable is a finite union of intervals and points. [Rolin, Servi and Speissegger, Main Corollary](https://arxiv.org/pdf/2203.15047#page=2) give one such expansion defining simultaneously the real exponential, Gamma on $(0,\infty)$ and Riemann zeta on $(1,\infty)$. Thus the result allows these operations, including compositions staying in those ranges, **in the coefficients**. For $D$ the same applies by the definable analytic coordinate change in §4.

Nor can further adjoining functions differentially algebraic over this field produce the transform. Indeed a finite such extension generates a differential field of finite transcendence degree by the minimal-relation argument of §1. A differential equation over that field for the transform would still imply one over the original field. This includes adjoining the sine and cosine of elements of the field using their coupled first-order equations, even with divergent real phases. These assertions concern germs for which all operations make sense in a common differential field of functions. We do not place unrestricted nested Gamma and zeta of oscillatory arguments in this class.

## 6. Several scales at once

Fix distinct positive **odd** integers $m$ in a finite set $\mathcal M$. Then
$$
        S(4+m^2 x),\qquad m\in\mathcal M,
$$
together with all their derivatives in $x$, are algebraically independent over the coefficient field in §5. This includes substitutions by positive rational squares as long as the ratios of the square roots are not integer powers of two. At the first rescaling, common denominators change the common variable, and powers of two only give nonzero constant factors by $F_p(4s)=4^{4-p}F_p(s)$. The latter identity is exactly why the ratio exception is needed for this proof.

It suffices first to show the assertion for derivatives of orders at least four. Indeed suppose one has a relation and take a minimal nonempty subfamily of functions whose jets are dependent. All jets of the other functions in this subfamily are algebraically independent after one function is removed. Hence the removed function is differentially algebraic over the field of those other jets. Its jets through order $N$ add only bounded transcendence degree over the other jets through order $N+C$ for a fixed $C$, by differentiating a minimal relation as in §1. This contradicts algebraic independence of all jets of orders four through $N$ when $N$ is large, by counting the independent elements. The first rescaling thus reduces the assertion to algebraic independence over $\mathbb C(s)$ of
$$
     F_{p,m}(s)=m^{2p-4} F_p(m^2s)
        =\sum_{\substack{j\in\mathbb Z\\q\ge1\ {\rm odd}}}
                 \frac{2^{-4j}y^4}{(s+y^2)^p},
            \qquad y=\frac{q}{m\,2^j},\quad p\ge5 .                  \tag{6}
$$

### Simultaneous choice of positions

Choose a large integer $b_0$ and write $H=2^{b_0}-1>4\max\mathcal M$, $x_0=1/H$, avoiding the finitely many zeros in §2. This time take $\beta_0=0$ and sequences that eventually have a one precisely at positions divisible by $b_0$. Let $n$ run through multiples of $b_0$ and take $m_n=b_{n-1}$. Thus $2^{-n}m_n\to x_0$. In (4) replace $q$ by $q/m$ on every grid to obtain $W_{p,m}(\beta)$.

For large $k<n$, $b_k/2^k$ approaches a finite set of rationals with reduced denominator $H$, by geometric summation on the eventual periodic tail. Thus it stays a fixed distance from every $q/m$ of interest. For $k\ge n$, $m_n/2^k<1/(2\max\mathcal M)$ for large $n$. These give the required versions of (2), while translation on the integer grids still works because the subtracted even integers become even after multiplication by $m$. Thus (3) and the polynomial reduction hold simultaneously for all $m$.

In the polynomial of minimal degree choose again the smallest active index $p$. Among the active coordinates with this index choose the **largest** $m_*$, so no other such $m$ is a multiple of $m_*$. Keep all digits below a large multiple $L$ of $b_0$, replace those from $L$ through $k_*=L+b$ by the binary digits of
$$
            A_b=\lfloor 2^b/m_*\rfloor
$$
in increasing order of significance, and keep all higher digits. We have
$$
     \tilde b_{k_*}=2^{k_*}/m_*+2^L e,\qquad
       e=b_{L-1}/2^L-\{2^b/m_*\}.
$$
For large $L$ one has $0<c\le |e|\le1$ uniformly in $b$, since $b_{L-1}/2^L\to1/H$ and the fractional parts have denominator at most $m_*$. Thus the targeted term at $k_*$ and $q=1$ again has modulus comparable to $2^{4b}2^{-(p-4)L}$.

### Distances on the other grids

Except at $k=k_*$ when $m_*$ divides $m$, the residues $\tilde b_k/2^k$ for $k\ge L$ stay a positive distance from the corresponding odd lattices $q/m$, uniformly for large $b,L$.

* For $k=L+i\le k_*$ the residue is $2^{b-i}/m_*+2^{-i}e$ modulo two. With $i<b$ the first term cannot be an odd lattice point, by parity after clearing the odd denominators. With $i=b$ this can happen only for multiples of $m_*$. Thus the first term has the required fixed separation in all nonexceptional cases. This handles large $i$. For bounded $i$ use instead the representation $(a_i+b_{L-1}/2^L)/2^i$ with $a_i$ an integer taken modulo $2^{i+1}$. The limits have denominator divisible by $H$, giving separation on this finite list.
* For $k=k_*+i$, $i>0$, the residue is $(a_i+1/m_*+2^{-b}e)/2^i$ with $a_i$ an even integer. At each bounded positive $i$ parity again gives separation from odd lattices as $b$ grows. At large $i$ the retained upper digits determine the residue to error $O(2^{-i})$ and have the same finite list of periodic limits of denominator $H$.

Hence the exceptional term dominates the change in coordinate $(p,m_*)$. Every other active coordinate of index $p$ changes by $O(2^{-(p-4)L})$, uniformly in $b$. For each fixed $b$, the higher indices $r>p$ still cost only $O_b(2^{-(r-4)L})$, including multiples of $m_*$. Subtract the polynomial values as in §3 and divide by the targeted change. Let $L\to\infty$ first. The absolute value of the partial derivative in this coordinate is bounded by $C 2^{-4b}$ at the original vector. Now let $b\to\infty$. This again contradicts minimality and completes the proof.

## 7. An elementary evaluation over one complete scale

There is a cancellation relevant to a single numerical value despite the preceding obstruction. For $\lambda\downarrow0$,
$$
        \boxed{\displaystyle
           S^{(3)}(4+4\lambda)-S^{(3)}(4+\lambda)\to a/576 .}        \tag{7}
$$
This statement also holds with $S$ replaced by $-Y$ from [DiskTrace (9)](DiskTrace.md#5-recovering-even-the-radial-part-from-a-single-angular-contrast), which uses the angular contrast with no diagonal moments. The holomorphic term contributes a difference tending to zero.

Indeed
$$
 \int_1^4 F_5(s)\,ds
    =\sum_{q\ge1\ {\rm odd}}q^4\int_0^\infty\frac{du}{(u+q^2)^5}
    =\frac14\sum_{q\ge1\ {\rm odd}}q^{-4}=\frac{\pi^4}{384}
$$
by the substitution $u=4^j s$. In view of $F_5(4s)=F_5(s)/4$, the same holds on $[r,4r]$ for every $r>0$. Write $\lambda=r\lambda_n$ with $1\le r<4$. By the uniform convergence in (1), the difference in (7) is
$$
     \frac{24aT^2}{(4T)^4}\int_r^{4r} F_5(s)\,ds+o(1)
       =a/576+o(1).
$$
This evaluates the whole periodic factor, including all its nonconstant frequencies, in one integration. Its absolute normalization is still the area of the limiting copies in §1. Recovering that coefficient independently remains necessary.


More explicitly, for $p\ge5$ and $t_k=2\pi k/\log4$, the $k$th Fourier coefficient of $\theta\mapsto 4^{(p-4)\theta}F_p(4^\theta)$ is
$$
    \frac{15}{16\log4}\,
    \frac{\Gamma(p-4-it_k)\Gamma(4+it_k)}{\Gamma(p)}\,
                       \zeta(4+2it_k).                              \tag{8}
$$
Use the same tiling with weight $s^{p-4-it_k}\,ds/(s\log4)$ and substitute $u=q^2 v$ in the remaining integral. This yields a beta integral and a sum over odd $q$ with $1-2^{-4-2it_k}=15/16$. Absolute convergence follows already from the calculation at $k=0$. Each coefficient is nonzero by the convergent Euler product and absence of zeros of Gamma. Thus an individual Fourier coefficient can have a simple Gamma and zeta expression even though the whole profile has no algebraic differential equation as in §§2–3.

## 8. Application to the holomorphic block

Let
$$
          U(z)=\sum_{k\ge0} u_k z^k
              =\int_M\frac{dm(c)}{1+zc/2}
$$
be the generating function of the [holomorphic moments](TipFilter.md). Then $U$ is differentially transcendental at $z=1$ over the coefficient fields of §5, with independent jets also for the separated substitutions of §6 in the variable $1-z$.

Indeed for $z=1-\lambda s$, $s>0$ fixed, write $x=(c+2)/2$. The $r$th derivative of the integrand is
$$
           \frac{r!\,(1-x)^r}{(x+\lambda s(1-x))^{r+1}} .
$$
At $\lambda=T h_n/2$, after multiplication by $\lambda^{r-3}$, its integral tends to $r!\,a T^2 (2/T)^4 F_{r+1}(s)$ for $r\ge4$. Indeed $|x+\lambda s(1-x)|\gtrsim_s |x|+\lambda$ since $\Re x\ge0$ and $1-\lambda s>1/2$ for large $n$. The tail estimate in §1 and the same limiting ray measure suffice. As in §5 the remaining argument only needs this first limit at positive real $s$.

In particular a nonzero fixed-width linear recurrence with polynomial coefficients in the original index, even one with error $O(e^{-\delta k})$ for some $\delta>0$, cannot give the $u_k$ for all sufficiently large $k$. Otherwise write that recurrence as $\sum_{j=0}^J P_j(k)u_{k+j}$ with polynomial coefficients, and sum against $z^k$. We obtain
$$
          \sum_{j=0}^J z^{-j}P_j(z\partial_z-j)U(z)
$$
holomorphic near $1$, since the finitely many initial terms give only Laurent polynomials there. The highest derivative coefficient is nonzero by the distinct powers $z^{-j}$ multiplying the common power of $z$. This contradicts the result over meromorphic germs at $1$. The proof still permits approximations of merely polynomial accuracy in $k$, including the block asymptotics of TipFilter.
