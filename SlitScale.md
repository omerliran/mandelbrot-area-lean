# The sharp transition for a finite Grunsky inverse

Informal proof for review, 29 December 2026. This tests the proposed replacement of a conjugate root value in the area calculation by an entry of a rational matrix. We find an explicit limiting function for the entry on the entire negative exterior ray, including the region where the matrix size and the parameter grow together. The result separates this transition from the unknown area.

For $f_c(z)=z^2+c$ let $\psi_c$ be the dynamical inverse Böttcher germ at infinity with leading term $w$. Use the normalization of [InverseTip](InverseTip.md),
$$
  \log\frac{\psi_c(w)-\psi_c(v)}{w-v}
     =-\sum_{m,n\ge1}\frac{A_{mn}(c)}{\sqrt{mn}}w^{-m}v^{-n}.
$$
The entries are polynomials by the expansion of $\psi_c(w)^2=\psi_c(w^2)-c$. Let $S_N(c)$ denote the submatrix on $1,3,\ldots,2N-1$. At almost every parameter angle the full odd matrix is unitary by [dynamical area zero](AtOne.md#orthogonality-of-the-shifted-dynamical-rows). Since $A_{11}=-c/2$, minus twice the first inverse entry there is $\bar c$. For the finite matrices write
$$
          B_N(c)=-2(S_N(c)^{-1})_{11},\qquad
          Q_N(t)=-B_N(-t)/2\quad(t\ge2).
$$
These are rational functions of their inputs. We show $0<Q_N(t)\le1$, increasing in $N$ in the weak sense and strictly decreasing in $t$.

## 1. Result

Let $r=g_{-t}(0)$ be the escape rate of zero and take $t>2$. With natural logs put
$$
        x=\frac{2\log N}{r},\qquad k=\lfloor x\rfloor,\qquad
        \alpha=x-k,\qquad \rho=\frac{r}{2^k}.
$$
Then as $r\to\infty$,
$$
 \boxed{\displaystyle Q_N(t)=e^{-(2-\alpha)\rho}+o(1).}            \tag{1}
$$
The error is uniform over all positive integer sizes $N$. When $\rho$ stays in a fixed compact subinterval of $(0,\infty)$ the error is $O((\log r)^2/r)$. The exponent $(2-\alpha)\rho$ is continuous at integer $x$ by the factor of two in $\rho$.

In particular, as $N\to\infty$, $Q_N(t)$ tends to one for every fixed $t\ge2$. For each fixed $0<\epsilon<4\log2$ we have the uniform alternatives
$$
 \begin{array}{lll}
  \log t\le(4\log2-\epsilon)\log N/\log\log N
                                    &\Longrightarrow & Q_N(t)\to1,\\
  \log t\ge(4\log2+\epsilon)\log N/\log\log N
                                    &\Longrightarrow & Q_N(t)\to0 .
 \end{array}                                                        \tag{2}
$$
In particular a fixed positive power of $N$ is already beyond the transition.

The proof uses the imaginary part of a polynomial on a family of radial slits. Both frequency classes $1$ and $-1$ modulo the size of an angular grid contribute. The upper bound isolates their effect using a Cauchy determinant and one averaged sine coefficient. For the lower bound we construct a polynomial with a prescribed trace in [CutFit](CutFit.md), using [an estimate for adding powers on two residue classes](PowerChange.md). Section 7 discusses the proposed area calculation. Section 8 extends (1) to the full odd block in trace norm and evaluates a determinant ratio at a special scale. Section 9 gives the exponential law for the rescaled derivative.

## 2. The half-plane image

Fix $c=-t<-2$ and write $f(z)=z^2+c$, $H=\{\Im z>0\}$, $W=\{w\in H:|w|>1\}$ and $\psi=\psi_c$. The Böttcher germ $\phi$ at infinity maps $H$ univalently into $W$, the omitted set has area zero, and the image contains all upper $w$ of sufficiently large modulus. Here are direct justifications.

Put $\beta=(1+\sqrt{1-4c})/2$. Since $|c|>\beta$, choose $\beta<R<|c|$. The inverse branches of $f$ are holomorphic on $B_R$ and map it inside $B_r$ for $r=\sqrt{R+|c|}<R$. They preserve the real diameter. In the hyperbolic metric of $B_R$ each contracts by at most $r/R$, by Schwarz–Pick followed by inclusion. A bounded orbit stays in $\overline B_\beta$ by the modulus escape test. Pulling back the orbit endpoints and their conjugates under the same inverse branch words shows all bounded orbits start on the real line.

All the $2^k$ roots of $f^k$ are real in $[-\beta,\beta]$, by iterated real inverse branches. Take any weak limit $\mu$ of their probability counting measures. Then
$$
 \lambda(z)=\int\log(z-x)\,d\mu(x),\qquad z\in H
$$
using argument in $(0,\pi)$, has real part the escape rate, by taking the limit of $2^{-k}\log|f^k|$. This is strictly positive on $H$. Near infinity $\exp\lambda$ is the normalized Böttcher germ, by equality of moduli and normalization at infinity. Also $\Im\lambda'(z)<0$ everywhere, so $\lambda$ is injective by integration over segments. Exponentiation preserves injectivity on this strip. Thus $\phi=\exp\lambda$ has the stated univalence. The germ and its inverse $\psi$ have real odd Laurent series. In particular reflection defines $\phi$ on the lower half-plane, and $\phi(-z)=-\phi(z)$ there and in $H$. The germ inverse takes all large upper $w$ into $H$ by reflection and univalence.

For $w\in W$ of nondyadic argument divided by $\pi$, every $w^{2^k}$ is nonreal. For $k$ large start at $\psi(w^{2^k})$ and descend under inverse branches of $f$. At every step both square-root preimages are nonreal and opposite. Their $\phi$ values are the two desired square roots since $\phi(f(z))=\phi(z)^2$ on each open quadrant by continuation of the germ. Exactly one gives the chosen value $w^{2^{k-1}}$. Continuing to $w$ proves the omission lies on a countable set of radial lines.

Put $R=e^r$. The actual omitted slits, in coordinates $w=e^{s+i\theta}$, are
$$
      \theta=\frac{\pi l}{2^j},\quad l\text{ odd},\quad
           0<l<2^j,\quad 0<s\le S_j:=2^{1-j}r,\qquad j\ge1 .
$$
Indeed $\phi$ takes the positive imaginary axis to the positive imaginary ray above $iR$ by $\phi(iy)^2=\phi(c-y^2)$, reflection and strict monotonicity on the negative real exterior. Conversely a purely imaginary image requires purely imaginary input by symmetry and injectivity. Ascending to the first purely imaginary angle by doubling proves necessity of the height condition for membership in the image. A nonreal input can first map to the real axis only from the imaginary axis. Descending by square roots gives sufficiency.

The escape rate is continuous on the plane by uniform convergence of $2^{-n}\log^+|f^n|$ from the bounded one-step error. The measure $\mu$ above is atomless, since an atom would force $\Re\lambda\to-\infty$ on vertical approach to it. Thus the argument integral also extends continuously to the real axis by dominated convergence. In particular $\phi$ has continuous upper boundary values. Finally $2r=\log|\Phi(-t)|=\log t+O(1/t)$ for the parameter exterior map $\Phi$, by the escape product at $-t$. The rate $r$ increases strictly with $t$ from zero by real symmetry and conformality of $\Phi$.

## 3. The exact energy of the trace

For a real polynomial $p=\sum_{n\ge1}v_n w^n/\sqrt n$, put $F=[p\circ\phi]_+$, $h=\Im(p\circ\phi)$, $j=\Im F$, $G=\Im p(1/\phi)$ and $U=h-j$. Write $A=A(-t)$, using only finite input vectors. Faber expansion gives
$$
 F(\psi(w))=p(w)+\sum_{n\ge1}(Av)_n w^{-n}/\sqrt n .
$$
Indeed the polynomial part of $\phi^n$ appears as the coefficient of $-w^{-n}/n$ in $\log((\psi(w)-z)/w)$, as one sees by substituting $z=\psi(v)$ into the two large-variable series. Work in the upper half-plane truncated by $|\phi|<P$ with $P$ larger than all slit radii, and let $E_P$ be the unnormalized real Dirichlet integral with bilinear variant $E_P(\cdot,\cdot)$. The outer boundary is smooth, the remaining boundary is a real interval. The functions $h,G$ are harmonic of finite energy there, by change of variables and the null omitted set. The mixed terms with $j$ can move the normal derivative onto $h,G$ because $j$ vanishes on the real axis. For a weak justification subtract a smooth extension of the outer trace of $j$ supported near the outer boundary and use zero-trace Sobolev approximation on the remainder. Orthogonality of the sine modes and outer flux give, writing $a=Av$,
$$
\begin{aligned}
 E_P(h)&=\tfrac\pi2\sum v_n^2(P^{2n}-1),&
 E_P(G)&=\tfrac\pi2\sum v_n^2(1-P^{-2n}),&
 E_P(h,G)&=0,\\
 E_P(j)&=\tfrac\pi2\sum (v_n^2 P^{2n}-a_n^2 P^{-2n}),&
 E_P(j,h)&=\tfrac\pi2\sum(v_n^2P^{2n}-a_n v_n),&
 E_P(j,G)&=\tfrac\pi2\sum(v_n^2-a_n v_n P^{-2n}).
\end{aligned}
$$
Consequently $E(U)=\pi(v^TAv-\|v\|^2/2)$ and
$$
 E(U+G)=\pi\,v^T(A-I)v.
$$
Here the final energies are on the full half-plane, by letting $P$ tend to infinity. The negative Laurent series and all the boundary computations at radius $P$ converge absolutely for $P$ large enough. No infinite matrix on unweighted sequence space is assumed bounded at these parameters.

Write $h_p(s,\theta)=(U+G)(\psi(e^{s+i\theta}))$. It is a continuous function on the closed half-strip $s\ge0,\ 0\le\theta\le\pi$, with zero trace along its three sides. On both banks of every slit it has the identical value
$$
                    \Im(p(w)+p(1/w)).
$$
Indeed at a finite point of the boundary of $\phi(H)$ any cluster point of the inverse is bounded and real. At the semicircle this also follows because every bounded orbit is real. Thus $\Im F$ tends to zero there, including along sequences approaching the accumulated slits. This proves the asserted continuity. Gluing the traces across finitely many slit segments on each compact strip away from $s=0$ gives the weak derivatives on the whole open half-strip. Equivalently use absolute continuity along almost every horizontal and vertical line. Angular Poincaré gives the global $L^2$ bound. We have
$$
        \mathcal E(h_p)=\int_0^\infty\int_0^\pi
                    (|\partial_s h_p|^2+|\partial_\theta h_p|^2)
                          \,d\theta\,ds
            =\pi v^T(A-I)v .                                       \tag{3}
$$

This energy is minimal among continuous functions with these traces, finite energy and $O(e^{-s})$ decay at infinity. Pulling any competitor back to $H$ by $\log\phi$ gives the same real boundary values as $U+G$, which is harmonic there. The difference has zero trace and is $O(1/|z|)$ at infinity. Radial cutoffs followed by zero-trace Sobolev approximation thus justify orthogonality of its gradient to that of $U+G$. Conformal change of variables gives minimality. This applies to $h_p$ itself since the Laurent expansion gives the required decay.

Consequently $A\ge I$ as a quadratic form on finite real vectors. As $t$ increases, the conditions on the half-strip are nested since only the lengths grow, hence the quadratic forms increase. At $t=2$ the inverse germ is $w+1/w$, so $A=I$ directly. Now take only real odd polynomials of degree less than $2N$, writing $a_n=v_n/\sqrt n$. By positive definiteness,
$$
       Q_N(t)=\max\{a_1^2: v^T A v\le1\} .                         \tag{4}
$$
This proves the weak monotonicities in $N$ and $t$. For $N$ fixed, $Q_N(2)=1$ and $Q_N(t)$ is rational with derivative $-1/2$ at two, by differentiating the inverse there. Thus it decreases strictly.

## 4. Effective degree on successive slits

For the polynomials in (4) we have
$$
        \sum n a_n^2\le1,\qquad
        \mathcal E(h_p)\le\pi(1-a_1^2).                              \tag{5}
$$
Every angle $\theta$ satisfies
$$
 \int_0^1 |p(u e^{i\theta})|^2\frac{du}{u}
 \le\sum_{n\ge1}\frac1{2n^2}
$$
by coefficient Cauchy–Schwarz.

On the logarithmic slit strip write $h=h_p$. Its energy is $\le\pi$, its trace is zero on $\theta=0,\pi$, and both banks of every slit have identical trace. At each fixed $s>0$ only finitely many slits meet the line, so for almost every $s$ the traces glue into a single absolutely continuous function of $\theta$ with
$$
 \sup_\theta |h(s,\theta)|^2\le\pi\int_0^\pi|\partial_\theta h(s,\theta)|^2\,d\theta .
$$
One can also use local $W^{1,2}$ gluing on any strip $s>\epsilon$, then let $\epsilon$ tend to zero. On a slit $h$ has value $\Im(p(w)+p(1/w))$. Integration in $s$ and the preceding disk bound on the term $p(1/w)$ give an absolute bound $M$ for
$$
 \left\|\Im p(u e^{i\theta})\right\|_{L^2((0,R_j),du/u)}
 \le M,\qquad
 R_j=e^{S_j},\qquad \theta=\pi l/2^j,\quad 0<l<2^j,\quad j\ge1. \tag{6}
$$
The angles in (6) include all coarser levels, which have larger slit heights. There is no cost proportional to the number of rays in this estimate.

### Sparse powers on one radial interval

For odd real polynomials $P=\sum_{n\le D}a_n w^n$ satisfying the $j$th family (6) with bound $M'$, put $d=2^{j+1}$, and sum the traces against the sine weights of a frequency $k$, $1\le k<d/2$ odd. Discrete sine orthogonality gives
$$
 \frac4d\sum_{l=1}^{d/2-1}\sin(2\pi k l/d)\Im P(u e^{2\pi i l/d})
 =\sum_{\substack{n\le D\\ n\equiv\pm k\bmod d}}\sigma_n a_n u^n ,
$$
where $\sigma_n=1$ on $k$ and $-1$ on $-k$. Its norm is at most $2M'$. Each odd $n$ is represented in exactly one such class. The powers $x^m$ have Gram matrix $1/(m+n)$ on $(0,1)$ for measure $dx/x$. The Cauchy determinant, or taking a ratio of the full and deleted determinants for the orthogonal residual, gives
$$
 |a_n|R_j^n\le 2M'\sqrt{2n}
 \prod_{\substack{m\le D,\ m\equiv\pm n\bmod d\\m\ne n}}\frac{m+n}{|m-n|}. \tag{7}
$$

For clarity the following bound uses absolute constants **uniform in $j$**:
$$
 \prod_{\substack{m\le D,\ m\equiv\pm n\bmod d\\m\ne n}}\frac{m+n}{|m-n|}
 \le C n^2 \exp(Cn/d)(D/n)^{4n/d}. \tag{8}
$$
For $m<2n$ the numerator is at most $3n$. In the progression of $n$ itself the distances on each side are $d,2d,\dots$ so the product is at most $e^{3n/d}$ per side by the exponential series. In the other progression remove the nearest term on each side, costing at most $(3n)^2$. The same bound then applies to the remaining factors. For $m\ge2n$ use
$$
 \log((m+n)/(m-n))\le 2n/m+C n^2/m^2.
$$
Over the two progressions the sums of $1/m$ and $1/m^2$ are bounded respectively by $1/n+(2/d)\log(D/n)$ and $1/(2n^2)+1/(dn)$, using the first term plus the decreasing integral on each progression, or zero if empty. These estimates prove (8). The exponent $4n/d$ comes from retaining **both** residue classes. Omitting the negative congruence would lose a factor of two.

### Truncation before passing to the next level

Since $R_{j+1}/R_j=R^{-2/d}$, (7)–(8) imply
$$
 |a_n| R_{j+1}^{n}\le C M' n^{5/2}
       \left(\frac{C D}{n\sqrt R}\right)^{4n/d}. \tag{9}
$$
Choose a sufficiently large absolute $K$ and set
$$
 D_1=2N-1,\qquad
 D_{j+1}=\min\left(D_j,\left\lceil K D_j/\sqrt R+
                    K d(1+\log d)\right\rceil\right),\qquad d=2^{j+1}.
$$
Apply (9) to the degree-$D_j$ truncation, with $M'$ its current bound in (6). The tail $n>D_{j+1}$, if nonempty, has norm on every radial interval $(0,R_{j+1})$ bounded by
$$
 \sum_{n>D_{j+1}}\frac{|a_n|R_{j+1}^{n}}{\sqrt{2n}}
 \le C M'\sum_{n>D_{j+1}} n^2 e^{-8n/d}
 \le C' M' d^3 e^{-4D_{j+1}/d}
 \le 2^{-j-2}M'.
$$
Here the finite sum of actual coefficients can be extended by zeros. The first exponential estimate and last inequality hold by taking $K$ large, uniformly in $d\ge4$. The bound is for all angles and hence for every subsequent radial interval as well. Inductively, starting with the original (6), all truncations meet the required family with $M'\le2M$, since the total discarded norms are bounded by $\sum_{j\ge1}2^{-j-2}(2M)\le M$.

For $\sqrt R\ge 2K$ this gives
$$
 D_j\le 2N(K/\sqrt R)^{j-1}+C_K j 2^j,\qquad
 |a_1|\le C\exp\left(2^{1-j}(\log D_j-\log R)\right). \tag{10}
$$
The second inequality follows by (7)–(8) with $n=1$.

## 5. The upper bound in the transition region

Assume $c_0\le\rho\le C_0$ for fixed $0<c_0<C_0$. Put $S_*=(1-\alpha/2)\rho$. Continue to work with the polynomials from (4).

Take $j=k+1$, $d=2^{j+1}=4r/\rho$, and $S_j=4r/d=\rho$. Then $d\asymp r$, $j=O(\log r)$. The effective degree of (10) satisfies
$$
 D_j\le 2N(K e^{-r/2})^k + C_K j2^j,\qquad
 \log D_j\le \alpha r/2+C\log r .
$$
Using (7)–(8) with $M'\le2M$ gives
$$
 |a_n|e^{ns}\le C n^{5/2}
       \exp\bigl(-n(S_*-s-C_1(\log r)/r)\bigr)\quad(n\le D_j).     \tag{11}
$$
The discarded coefficients obey
$$
 \sum_{n>D_j}|a_n|e^{nS_j}/\sqrt{2n}\le C.                         \tag{12}
$$
Indeed each discard at $i<j$ has this bound with right side $2^{-i-2}\cdot2M$ at $S_{i+1}\ge S_j$, and the discarded intervals of indices are disjoint. Thus no accumulating constant in the discarded tail needs to tend to zero.

Let $S=S_*-C_2(\log r)/r$ with $C_2$ sufficiently large depending only on $c_0,C_0$ and the absolute constants. Then uniformly on $0\le s\le S$,
$$
        \sum_{n\ge d-1}|a_n|(e^{ns}+e^{-ns})=O(r^{-3}).           \tag{13}
$$
For the terms in (11), sum $C n^{5/2}\exp(-(C_2-C_1)n\log r/r)$ from $d-1\gg r$, enlarging $C_2$ to dominate any fixed power of $r$. For (12) use the supremum of $\sqrt{2n}\exp(-nC_2\log r/r)$ on the same range. No assumption on whether $D_j$ exceeds $d-1$ is needed.

Write $\theta_l=2\pi l/d$, $1\le l<d/2$. Since $s\le S\le S_j$, every $\theta_l$ is on a slit and
$$
 h(s,\theta_l)=\sum_n a_n(e^{ns}-e^{-ns})\sin(n\theta_l).
$$
Consequently the first discrete sine coefficient satisfies
$$
 b(s):=\frac4d\sum_{l=1}^{d/2-1}h(s,\theta_l)\sin\theta_l
       =2a_1\sinh s+O(r^{-3}) \quad (0\le s\le S) .               \tag{14}
$$
This uses sine orthogonality and (13) for the aliases $n\equiv\pm1\bmod d$, $n>1$.

### Sharp cost of the averaged coefficient

Put $\ell=1/d$ and let $L(h)$ be the average of $b$ on $[S-\ell,S]$. This interval has positive length for large $r$, since $S\ge c_0/3$. It matters that one averages in radius, since point evaluation in two-dimensional Dirichlet energy is unbounded. Expand the genuine angular sine series
$$
 h(s,\theta)=\sum_{n\ge1} b_n(s)\sin(n\theta),\qquad
 \sum_{n\ge1}\int_0^\infty\bigl(|b_n'|^2+n^2|b_n|^2\bigr)\,ds
                     =\frac{2}{\pi}\mathcal E(h).
$$
Each $b_n(0)=0$. The angular series converges absolutely for almost every $s$ by Cauchy–Schwarz, and the sum of absolute values is locally integrable in $s$. Discrete sine orthogonality therefore computes $L$ by adding the averages of the $b_n$ with $n\equiv1\bmod d$ and subtracting those with $n\equiv-1\bmod d$.

For $n=1$ point evaluation at $u>0$ has squared norm $(1-e^{-2u})/2$ in the displayed one-dimensional norm. For instance the least-energy function equal to one there is $\sinh(s)/\sinh(u)$ below $u$ and $e^{u-s}$ above, with energy $\coth u+1$. Averaging over our interval has squared norm at most $(1-e^{-2S})/2$ by the triangle inequality. For $n>1$ the squared norm of averaging is at most $1/(\ell n^2)$ by Cauchy–Schwarz. Over the relevant higher aliases this sums to $O(1/d)$, since they are $md\pm1$, $m\ge1$. Orthogonality of modes gives
$$
 |L(h)|^2\le \left(\frac{1-e^{-2S}}{2}+O(1/d)\right)\frac2\pi \mathcal E(h).
$$
But (14) implies $L(h)=2a_1\sinh S+O(1/d)$, since $|a_1|\le1$ and $S\le C_0$. By (5),
$$
 4a_1^2\sinh^2 S\le(1-e^{-2S})(1-a_1^2)+O(1/d).
$$
The identity $4\sinh^2 S+(1-e^{-2S})=e^{2S}-1$ yields $a_1^2\le e^{-2S}+O(1/d)$ since $S$ stays bounded away from zero. Now take the supremum in the finite variational formula and use $|S-S_*|=O((\log r)/r)$. We have proved $Q_N(t)\le e^{-2S_*}+O((\log r)/r)$.

## 6. The matching lower bound

Again suppose $c_0\le\rho\le C_0$. For large $r$ replace $x$ by
$$
        x'=x-K'(\log r)^2/r,\qquad k'=\lfloor x'\rfloor,\quad
        \alpha'=x'-k',\qquad J=k'+1,
$$
where $K'$ is a large fixed constant. Now $S_J=r/2^{k'}\in[c_0,2C_0]$ and $d_J=2^{J+1}$. Put $u'=(1-\alpha'/2)S_J$. By continuity across integer changes and the bounded slope in the $x$ variable,
$$
                    u'=S_*+O((\log r)^2/r).
$$
Choose $u$ by projecting $u'$ onto the interval
$$
              [S_J/2+100B/d_J,\,S_J-100B/d_J]
$$
of [CutFit](CutFit.md), changing it by $O(1/r)$. The polynomial there satisfies
$$
      \log\deg p\le\frac{k'r}2+\frac{d_J}4(S_J-u)+O((\log r)^2)
                    =\frac{x'r}2+O((\log r)^2).
$$
The constants on the right depend only on $c_0,C_0$ since CutFit works uniformly in the fixed compact interval. Thus taking $K'$ large ensures $\deg p<2N$. We have $a_1=1$ and $\|v\|^2=1+O(e^{-r})$.

On the half-strip use the trial function $V(s)\sin\theta$ from CutFit (2)–(3). Its energy is $\pi(e^{2u}-1+O(1/r))$. We correct the small remaining trace errors as follows. For each angle $\theta_0$ of first level $j$ write $e(s)$ for its error on $0\le s\le S_j$, extend linearly to zero at $2S_j$, and set it to zero thereafter. Let $\chi$ be smooth, supported in $(-1,1)$, with $\chi(0)=1$. Add
$$
             e(s)\chi\left(\frac{\theta-\theta_0}{\kappa s}\right),
                     \qquad\kappa=\frac{\pi}{16r}.
$$
The supports are disjoint in $s>0$ and miss $\theta=0,\pi$. Indeed if $j$ is the largest level of any two active segments at $s$, their angles differ by at least $\pi/2^j$ and $s<2S_j=4r/2^j$. The sum extends continuously to zero at $s=0$ since $|e(s)|\le s e^{-r}$. Each correction has energy at most
$$
       C(\kappa+\kappa^{-1})
          \int_0^{2S_j}\left(s |e'(s)|^2+|e(s)|^2/s\right)ds
                    \le C r S_j^2 e^{-2r}.
$$
Summing with multiplicities $2^{j-1}$ costs $O(r^3e^{-2r})$. Cauchy–Schwarz controls the cross term with the first trial function. The corrected function satisfies all the boundary conditions and the decay in §3. Thus
$$
        v^T A v=\|v\|^2+\mathcal E(h_p)/\pi
                          \le e^{2u}+O(1/r).
$$
Rescale in (4) to get $Q_N(t)\ge e^{-2S_*}-O((\log r)^2/r)$, as required.

To remove the compactness condition in (1), take sequences $r\to\infty$. If $\rho\to\infty$, fix a large positive $L$ and increase $N$ if needed to $\lceil\exp(k' r/2)\rceil$ with $k'=\lfloor\log_2(r/L)\rfloor$. This gives a comparison with $\rho'\in[L,2L)$ and $\alpha'=o(1)$ for large $r$, so the upper limit is at most $e^{-2L}$. If $\rho\to0$, the same comparison with $L$ small now decreases $N$ and gives a lower limit at least $e^{-4L}$. Here the comparison parameter is the same $t$, and we used monotonicity in the size. Taking subsequences gives the full uniform conclusion.

For (2) take the two boundary values of $\log t$ given there. At these values $r\sim(\log t)/2$. Thus $2^k$ is within a factor two of
$$
               (\log N)^{4\log 2/(4\log 2\pm\epsilon)+o(1)} .
$$
In the lower case $\rho\to0$, in the higher case $\rho\to\infty$. Use (1) and monotonicity in $t$ to conclude.

## 7. Why ordinary continuation from this ray fails

On any connected open set meeting the ray in an accumulation set, every locally spherically uniform subsequential meromorphic limit of $B_N$ must equal $-2$ everywhere by (2). In particular there is no normal subsequence near $-2$, since $B_N(-2)=-2$ and $B_N'(-2)=-1$ for every $N$. Near infinity the following exact first coefficient gives a second obstruction.
In fact for each fixed $N$
$$
 B_N(c)=4 N^2/c+O_N(c^{-2}). \tag{15}
$$
To see this, put $c=-R^2$, $r=1/R$ and $Y_r(w)=\psi_c(Rw)/R$. The formal identity
$$
 Y_r(w)^2=1+rY_r(w^2/r)
$$
in odd Laurent germs gives coefficientwise polynomials in $r^2$ regular at $r=0$. Indeed for $Y_r=w+\sum_{j\ge1}a_j(r)w^{1-2j}$ the right side is $1+w^2+\sum_{j\ge1}a_j(r)r^{2j}w^{2-4j}$, so comparison solves recursively using only previous $a_j$ at each step. Thus $Y_0(w)=\sqrt{w^2+1}$ at infinity.

The scaled matrix $R^{-m-n} A_{mn}(-R^2)$ is the Grunsky matrix of $Y_r$. For $G_s(w)=\sqrt{w^2+s}$,
$$
 \partial_s\log\frac{G_s(w)-G_s(v)}{w-v}
       =-\frac1{2G_s(w)G_s(v)}.
$$
Integrating $0\le s\le1$ shows that the limiting odd block $M_N$ is the $L^2[0,1]$ Gram matrix of
$$
 q_j(s)=\sqrt{(2j+1)/2}\binom{-1/2}{j}s^j,\qquad 0\le j<N.
$$
Every such block is positive definite, and $(M_N^{-1})_{11}=2N^2$. Indeed evaluation at zero has coordinate vector $(1/\sqrt2,0,\ldots)$ and its squared norm in this polynomial space is $\sum_{j<N}(2j+1)=N^2$ by the shifted Legendre orthonormal basis. Undoing the diagonal scaling proves (15). Equivalently, (15) can be obtained from the inverse of the Hilbert matrix. Since $B_N(\infty)=0$, the real-ray limit already contradicts meromorphic normality there, and the unbounded derivatives in the coordinate $1/c$ give a separate obstruction.

The finite inverse can still be evaluated at each individual complex input away from its poles. This argument rules out obtaining a nonconstant analytic limit by continuation of the real-ray limit. It says nothing against convergence on other sets separately. In particular neither (1) nor the coefficient in (15) gives a replacement for conjugation in the original area pairing.

## 8. Extension to the odd inverse in trace norm

Let $B$ denote the odd inverse section $S_N(-t)^{-1}$ extended by zero and let $D(S)$ be the diagonal operator on odd indices with $D(S)_{nn}=e^{-2nS}$. In the same critical regime,
$$
                      \|B-D(S_*)\|_1\longrightarrow0               \tag{16}
$$
in trace norm. The comparison operator is allowed to vary with $N,t$ as before. Here we use only odd modes.

For any fixed finite set $I$ of odd modes, apply §5 with the discrete sine coefficient of frequency $n$ for each $n\in I$. For large $r$ all $n<d/2$, and the alias classes $\pm n\bmod d$ are disjoint. Each $L_n(h)$ is the average of the corresponding discrete coefficient on $[S-1/d,S]$. Its squared norm for $(2/\pi)\mathcal E(h)$ is bounded by
$$
               G_n(S)+C_I/d,\qquad
               G_n(S)=\frac{1-e^{-2nS}}{2n}.
$$
Indeed the one-dimensional norm for mode $n$ is $\int(|b_n'|^2+n^2|b_n|^2)$, with point evaluation squared norm $G_n(s)$ by the same argument. The higher aliases again cost at most $C_I/d$. Since these functionals use disjoint sets of modes, Bessel's inequality gives
$$
 \sum_{n\in I}\frac{|L_n(h)|^2}{G_n(S)+C_I/d}\le\frac2\pi \mathcal E(h).
$$
The coefficient bound in (13) applies identically starting at $d-\max I$ instead of $d-1$. Hence $L_n(h)=2a_n\sinh(nS)+O_I(1/d)$. Using $v^TAv\le1$ and $\mathcal E(h)=\pi(v^TAv-\|v\|^2)$ gives
$$
       \sum_{n\in I}e^{2nS_*}|v_n|^2
             \le 1+O_I((\log r)/r).
$$
Duality of the finite variational principle implies
$$
 \langle B y,y\rangle
       \le (1+O_I((\log r)/r))\langle D(S_*)y,y\rangle
                    \qquad (\operatorname{supp}y\subset I).         \tag{17}
$$

For the diagonal reverse inequality fix odd $n$. Run [CutFit](CutFit.md) starting from $p(w)=w^n$, with auxiliary mode $-n$ instead of $-1$. At the first level $n<d_J/2$ for large $r$. Use the filter of its class, with
$$
 A_* = e^{2nT_J}F(n)/F(-n)
          = e^{2nu}\bigl(1+O_n(1/L_J)\bigr).
$$
The initial profile $h=e^{ns}H_n(T_J-s)-A_*e^{-ns}H_{-n}(T_J-s)$ has derivative $n(e^{ns}H_n+A_*e^{-ns}H_{-n})$, again by exact cancellation. The estimates of CutFit apply with constants depending on this fixed $n$. The global profile is now matched to $2\sinh(ns)$ and $(A_*-1)e^{-ns}$, with angular factor $\sin(n\theta)$. Its energy is $\pi n(e^{2nu}-1)+O_n(1/r)$, since the angular derivative contributes the corresponding squared frequency. The trial coefficient at $n$ is $\sqrt n$. At smaller $d_j$ the sign of the class may change, but the literal term indexed by $-n$ is retained at every stage, using its sign in the class of $\pm n$. No odd $n$ is congruent to zero or $d_j/2$. All other estimates are unchanged except for constants, including the coefficient bound from the squared radial integral. Thus $B_{nn}\ge e^{-2nS_*}-O_n((\log r)^2/r)$. On a fixed $I$ this diagonal result and (17) give matrix convergence, since the positive difference between the upper diagonal matrix in (17) and the compression of $B$ has trace tending to zero.

To pass to trace norm on the entire odd subspace, put $s=0$ in (11). For every unit-cost trial, $|v_n|\le C n^3 e^{-c n}$ for $n\le D_j$, because $S_*\ge c_0/2$. For $n>D_j$ use (12), giving $|v_n|\le C n e^{-n\rho}$. The variational principle now yields
$$
                   0\le B_{nn}\le Cn^6 e^{-2c n}
$$
uniformly in the whole block. Positivity implies $|B_{mn}|\le\sqrt{B_{mm}B_{nn}}$, so there is a summable majorant for the absolute sum of matrix entries, also for $D(S_*)$. Finite-block convergence and the triangle inequality for the trace norms of the matrix units prove (16).

### A scalar consequence and its scope

In particular uniformly on compact $z$ sets,
$$
 \frac{\det(S_N(-t)+zI)}{\det S_N(-t)}
      =\det(I+zB)
      = \prod_{n\ge1,\ n\ {\rm odd}}(1+z e^{-2nS_*})+o(1).
$$
For instance expand both determinants by principal minors. Hadamard's bound by the product of diagonal entries for positive matrices yields a summable uniform majorant by the preceding estimate. Another scalar consequence is $\operatorname{Tr} B=1/(2\sinh(2S_*))+o(1)$.

One closed value occurs at $S_*\to\pi/2$, $z=1$, when the limiting determinant is
$$
                            2^{1/4}e^{-\pi/24}.
$$
Here is a short independent reason. Set $q=e^{-\pi}$ and $P_\pm=\prod_{n\ {\rm odd}\ge1}(1\pm q^n)$. On the punctured plane the product
$$
 G(z)=\prod_{n\ {\rm odd}\ge1}(1+q^nz)(1+q^n/z)
$$
satisfies $G(q^2z)=G(z)/(qz)$. Comparing Laurent coefficients gives $G(z)=C\sum_{j\in\mathbb Z}q^{j^2}z^j$ with a nonzero constant $C$. Write $\theta_3(q)=\sum q^{j^2}$, $\theta_4(q)=\sum(-1)^j q^{j^2}$, $\theta_2(q)=\sum q^{(j+1/2)^2}$. The Gaussian Fourier expansion $\sum_j e^{-\pi(j+x)^2}=\sum_j e^{-\pi j^2}e^{2\pi ijx}$ at $x=1/2$ gives $\theta_2(q)=\theta_4(q)$. Splitting the double sums by parity after the substitution of sum and difference indices gives $\theta_3(q)^2=\theta_3(q^2)^2+\theta_2(q^2)^2$, $\theta_4(q)^2=\theta_3(q^2)^2-\theta_2(q^2)^2$, and $\theta_2(q)^2=2\theta_3(q^2)\theta_2(q^2)$. Thus $\theta_3(q)^4=2\theta_4(q)^4$. Comparing $G(1),G(-1),G(q)$ and using $\prod_{j\ge1}(1+q^{2j})=1/(P_+P_-)$ yields
$$
 (P_+/P_-)^2=2^{1/4},\qquad
             2q^{1/4}/(P_+^2P_-^4)=1 .
$$
These give $P_+=2^{1/4}q^{1/24}$ as claimed. The scale is attained for instance by choosing $r=(\pi/2)2^k$ and $N=\lceil\exp(kr/2)\rceil$ as $k\to\infty$.

This evaluates a determinant **ratio in the escaping real regime**. It does not evaluate any area statistic of $M$. The determinant ratio is universal in this limit and has no available continuation theorem to the parameter-plane reflection statistics. For fixed size the rational entries can be continued, while at infinite size even normality near both real endpoints fails as discussed in §7.


## 9. Distribution of the derivative on the full escaping ray

The following scaled probability law does not require a subsequence in the phase $\alpha$. Write $d\nu_N(t)=-dQ_N(t)$ on $[2,\infty)$. This is a probability by monotonicity, $Q_N(2)=1$, and $Q_N(\infty)=0$.

For each $N>1$ the map
$$
            Y_N(t)=S_*(r(t),N)=\frac{(1+k/2)r(t)-\log N}{2^k},
            \qquad k=\left\lfloor2\log N/r(t)\right\rfloor
$$
is continuous strictly increasing from zero to infinity, defining it to be zero at $t=2$. The two expressions at every transition between successive $k$ agree. For fixed $s>0$ let $t_N(s)$ solve $Y_N(t)=s$. Then $s\le \rho<2s$ and $r(t_N(s))\to\infty$, the latter because bounded $r$ would give $k\to\infty$ and $Y_N\to0$. Thus
$$
          \nu_N(Y_N>s)=Q_N(t_N(s))\to e^{-2s}.
$$
This gives an exponential law of rate two, or equivalently $e^{-2Y_N}$ converges in distribution to the uniform law on $(0,1)$.

In fact $Q_N(t)\le C e^{-2Y_N(t)}$ uniformly on the whole escaping ray. For $r\ge2\log(2K)$ use directly (10) at $j=k+1$, which gives $\log D_j\le\alpha r/2+C(k+1)$ with an absolute constant even when $k=0$. Thus the extra exponent is at most $C'(k+1)/2^k$. For smaller $r$ use $Q_N\le1$ and $Y_N\le r$. Integration by parts and dominated convergence now give locally uniformly on $\Re z<2$,
$$
                \int e^{zY_N(t)}\,d\nu_N(t)\longrightarrow
                          \frac{2}{2-z}.
$$
The exponential moment at $z=2$ already diverges at each fixed $N$. Indeed as $t\to\infty$ at fixed $N$, $Y_N=r-\log N$, $t\sim e^{2r}$ and $Q_N(t)\sim 2N^2/t$ by (15). The fixed-size tail prefactor $2$ differs from the prefactor $1$ in the limiting law.
