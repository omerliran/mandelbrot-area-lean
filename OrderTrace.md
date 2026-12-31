# The trace after removing polynomial vector fields

31 December 2026. Informal. Set $f(z)=z^2+c$, $X_j=f^j(c)$, $D_j=(f^j)'(c)$, and use $dm=dA/\pi$. We examine $a=m(M)$ through the common zero in [SimpleTwo](SimpleTwo.md) and [the higher order determinants](OrbitOrders.md).

## 1. The trace across orders

For hyperbolic parameters other than centers, write $\mathcal Z_m(c)$ for the **repelling** determinant zero list of order $m+1$, $m\ge1$. This means the zeros, with multiplicity, of the entire continuation of
$$
    E_m(t,c)=\exp\left(-\sum_{n\ge1}\frac{t^n}{n}
        \sum_{f^n(y)=y,\ y\ {\rm repelling}}
                  \frac{1}{L_y^m(L_y-1)}\right),\qquad L_y=(f^n)'(y).
$$
In particular $E_1$ is the function $E$ from [SignedCount §8](SignedCount.md#8-the-reciprocal-sum-of-the-other-zeros), and its zeros agree with the time zeros of the susceptibility series for generic $c$. All statements on individual parameters will exclude the countable set of parameters with a finite critical orbit.

The fixed **factor** exists at all orders,
$$
              1-t/2^m\quad\text{divides }E_m(t,c)
                        \qquad(c\text{ attracting}).
$$
For every $m$ remove one occurrence of this factor on each attracting component. Write $Z_m(c)$ for the sum of $2^m/t$ over all remaining zeros. Nothing is deleted at escaping parameters. This definition does not require simplicity.

For $|x|<1/2$ one obtains
$$
   \boxed{\displaystyle
       \sum_{m\ge1}x^m Z_m(c)
         =\sum_{\alpha\ {\rm repelling\ fixed}}\frac{x}{(\alpha-x)(2\alpha-1)}
              -\mathbf1_M(c)\frac{x}{1-x},\qquad
       \int_{|c|<3}Z_m(c)\,dm(c)=-a.}                               \tag{1}
$$
Here and below the identification with $M$ uses [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) up to a null set. The reciprocal sums converge absolutely at each parameter in question. The integrals are integrals of the resulting sums.

We will get (1) from a *single* operator with a moving evaluation point. On the critical orbit the points $c$ and $-c$ have the same next iterate. They give two trace integrals $1/4-a$ and $a-127/32$. Their sum can be evaluated by an operator regular at infinity. The issue is how to evaluate one of them individually.

## 2. A trapping neighborhood

For a fixed parameter as above choose an open set $U$ containing zero and the closure of the forward critical orbit in the sphere, made of finitely many disjoint round disks with disjoint closures, with $f(\bar U)\subset U$. Include an exterior disk about infinity in the escaping case only. In the attracting case take small disks about the cycle mapping strictly inside each other in order (use radii adapted to the multiplier). In the escaping case take one sufficiently large exterior disk. Take these disks with no orbit point on the boundary. Then add successively small disks around the finitely many earlier points in reverse order.

For $m\ge0$ act on holomorphic functions $h$ on $U$ by
$$
 B_m h(z)=2^{-m}\frac{h(f(z))-\sum_{2j<m} h^{(j)}(c) z^{2j}/j!}{z^m}.
                                                                    \tag{2}
$$
The function $h$ is allowed a pole of order at most $m$ at infinity if present. The spaces can be taken Hilbert spaces by using on each finite disk the Hardy square norm, and on the exterior disk in $w=1/z$ the same norm on $w^m h(1/w)$. On a finite disk containing zero the quotient in (2) is regular. The polynomial space $\mathcal P_m$ of degrees at most $m$ is invariant. The diagonal of its matrix in ascending degrees is zero except for $2^{-m}$ at degree $m$, since below degree $m$ the output degree drops strictly.

The operators are trace class with exponentially decreasing singular values. In disk coordinates each restriction uses evaluations on a compact subset of the target disk, followed by bounded multiplications on source boundaries, with only a finite number of added evaluations of derivatives. Approximation by the first $N$ Taylor monomials on each disk has rank $O(N)$ with error $O(r^N)$ for some $r<1$. Choose the disk boundaries to avoid zero. The quotient by $\mathcal P_m$ is equivalent to subtracting the jet of order $m$ at zero and dividing by $z^{m+1}$. This is a bounded isomorphism onto a space of functions $g$ holomorphic on $U$, vanishing at infinity if present. Inverse by multiplication by $z^{m+1}$ and taking the class. Thus the operator $A_m$ induced by $2^m B_m$ on this fixed space is
$$
         A_m g(z)=
       \left[\frac{f(z)^{m+1}}{z^{2m+1}}\,g(f(z))\right]_{\ge0}.
                                                                    \tag{3}
$$
Brackets here mean deleting the principal part at zero globally, on every disk.

## 3. The determinant computation

The $n$th power of the diagonal block at infinity of $B_m$ has trace $2^{-mn}$. In reciprocal coordinates the composition has weight $2^{-m}(1+cw^2)^m$ and argument $w^2/(1+cw^2)$. The jet subtraction uses a different disk. We account for paths using both the composition and the subtraction by the rank correction below.

To do this omit the subtraction initially. When $m>0$ use a trapping set with the first disk, the one around zero, removed. All the other disks avoid zero and map strictly inside the reduced set. This is possible since zero is never revisited or accumulated on. The removed disk has no incoming evaluations, and hence no effect on nonzero spectrum. On the remaining space put
$$
        Lh=(2z)^{-m}h(f(z)),\qquad
        B_m=L-\sum_{0\le j<m/2}(2z)^{-m}z^{2j}\epsilon_j,\qquad
        \epsilon_j h=h^{(j)}(c)/j!.
$$
For $L$ only the disks on the cycle (or infinity) contribute to traces of powers. In a disk mapped strictly inside itself by $f^p$ the weighted composition for $L^p$ has diagonal entries $\lambda^{k-m}$, $k\ge0$, in powers of the coordinate centered on the attracting point. Here $\lambda$ is the multiplier and $p$ the least period. Thus the Fredholm determinant of $I-tL$ is
$$
   \begin{cases}
   \prod_{k\ge0}(1-t^p\lambda^{k-m})&\text{attraction},\\
   1-t/2^m&\text{escape}.
   \end{cases}                                                      \tag{4}
$$
In the second case only the constant term in the coordinate at infinity contributes. In both cases one can also see (4) by tracing Taylor projections in the orthonormal monomials and using the determinant expansion at zero.

By the finite rank determinant identity, the extra factor from the subtraction is precisely $S^{[m+1]}$ in [OrbitOrders §2](OrbitOrders.md#2-the-determinant-and-its-inverse). Indeed the coefficient matrix for the $t^i$ term inside the finite determinant, $i\ge1$, has $(j,l)$ entry
$$
 2^{-m}[v^j]\,(f^{i-1})'(c+v)^{-m} f^{i-1}(c+v)^{2l-m},
                   \qquad 0\le j,l<m/2 .
$$
It is the transpose of $-M_i$ there, indexing from zero. The formula also holds with empty matrix and extra factor one for $m=0$. Inserting the fixed point expansion [OrbitOrders (1)](OrbitOrders.md) and the index identity $\sum_{f^n(y)=y}(L_y-1)^{-1}=0$ gives
$$
 \det(I-tB_m)=
       \begin{cases}
          E_m(t,c) &\text{attraction},\\
          (1-t/2^m)E_m(t,c)&\text{escape}.
        \end{cases}                                                 \tag{5}
$$
Indeed $\sum_{r=1}^m L^{-r}=(1-L^{-m})/(L-1)$, and the factor in (4) on a finite cycle cancels precisely the term from that cycle. For $m=0$ define $E_0$ by the same repelling series.

The polynomial block in (2) therefore proves divisibility in the attracting case and gives
$$
       \det(I-x A_m)= E_m(2^m x,c)\,
                 (1-x)^{-\mathbf1_{\rm attracting}}.                \tag{6}
$$
This is an entire function. The Fredholm product is absolutely convergent on compact sets since the operator is trace class. In particular $\operatorname{Tr} A_m=Z_m(c)$ for $m\ge1$ and (1) follows pointwise by first derivatives. For $m=0$ the same trace is $\mathbf1_{H_1}/(1-2\alpha)-\mathbf1_M$ where $\alpha$ denotes the attracting fixed point when present.

## 4. Summing all the orders before taking the trace

For small $|x|$ set $v=c/(1-x)$. Then
$$
     \mathcal A_x g(z)=\sum_{m\ge0} x^m A_m g(z)
          =\frac{z}{1-x}\frac{f(z)g(f(z))-v g(v)}{f(z)-v} .         \tag{7}
$$
To see the formula, sum before projecting in (3) on the circles of $\partial U$. The geometric series is uniformly convergent for small $x$. The two possible poles $z^2=v-c$ are inside the disk about zero, and deleting their principal parts gives precisely the term involving $g(v)$. Equivalently expand in $x$ after this subtraction. The subtracted expression has coefficients given by negative powers only, and the resulting quotient is regular at zero. All these operations hold as trace class power series, by Taylor approximation on slightly larger compact sets at the evaluated points.

For any $x\ne1$ with $v\in U$ the right hand side of (7) is defined and trace class. We can also add to $U$ disks around further points if their orbits enter $U$, taking a finite tower of disks. In particular we can use $x=2$ and $v=-c$, since $f(-c)=f(c)$. Then a Cauchy integral gives
$$
 \begin{aligned}
  \operatorname{Tr}\mathcal A_x
      &=\frac{1}{2\pi i}\oint_{\partial U}
                   \frac{z^2\,dz}{(1-x)(z-f(z))(z-v)}\\
      &=\frac{x}{x-x^2-c}
        +\mathbf1_{H_1}\frac{\alpha}{(\alpha-x)(1-2\alpha)}
        -\frac{\mathbf1_M}{1-x}.                                   \tag{8}
 \end{aligned}
$$
The Cauchy kernel in the operator is $zw/((1-x)(w-f(z))(w-v))$ integrated in $w$ with $dw/(2\pi i)$. At infinity the input $g$ vanishes. The diagonal trace rule here follows directly by expanding the kernel on boundary circles, which have positive distance from the evaluated points. On each finite disk only negative Fourier powers in the input circle contribute to evaluation there. In the exterior disk only nonnegative powers in $w$ contribute, paired with $g$ of strictly negative powers. Terms regular on the input disk make zero contribution to the contour of the diagonal on that disk, including in the exterior case since the output vanishes at infinity. The only finite residues are at $v$ and an attracting fixed point when present. In the escaping case the residue at infinity contributes $1/(1-x)$. Use
$$
   \frac{v^2}{(1-x)(v-f(v))}=\frac{x}{x-x^2-c}-\frac1{1-x}.
$$
Coincident finite poles inside are interpreted by continuation. Formula (8) gives a rational continuation of the *trace* even when no common trapping set can be used.

## 5. Integrating the trace

Using (8) for the rational continuation, for $|x-x^2|<3$ one obtains
$$
 \boxed{\displaystyle
      \int_{|c|<3}\operatorname{Tr}\mathcal A_x\,dm(c)
          = -\frac{a}{1-x}+
       \begin{cases}
                   1/4 & |x|\le1/2,\\
                   x\overline{(x-x^2)}+1/(16x)&|x|\ge1/2,
       \end{cases}\quad(x\ne1).}                                    \tag{9}
$$
In fact the first summand of (8) integrates to $x\overline{(x-x^2)}$. The second integrates, by $c=\alpha-\alpha^2$, to
$$
             \int_{|\alpha|<1/2}
                   \frac{\alpha(1-2\bar\alpha)}{\alpha-x}\,dm(\alpha).
$$
For $|x|<1/2$ use $\alpha/(\alpha-x)=1+x/(\alpha-x)$ and the disk Cauchy integrals of $1$ and $\bar\alpha$. The result is $1/4-x(\bar x-\bar x^2)$. Outside that disk only the term with $\alpha\bar\alpha$ contributes by expansion in $1/x$. The formulas agree by continuity on the circle. On compact subsets of $|x|<1/2$ the full repeller sum defining the rational continuation in (8) is bounded by $C |1-4c|^{-1/2}$, allowing coefficient extraction after integration. This proves the integral in (1).

At $x=0,2$ the outputs are odd in $z$, and on odd inputs one has
$$
    \mathcal A_2 g=-\frac{z^2}{z^2+2c}\mathcal A_0 g,\qquad
    (\mathcal A_0+\mathcal A_2)g=\frac{2c}{z^2+2c}\mathcal A_0 g.   \tag{10}
$$
Use symmetric trapping neighborhoods if needed by adding the reflected disks. For an infinite critical orbit the reflected finite prefix cannot meet the prefix, except at zero, since equal squares give the same next iterate. The cycle has distinct reflections disjoint from it and the prefix. Shrink disks as needed. The singularities in (10) are removable since $f(z)=-c$ there. This cancellation does give a finite integral, namely $-119/32$. But it is exactly the sum of the two calculations from (9) and gives no second scalar equation.

## 6. The polynomials and the point at infinity

Write $\phi_c$ for the dynamical exterior coordinate, normalized at infinity. Near infinity let $V_c(z)=\phi_c(z)/\phi_c'(z)$. Then
$$
       V_c(f(z))=z V_c(z),\qquad
       V_c(z)=z+\sum_{j\ge1}\frac{c}{z f(z)\cdots f^{j-1}(z)}.
$$
The second identity follows by iterating the first and using $V_c(z)=z+O(1/z)$ at infinity. Thus each coefficient is an integer polynomial in $c$. The polynomial part $Q_m=[V_c(z)^m]_+$ at infinity is the unique monic eigenvector of degree $m$ of $2^m B_m$ for eigenvalue one. Indeed
$$
                Q_m(f(z))-z^m Q_m(z)
$$
has degree below $m$ by taking polynomial parts in the functional equation. The triangular action proves uniqueness. In particular these polynomial eigenvectors come from the same exterior coordinate as $c S(2,c)=V_c(c)$ at escape.

There is an exact check for arbitrary finite products with moving evaluations. Normalize (7) as
$$
     T_v g(z)=z\frac{f(z)g(f(z))-v g(v)}{f(z)-v}.
$$
Take any finite list of marks $v\in U$ different from infinity, for example any finite portion of the critical orbit. Denote by $U^+$ the trapping set after adjoining a sufficiently large exterior disk if none was present. For any polynomial $W$ in the $A_m$ and $T_v$ with no scalar term, allowing noncommuting variables,
$$
      \operatorname{Tr}_U W=\operatorname{Tr}_{U^+} W
                                     -W(1,\ldots,1)\mathbf1_M .     \tag{11}
$$
On adjoining the disk the old output does not use the new input. On the new diagonal block every operator sends $z^{-k}$ to $z^{1-2k}(1+O(z^{-2}))$ for $k\ge1$, with no contribution from the subtracted terms. Its matrix is triangular with diagonal $1,0,\ldots$ and this persists in every nonempty product. This proves (11). In particular, a finite cancellation of that exterior block also removes the desired coefficient.

### A direct check for every power

For an independent proof of (6), put $H(z)=f(z)^{m+1}/z^{2m+1}$, an ordinary power in the numerator. Start with $K_0(z,w)=1/(w-z)$ and form
$$
        K_{j+1}(z,w)=H(z)K_j(f(z),w)-\sum_{l=1}^{2m+1}p_{j,l}(w) z^{-l}
$$
by deleting the principal part at zero. The kernels with $j\ge1$ represent $A_m^j$ on $\partial U$. Their only possible finite poles lie over $w=f^j(z)$ and $w=X_i$ with $0\le i<j$. Indeed the projection removes the denominator at zero for generic $w$, hence as a rational identity, and the deleted coefficients are $O(1/w)$ as seen on a small circle about zero. Tracing on the diagonal works as for (8).

The contribution before any subtraction has numerator
$R_j(z)=\prod_{i<j}H(f^i(z))$ over $w-f^j(z)$. At each repelling fixed point $y$ of $f^n$ the diagonal residue comes only from this term, giving $2^{mn}/(L_y^m(1-L_y))$ by telescoping. At infinity $R_j(z)\sim z^{2^j-1}$. Each subtraction term on the diagonal has form $R_j(z)p_{n-1-j,l}(z)/f^j(z)^l=O(1/z^2)$. Thus the diagonal is $-1/z+O(1/z^2)$ at infinity. Taking minus the sum of the residues outside $U$ gives
$$
 \boxed{\displaystyle
   \operatorname{Tr} A_m^n=
                     \sum_{y\ {\rm repelling}}
                     \frac{2^{mn}}{L_y^m(L_y-1)}
                          -\mathbf1_M .}                            \tag{12}
$$
Taking the Fredholm logarithm near zero proves (6) again. This proof also applies at $m=0$. The [rational tests](check_order_trace.py) verify the eigenvectors, the operator summation and the two versions of the fixed point trace on finite examples.
