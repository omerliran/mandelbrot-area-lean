# Coefficients of the inverse derivative near multiples of a power of two

Informal mathematics, December 31, 2026. Write $P_0(c)=c$, $P_{n+1}(c)=P_n(c)^2+c$ and $d=2^n$. The exterior inverse of the Mandelbrot set is $\Psi$, with inverse $\Phi$. Throughout the note put
$$
      x=1/w,\qquad J(x)=\Psi(1/x),\qquad S(x)=\Psi'(1/x),
      \qquad A_H(x)=x\,H(J(x))/S(x)
$$
for a polynomial $H$. Allow finitely many negative Laurent indices. In the dynamical plane use $\psi_c(v)=v+\sum_{j\ge1}b_j(c)v^{-j}$, with $\psi_c(v^2)=\psi_c(v)^2+c$. For the formal calculations all we need is the germ at infinity.

Two sequences of polynomials occur in the result. Define them by
$$
 \sum_{q\ge0} R_q(c)z^q=
  \frac{z(\psi_c(1/z)-c)}{\psi_c'(1/z)},\qquad
 \sum_{q\ge0} U_q(c)z^q=
  \frac{2z(\partial_c\psi_c(1/z)-1)}{\psi_c'(1/z)} .
$$
Here the prime differentiates the dynamical variable. The first few pairs are $(1,0),(-c,-2),(-c,-1),(c^2/2,c)$.

**Exact central coefficient.** If $q\ge1$, $d\ge2q+8$ and $\deg H\le d/2-q-2$, then
$$
 \boxed{\displaystyle
 [x^{qd}]A_H=[x^0]A_{H R_q}
                 -\frac1d [x^0](H U_q)(J).}                         \tag{1}
$$
In particular the high coefficient on the left is exactly affine in $1/d$ from a specified depth on. Two such depths recover the full list of holomorphic moments through a prescribed order by a triangular calculation in §2. The contributions from the two polynomial sequences play different roles here.

**Surrounding coefficients.** For fixed $q\ge1$, $H$ and $k\in\mathbb Z$,
$$
    [x^{qd+k}]A_H\longrightarrow[x^k]A_{H R_q}.                    \tag{2}
$$
When $H(-2)=0$ there is convergence over **all** offsets together,
$$
 \boxed{\displaystyle
     \sum_{k\in\mathbb Z}
      \frac{\big|[x^{qd+k}]A_H-[x^k]A_{H R_q}\big|^2}{1+|k|}
                      \longrightarrow0 .}                          \tag{3}
$$
For example take $A=A_{c+2}$. Then
$$
   [x^d]A=-1+3/d\quad(d\ge4),\qquad
   \sum_{i=1}^d\frac{|[x^{d-i}]A+\mathbf1_{i=1}|^2}{i}\to0.
$$
The first identity follows from (1) for large $d$ and directly for $d=4,8$. At $d=2$ the coefficient is $1/4$. In (3) with $H=1$ the analogous sum would be infinite, by the pole contribution in [InverseMean (7)](InverseMean.md). Indeed $R_q(-2)=2$ for $q\ge1$ by the Chebyshev formula, while the leading pole on the translated side has only its original weight.

The proofs of (2) and (3) involve no area value. The argument uses a reciprocal divided difference of $\Psi$ as an operator on the circle. Localization gives a summable bound on groups of coefficients that include the transition between the two sides of (2). Section 8 gives a separate proof of (2) which also allows other angular tests. We use the geometry at harmonic-almost every parameter. A proof of local connectivity everywhere is unnecessary.

## 1. An exact Laurent calculation

Let $F_j$ and $F_j^c$ denote the parameter and dynamical Faber polynomials. For example $F_j$ is the polynomial part of $\Phi^j$. Use dynamical Grunsky coefficients given by
$$
 F_a^c(\psi_c(v))=v^a+a\sum_{j\ge1}\gamma_{aj}(c)v^{-j}.
$$
The coefficient of $v^{-a}u^{-j}$ in
$-\log((\psi_c(v)-\psi_c(u))/(v-u))$ is $\gamma_{aj}$. Hence
$\gamma_{a1}=\gamma_{1a}=b_a$. The equation for $\psi_c$ and the leading square root at infinity give $b_{2j}=0$, $b_1=-c/2$ and $\deg b_j\le(j+1)/2$ recursively. The log expansion then gives $\deg\gamma_{aj}\le(a+j)/2$.

The orbit relation $P_n(\Psi(w))=\psi_{\Psi(w)}(w^d)$ holds at infinity by the definition of the parameter chart. In particular, for $1\le a\le q$ and $d\ge2q+8$,
$$
          F_{ad}(c)=F_a^c(P_n(c)).
$$
Indeed the correction terms $\gamma_{aj}(c)\Phi(c)^{-dj}$ have negative degree. Put $G=\Phi'/\Phi$, $T_p=\Phi^{pd}G^2$. Differentiating the full Laurent identity gives
$$
 \frac{F_{ad}'}{ad}=
   \Phi^{ad}G+
   \sum_{j\ge1}\left(-j\gamma_{aj}G+
                     \frac{\gamma_{aj}'}{d}\right)\Phi^{-dj}.
                                                                     \tag{4}
$$
Primes on the coefficients now denote differentiation in $c$.

Write $X\equiv_l Y$ if $X-Y$ is a polynomial plus $O(c^{-l})$. In particular $\Phi^{pd}G\equiv_{d-p}0$ for $1\le p\le q$. For $q=a+1\ge2$, multiply (4) for $a$ and $1$. Since the product of the left sides is a polynomial, we obtain
$$
 T_q\equiv_{d-q}
    \sum_{j=1}^{q-1} j b_j T_{q-1-j}
            +b_{q-1}T_0-\frac{2b_{q-1}'}d\,G .                     \tag{5}
$$
For clarity, the terms with both factors from the sums have order at most $c^{-2d+q}$. Those with one factor from a sum and a negative remaining power of $\Phi^d$ are $O(c^{-d+q})$ by the degree bound. The terms $b_j'\Phi^{pd}G$ with $p=q-1-j>0$ can be discarded since $p+\deg b_j'\le q$. At $p=0$ both copies of the derivative term remain.

At $q=1$ use the same multiplication for the pair of degrees $d/2,d/2$. This gives $T_1\equiv_{d/2-1}-cG^2+2G/d$. The sharper error compared with (5) follows already from the odd indices of $\gamma_{1j}$, since the next terms have power at most $\Phi^{-d}$. Induction in (5) gives
$$
         T_q\equiv_{d/2-q} R_qG^2-U_qG/d.                            \tag{6}
$$
Indeed the inductions for $R_q$ and $U_q$ have the common term $\sum_{j=1}^{q-1}j b_j V_{q-1-j}$, with respective additions $b_{q-1}$ and $2b_{q-1}'$. Multiplying by $b_j$ loses at most $(j+1)/2$ in the error exponent, which fits within $j+1$. The generating series in the introduction follow on summing since $\psi_c'(1/z)=1-\sum j b_j z^{j+1}$.

Multiply (6) by $H$ and take the coefficient of $c^{-1}$. The error contributes zero. Under $c=\Psi(w)$, $G(c)\,dc=dw/w$, so the result is precisely (1).

## 2. The information in the two depths

Let $\mu$ be harmonic probability on $M$ from infinity. Then $[x^0]B(J)=\int B\,d\mu$ for any polynomial $B$. With $H=1$, put $t_m=[x^m]S^{-1}$. Equation (1) yields
$$
       2d(t_{2qd-1}-t_{qd-1})=\int U_q(c)\,d\mu(c).                 \tag{7}
$$
For every $j\ge0$, $U_{2j+1}$ has degree $j$ with leading coefficient $-2(-1)^j\binom{1/2}{j}$. Indeed $\psi_c$ is odd, so the odd part of the series for $U$ is $-2z/\psi_c'(1/z)$. Now
$$
 \frac1{\psi_c'(1/z)}=\frac{z\psi_c(1/z)}{\psi_c'(1/z^2)},\qquad
       (z\psi_c(1/z))^2=z^2\psi_c(1/z^2)-cz^2 .
$$
At frequency $2j$ a term of degree $j$ can only come from the square root of $1-cz^2$, by the degree bounds above. Thus (7) determines all the holomorphic moments $m_j=\int c^j\,d\mu(c)$ up to any desired index from a finite set of $t_m$. Also $R_{2j+1}=cU_{2j+1}/2$ and $R_{2q}=R_q$, the latter by the two displayed equations.

Here is how this reaches the area. Outside a large circle
$$
 \Phi(c)=c\exp\left(-\sum_{j\ge1}\frac{m_j}{j c^j}\right),
 \qquad [w^{-r}]\Psi(w)=-\frac{[c^{-1}]\Phi(c)^r}{r}
                                \quad(r\ge1).
$$
These follow by the equilibrium potential and change of variable in a residue. Consequently for any $N\ge1$ use $q=1,3,\ldots,2N+3$ and one power of two $d\ge4N+14$ in (7). With just these data the finite expression
$$
   1-\sum_{r=1}^N\frac1r
        \left([y^{r+1}]
             \exp\left(-r\sum_{j=1}^{N+1}m_j y^j/j\right)\right)^2
                                                                     \tag{8}
$$
is the usual area upper sum, decreasing to $|M|/\pi$.
This identifies what the arithmetic cancellation in (1) buys. It separates the two terms exactly, including the one suppressed by $1/d$. The limiting values alone in (2) lose that term. Substitution in (8) retains the original unsummed Dirichlet energy. A finite evaluation of that energy is still missing.

### 2.1. A single odd multiplier also suffices

If we vary the polynomial amplitude instead, take just $q=3$. Define
$$
    L_{j,d}=2d\big([x^{6d}]A_{F_j}-[x^{3d}]A_{F_j}\big)
                      \quad (1\le j\le d/2-5,\ d\ge16).
$$
Since $U_3(c)=c$, (1) gives
$$
   L_{j,d}=[x^0]J F_j(J)=(j+1)[w^{-j}]\Psi(w).
$$
Indeed $F_j(\Psi(w))$ has only one nonnegative mode, $w^j$. Its coefficient at $w^{-1}$ is $j[w^{-j}]\Psi(w)$ by symmetry of the parameter Grunsky coefficients. Thus we have the single limit
$$
 \frac{|M|}{\pi}=\lim_{\substack{d=2^n\\ n\to\infty}}
           \left(1-\sum_{j=1}^{d/2-5}\frac{j}{(j+1)^2}L_{j,d}^2\right).
$$
Every included summand is already exact at that depth. No exchange of a pointwise coefficient limit with a growing sum is used. In particular taking only the limiting central coefficients before forming the difference would discard the entire contribution.

### 2.2. A complete recurrence using only the multiplier one

There is a sharper range when $q=1$. In this range a single extra term matters. For $d=2^n\ge2$ and $0\le l\le d-1$,
$$
 \boxed{\displaystyle
     [x^d] A_{c^l}
         =-[x^0]A_{c^{l+1}}+\frac2d[x^0]J^l
                            -(1-1/d)^2\mathbf1_{l=d-1}.}             \tag{8b}
$$
This law and the normalization $\Psi(w)=w-1/2+O(1/w)$ uniquely force every coefficient of the actual parameter map.

For the proof take $s=d/2$. The inverse recursion gives $b_3(c)=-c^2/8-c/4$. Write $E_j=-j b_j G+b_j'/s$, so
$$
       P_{n-1}'/s=G\Phi^s+E_1\Phi^{-s}+E_3\Phi^{-3s}+\cdots.
$$
The square has initial terms $\Phi^d G^2+cG^2-2G/d$. The next term is
$$
      (E_1^2+2G E_3)\Phi^{-d}
                   = (1-1/d)^2 c^{-d}+O(c^{-d-1}).
$$
Indeed $E_1=cG/2-1/(2s)$, and $2G E_3=3/4-1/(2s)+O(c^{-1})$. All remaining terms are $O(c^{-d-1})$. For example the term with $E_5$ and the leading factor has order at most $c^{1-2d}$, as does the product with $E_1 E_3$, and the degree bound on $b_j$ covers the rest. Take the residue after multiplication by $c^l$. The polynomial square contributes zero, proving (8b).

To verify uniqueness put $V=xJ=1+\sum_{j\ge0}\beta_j x^{j+1}$, with $\beta_0=-1/2$. Then $S=V-xV'$. The left side is $[x^{d+l-1}]V^l/S$. The last unknown, $\beta_{d+l-2}$, occurs linearly with coefficient $d+2l-2$. The right side involves only $\beta_j$ with $j\le l-1$. Except for the tautology $d=2,l=0$ the coefficient is positive. The ranges $d-2\le j\le2d-3$ partition the nonnegative indices. This proves uniqueness even among formal Laurent series.

For example the comparison series of [OddSamples §§2–3](OddSamples.md) preserve the scalar samples at every positive multiple of four while changing the area expression. They already fail (8b) at $d=4$ with amplitude $c+2$, by linearity. Their $\beta_3$ is $13/128$ in place of $15/128$, with earlier terms unchanged. The left side changes by $4(-2/128)=-1/16$, from $-1/4$ to $-5/16$, while the right side stays fixed. Thus the coupled recurrence rules out the entire comparison family. Its uniqueness is a statement about which coefficients to sum. It does not evaluate the sum.

## 3. A reciprocal divided difference on the circle

For the rest of the proof put
$$
   D(x,y)=\frac{x^{-1}-y^{-1}}{J(x)-J(y)}.
$$
This is holomorphic on the bidisk after taking removable values. Its matrix of Taylor coefficients is a contraction on $\ell^2$. To see this, use the classical Grunsky inequality for $\Psi$ in the form $\|C\|\le1$ with
$$
                \log D(x,y)=\sum_{m,n\ge1}C_{mn}
                                     \frac{x^m y^n}{\sqrt{mn}}.
$$
On two copies of the disk take the block kernel with diagonal kernels $-\log(1-x\bar y)$, and cross kernel $\log D(x,\bar y)$ and its adjoint. Its positivity follows by testing the block matrix with diagonal $I$ and cross term $C$ on the evaluation vectors $(x^m/\sqrt m)_{m\ge1}$. Take the entrywise exponential on finite samples. Positivity is preserved by the Schur product theorem. Now the diagonal kernel is $1/(1-x\bar y)$ and the cross kernel is $D(x,\bar y)$. Fourier integration on circles of radius $r<1$ and division by the corresponding powers of $r$ give the positive coefficient block matrix. This proves the contraction.

Use normalized circle measure $d\sigma$. The kernel $K(x,y)$ in the angular convention sends the monomial $y^{-b}$ to the column $\sum_a K_{ab}x^a$. Thus $D$ defines a bounded operator on the full circle with indices extended by zero. It is the strong limit of its radial regularizations, by diagonal contractions. Write
$$
                   E(x,y)=H(J(x))D(x,y).
$$
Multiplication by $H(J)$ on the circle is bounded, with radial convergence strong on $L^2$, since $\Psi$ is bounded on a fixed inner collar.


### 3.1. Localization

Let $I$ be an arc of angular length $\le C_0 h$, $0<h<1/4$, centered at $e^{-i\theta}$. Put $p=1-h$, $w_0=e^{i\theta}/p$. We have
$$
 \|\mathbf1_I D\mathbf1_I\|_{2\to2}\lesssim h/|\Psi'(w_0)|,
 \qquad
 \|\mathbf1_I E\mathbf1_I\|_{2\to2}
   \lesssim h^2+h\frac{|\Psi(w_0)+2|}{|\Psi'(w_0)|}
                        \quad\text{if }H(-2)=0 .                    \tag{9}
$$
Constants may depend on $C_0,H,\Psi$. First take the exterior map analytic and injective up to the circle. Use
$$
 \tau(z)=e^{i\theta}\frac{z+p}{pz+1},\qquad
 B=e^{i\theta}(p^2-1)/p^2,\qquad
 V(z)=\frac{B\Psi'(w_0)}{\Psi(\tau(z))-\Psi(w_0)} .
$$
Thus $\tau(z)=w_0+B/z+O(z^{-2})$ at infinity and $V$ is normalized univalent, with a removable zero at the pole of $\tau$. For $w=\tau(z),v=\tau(t)$ the exact change of kernel is
$$
 D(1/w,1/v)=
 -\frac{B\Psi'(w_0)e^{i\theta}(1-p^2)}
 {(pz+1)(pt+1)(\Psi(w)-\Psi(w_0))(\Psi(v)-\Psi(w_0))}
                          D_V(1/z,1/t).
$$
Here $D_V$ uses $V$ in place of $\Psi$. The change on the two $L^2$ circles introduces the factors $|\tau'(z)\tau'(t)|^{1/2}$. The resulting separable multiplier has modulus
$$
  |B\Psi'(w_0)|\frac{|\tau'(z)|}{|\Psi(w)-\Psi(w_0)|}
                 \frac{|\tau'(t)|}{|\Psi(v)-\Psi(w_0)|}.
$$
On the preimage of $I$ under the reflected circle parametrization,
$|\tau'(z)|=|1-p e^{-i\theta}w|^2/(1-p^2)\lesssim h$. Koebe quarter at $w_0$ gives $|\Psi(w)-\Psi(w_0)|\gtrsim h|\Psi'(w_0)|$. The same estimates hold in the other variable. Apply the contraction for $D_V$, and for the second bound use also
$$
   |H(\Psi(w))|\lesssim|\Psi(w)-\Psi(w_0)|+|\Psi(w_0)+2|.
$$
This proves (9). In general apply the proof to $\Psi(\rho w)/\rho$ and let $\rho\downarrow1$. The associated kernel has coefficients $D_{ab}\rho^{-a-b}$, so the strong convergence noted above applies.

## 4. Decay of matrix entries and a summable bound

Use a smooth cutoff $\chi_h(x,y)$ in the difference of the angles, supported at distance $\lesssim h$. We use either a cutoff equal to one through distance $h$, zero beyond $2h$, or the difference of two neighboring such cutoffs on the dyadic scales. Put
$$
        B_h^2=h^3+h\int_{\mathbb T}
        \left|\frac{\Psi(\xi/(1-h))+2}{\Psi'(\xi/(1-h))}\right|^2
                   d\sigma(\xi).
$$
For $H(-2)=0$ every row and every column of the full angular Fourier matrix of $\chi_h E$ has squared norm at most $C h B_h^2$. For an annular cutoff the corresponding bound for $\chi_h E/(x-y)$ is $C B_h^2/h$.

Indeed a smooth scaled difference cutoff has Fourier coefficients bounded by $C h(1+h|k|)^{-2}$. It acts on kernels by a uniformly absolutely summable combination of unitary multipliers on either side. Division by $x-y$ on an annulus costs an additional factor $C/h$ by the same estimate after removing one unit factor. Partition the output into arcs of size comparable to $h$. On each arc the input only uses a bounded enlargement, where a unit monomial has norm $O(\sqrt h)$.
Apply (9) and sum the squares over the output arcs. At radius $1/(1-h)$, Koebe distortion on a bounded chain of disks gives comparable derivatives and oscillation of $\Psi$ bounded by $C h|\Psi'(w_0)|$ on each enlarged arc. This bounds the sum of squares of the second right side of (9) by $C B_h^2$. The same proof exchanges the input and output. For a fixed outer portion the norm bound for $E$ suffices.

### 4.1. Summability specific to the parameter map

For dyadic $h$ tending to zero,
$$
           B_h^2\lesssim(\log(1/h))^{-3/2}.                         \tag{10}
$$
We spell out where the weight is used. Put $t=-\log(1-h)$. In [InverseMean §3, (17)](InverseMean.md) take a dyadic angular shell at distance comparable to $r$ from the negative real ray, from $t^{2/3}$ to a small constant. On it $|\Psi+2|\lesssim r^2$ by the uniform tip expansion. The contribution of this shell to $B_h^2$ is bounded by
$$
            C(t r^3+r^6\exp(-b r^4\log(1/t)))
$$
with $b>0$. Sum below and above $(\log(1/t))^{-1/4}$ separately to get (10). On the central arc the squared numerator is $O(t^{8/3})$ and the normalized inverse-square integral is bounded by [InverseMean (7)](InverseMean.md). The remaining outer arc has a power saving by the proof following (17) there. This also proves
$$
          \sum_{j\ge0}\frac{|[x^j]A_H|^2}{1+j}<\infty
                                      \qquad(H(-2)=0)              \tag{11}
$$
by integration on the disk after the finite principal part is removed. Indeed $H(J)/(J+2)$ stays bounded on the outer collar. One can integrate the same bound over all small positive $h$.

### 4.2. Fixed entries

For arbitrary $H$, the first inequality of (9) and the inverse-square mean give a bound $C h$ for the squared norm of each column of the near-diagonal cutoff $\chi_h E$, since
$$
 h^3\sum_I |\Psi'(w_I)|^{-2}
    \lesssim h^2\int_{\mathbb T} |\Psi'(\xi/(1-h))|^{-2}d\sigma
    \lesssim h
$$
where $w_I$ is the point $w_0$ attached to arc $I$. In fact
$$
                   E_{mn}\to0\quad\text{as }\max(m,n)\to\infty.    \tag{12}
$$
To check this for the remainder at any fixed $h$, take a compact set of angles of measure at least $1-\epsilon$ where radial convergence is uniform and the limiting map is continuous and injective. This is possible by [Zakeri, Theorem 1(iii)](https://zakerimath.com/papers/mbiacc_new.pdf#page=1) and Egorov's theorem. On the product of these sets the two images are uniformly separated away from the diagonal. Thus the restriction of $(1-\chi_h)E$ to this product is Hilbert–Schmidt. For justification use radial regularization first, converging in $L^2$ of the product after cutoff, while the operators converge strongly. Every entry of the restricted matrix tends to zero at infinity. The cost of discarding the complement is at most $C\sqrt\epsilon$ in each entry, by the uniform operator bound and the modulus of the two monomials. Send $\epsilon$ and then $h$ to zero.

## 5. A sum along short diagonals

For $i\ge1$ and any kernel $K$ put
$$
       H_i^{m,n}(K)=[x^my^n]\; xy\,\frac{x^i-y^i}{x-y}K(x,y).
$$
For $H(-2)=0$ we claim
$$
          \sum_{i\ge1}\frac{|H_i^{m,n}(E)|^2}{i}\to0
                       \qquad(\min(m,n)\to\infty).                  \tag{13}
$$
For dyadic $I$ and an annulus at scale $h$, the two estimates in §4 give
$$
 \left(\sum_{I\le i<2I}\frac{|H_i^{m,n}(\chi_h E)|^2}{i}\right)^{1/2}
              \lesssim\min\{\sqrt{Ih},1/\sqrt{Ih}\}\,B_h.           \tag{14}
$$
For the first bound, expand the divided difference as a sum of $i$ terms, and cancel the denominator by Cauchy–Schwarz. As $i$ varies each matrix entry occurs at most once, on at most $2I$ distinct rows in total. Use the row bounds. For the second bound keep $x^i-y^i$ as a difference. Only a single row and a single column of the divided kernel are needed. The fixed outer portion satisfies the same estimate at scale one.

Use a partition into the dyadic annuli and the fixed outer portion. There is no contribution left supported on the diagonal, because for each fixed $i$ the entry of the near-diagonal remainder tends to zero by the column bound. The block bounds in (14) sum by convolution with $2^{-|j|/2}$ in the logarithmic indices. By (10) the squared norm in each block is bounded by $C(\log(2I))^{-3/2}$ independently of $m,n$. The bound is summable over dyadic $I$. Now each fixed term tends to zero by (12), proving (13).

## 6. Two Faber derivatives

Take positive indices $m,n$. Let $Q$ be any polynomial primitive of
$$
              Q'(c)=H(c)\frac{F_m'(c)F_n'(c)}{mn}.
$$
We claim, whenever $H(-2)=0$,
$$
      \sum_{k\ne0}\frac1{|k|}\left|[w^{-1-k}]Q'(\Psi(w))\Psi'(w)\right|^2
         \longrightarrow0\qquad(\min(m,n)\to\infty).               \tag{15}
$$
The coefficient at $k=0$ vanishes identically by the existence of the primitive. For each fixed $k$ the coefficient itself tends to zero for arbitrary $H$.

Use circles $1<|w|<|v|$, with every contour integral divided by $2\pi i$. The coefficient is exactly
$$
 \oint\!\oint
   \frac{w^k-v^k}{\Psi(v)-\Psi(w)}
       H(\Psi(w))\frac{(F_m\circ\Psi)'(w)}m
                  \frac{(F_n\circ\Psi)'(v)}n\,dw\,dv .             \tag{16}
$$
The first term uses Cauchy's formula on the outer circle, and the subtracted term vanishes by integrating the polynomial $H(c)F_m'(c)$ against $dc/(\Psi(v)-c)$ on the inner one. On retaining only the leading derivatives $w^{m-1},v^{n-1}$ the result is
$$
          -[x^m y^n]\frac{x^{-k}-y^{-k}}{x^{-1}-y^{-1}}E(x,y).
$$
For fixed $k$ the quotient is a finite Laurent polynomial, so this tends to zero by (12). From the parameter Grunsky expansion,
$$
      \frac{(F_m\circ\Psi)'(w)}m
           =w^{m-1}-\sum_{l\ge1}\sqrt{l/m}\,C_{ml}w^{-l-1}.
$$
Only finitely many $l$ can affect a fixed $k$ since the kernel has bounded pole orders. Those contributions tend to zero by boundedness, including the terms with a correction in both derivatives.

For $k=-i$ with $i\ge1$ the leading expression is $H_i^{m,n}(E)$. There are no negative $y$ indices to select a derivative correction in $v$. For the $w$ correction only $l<\deg H$ can occur, and only the terms $x^a y^{i+1-a}$ with $1\le a\le\deg H-l$ in the divided difference. At each fixed $l,a$ the sequence in $i$ samples distinct entries of one row of $E$, with bounded square sum. The factor $\sqrt{l/m}$ tends to zero. Thus (13) gives (15) for $k<0$.
 The opposite sum is no larger, since by Green's formula the difference of the two sums on the circle $|w|=r>1$, with weights $r^{-2k}$ inserted, is
$$
        \int_{\{c:\,\log^+|\Phi(c)|\le\log r\}} |Q'(c)|^2\,dm(c),
        \qquad dm=dA/\pi
$$
with the Green function extended by zero on $M$. Take $r\downarrow1$. This also proves that the integral over $M$ tends to zero when $H(-2)=0$.

## 7. From Faber derivatives to the moving coefficients

Apply (15) and (16) to $m=ad$, $n=d$, where $a=q-1\ge1$ is fixed. By (4), with $c=\Psi(w)$,
$$
  \frac{(F_{ad}\circ\Psi)'(w)}{ad}
     =w^{ad-1}-\sum_{j\ge1}j\gamma_{aj}(c) w^{-dj-1}
                +\frac{\Psi'(w)}{d}\sum_{j\ge1}\gamma_{aj}'(c)w^{-dj}.
$$
To calculate $Q'(\Psi(w))\Psi'(w)$ multiply this and its $a=1$ counterpart by $H(\Psi(w))/\Psi'(w)$. For the coefficients of $w^{-1-k}$ with $k\le d/2$, the result without the parameter derivatives is
$$
 [x^{qd+k}]A_H
       -\sum_{j=1}^{q-1}j[x^{(q-1-j)d+k}]A_{H b_j}
       -[x^k]A_{H b_{q-1}} .                                      \tag{17}
$$
All omitted high $j$ and double corrections lie beyond this range for large $d$, by the degree estimate of §1. The remaining derivative terms have the form $1/d$ times shifted coefficients of finitely many fixed polynomials in $\Psi$, since $\Psi'$ cancels. They tend to zero in unweighted square sum by Parseval.

It follows that (17) tends to zero for each fixed $k$, and in the norm of (3) when $H(-2)=0$. For the latter, to include $k>d/2$ use (11) on each term with shift $pd$, since $(1+pd+k)/(1+k)\le1+2p$. For $q=2$ only zero shifts are needed on the right, and $2b_1=R_2=-c$. This gives $q=1$ as well by replacing $d$ with $d/2$. Induction gives exactly (2) and (3), using the recurrence for $R_q$ after (6).

A concrete instance of (16) with $H(c)=c+2$ has no corrections in the two derivative factors for any $i\ge1$,
$$
 H_i^{d,d}(E)=[x^{2d-i}] A+(1-1/d)\mathbf1_{i=1}.                  \tag{18}
$$
Indeed $P_n=F_d$ and at infinity
$$
 \frac{(\Psi+2)P_n'(\Psi)^2\Psi'}{d^2}
       =w^{2d-1}A+x\Psi A-(x\Psi+2x)/d+O(w^{1-2d}).
$$
This displays both the isolated coefficient and the contribution that cancels it. The norm in (3) controls one whole translated sequence at a time. Its constants depend on $q$ and $H$.

## 8. A geometric proof for individual offsets

Here is a separate way to see the cancellation for the critical orbit. For $d=2^n$ and the equipotential $\Gamma_d$ at height $1/d$, we have
$$
 \sup_{\operatorname{Lip}(h)\le1}
 \left|\frac1{2\pi i}\int_{\Gamma_d}
      h(\Phi(c))\,H(c)\left(\frac{P_n'(c)}{d}\right)^2 dc\right|\to0 .
                                                                     \tag{19}
$$
One may take any fixed polynomial $H$. The functions $h$ are defined on $|w|=e^{1/d}$, with the Euclidean metric. Constants have no effect.

For $p\in\Gamma_d$ put
$$
       L_d(p)=\sup_{p'\in\Gamma_d,\ p'\ne p}
               \frac{|\Phi(p)-\Phi(p')|}{|p-p'|}.
$$
For $|w|=e^{1/d}$ the vector $e(w)=(w^{-j}/\sqrt j)_{j\ge1}$ has squared norm $l=-\log(1-e^{-2/d})$. The Grunsky contraction gives $L_d\le e^l=O(d)$. In fact for harmonic-almost every $\xi$,
$$
             p_d\to\xi,\quad p_d\in\Gamma_d
                     \quad\Longrightarrow\quad L_d(p_d)=o(d).
                                                                     \tag{20}
$$
Take $\xi$ having the unique impression property of [Zakeri, Theorem 1(iii)](https://zakerimath.com/papers/mbiacc_new.pdf#page=1) with angle $u\in\mathbb T$, also satisfying the derivative estimate [ExteriorTrace (3)](ExteriorTrace.md) at that angle. These are full-measure properties. If (20) fails along a subsequence, take $w_d=\Phi(p_d)$ and $v_d$ witnessing a quotient at least $b d$ for some $b>0$. Then $\Psi(v_d)\to\xi$ as well, so $w_d,v_d\to u$ by the impression property. Since
$$
  \Re(e(v_d)^t C e(w_d))=\log|D(1/w_d,1/v_d)|\ge l-O(1),
$$
we have $\|C e(w_d)-\overline{e(v_d)}\|^2=O(1)$. The $m$th coordinate of $C e(w_d)$ is $(F_m(p_d)-w_d^m)/\sqrt m$. Fatou's lemma gives
$$
                  \sum_{m\ge1}|F_m(\xi)-2u^m|^2/m<\infty .
$$
By the Faber generating identity and Cauchy–Schwarz, at $z=e^t u$ as $t\downarrow0$ this implies
$$
       -\log\frac{\Psi(z)-\xi}{z}
       =\sum_{m\ge1}\frac{F_m(\xi)}{m z^m}
       =-2\log(1-u/z)+O(\sqrt{\log(1/t)}).
$$
It would follow that $|\Psi(z)-\xi|=t^{2+o(1)}$, contradicting the lower distance bound $t^{1+\epsilon}/4$ from ExteriorTrace for $\epsilon<1$.

### 8.1. Which measures need (20)?

In fact in (19) we can replace the square by $B_d'(c)C_d'(c)/d^2$ for any polynomials of degrees at most $Ld$ bounded by a fixed $B$ on $M$. Write $g$ for the Green function, put $\Omega_d=\{g<1/d\}$ and consider
$$
          \nu_d=\mathbf1_{\Omega_d}|B_d'|^2\,dm/d.
$$
Every weak limit is dominated by a constant times $\mu$. Here are details to ensure that no uniform boundary regularity has entered this claim. By the exterior maximum principle $|B_d|\le B e^{Ldg}$. Take $K>1+B e^L$ and let $W(v)$ be the log potential of uniform probability on $|v|\le K$, minus its value at zero. This equals $|v|^2/(2K^2)$ on the disk and $\log(|v|/K)+1/2$ outside. Thus
$$
    0\le V_d=W(B_d)/d\le Lg+O(1/d),\qquad
    \nu_d\le K^2\Delta V_d/(2\pi).
$$
The Laplacians have uniformly bounded mass by the degrees. On a subsequence use local $L^1$ compactness of subharmonic functions to get $V_d\to V$ with $0\le V\le Lg$. The limit of $\nu_d$ is supported on $M$.

To see $\mathbf1_M\Delta V\le L\Delta g$, smooth $U=Lg-V\ge0$ by a nonnegative disk mollifier of radius $\delta$. For $r>0$ and smooth compactly supported $\varphi\ge0$, applying the Laplacian to $r(1-e^{-U_\delta/r})$ gives
$$
 \int \varphi e^{-U_\delta/r}\Delta U_\delta\,dA
                        \ \ge -r\int|\Delta\varphi|\,dA .
$$
Bound the positive term from $L\Delta g$ by dropping the exponential and retain only the mollified restriction of $\Delta V$ to $M$ in the subtracted term. On its support $U_\delta\to0$ uniformly by $U\le Lg$ and continuity of $g$. Let $\delta\to0$ and then $r\to0$. This proves the desired inequality, as $\Delta g=2\pi\mu$.

### 8.2. Extending the angular test

Extend $h\circ\Phi$ from $\Gamma_d$ into $\Omega_d$ by a Lipschitz function $f$ satisfying
$$
                  |\nabla f(z)|\le C L_d(p)
$$
for a nearest boundary point $p$ to $z$. For example take Whitney squares in the open set, choosing a nearest boundary value at the center of each, and interpolate by a smooth partition of unity with bounded overlap and derivative bounded by a constant divided by the square side. For all active squares the chosen points are within $C\operatorname{dist}(z,\Gamma_d)$ of $p$, so subtract the common value at $p$ before differentiating. This proves the bound and the usual global Lipschitz estimate by comparing with boundary values on any segment that meets the boundary.

At every good $\xi$ of (20), for every $z_d\in\Omega_d$ tending to $\xi$, the nearest points tend to $\xi$ by radial landing, so $|\nabla f(z_d)|/d\to0$ uniformly over the tests. This ratio is bounded. It follows that its integral against $\nu_d$ tends to zero. Indeed at any positive threshold each good point has a neighborhood avoiding the upper level set eventually, by the sequential property. For a subsequential weak limit cover a compact set of arbitrarily large measure by finitely many such neighborhoods and apply the closed-set bound to the complement. The same holds with $C_d$. Apply Stokes to $f H B_d'C_d'/d^2$ and use $2|B_d'C_d'|\le |B_d'|^2+|C_d'|^2$ to conclude (19) in this generality.

For fixed $a$, $F_{ad}(c)=F_a^c(P_n(c))$ is uniformly bounded on $M$ by the critical orbit bound and the fixed polynomial. Thus (19) with $h(w)=w^k$, scaled by its bounded Lipschitz constant if necessary, proves the fixed-offset cancellation needed for (17) independently. It does not give the full weighted sum (3).

## 9. Checks and remaining question

The [exact check](check_moving_coefficients.py) uses the dynamical square root to compute $R_q,U_q$, and formal reversion of a finite critical orbit at infinity to compute $S$ and $J$. It verifies (1) for $d=16,32,64$, $1\le q\le12$ under the depth restriction and every monomial $H$ of the stated degrees. It also reconstructs the first six moments from (7) and verifies the fixed-multiplier identity in §2.1 and the full recurrence (8b) through $d=64$. It checks (18) by a separate bivariate expansion through $d=32$. These are checks of the algebra. The analytic convergence statements here are informal proofs.

The exact calculation gives two-depth data for each finite part of (8). The full weighted calculation goes in a different direction, controlling all offsets at fixed multiplier $q$. Neither gives a summation of (8) over its unbounded index. That is the step required to turn this into a closed form.
