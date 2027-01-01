# A complementary determinant for the Laplace area

Informal calculation, 1 January 2027. This is a companion to [the positive variance formula](DirichletVariance.md). Here $dm=dA/\pi$. Begin with any monic complex polynomial $P$ of degree $d\ge2$ with simple roots. For $1\le i,j\le d-1$ let
$$
      H_s(P)_{ij}=\int_{\mathbb C} c^{i-1}\bar c^{j-1}
                                           |P(c)|^{-2s} dm(c).
$$
Use ordinary integrals when they converge and meromorphic continuation otherwise. For the entire matrix the strip of convergence is $1-1/d<\Re s<1$. We use $\gamma(q)=\Gamma(q)/\Gamma(1-q)$ and $\Delta=\prod_{i<j}(a_i-a_j)$ for the roots $a_i$. Then
$$
 \boxed{\displaystyle
       \det H_s(P)=\frac{\gamma(1-s)^d}{\gamma(d(1-s))}
                                          |\Delta|^{2-4s}.}           \tag{1}
$$
There is an inverse identity giving the first moment as a complementary determinant. Write $H^{[r]}$ for the leading principal matrix of size $r$, with determinant one at size zero. Then
$$
 \boxed{\displaystyle
          (H_s)_{11}=-\frac{\det H_{1-s}^{[d-2]}}
                              {(1-ds)^2 \det H_{1-s}}.}               \tag{2}
$$
The full denominator has been evaluated in (1). In (2) a pole of the right side is interpreted by the resulting meromorphic identity. We give direct proofs, including the signs, without requiring general results on the [periods of punctured spheres](https://arxiv.org/abs/math/0507534) or [single-valued integration](https://arxiv.org/abs/1810.07682). Equation (1) is a complex version of the Dixon–Anderson integral. See also [Neretin on complex beta integrals](https://link.springer.com/article/10.1007/s11139-023-00804-3).

The full determinant (1) overlaps the finite determinant already calculated in [RootMellin §4](RootMellin.md#4-the-finite-determinant-and-the-trace-it-misses). The complementary minors are central here. [RootMellin §6](RootMellin.md#6-even-knowing-the-trace-at-every-parameter-need-not-give-the-area) gives controls for inferring area from incomplete trace data.

For $P=P_n$ of degree $d=2^n$, take for instance $s=(\lfloor\sqrt d\rfloor+1/2)/d$ for $n\ge2$. By (4) of the positive variance formula the left side of (2) tends to $a=|M|/\pi$. In particular
$$
 \boxed{\displaystyle
 a=-\lim_{n\to\infty}\frac{\gamma(ds)}
      {(1-ds)^2 \gamma(s)^d}\,|\Delta|^{2-4s}
                           \det H_{1-s}^{[d-2]}.}                     \tag{3}
$$
The discriminant is available by rational operations, since $\Delta^2$ is a signed resultant for integer coefficients. The determinant of the smaller matrix in (3) remains to be evaluated. The use of a determinant one row smaller is important. It will keep precisely the information missing in (1).

## 1. The complete determinant

For real $s$ in the convergence strip expand two Vandermonde determinants to get
$$
 \det H_s=
   \frac1{(d-1)!}\int
      \prod_{\ell<k}|z_\ell-z_k|^2
      \prod_{\ell=1}^{d-1}|P(z_\ell)|^{-2s}\,
                              \prod_{\ell=1}^{d-1}dm(z_\ell).
$$
Set $Q(c)=\prod_{\ell=1}^{d-1}(c-z_\ell)$ and $v_i=Q(a_i)/P'(a_i)$. Then $\sum_i v_i=1$ by partial fractions and the top coefficient, and the $v_i$ with this sole constraint determine $Q$. The change of the $z_\ell$ to the $d-1$ lower coefficients of $Q$ has complex Jacobian up to sign equal to their Vandermonde. This follows by evaluating the differentiated polynomial at each $z_\ell$. The map is $(d-1)!$ to one off a null set.

The map from those coefficients to $v_1,\ldots,v_{d-1}$ has determinant of modulus $|\Delta|^{-1}$, by the Vandermonde on the first $d-1$ roots divided by $\prod_{i<d}|P'(a_i)|$. Finally $\prod_\ell |P(z_\ell)|=\prod_i |Q(a_i)|=|\Delta|^2\prod_i|v_i|$. This gives
$$
   \det H_s=|\Delta|^{2-4s}
           \int_{\sum v_i=1}\prod_{i=1}^d |v_i|^{-2s}
                                      \prod_{i=1}^{d-1}dm(v_i).
$$
The last integral is a repeated convolution. With $K_q(c)=|c|^{2q-2}$, we have
$$
             K_p*K_q=\frac{\gamma(p)\gamma(q)}{\gamma(p+q)}
                                            K_{p+q}
$$
for $p,q>0$, $p+q<1$, by the scalar [complex beta integral](GammaGrid.md). Apply this with $d$ equal parameters $1-s$ and evaluate at one. This proves (1).

For continuation it suffices to work below $\Re s=1$. Cut the exterior off at a large radius $R$ and expand
$$
      P(c)^{-s}=c^{-ds}\sum_{h\ge0} p_h(s)c^{-h}
$$
outside. Use the conjugate coefficients of $P$ with the same parameter $s$ for the other factor. Both expansions converge normally for $|c|\ge R$ locally uniformly in $s$, after the initial powers are removed. Angular integration for entry $(i,j)$ keeps only $i-h=j-k=l$. The radial term is $R^{2(l-ds)}/(ds-l)$. Subtraction of finitely many such terms provides meromorphic continuation. In particular there are no poles in $0<\Re s<1$ except possibly $ds=1,\ldots,d-1$, each simple for any entry.

## 2. A pairing at infinity

For the moment work in $0<\Re s<1$ with $ds\notin\mathbb Z$. Use the monomial column $f_i(c)=c^{i-1}$ and put
$$
      B_s(P)_{ij}=[c^{-1}]
        \left(\int f_i(c)P(c)^{-s}\,dc\right) f_j(c)P(c)^{s-1}.        \tag{4}
$$
The primitive is by termwise integration at infinity without a constant. The total exponents are integral. In particular $B_{ij}=0$ for $i+j<d$, and
$$
                       B_{i,d-i}=1/(i-ds).
$$
It follows that $B_s$ is invertible. There is another way to express it. With the common adapted polynomials
$$
                F_i(c)=[P(c)^{i/d}]_+,\qquad p_i(c)=F_i'(c)/i ,
$$
where $+$ keeps the polynomial part at infinity, the corresponding matrix $B_s$ is **exactly anti-diagonal** with the same indicated values. Indeed use the formal coordinate $w=P(c)^{1/d}$, where $p_i(c)\,dc=(w^{i-1}+O(w^{-2}))\,dw$. The residue in (4) is invariant under this substitution. No error term contributes since $1\le i,j<d$. Both changes of basis are unit triangular.

We claim in the original basis that
$$
 \boxed{\displaystyle
       H_s\,\widehat B_s^{-\mathsf T} H_{1-s}^{\mathsf T}=-B_s,\qquad
       \widehat B_s=B_s(\overline P),}                                \tag{5}
$$
where $\overline P$ means conjugating the coefficients and $-\mathsf T$ denotes the inverse transpose. It also holds in the adapted basis, transforming the two factors of each $H$ by the basis and its conjugate and both factors of $B$ by the basis.

Equivalently $H_s=-B_s H_{1-s}^{-\mathsf T}\widehat B_s^{\mathsf T}$. The first row of $B_s$ has just the last entry. This proves (2) by the cofactor rule, assuming (5). More generally the determinants of the first $r$ rows and columns satisfy
$$
       \det H_s^{[r]}=
          \frac{(-1)^r}{\prod_{i=1}^r (i-ds)^2}\,
               \frac{\det H_{1-s}^{[d-1-r]}}{\det H_{1-s}}
                          \qquad(0\le r\le d-1) .                     \tag{6}
$$
Indeed only the last $r$ columns of $B_s$ enter and their determinant is fixed by the anti-diagonal. Apply the complementary minor identity. All the determinants in (6) are unchanged on passing to the adapted basis.

## 3. Proof of the inverse identity

First take $P(c)=c^d-1$. Then $B_s$ is anti-diagonal and $H_s$ is diagonal by rotational symmetry. The substitution $z=c^d$ followed by the complex beta integral gives
$$
      (H_s)_{ii}
          =\frac1d\frac{\gamma(i/d)\gamma(1-s)}
                       {\gamma(i/d+1-s)}.
$$
Initially $i/d<\Re s<1$ suffices. Since $\gamma(1-t)=1/\gamma(t)$ and $\gamma(t+1)=-t^2\gamma(t)$, the product with the $(d-i)$th diagonal element of $H_{1-s}$ is $-1/(i-ds)^2$. This is exactly (5).

Now vary the coefficients holomorphically with parameter $\lambda$, and write $Q=\partial_\lambda P$, $\deg Q<d$. For each $i$ take the unique pair of polynomials
$$
    Q f_i=U_i P'+V_i P,\qquad \deg U_i<d,\quad \deg V_i\le d-2 ,
$$
by interpolation on the roots. In particular $U_i(a)=Q(a) f_i(a)/P'(a)$ there.
Define $M_s$ by $(M_s f)_i=-U_i'-sV_i$. We have
$$
   \partial_\lambda(f_i P^{-s})
         =(M_s f)_i P^{-s}+\partial_c(U_i P^{-s}).
$$
Consequently
$$
 \begin{aligned}
       \partial_\lambda H_s&=M_sH_s,&
       \partial_{\bar\lambda}H_s&=H_s\widehat M_s^{\mathsf T},\\
       \partial_\lambda B_s&=M_sB_s+B_s M_{1-s}^{\mathsf T},&
       \partial_{\bar\lambda}B_s&=0.
 \end{aligned}                                                         \tag{7}
$$
Again a hat conjugates the polynomial data, leaving $s$ unchanged.

Here are details securing both differentiations. For $B_s$, the terms from the two total derivatives contribute the residue of
$$
                    (U_i f_j-f_i U_j)/P .
$$
Use integration by parts for the second term in the coefficient of $c^{-1}$. The numerator vanishes on all roots of $P$, so this is a polynomial and the residue vanishes.

For $H_s$, first work on a sufficiently large bounded disk and take $0<\Re s<1/2$ for differentiating at the simple roots. The derivative is locally integrable there. One can use a translated coordinate at each moving root and integrate by parts against a smooth cutoff. The omitted circle of radius $\epsilon$ then costs $O(\epsilon^{1-2\Re s})$. Thus the only extra term is the outer boundary integral of $U_i\bar f_j |P|^{-2s}$ times the constant multiple of $d\bar c$ prescribed by Stokes. The disk identities continue to $\Re s<1$ since in the coordinates centered on the roots the differentiated integrals with moving cutoffs are holomorphic there. For $1-1/d<\Re s<1$ pass to infinity. The outer boundary is $O(R^{2d-2-2d\Re s})$, which tends to zero. The same reasoning applies to $\bar\lambda$. Meromorphic continuation proves (7).

By (7), $L=H_s\widehat B_s^{-\mathsf T} H_{1-s}^{\mathsf T}$ satisfies
$$
         \partial_\lambda L=M_s L+ L M_{1-s}^{\mathsf T},\qquad
         \partial_{\bar\lambda}L=0 .
$$
The three terms in the second derivative cancel exactly. Thus $L$ and $-B_s$ satisfy the same homogeneous equations and agree at $P=c^d-1$. Any two monic polynomials with simple roots are joined by a piecewise smooth path of such polynomials, by moving the roots in the plane avoiding collisions. Uniqueness along the path proves (5).

## 4. What a pole does to the complementary determinant

Let $k$ be an integer with $1\le k\le d-1$. In the adapted basis $p_i$ above, the only entry with a pole at $ds=k$ is $(k,k)$, with principal part $1/(ds-k)$. Indeed the exterior of a sufficiently large sublevel can be integrated using $w=P^{1/d}$, where
$$
                   p_i(c)\,dc=(w^{i-1}+O(w^{-2}))\,dw .
$$
The radial integrals of the leading terms give that principal part, and the tails are regular. In particular the determinant after removing index $k$ has an explicit regular value. Put $Z_s=\det H_s$ from (1). In the following formulas a hat on an index indicates its omission in the adapted basis. Then
$$
       \left.\det H_s^{\widehat k}\right|_{s=k/d}
             =\lim_{s\to k/d}(ds-k)Z_s
             =\frac{(-1)^{d-k-1}\gamma(1-k/d)^d}
                       {((d-k-1)!)^2}
                       |\Delta|^{2-4k/d}.
$$
For the last equality use $\gamma(h-\epsilon)\sim(-1)^{h-1}((h-1)!)^2\epsilon$ at positive integers $h$.

For instance
$$
       \det H_{1-1/d}^{[d-2]}=\gamma(1/d)^d|\Delta|^{4/d-2}.
$$
Every entry of this determinant is an ordinary convergent integral. Substituting into (2) corresponds to the pole of $(H_s)_{11}$ at $s=1/d$. To recover the regime of (3) one needs the deletion of an additional direction. More precisely, for $2\le k\le d-1$,
$$
  \int_{\mathbb C}|P(c)|^{-2k/d}\,dm(c)
       =-\frac1{(1-k)^2}
         \frac{\det H_{1-k/d}^{\widehat{d-k},\,\widehat{d-1}}}
              {\det H_{1-k/d}^{\widehat{d-k}}}.                       \tag{8}
$$
Both determinants on the right use the regular values of the retained entries. This follows by taking the leading singular coefficients on the right of (2), since $d-k\le d-2$. Thus even at integer $ds$ the denominator calculation leaves a smaller determinant. In the special case $k=2$ the numerator itself consists entirely of convergent integrals.

### Duality between two convergent determinants

For $1\le k<d$ set
$$
         Z(P,k)=\det H_{k/d}^{[k-1]} .
$$
These are positive determinants of absolutely convergent moment integrals, with $Z(P,1)=1$. There is a formula involving only such determinants,
$$
 \boxed{\displaystyle
        Z(P,k)=\gamma(k/d)^{-d}|\Delta|^{2-4k/d}\,Z(P,d-k).}           \tag{9}
$$
Indeed set $r=k-1$ in (6). The determinant in the numerator on the right has size $d-k$ and its last entry supplies the pole at $s=k/d$. The denominator has the same pole with the explicit leading coefficient just computed at the complementary index. Its sign and factorial cancel those from (6). This gives (9) including the two endpoints. In particular
$$
   \int_{\mathbb C} |P|^{-4/d}\,dm
        =\gamma(2/d)^{-d}|\Delta|^{2-8/d}\, Z(P,d-2)
                               \qquad(d\ge3).
$$
By the argument for (4) in the variance formula, this last integral for $P=P_n$ tends to
$$
                  a+1+\sum_{m\ge1}\frac{m}{m+2}e_m .
$$
It still contains exterior mass. Using $k=d/2$ for even $d$ makes (9) an identity with multiplier one.
