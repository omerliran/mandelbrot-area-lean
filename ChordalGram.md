# The quadratic rows and the constant term of the second sum

Informal proof, 1 January 2027. We evaluate [the positive polynomials](ChordalKernel.md#3-positive-coefficients-indexed-by-order) at two families of tests. Every coefficient at each degree comes from finite rational arithmetic. The first derivative at zero and the value at one have elementary limits at powers of two. At two the second family has a linear term followed by the exact area as a constant term.

Write $J(v)=v+1/v$, $p(v)=\Psi(1/v)=v^{-1}-1/2+\sum_{j\ge1}b_jv^j$ and
$$
       g(v)=G(J(v))=\sum_{j\ge1}g_jv^j,\qquad
       g_j=\mathbf1_{j=1}-b_j,\qquad
       g_1=m_0=\frac78 .
$$
Use $U_j$ below for the second-kind Chebyshev polynomial **with argument divided by two**, that is, $U_j(2\cos\theta)=\sin((j+1)\theta)/\sin\theta$. Set $L_j(J(v))=v^j+v^{-j}$. Then
$$
       \frac1{J(v)-x}=\sum_{d\ge1}U_{d-1}(x)v^d,\qquad
       L_d'=dU_{d-1},\qquad L_d=U_d-U_{d-2}\quad(d\ge2).
$$
In particular $g_j=\int U_{j-1}\rho\,dx$ and
$$
                       \sum_{j\ge1}j g_j^2=2m_0-a                    \tag{1}
$$
by [ChordalHeat (2)](ChordalHeat.md#1-from-the-upper-half-of-the-exterior-to-a-density).

## 1. Polynomial and matrix identities

Pull the logarithm back to the bidisk, with removable singularities at the axes and the diagonal,
$$
 \begin{aligned}
    K(v,w)&=\mathcal K(J(v),J(w))
     =\log\frac{p(v)-p(w)}{J(v)-J(w)}
     =\log(1+B(v,w)),\\
    B(v,w)&=\frac{vw}{1-vw}\,\frac{g(v)-g(w)}{v-w}.
 \end{aligned}
$$
Define $Z^U_q(d)=Z_q(U_{d-1})$ and $Z^L_q(d)=Z_q(L_d)$ as in [ChordalKernel (5)](ChordalKernel.md#3-positive-coefficients-indexed-by-order). For $d\ge2$,
$$
 \boxed{\begin{aligned}
       Z^U_q(d)&=[v^d w^d] e^{qK(v,w)},\\
       Z^L_q(d)&=[v^{d+1} w^{d+1}](1-v^2)(1-w^2)e^{qK(v,w)}.
 \end{aligned}}                                                        \tag{2}
$$
Indeed $\prod_\ell(J(v)-x_\ell)^{-1}$ is the divided difference of the resolvent in $x$. Coefficient extraction at $v^d$ gives the divided difference of $U_{d-1}$. The constant term of the exponential does not affect these coefficients. The first line also holds at $d=1$. These polynomials in $q$ have nonnegative rational coefficients by positivity and the rational Laurent recursion in [ChordalHeat §5](ChordalHeat.md#5-one-sided-convolution-with-no-unknown-angular-labels).

In particular for $d,e\ge2$ both powers of two,
$$
          [v^d w^e]K=\frac3{4d}\mathbf1_{d=e},\qquad
          \left.\frac{d}{dq}Z^U_q(d)\right|_{q=0}=\frac3{4d}
$$
by [ChordalKernel (4)](ChordalKernel.md#2-where-the-quadratic-equations-enter).

## 2. The sums at one

We have
$$
       Z_1^U(d)=\sum_{j=0}^{d-1}g_{2j+1}\to\frac78,\qquad
       Z_1^L(d)=2m_0+g_{2d+1}-g_{2d-1}\to2m_0.                        \tag{3}
$$
The formulas follow from $U_{d-1}^2=\sum_{j=0}^{d-1}U_{2j}$, $L_d^2=2+L_{2d}$ and [the first sum](ChordalKernel.md#3-positive-coefficients-indexed-by-order). For convergence on the left use $G(2+)=5/4$ and $G(-2-)=-1/2$ from the real landing values. Monotone convergence gives
$$
          \int\frac{2\rho(x)}{4-x^2}\,dx
                         =\frac{G(2+)-G(-2-)}2=\frac78 .
$$
Now $U_{d-1}(x)^2=2(1-\cos(2d\theta))/(4-x^2)$ for $x=2\cos\theta$, so Riemann–Lebesgue after changing variables proves the limit. The other follows already from (1).

## 3. The second sum

For $d\ge2$ we have
$$
 \boxed{\begin{aligned}
     Z^L_2(d)&=2Z^L_1(d)+2\sum_{1\le k<d}(d-k)g_k^2
           +\sum_{|k|<d}(d-|k|)g_{d+k}g_{d-k},\\
             &=2d\sum_{k\ge1}g_k^2+2a+o(1).
 \end{aligned}}                                                       \tag{4}
$$
Indeed $e^{2K}=1+2B+B^2$. Use
$$
        (1-v^2)(1-w^2)=(1-vw)^2-(v-w)^2
$$
on the square term.
 After removing $v^2w^2$, the first term gives the diagonal at $d-1$ of $((g(v)-g(w))/(v-w))^2$. Each ordered pair of indices $(d+k,d-k)$ contributes with multiplicity $d-|k|$ by the finite geometric sum. The other term gives the same diagonal of $-(g(v)-g(w))^2/(1-vw)^2$, yielding the sum of squares in (4).

The last sum in the first line of (4) has absolute value at most
$$
         2\left(\sum_{j\ge d} jg_j^2\right)^{1/2}
            \left(\sum_{j\ge1} jg_j^2\right)^{1/2}
$$
since $d-|k|\le\sqrt{(d+k)(d-k)}$. Extending the sum of squares to all indices costs at most twice the same energy tail $\sum_{j\ge d}jg_j^2$. Thus (3) and (1) give the constant $4m_0-2(2m_0-a)=2a$.

In particular
$$
             \lim_{n\to\infty}
                   \left(Z_2^L(2^n)-\tfrac12 Z_2^L(2^{n+1})\right)=a .
$$
This rational sequence is a test of a proposed global cancellation. Substitution of the known first and second sums reduces it to (1), so by itself it supplies no independent equation. [ChordalTime §5](ChordalTime.md#5-what-would-have-to-be-evaluated) gives controls that also keep (3)'s limits and any finite block of these polynomials with different constant terms in (4). See [finite rational checks](check_chordal_kernel.py).
