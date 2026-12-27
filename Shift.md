# Recovering the area from nonzero shifts of the exterior coefficients

Informal mathematics, 27 December 2026. This uses the actual quadratic recurrence in both planes. Let $f_c(z)=z^2+c$, $P_n=f_c^n(c)$, $M$ the Mandelbrot set, $dm=dA/\pi$, $a=m(M)$ and
$$
             \Psi(w)=\sum_{l\le1} c_l w^l,\qquad c_1=1
$$
the normalized exterior inverse of $M$. Thus $c_{-l}=b_l$ for $l>0$. Throughout, use zero for coefficients above the stated range.

## 1. The quantities to compute

For any polynomial $A$ in one variable or $A(c)=1/c$, put
$$
 X_m(A)=\sum_{l\le1}\overline{c_l}
           [w^{l-m}]\ w\Psi'(w) A(\Psi(w)) .
$$
The series is absolutely convergent. It only needs the rational Laurent coefficients for these rational functions with rational coefficients. For $A=1$ it is the correlation
$$
         X_m(1)=\sum_{l\le1} (l-m)c_{l-m}\overline{c_l}.
$$
For $A(c)=1/c$ use the logarithmic derivative at infinity. For polynomial $A=Q'$ one can use $(l-m)[w^{l-m}]Q(\Psi(w))$ for the extracted coefficient.

Write $\psi_c(W)$ for the inverse dynamical Böttcher germ at infinity, with $\psi_c(W)\sim W$ and $\psi_c(W)^2+c=\psi_c(W^2)$. Define polynomials $R_j$ by
$$
 \frac{\psi_c(W)}{W\psi_c'(W)}=\sum_{j\ge0} R_j(c) W^{-j}.
$$
Here $R_0=1$, the odd coefficients vanish and $R_j$ for $j>0$ is divisible by $c$. Crucially $R_{2^q}=-c$ for every $q\ge1$.

For $q\ge1$ set $N=2^q$. With $n=k!-1$, $d=2^n$, define
$$
 T_q=\lim_{k\to\infty}\sum_{0\le j<N}
                      X_{(N-j)d}(R_j/c).
$$
Then
$$
                  \boxed{\quad T_q=a+O(2^{-q}).\quad}              \tag{1}
$$
For example the first expression is the limit of $X_{2d}(1/c)$. The second is the limit of $X_{4d}(1/c)-X_{2d}(1)$. The statement uses no $X_0(1)=a$ on the right of the defining formula. The size of the shifts and the rational Laurent series in each $X$ remain unbounded. The rate in (1) concerns the outer limit only.

## 2. Moving products to the boundary

Let $U$ be holomorphic in the exterior with at most a pole at infinity and bounded near the boundary. Put
$$
 {\cal B}(U)=\sum_{l\le1}\overline{c_l}
                        [w^l]w\Psi'(w) U(w).
$$
The negative coefficients of $w\Psi'U$ are square summable with weights $1/|l|$. Indeed $\Psi'$ is square integrable on $1<|w|<2$ by univalence, so this follows from Parseval and radial integration with measure $dr/r$. Cauchy–Schwarz with $\sum_{j\ge1}j |c_{-j}|^2\le1$ proves absolute convergence, also justifying the definition of $X_m$. For $U=H\circ\Psi$ with $H$ a polynomial, Green's formula gives
$$
                    {\cal B}(H\circ\Psi)=\int_M H(c)\,dm(c).
$$
To check this take the contour $\Psi(\{|w|=r\})$, integrate $H(c)\overline c\,dc/(2\pi i)$, and let $r\downarrow1$. Each matched coefficient has a factor $r^{2l}$ and the filled domains decrease to $M$.

If $U$ is bounded by $L$ on the entire exterior and has leading order at most $w^{-b}$ for $b\ge2$, then
$$
 \left|{\cal B}(U)\right|
       \le C L\left(\sum_{j\ge b-1}j|c_{-j}|^2\right)^{1/2}.
                                                                  \tag{2}
$$
This follows from the same estimate since the product begins at most at $w^{1-b}$.

## 3. Exact removal of the constant frequency

The inverse germ is odd by the quadratic equation and the normalization at infinity. Its coefficients as well as the $R_j$ are rational polynomials in $c$ by recursion, and its specialization at $c=0$ is $W$. Differentiating gives
$$
     \frac{\psi_c(W)}{W\psi_c'(W)}
       =\frac{\psi_c(W^2)}{W^2\psi_c'(W^2)}
                 -\frac{c}{W^2\psi_c'(W^2)} .
$$
The last term has only indices congruent to $2$ modulo $4$. Thus $R_2=-c$ and $R_{4j}=R_{2j}$, giving the claimed identity.

Consider the polynomial in the parameter
$$
 H_{n,q}(c)=1+\frac{P_n(c)}c\frac{(f_c^q)'(P_n(c))}{2^q}
           =1+\frac{P_n(c)}c\prod_{i=0}^{q-1}P_{n+i}(c).
$$
The derivative is in the dynamical variable. Set $c=\Psi(w)$, $W=w^d$. The Böttcher identities give $P_n(c)=\psi_c(W)$ and
$$
 H_{n,q}(\Psi(w))=
           1+ W^N\frac{\psi_c(W)}{c W\psi_c'(W)}\psi_c'(W^N).
$$
These hold as germ identities and suffice at infinity. At fixed $c$, $\psi_c'(W^N)=1+O(W^{-2N})$. Hence the entire $W^0$ term vanishes by $R_N=-c$. After substitution we obtain
$$
 H_{n,q}(\Psi(w))=\sum_{j<N}w^{(N-j)d} R_j(\Psi(w))/\Psi(w)+U_{n,q}(w),
 \qquad U_{n,q}=O(w^{-d})
                                                                  \tag{3}
$$
as $w\to\infty$ once $n$ is large enough for fixed $q$. In fact a coefficient of $W^{-l}$ in the remaining series has degree at most $(l+N)/2$ in $c$. To see the bound, use
$\psi_c(W)/W=(\psi_c(W^2)/W^2-c/W^2)^{1/2}$ and induction, then invert series with constant term one. Only even $l\ge2$ occur. Equivalently, expand the polynomial $H_{n,q}$ in $\psi_c(W)$ before making the substitution, keeping its one possible $1/c$ coefficient. Thus the negative remainder has powers at most $-ld+(l+N)/2\le-d$ for $d$ large.

Also $|U_{n,q}|\le C_q$ on the exterior. On approaching $|w|=1$ all cluster parameters lie in $M$, so $|P_i|\le2$, and $|\Psi|\ge1/4$ in the exterior. Apply the maximum principle to the remainder. Equations (2) and (3) now give
$$
           \int_M H_{n,q}\,dm
               =\sum_{j<N}X_{(N-j)d}(R_j/c)+o_{n\to\infty}(1).
                                                                  \tag{4}
$$
In the same way the individual limits exist. For $m\ge1$ fixed, the monic dynamical Faber polynomial $F_{m,c}$ satisfies
$F_{m,c}(\psi_c(W))=W^m+O(W^{-1})$ with the zero constant term. Its coefficients are polynomials in $c$ by triangular elimination. For polynomial $A$ we get
$$
        X_{md}(A)=\int_M A(c)F_{m,c}(P_n(c))\,dm(c)+o(1)
                                                                  \tag{5}
$$
since the remainder in the exterior is bounded and begins at most at $-d+O_{m,A}(1)$. For $A=1/c$, $F_{m,0}(0)=0$ gives polynomiality after division, and the remainder estimate still holds. One can check the order directly using the same linear degree bound in the Laurent index. In particular $F_{2^j,c}=f_c^j$.

## 4. Averaging over attracting components

Use [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). For almost every $c\in M$, the immediate component containing zero contains a point $u(c)$ of an attracting cycle. The critical point theorem for attracting cycles gives this component since zero is the only finite critical point. Through $n=k!-1$ we have $P_n(c)\to u(c)$. For fixed $q$ all the polynomial observables above are bounded on $M$ uniformly in $n$, with the removable quotient by $c$ controlled by the maximum principle on $|c|\le1/4$. Equations (4) and (5) and dominated convergence prove existence of the limits, in particular
$$
             T_q=a+2^{-q}\int_M\frac{u(c)}c(f_c^q)'(u(c))\,dm(c).
                                                                  \tag{6}
$$

Here is a bound for the signed integral uniform in $q$. On each attracting component $H$, let $g$ be the inverse multiplier, $s_H=|g'(0)|$. The [extended disk and growth estimates](MultiplierSheets.md) give absolute $S>1$ and $C$ such that $g$ extends to $|v|\le S$, with $|g(v)-g(0)|\le Cs_H$ there. Reduce $S$ a little if needed. The selected phase $u(g(v))$ is holomorphic on the open disk $|v|<1$ by the implicit function theorem, absence of collisions and local constancy of selection by critical attraction among the branches. The factor $u(c)/c$ is regular also at $c=0$.

Fix $1/S<r<1$. For holomorphic $J$ on the multiplier disk, bounded for that component, we have
$$
 \left|\int_H J(g^{-1}(c))\,dm(c)\right|
     \le C_r s_H^2 \max_{|v|=r}|J(v)| .                         \tag{7}
$$
In fact write $g(v)=\sum g_jv^j$ and $Jg'=\sum h_jv^j$. The integral is $\sum_{j\ge0}h_j\overline{g_{j+1}}$ by disk orthogonality. Cauchy gives $|h_j|\le C_r s_H r^{-j}\max_{|v|=r}|J|$ and $|g_{j+1}|\le Cs_H S^{-j-1}$. Summing gives (7).

For the integrand of (6) the maximum in (7) is bounded independently of $H$ and $q$. On the fixed component $u=v/2$ and $c=u-u^2$, so this follows immediately. Elsewhere $|c|\ge1/4$. Let $V$ be the immediate component containing zero, let $p$ be the period, and choose a Riemann map $h$ of the disk onto $V$ with $h(0)=u$. The return $f_c^p:V\to V$ is proper of degree two with its unique critical point at zero. Indeed the bounded immediate components are simply connected by the maximum principle applied to iterates on Jordan curves, and the restrictions to consecutive components are proper. All steps except the one through the unique critical point have degree one. The disk conjugate of the return is a degree two Blaschke product fixing zero with multiplier modulus $r$. Up to a unit factor it is $z(z-b)/(1-\overline b z)$, $|b|=r$. Its critical point in the disk has modulus
$$
             |h^{-1}(0)|=r/(1+\sqrt{1-r^2}).
$$
Koebe growth then gives $|u|\le C_r |h'(0)|$. Since every $f_c^q\circ h$ maps the disk into $|z|\le2$, Cauchy gives $|(f_c^q)'(u)|\,|h'(0)|\le2$. This proves the asserted bound. Sum (7) over components, using $\sum_H s_H^2\le\sum_H m(H)=a$, and apply (6). This proves (1).

### Summability of the error

In fact
$$
                 \sum_{q\ge1}4^q|T_q-a|^2\le C a^2 .
$$
Apply (7) to any finite linear combination with coefficients $d_q$ of square sum at most one of $E_q(c)=u(c)(f_c^q)'(u(c))/c$. On the circle $|v|=r$ in each chart it suffices by Cauchy–Schwarz to bound $\sum |E_q|^2$ uniformly. The fixed component is immediate by the geometric series. Elsewhere the disjoint immediate components $V_0=V,V_1,\ldots,V_{p-1}$ are in the disk of radius two. For $0\le j<p$ the derivative of $f_c^j\circ h$ at zero has modulus at most the conformal radius of $V_j$ at $f_c^j(u)$ by Schwarz's lemma, and the square of that radius is at most $m(V_j)$ by the disk area formula. Thus
$$
 \sum_{q\ge0}|u(f_c^q)'(u)|^2\le
    \frac{C_r}{1-r^2}\sum_{j<p}m(V_j)\le \frac{4C_r}{1-r^2}.
$$
Use $|c|\ge 1/4$, sum (7) and take the supremum over the coefficients. This proves the claim. In particular the error in (1) is $o(2^{-q})$.

## 5. One positive shift with a varying polynomial

For every sufficiently large $n$ subtract the largest factorial at most $n/2$ from $n$ to obtain $l$. For any fixed polynomial $B$ write $I(B)=\int_M B\,dm$. Then
$$
 \boxed{\quad I(B)=2\lim_{n\to\infty}X_{2^n}\left(B\,\frac{P_n-P_l}{c}\right).\quad} \tag{8}
$$
For $B=1$ this is a single sequence of positive shifts recovering the normalized area. The polynomial in the shift tends to zero in every finite $L^p(M)$, $p\ge1$.

In fact writing $z=\Psi(w)$, $d=2^n$ and $e=2^l\le d/2$, we have
$$
 P_n(z)=w^d-\tfrac12 z w^{-d}+O(w^{2-3d}),\qquad P_l(z)=O(w^e)
$$
at infinity by the same weight bound. Consequently
$$
       \frac{(w^d-P_n(z))(P_n(z)-P_l(z))}{z}-\frac12=O(w^{e-d}).
$$
This function is uniformly bounded throughout the exterior by the maximum principle, since $|z|\ge1/4$ there and the orbit values have boundary limsup at most two. Multiplication by $B(z)$ loses only $\deg B$ orders at infinity and preserves uniform boundedness for $n$ sufficiently large. Thus by (2),
$$
 X_d\left(B\,\frac{P_n-P_l}{c}\right)=
 \tfrac12 I(B)+I\left(B\,\frac{P_n(P_n-P_l)}c\right)+o(1).
$$
The second integral tends to zero. Indeed $l\to\infty$, and $n-l$ is eventually divisible by every fixed period. Hence $P_n-P_l$ tends to zero almost everywhere on $M$ by the same exceptional-null theorem. The removable quotients are uniformly bounded by the disk maximum principle. This proves (8) and the $L^p$ assertion. Here the entire signal comes from the first inverse correction $-z/2$, whose contribution is precisely the original area functional.

## 6. What is still needed

Both formulas require the infinite correlations defining $X_m$. The [estimate for two comparable orbit lengths](Inside.md#8-an-orbit-product-with-small-harmonic-mean-and-large-area-mean) shows that $\int_M |H_{n,q}-1|\,dm$ is exponentially small when $n=q$. In (3)–(4) the exterior error is controlled only with $q$ fixed. We therefore do not replace the iterated limit in (1) by a diagonal limit. The [truncation calculation](Inside.md#which-error-a-rational-truncation-retains) also gives an obstruction to evaluating the related parameter Faber sum by simply dropping its high negative frequencies. Neither obstruction decides whether the value has an independent finite evaluation.
