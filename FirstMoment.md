# Just the first moment on the small level curve

Informal proof, 29 December 2026. Put
$$
 Z_0(c)=0,\quad Z_{j+1}(c)=Z_j(c)^2+c,\qquad
 A_n(c)=2^n\prod_{j=1}^n Z_j(c),\qquad
 Q_n(c)=\sum_{j=0}^n\frac{c^j}{j!}.
$$
For $t=(n+1)^{-3}e^{-L+i\theta}$ define $\mathcal B_n(t)$ by the two real equations in one complex number
$$
               A_n(c)Q_n(c)=t Q_n(\bar c),\qquad |c|\le 2.           \tag{1}
$$
The inequality only discards the trivial zeros of $Q_n$. All the remaining solutions lie on the ordinary level curve $|A_n|=|t|$. For all sufficiently large $n,L$, uniformly in $\theta$, there are precisely $2^n-1$ distinct solutions and
$$
 \boxed{\quad
 \left|2^{n-1}-1+\sum_{b\in\mathcal B_n(t)} b
                  -m\{|A_n|<|t|\}\right|
         \le C\left(\sqrt{1+L}\,e^{-L}+\frac{2^n}{n!}\right).}       \tag{2}
$$
Here $dm=dA/\pi$. In particular for real rational $t_n=(n+1)^{-4}$ we get
$$
            \frac{|M|}{\pi}
                =\lim_{n\to\infty}\left(2^{n-1}-1+
                          \sum_{b\in\mathcal B_n(t_n)} b\right).     \tag{3}
$$
There are no derivative weights or area terms on the right. The real structure of (1) is important. Replacing $\bar c$ by an unrestricted second variable and summing all algebraic solutions would be a different computation.

This extends [SmallTarget](SmallTarget.md) and uses the same disks. The earlier [Shear](Shear.md) concerned a single exterior level of an iterate. Here there is a separate curve in every attracting component through period $n$, and the first moment needs no scaling factor. Formula (2) estimates the error to the indicated finite level only.

## 1. Counting

Write $A=A_n$, $Q=Q_n$, $H(c)=A(c)Q(c)-t\overline{Q(c)}$ and $B=Q'/Q$. Uniformly on $|c|\le2$, for $n$ large,
$$
       |Q|+|1/Q|\le C,\qquad |B-1|\le C 2^n/n!.                    \tag{4}
$$
Indeed $Q$ converges uniformly to the exponential there, and $Q'-Q=-c^n/n!$. Each zero of $Q$ is simple by the same identity. Outside $|c|\le2$, $|A|>1$, so all zeros of $H$ there are zeros of $Q$. They have positive orientation because $|A Q'|>|tQ'|$ at such points.

Use $\delta_n=(n+1)^{-3}$ and the disks $W$ of [SmallTarget §1](SmallTarget.md#1-disks-over-a-small-target), each with $A(g(z))=\delta_n z^k$, where $g$ maps the unit disk conformally to $W$ and $k=\lfloor n/p\rfloor$ for the attracting period $p$. All solutions of (1) belong to these disks. Set $r=e^{-L/k}$. In the $z$ coordinate we require $z=r e^{ix}$ and
$$
             kx+2\arg Q(g(r e^{ix}))=\theta\bmod 2\pi .
$$
A continuous periodic argument exists by (4). The absolute value of the derivative of its double is at most
$$
           2r\,|B(g(z))|\,|g'(z)|\le C r/(1-r)\le C k/L
$$
by Cauchy and boundedness of $g$. Thus the phase increases strictly through $k$ turns when $L$ is sufficiently large. Each solution has positive Jacobian. Indeed $H/(t\overline Q)+1$ has modulus $|z|^k/r^k$ and the increasing angle above up to a constant. This gives $k$ simple solutions. Summing $k$ gives the degree of $A$.

## 2. The first moment

Off the zeros,
$$
        d\left(c\,\frac{dH}{H}\right)
                    = 2i\,\frac{t\,\overline{Q'(c)}}{H(c)}\,dA .
$$
Apply Stokes on a large disk with small disks about the zeros removed, dividing by $2\pi i$. At infinity the contour integral tends to the sum of the roots of $A Q$, since the relative correction to $A Q$ and its angular derivative are $O_n(|c|^{-\deg A})$. At a simple zero of positive Jacobian the small counterclockwise integral tends to the zero itself by the local winding number. The integral on the plane is absolutely convergent, with singularities of order at most an inverse distance. The zeros of $Q$ cancel from the two sums. Also the roots of $A$ sum to $1-2^{n-1}$ by its product formula, since $Z_1$ has only the root zero and the roots of $Z_j$ sum to $-2^{j-2}$ for $j\ge2$ by the recursion. Consequently
$$
    2^{n-1}-1+\sum_{b\in\mathcal B_n(t)} b
         =\int_{\mathbb C}
              \frac{\overline{B(c)}}{1-A(c)Q(c)/(t\overline{Q(c)})}
                      \,dm(c).                                     \tag{5}
$$

On $|c|\le2$ outside the disks $W$ the integral is $O(e^{-L})$. For $|c|>2$ we have $|A|\ge 4|c|^2(|c|-1)$ from the first two factors. The integral there is $O(n |t|)$, since $B$ is a sum of $n$ simple fractions, each absolutely integrable against $|c|^{-3}dm(c)$ on this region with uniformly bounded integral. For each fraction split at distance one from its pole.

## 3. Signed comparison

On $W$, change variables to $c=g(z)$, so the integrand in (5), including the Jacobian, becomes
$$
    \frac{|g'(z)|^2\,\overline{B(g(z))}}
         {1-e^{-i\theta}(z/r)^k Q(g(z))/\overline{Q(g(z))}} .
$$
The geometric expansion inside $|z|<r$ has a constant term integrating to $m(g(r\mathbb D))+O((2^n/n!)m(W))$ by (4). On $|z|>r$ the expansion in inverse powers starts at order one. To bound both remainders use analytic primitives $U_h,V_h$ with zero constant terms and
$$
  U_h'=g' (Q\circ g)^h,\qquad
  V_h'=g'(B\circ g)(Q\circ g)^{-h},\qquad h\in\mathbb Z\setminus\{0\}.
$$
Each has squared Dirichlet norm at most $C^{|h|}m(W)$ by (4), for some fixed $C$. If their coefficients are $u_j,v_j$, then the term at $h>0$ in the inner expansion integrates to
$$
      e^{-ih\theta}\sum_{j\ge1} j\,u_j\bar v_{j+hk} r^{2j+hk}.
$$
For the term with index $-h$ on the outside use the coefficients of $U_{-h},V_{-h}$ instead. The integral is
$$
       -e^{ih\theta}\sum_{j\ge1}(j+hk)u_{j+hk}\bar v_j
                                     r^{hk}(1-r^{2j}).
$$
These are the two integrals in [SmallTarget (9)](SmallTarget.md#3-the-signed-error) with separate analytic factors. The same Cauchy–Schwarz estimate gives a combined bound
$C^h e^{-hL}(1+\sqrt{1+2hL})m(W)$. The finite geometric sums are dominated on each side by twice the absolute value of the corresponding geometric limit, integrable by §2 and the bounded numerator term. Thus the termwise calculation is valid.

Sum over $h\ge1$ with $L\ge\log(2C)$ and over the disks $W$. The total error is $O(\sqrt{1+L}\,e^{-L}+2^n/n!)$, which proves (2). For the choice in (3) use $L=\log(n+1)$ and the convergence of the sublevel areas by [SmallTarget §4](SmallTarget.md#4-limits).

## 4. A real polynomial with rational coefficients

For the real target in (3) one explicit polynomial over the rationals has exactly $2^n-1$ **real** roots for all sufficiently large $n$, and their sum gives the required first moment. Put $d=2^n-1$, $N=(d+n)^2-n^2$. In independent variables $z,w$ solve
$$
   A(z)Q(z)-tQ(w)=A(w)Q(w)-tQ(z)=0.                                \tag{6}
$$
There are $(d+n)^2$ solutions with multiplicities, since the leading forms are nonzero multiples of $z^{d+n},w^{d+n}$ with no intersection at infinity. Equivalently, after division by their leading constants these two equations are a Gröbner basis for graded order, by the relatively prime leading monomials. The $n^2$ pairs with $Q(z)=Q(w)=0$ are simple by (4) and $|A|>1$ outside radius two. Their Jacobian determinant is
$Q'(z)Q'(w)(A(z)A(w)-t^2)$.

For a nonzero rational $s$, in particular $s=1$, take the characteristic polynomial of multiplication by
$$
               X_s=(z+w)/2+i s(z-w)/2
$$
in the quotient by (6). Divide it by the characteristic polynomial in the quotient by $Q(z)=Q(w)=0$. Call the resulting monic polynomial $R_s$. Indeed a finite quotient over $\mathbb C$ splits into the local factors at its points. On each, multiplication by $X_s$ is its value plus a nilpotent, so its characteristic polynomial counts that value with the local multiplicity. This proves exact division and degree $N$. Both characteristic polynomials are rational, since conjugating the entries in $\mathbb Q(i)$ is equivalent to swapping the variables.

Every $R_s$ has distinct roots. We give the arithmetic argument in §5. Conjugating the projected value is equivalent to sending $(z,w)$ to $(\bar w,\bar z)$. Thus for every pair retained after division the projected value is real if and only if $w=\bar z$. This gives the claimed count, and
$$
          \boxed{\displaystyle
            \sum_{\substack{R_1(x)=0\\x\in\mathbb R}} x
               =\sum_{b\in\mathcal B_n(t)}(\Re b-\Im b)
               =\sum_{b\in\mathcal B_n(t)} b .}                       \tag{7}
$$
The last equality follows by conjugation symmetry for real $t$. No selection of a slope is needed.

An equivalent computation substitutes $z=x+(1+i)y$, $w=x+(1-i)y$ in (6) and uses the resultant in $y$ of the real and imaginary coefficient polynomials of the first equation. Use the analogous resultant for $Q(z)$ in the denominator. Both resultants are understood up to constants, so take the monic quotient. Indeed the real and imaginary parts are invertible linear combinations of the two equations. The first equation of (6) after substitution has constant nonzero leading coefficient in $y$. Keeping it and eliminating with the other equation computes the determinant of the second equation on the free $\mathbb C[x]$-module given by the first, up to a constant. Its cokernel is the quotient algebra. Smith form over $\mathbb C[x]$ shows that the determinant is the characteristic polynomial of $x$ on that algebra up to a constant. If a real or imaginary leading coefficient vanishes, first use the combination with nonzero leading coefficient as the monic relation, which gives the same argument.

## 5. Separation by the same projection at every depth

Let $P=A/2^n$ and $Q_*=n!Q$, both monic with integer coefficients. Write $T=t/2^n$. Only $t$ rational with $v_2(T)=-m<0$ is needed for this section, where $v_2(2)=1$. This includes $t=(n+1)^{-4}$. The two equations are
$$
          P(z)Q_*(z)=T Q_*(w),\qquad P(w)Q_*(w)=T Q_*(z).           \tag{8}
$$
All $N=d(d+2n)$ pairs left after division can be realized in one extension of $\mathbb Q_2$ whose nonzero elements have valuations in $\frac1d\mathbb Z$. First choose a finite field of characteristic two containing the roots of unity of order $N$, which is odd. Use the corresponding unramified extension $E$ of $\mathbb Q_2$ and adjoin $\pi_0$ with $\pi_0^d=2$.

Here are details of the field construction. Lift a monic irreducible polynomial giving the finite field to a monic polynomial over $\mathbb Z_2$ of the same degree. In the quotient over $\mathbb Q_2$, use the minimum valuation of the coefficients in the power basis. After scaling two elements to minimum valuation zero, their product still has nonzero reduction in the finite field. This gives a field $E$ with integer valuations. In the quotient adjoining $\pi_0$, use the minimum of $v(a_j)+j/d$ for $\sum_{j<d} a_j\pi_0^j$. The minimum for nonzero elements is unique by the distinct fractional parts. Valuations add under multiplication by the relation $\pi_0^d=2$ and the unique minimal term. Both quotients are fields since they are finite-dimensional domains, complete by coefficientwise completeness. Denote the latter field by $K$.

Substitute $z=\pi_0^{-m}u$, $w=\pi_0^{-m}v$ into (8), and multiply by $\pi_0^{m(d+n)}$. Reduction modulo $\pi_0$ gives
$$
                 u^{d+n}=v^n,\qquad v^{d+n}=u^n ,
$$
since $2^m T$ is an odd unit of $\mathbb Q_2$. There are $N$ nonzero pairs over the chosen finite field. Indeed with $\xi=u/v$ one needs exactly $\xi^{d+2n}=1$ and $v^d=\xi^n$. The Jacobian at each pair is invertible, since logarithmic differentiation of the monomials gives determinant $(d+n)^2-n^2=N$, odd. Each such pair lifts to a solution over $K$. Explicitly an approximate solution modulo $\pi_0^j$ can be corrected modulo $\pi_0^{j+1}$ by adding $\pi_0^j$ times a solution of the linearized system over the residue field. Take the limit.

These pairs have $v_2(z)=v_2(w)=-m/d$, so neither monic integral $Q_*$ factor vanishes. Together with the $n^2$ discarded points they exhaust (6) by the degree calculation. For this local count the discarded points exist as distinct pairs over the algebraic closure whether or not any of them meet the radius-two disk over $\mathbb C$. All the pairs are algebraic over $\mathbb Q$ since they belong to a finite system with rational coefficients.
There is no $i$ in $K$, since $i^2=-1$ would give $(1+i)^2=2i$ and $v_2(1+i)=1/2$, impossible for odd $d$. Transfer any proposed collision of two $X_s$ values from algebraic numbers into an algebraic closure of $\mathbb Q_2$. Both pairs have coordinates in $K$. For rational $s\ne0$ a collision would force both the sum and the difference of the coordinates to agree, by linear independence of $1,i$ over $K$. This proves separation. The [check script](check_first_moment.py) constructs the projected polynomials with integer resultants and tests squarefreeness and real-root counts by exact arithmetic. At $n=1,2,3,4,5$ the respective degrees are $3,21,91,345,1271$ and the numbers of simple real roots are $1,3,7,15,31$. These checks include small $n$ outside the range of the asymptotic proof.

## 6. Why summing all conjugates loses information

For the specific $t_n=(n+1)^{-4}$ the real-root sum in (7) is **irrational for every sufficiently large $n$**. This is a statement about the finite sums. It gives no irrationality conclusion for their limit.

Fix any prime $p$ and extend the usual absolute value $|p|_p=p^{-1}$ to the algebraic numbers. Every solution of (8) satisfies
$$
          \max(|z|_p,|w|_p)\le\max(1,|T|_p^{1/d}).
$$
Indeed if the maximum $M_0$ occurs at $z$ and is larger than one, monicity and integrality imply
$M_0^{d+n}=|T|_p |Q_*(w)|_p\le |T|_p M_0^n$. The other case is symmetric. The sum in (7) can be taken as the sum of the first coordinates alone. Hence it satisfies the same bound. For every prime this is strictly less than $p$ for large $n$, since
$$
         \log_p^+ |T|_p\le n+4\log_2(n+1)<2^n-1 .
$$
If the sum were rational, it would be an integer. But the integer translate in (3) tends to a number strictly between zero and one. Positivity follows already from the main cardioid. The exterior area theorem gives $a=1-\sum_{j\ge1}j |b_j|^2$ with $b_1=1/8$ for the exterior inverse of $M$, so $a<1$. Indeed the exterior coordinate is $\Phi(c)=\sqrt{c^2+c}+O(c^{-2})=c+1/2-1/(8c)+O(c^{-2})$ at infinity, by taking successive roots of $Z_j$ normalized at infinity. The correction factor from $Z_j$ to $Z_{j+1}$ is $(1+c/Z_j^2)^{1/2^j}$, of relative order $1+O(c^{-3})$ for $j\ge2$. Reversion gives the stated $b_1$. This proves the assertion.

Thus the real-root restriction in (7) cannot just be replaced by ordinary symmetric arithmetic over the rational coefficients. An evaluation of the limit in the prescribed finite grammar remains open.
