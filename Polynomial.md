# A polynomial scale at the upper end of the transition

Informal proof, December 28. The area returns much earlier than
the bound in [Transition](Transition.md) (2a) requires. We prove
a uniform sufficient condition. We have no corresponding lower
bound of this order.

Put $s=\log R>0$, $F(w)=\Psi(Rw)$ and $a_R=|\Omega_R|/\pi$
as in [Charges](Charges.md). Write $\mathcal V_\lambda(R)$ for
the positive charge statistic of [Activity](Activity.md).
For sufficiently small $s>0$ and some absolute $B$,
$$
 \boxed{\displaystyle
   \sup_{\lambda\ge B s^{-5}\log^2(2/s)}
         |\mathcal V_\lambda(R)-a_R|=O(s\log(2/s)).}                  \tag{1}
$$
In particular, in the original signed root problem with
$D=2^m$, $R=1+1/\lceil m^{1/100}\rceil$ and weights
$t^{2l(S)}\Delta(S)\Delta(S^c)$, one gets
$$
   V_{D,t}\longrightarrow a=|M|/\pi
   \quad\text{uniformly for}\quad
                Dt^2\ge B'(\log D)^{1/20}(\log\log D)^2 .           \tag{2}
$$
Indeed $\lambda_D=Dt^2/(1-t^2)\ge Dt^2$ and Transition (1)
has error $D^{-1+o(1)}$. The domains decrease to $M$.
There is no error rate for $a_R\to a$ here.

The estimate uses a positive complementary random field.
We control its quadratic moments by an auxiliary family of
ellipses, even for the highly irregular original limiting shape.
The power five comes from bounding minors and a tail, with
no claim of optimality.

## 1. A positive complementary field

In this section $X=X^\lambda$ denotes the disk limit of the
normalized cosine statistics $X_n=D_{T_n}/\sqrt n$ of Activity,
with no change of weights. Write
$$
 M_\lambda(u)=\mathbb E e^{w^t X},\quad
 u(\theta)=\sum_{n\ge1} u_n\cos(n\theta),\qquad w_n=\sqrt n\,u_n.
$$
For finite real sources there exists a real random sequence
$Y=Y^\lambda$ such that
$$
 \mathbb E e^{i w^tY}=e^{-w^t w/4}M_\lambda(u).
                                                                    \tag{3}
$$
This $Y$ is defined by (3), separately from any sine variables
in Transition. To prove existence use Charges (6) at $q=0$ with
$H(x)=x$. Its left side on the lift of §2 there is a characteristic
function, since the lift is linear in the coefficients.
For fixed $\lambda$ and each finite list of modes the right
side tends to (3) by Activity and the squared norm of that
lift. Apply the continuity theorem and consistency under
restriction. Both fields are invariant under simultaneous
sign reversal.

Both obey
$$
 \mathbb E e^{w^tX},\ \mathbb E e^{w^tY}\le e^{\|w\|^2/4}
                            \qquad(w\text{ real}).                 \tag{4}
$$
For $X$ this follows at once. For $Y$, in the finite mesh
formula use an imaginary multiple of the lift, allowed by
Gaussian integration with the finite product weight.
The disk sum with imaginary source is bounded in modulus
by its mass. This gives the bound for $Y$ by passage to
the limit. Thus (3) extends to complex sources by analyticity
and both formulas extend to square summable sources by
$L^2$ convergence and uniform integrability.

Let $C$ be the symmetric Grunsky matrix of $F/R$, $K=C(I-C)^{-1}$.
For exponentially decreasing real $l$, put $m=(I-C)l$. Then
$$
 \frac{\mathbb E\exp(-X^t K X+l^tX)}
       {\sqrt{\det(I-C)}\exp(l^t(I-C)l/4)}
       =\mathbb E\exp(Y^t C Y+i m^tY).                             \tag{5}
$$
In finite dimension with $C$ negative definite, average (3)
over $w$ real Gaussian with mean $l$ and covariance $-2K$.
The factor $\exp(w^tw/4)$ gives the denominator on the left
and changes the mean and covariance to $m,-2C$, respectively.
This proves (5) by absolute convergence. Using a fixed real
orthogonal diagonalization, continue each eigenvalue in the
open unit disk. The inequalities $\Re(c/(1-c))>-1/2$ and
$\Re c<1$ give absolute convergence locally uniformly by (4).
The square root is fixed at $C=0$.

Now truncate $C,l$ and pass to the limit at each fixed $s$
using the exponential sandwich
$$
      C=\Lambda C_0\Lambda,\quad
      \Lambda_{nn}=e^{-sn/2},\qquad \|C_0\|\le1.                    \tag{6}
$$
Indeed the sections have norm bounded by $e^{-s}$, converge
in trace norm, and their $K$ matrices have the same outside
diagonal factors, with bounded middle operator for fixed $s$.
Both quadratic forms converge in $L^1$ by (4), or by
$K=C+C(I-C)^{-1}C$ and convergence of the weighted vectors.
Uniform integrability follows from $-K\le-C$ and
$\mathbb E\exp(d\|\Lambda Y\|^2)\le
\prod_n(1-d e^{-sn})^{-1/2}$ for $1<d<e^s$ by (4) and Gaussian
linearization. The same holds for $X$. Take $d$ slightly
smaller to absorb the linear terms.

After normalizing each tilted law, take two derivatives
in directions $l_1=e_1$, $l_2=(I+2C)e_1$ at zero in (5).
With $m_j=(I-C)l_j$ the result by Activity (15) is
$$
 a_R-\mathcal V_\lambda(R)
    =R^2\frac{\mathbb E[(m_1^tY)(m_2^tY)e^{Y^tCY}]}
                {\mathbb E e^{Y^tCY}}.                             \tag{7}
$$
The two vectors $\Lambda^{-1}m_j$ have bounded norm for small
$s$ by (6). Hence the numerator without its exponential is controlled by
the first moment of $\|\Lambda Y\|^2$. We will first prove
$\mathbb E[\exp(\|\Lambda Y\|^2)-1]=O(s)$, then control the
tilted tails separately.

Introduce nonnegative coefficients
$$
 D_\lambda(r)=\mathbb E\exp\left(\sum_{n\ge1}r^nY_n^2\right)
       =1+\sum_{k\ge1}d_k(\lambda) r^k .
$$
For $0<r<1$ we have $D_\lambda(r)\le\prod (1-r^n)^{-1/2}$
by (4). At $r=e^{-u}$ the logarithm of the product is at most
$\sum_{j\ge1}(2u j^2)^{-1}$ by expansion. Consequently
$d_k\le\exp(C_1\sqrt k)$ by taking $u=1/\sqrt k$.
The key improvement at the lower indices is
$$
     d_k(\lambda)\ \le\
             \sum_{m=1}^{k+1}\frac{1}{m!}
              \left(\frac{C_2 k^3\log^2(2k)}{\lambda}\right)^m
                   \qquad (k\ge1,\ \lambda>0).                    \tag{8}
$$

To deduce (1), first estimate $D_\lambda(e^{-s})-1$.
For $k>C_3 s^{-2}$ use $d_k\le e^{C_1\sqrt k}$ with $C_3$
sufficiently large, giving $O(e^{-c/s})$ in total.
For $k\le C_3 s^{-2}$ choose $B$ in (1) large enough to make
$u_k=C_2 k^3\log^2(2k)/\lambda\le sk/2$.
By (8), $d_k\le u_k e^{u_k}$, so the sum of these terms
is $O(\lambda^{-1}s^{-4}\log^2(2/s))=O(s)$.

Thus the denominator in (7) differs from one by $O(s)$,
and the tilted and original $Y$ laws are within $O(s)$ in
total variation. The untilted expectation of $(m_j^tY)^2$
is $O(s)$ from (6) and $\mathbb E\|\Lambda Y\|^2=O(s)$.
The normalized tilted law also has a uniform Gaussian tail
on these linear forms. Indeed set $l=-iu l_j$, $u$ real, in
(5) and divide by its value at zero. The characteristic
function of the normalized $X$ law has modulus at most one, so
$$
   \mathbb E_{\rm tilted} e^{u m_j^tY}
       \le \exp(u^2 l_j^t(I-C)l_j/4)\le \exp(C_4u^2).
$$
Cut each square at $C_5\log(2/s)$ with $C_5$ sufficiently
large. The tilted tail costs $O(s)$ and the truncated part
costs $O(s\log(2/s))$ by total variation. Using Cauchy–Schwarz
in (7) proves (1) subject to (8).

## 2. The inverse in the sine basis

Use $z=e^{i\theta}$, $x=\cos\theta$, $d=i\sin\theta$,
$Jz^n=\operatorname{sgn}(n)z^n$ and $\Pi f=[f]_0$ the
constant coefficient. Write
$$
  A_u=\tfrac12(e^u J e^{-u}+e^{-u}J e^u),
  \qquad v=Ju=i\sum_{n\ge1} u_n\sin(n\theta),\qquad c=\cosh v .
$$
For now work coefficientwise in the $u_n$, grading each with
weight $n$. The perturbed sine operator $L_o+H(u)$ of Activity
is $d A_u$ on odd Laurent polynomials. The following identities
give its inverse with the even section convention.
$$
 A_u A_v=I-(\cosh u)\Pi c,\qquad
 R_u p=A_v(p/d)+[c p/d]_0\, c h,\qquad h=x/d.                      \tag{9}
$$

For multiplication $P$ with only nonnegative, respectively
only nonpositive, frequencies,
$JPJ=P\mp[J,P]-[P]_0\Pi$, by the signs of the row and column
indices. In $A_u A_v$ each middle multiplier
$e^{\delta v-\epsilon u}$, $\epsilon,\delta=\pm1$, is one-sided
with constant coefficient one. The commutator terms after
multiplication by the two outer factors are
$$
  \epsilon\delta
    (e^{\epsilon u}J e^{-\epsilon u}-e^{\delta v}J e^{-\delta v}).
$$
They sum to zero. This proves the product identity in (9).

Use the distributions
$\Delta=\sum_{j\in\mathbb Z}z^{2j}$, $h=-J\Delta$.
Then $d h=x$, and $e^{\pm v}\Delta=\Delta$ since $v$ vanishes
at the endpoints. Hence $A_v\Delta=-c h$, and $R_u p$ in (9)
is $A_v(q-\Delta[c q]_0)$ where $q=p/d$ is an even polynomial.
This gives $d A_u R_u p=p$ by the first identity and $d\Delta=0$.

Use the orthonormal basis $\phi_j=\sqrt2\sin(j\theta)$,
$j\ge1$, for $d\theta/\pi$ on $(0,\pi)$. Put $L=dJ$ on
this space and let $G$ be the skew tridiagonal with subdiagonal
$(j+1/2)/2$ at position $(j+1,j)$, so the background in
Activity §2 is $L+\lambda^{-1}G$.
Each positive weight term of $d A_u-L$ is supported inside
the first $w+1$ indices for weight $w$. In fact in
$e^u[J,e^{-u}]$ a term at frequency displacement cost $w$
must pass through a change of sign or zero, so the input
and output absolute indices sum to at most $w$ before the
one final shift by $d$.

Consequently the inverse of the even leading section of size
$M=2k+2$ agrees with the restriction of $R_u$ through weight
$2k$. To see this first enlarge to arbitrary even size. A
tridiagonal tail of even size connects by just one edge and
has zero Schur correction. The assertion therefore reduces
to agreement at all sufficiently large even sizes on the
fixed columns in question. This follows from (9) since
$(c-1)h$ is Laurent polynomial at each weight, and the only
remaining infinite tail is a multiple of $h$, supported on
even indices. The first omitted index is odd, so no entry
from that tail is needed in the equation. This argument also
applies to the unperturbed inverse and to Pfaffian ratios
with the same tail.

For independent standard real normals $g_n$ make the
substitution
$$
        u_n=-i\sqrt{2/n}\,r^{n/2}g_n,\qquad
        v(\theta)=\sum_{n\ge1}\sqrt{2/n}\,r^{n/2}g_n\sin(n\theta).
                                                                    \tag{10}
$$
Use $r^{1/2}$ formally. Formula (3) and the Pfaffian
expansion of Activity §§3–4, including its value
$M_\infty(u)=e^{w^tw/4}$, show that
$$
 d_k(\lambda)=[r^k]\,
 \frac{1}{P_M(\lambda)}
 \mathbb E_g\left[
   \frac{\operatorname{Pf}((d A_u+\lambda^{-1}G)_M)}
        {\operatorname{Pf}((d A_u)_M)}
              \right],\qquad
 P_M(\lambda)=\prod_{j=1}^{M/2}\left(1+\frac{2j-1/2}{\lambda}\right).
                                                                    \tag{11}
$$
Indeed the Gaussian integral on the left of (3) gives
$D_\lambda(r)$ termwise, and the denominator $P_M$ comes
from the unique matching in the two tridiagonal backgrounds.
No term of weight above $2k$ is needed.

Apply Activity (5) to the numerator ratio of (11) and use (9)
coefficientwise. Its expectation, through $r^k$, equals
$$
  \sum_{\substack{I\subset\{1,\ldots,M\}\\ |I|=2m,\ m\ge0}}
       (-1/\lambda)^m \operatorname{Pf}(G_I)
                  \mathbb E_g\operatorname{Pf}((R_u)_I).          \tag{12}
$$
Here $I$ denotes a principal submatrix. To prove (8) we give a
holomorphic realization of the last expectation, and estimate
it on complex circles in $r$.

## 3. From the inverse kernel to an ellipse

For $0<\theta,\beta<\pi$ put $a=\tan(\theta/2)$,
$b=\tan(\beta/2)$. At distinct angles the kernel of $R_u$
with measure $d\beta/\pi$ is
$$
 R_u(\theta,\beta)=
   \frac{1}{4\sin\theta\sin\beta}
   \sum_{\epsilon,\delta=\pm1}
       e^{\epsilon v(\theta)+\delta v(\beta)}
             \frac{\epsilon a-\delta b}{\epsilon a+\delta b}.       \tag{13}
$$
Indeed $J$ has kernel $i\cot((\theta-\beta)/2)$ with normalized
full-circle measure, in the principal value sense. This follows
by damping mode $n$ by $\rho^{|n|}$ and taking $\rho\uparrow1$.
Fold at the real axis for the even input $p/d$ in (9), then
include the last term there. With $x=\cos\theta$, $y=\cos\beta$
one obtains
$$
 \frac{-(1-xy)\cosh v(\theta)\cosh v(\beta)
       +\sin\theta\sin\beta\sinh v(\theta)\sinh v(\beta)}
      {\sin\theta\sin\beta\,(x-y)} ,
$$
which gives (13) by the half-angle formulas.

Let $I=\{j_1<\cdots<j_n\}$ with $n=2m>0$. Antisymmetry gives
$$
 \operatorname{Pf}((R_u)_I)=
  \int_{\theta_1<\cdots<\theta_n}
   \det[\phi_{j_a}(\theta_i)]_{i,a}
    \operatorname{Pf}[R_u(\theta_i,\theta_j)]_{i,j}
              \prod_i\frac{d\theta_i}{\pi}.                       \tag{14}
$$
All angles range in $(0,\pi)$, and the kernel on the diagonal
is set to zero. For a bounded skew kernel this follows by
expanding and antisymmetrizing over the full cube, then using
symmetry of the product. For (13) first cut away the endpoints
and a symmetric strip about the diagonal of each pair. In
each matrix element the two test functions can be
antisymmetrized. After division of each row by its sine the
resulting determinant is polynomial in the cosines and
divisible by their Vandermonde. This cancels every denominator
$x-y$ from a matching. Thus the cutoffs can be removed both
for single matrix entries and for (14), by dominated convergence
at each field order. To see agreement with the principal value
from $J$, its damped kernel is bounded by
$C/|\sin((\theta-\beta)/2)|$ away from the diagonal, with
the reflected analog on folding. The quotients $p/d$ for
sine polynomials are smooth. Subtracting the diagonal value
in the full-circle integral against this odd kernel gives
the ordinary symmetric principal value. Alternatively take
the symmetric cutoff on the full circle, for which the
reflected endpoint strips shrink to zero against the sine
tests. The term involving $h$ uses $d h=x$, so it is ordinary
integration after multiplying by a sine.

Put $a_i=\tan(\theta_i/2)$. By multilinearity and Schur's
Pfaffian identity, the second factor in (14) is
$$
 \frac{1}{\prod_i 2\sin\theta_i}
   \sum_{\epsilon\in\{\pm1\}^n}
   e^{\sum_i\epsilon_i v(\theta_i)}
         \prod_{i<j}\frac{\epsilon_i a_i-\epsilon_j a_j}
                            {\epsilon_i a_i+\epsilon_j a_j}.       \tag{15}
$$
The Pfaffian identity itself follows by multiplying by all pair
sums. The resulting alternating polynomial is a scalar multiple
of the Vandermonde by degree. Send each successive positive
variable to a scale much smaller than the preceding one, so all
upper entries tend to one and the constant is fixed.

With (10), average each exponential in (15). Its replacement is
$$
  \exp\left(\sum_{l\ge1}\frac{r^l}{l}
                      \left(\sum_i \epsilon_i\sin(l\theta_i)\right)^2\right).
                                                                    \tag{16}
$$
This is analytic for $|r|<1$, locally bounded uniformly in
the angles at fixed $n$. With the determinant in (14) each
term of (15) is separately integrable, since at any pair its
pole is at most $2/|\cos\theta_i-\cos\theta_j|$ and the same
Vandermonde cancels all such factors. Thus (14) with (15)–(16)
gives the required analytic function of $r$, with Taylor
coefficients given by the formal rule (10).

For $z_i=e^{i\epsilon_i\theta_i}$ put
$$
     A_i=z_i+r/z_i,\qquad B_i=1/z_i+r z_i .
$$
These are the images of the two conjugate points under the
same exterior ellipse map, also when $r$ is complex.
The modulus of (16) times that of the pair product in (15) is
$$
 \left|\det\left[\frac1{A_i-B_j}\right]\right|^{1/2}
 \prod_i |A_i-B_i|^{1/2}
       \left|\frac{(1-r z_i^2)(1-r z_i^{-2})}{(1-r)^2}\right|^{1/4}.
                                                                    \tag{17}
$$
In fact the single-index terms of (16) give the fourth roots.
For a pair, the original ratio in modulus is
$|z_i-z_j|/|z_i-1/z_j|$. Expanding $\log(1-w)$, the pair
part of (16) multiplies this in modulus by
$$
  \left|\frac{(1-r z_i z_j)(1-r/(z_i z_j))}
                 {(1-r z_i/z_j)(1-r z_j/z_i)}\right|^{1/2}.
$$
Together these give the square root of
$\left|(A_i-A_j)(B_i-B_j)/((A_i-B_j)(B_i-A_j))\right|$.
Use the Cauchy determinant to obtain (17). The single-index
product in (17), including $|A_i-B_i|^{1/2}$, costs at most
$2\sqrt{\sin\theta_i}$ per index.

## 4. Estimating the minors

Set $\xi_i=\log\tan(\theta_i/2)$, so
$d\theta_i=\sin\theta_i\, d\xi_i$, and use the matrix
$$
        T_{ij}=\frac{\sqrt{\sin\theta_i\sin\theta_j}}{A_i-B_j}.
$$
Thus after including the volume factors, the bound for each
sign term in (14)–(17) is a constant to the power $n$ times
$$
       |\det[\phi_{j_a}(\theta_i)]|\,|\det T|^{1/2}
                                 \prod_i d\xi_i .
$$

Put $h=(1-|r|)^{-1}$, $\delta_i=\min(1,\min_{j\ne i}|\xi_i-\xi_j|)$.
We have
$$
      |T_{ii}|\le h/2,\qquad
      |T_{ij}|\le\frac{h}{|\xi_i-\xi_j|}\quad(i\ne j).
$$
Indeed $|A_i-B_j|\ge h^{-1}|z_i-z_j^{-1}|$.
The latter chord divided by $\sqrt{\sin\theta_i\sin\theta_j}$
is either $2\cosh((\xi_i-\xi_j)/2)$ or
$2|\sinh((\xi_i-\xi_j)/2)|$, the first case on the diagonal.
The matrix with entries $\sqrt{\delta_i\delta_j}T_{ij}$ has
every row norm at most $C h$. For a fixed $i$, the intervals
centered at the other $\xi_j$ of lengths $\delta_j/2$ are
disjoint and lie at distance at least $3\delta_i/4$ from
$\xi_i$. Integrate $|\xi_i-u|^{-2}$ on them to get
$\sum_{j\ne i}\delta_j/|\xi_i-\xi_j|^2\le C/\delta_i$.
By Hadamard's inequality
$$
 |\det T|^{1/2}\le
       (C h)^m\prod_{i=1}^n\delta_i^{-1/2}
    \le(C h)^m\prod_{i=1}^{n-1}\frac1{\min(1,\xi_{i+1}-\xi_i)}.     \tag{18}
$$
Each gap in the sorted list was used at most twice.

Adjoin endpoints $\theta_0=0$, $\theta_{n+1}=\pi$.
Omit a largest of the $n+1$ angular gaps, say the one after
$\theta_j$. On the left take row differences of the sine
determinant toward zero. On the right take row differences
toward $\pi$. The two endpoint rows used in the differences
are zero. These triangular operations give
$$
   |\det[\phi_{j_a}(\theta_i)]|\le
   (C\sqrt n)^n\prod_{0\le i\le n,\ i\ne j}
                      \min(1,M(\theta_{i+1}-\theta_i)).           \tag{19}
$$
The omitted gap is at least $\pi/(n+1)$, so its cost in (18)
is $O(n+1)$ if internal. It also bounds all the variables
on the left from above by $C\log(2M)$ in $\xi$, and those
on the right from below by $-C\log(2M)$.

To integrate the remaining factors, on the left start at
$\xi_j$ and go downwards. For fixed preceding $\xi_*$, including
$-\infty$ at the endpoint, the cost per integration is at most
$$
 \int_{\xi_*}^{C\log(2M)}
       \frac{\min(1,2M e^\xi,M(\xi-\xi_*))}
            {\min(1,\xi-\xi_*)}\,d\xi
              \le C'\log(2M).
$$
Indeed $\theta\le 2e^\xi$ and $d\theta/d\xi\le1$.
For $\xi-\xi_*<1$ use the two terms $1,M(\xi-\xi_*)$.
Otherwise use $1,2M e^\xi$. The same bound applies by reflection
on the right. Dropping all other ordering restrictions between
the two groups is valid for this upper bound.

Summing over gaps and signs, with $n=2m$, proves
$$
    \left|\mathbb E_g\operatorname{Pf}((R_u)_I)\right|
        \le \big(C h\,m\log^2(2M)\big)^m .
$$

In (12), $\operatorname{Pf}(G_I)$ is zero unless $I$ is
covered by $m$ disjoint adjacent pairs. Such a cover is unique
if it exists. There are at most $M^m/m!$ choices and the
Pfaffian is bounded by $M^m$. For $k\ge1$ the empty set
has no coefficient at $r^k$. For each $1\le m\le k+1$ take
the Cauchy estimate on $|r|=e^{-m/k}$, costing $e^m$ with
$h\le C k/m$. As $P_M\ge1$ and $M=2k+2$ this gives
$$
      d_k\le
       \sum_{m=1}^{k+1}\frac{1}{m!}
         \left(\frac{C_2 k^3\log^2(2k)}{\lambda}\right)^m .
$$
This proves (8) and hence the asserted bound.
