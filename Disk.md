# A single limit for the conjugate-pair restriction

Informal proof, December 28. Use the notation of [Spin](Spin.md).
We now keep the original Vandermonde power and restrict the choices to
**one per conjugate pair**. In this note use a slower approach to the boundary,
$$
  D=2^m,\quad k=\lceil m^{1/100}\rceil,\quad R=1+1/k,\quad
        s=\log R,\quad h=R^D,\quad Q=P_m .
$$
The data are algebraic at every step. The unrestricted signed covariance
of $L,\bar L$ still tends to $a=|M|/\pi$ by the same proof as in Spin §2.
The restricted probability is proportional to $|\Delta|^2$, and
$$
     \boxed{\displaystyle\lim_{m\to\infty}
                \operatorname{Var}(\Im L)=\frac7{16}.}
$$
In fact $\Im L$ tends to a centered Gaussian of that variance, with
convergence of every moment. On this restricted space $\Re L$ is
constant and this variance is exactly the mixed covariance.
Both answers use the same roots of $Q^2+h^2$. The relation of these
statistics still requires care since the unrestricted weights can
be complex.

## Circle calculation

Take an even integer $D$, $\theta_j=(j+1/2)\pi/D$, $0\le j<D$.
Choose signs $\epsilon_j=\pm1$ with probability proportional to
the squared modulus of the Vandermonde on $e^{i\epsilon_j\theta_j}$.
For any fixed finite collection of positive integers $k$ we obtain
independent real Gaussian limits of variance $k/2$ for
$$
             Y_k=\sum_j\epsilon_j\sin(k\theta_j).
$$
We first prove this coefficient by coefficient. Let
$f(\theta)=\sum_{n=1}^N f_n\sin(n\theta)$ and
$U=e^f$. The generating function is
$Z_D(f)=\mathbb E\exp(\sum f_n Y_n)$.

## 1. Pfaffian

Write $t_j=\tan(\theta_j/2)$, $x_j=\cos\theta_j$ and
$s_j=\sin\theta_j$. The weight, up to a constant, equals
$$
 \prod_{i<j}\frac{\epsilon_j t_j-\epsilon_i t_i}
                   {\epsilon_j t_j+\epsilon_i t_i}
     =\operatorname{Pf}\left(\frac{\epsilon_j t_j-\epsilon_i t_i}
                                   {\epsilon_j t_j+\epsilon_i t_i}\right).
$$
Indeed the square of the chord has numerator proportional to
$(\epsilon_j t_j-\epsilon_i t_i)^2$, and multiplication of the
difference by the sum gives $t_j^2-t_i^2$. The second identity
follows by clearing the product of sums in the Pfaffian. The
resulting polynomial is alternating of the minimal degree.
The factor is one by making consecutive positive variables have
successive ratios tending to infinity, since the skew matrix with
ones above the diagonal has Pfaffian one by expansion on the
first row.

Each variable occurs once per term of the Pfaffian. Summing
independently over signs gives
$$
 Z_D(f)=\frac{\operatorname{Pf}
       (C_f A C_f+S_f B S_f)}{\operatorname{Pf}(A)},
 \qquad
 A_{ij}=\frac{1-x_i x_j}{x_i-x_j},\qquad
 B_{ij}=\frac{-s_i s_j}{x_i-x_j},                                  \tag{1}
$$
where both diagonals are zero, and $C_f,S_f$ are diagonal matrices
of $\cosh f,\sinh f$ on the upper nodes. Indeed the original
entries are $A_{ij}+\epsilon_i\epsilon_j B_{ij}$.

## 2. A nearest-neighbor matrix

Extend to the reflected full circle grid, let $e_n=e^{in\theta}$,
and take $e_{n+2D}=-e_n$. Reflection $*$ takes $e_n$ to $e_{-n}$
without conjugating scalars. The even subspace has basis
$1,e_n+e_{-n}$ for $1\le n<D$, the odd subspace has
$e_n-e_{-n}$ for $1\le n\le D$. Set
$$
 L_D e_n=c_{n+1/2}e_{n+1}-c_{n-1/2}e_{n-1},
 \qquad c_q=(\operatorname{sgn}q-q/D)/2\quad(0<|q|<2D)
$$
using periodic extension of $c_q$ with period $2D$. On even
inputs the operator is $A/D$ in node coordinates. On odd inputs
it is $-B/D$. Thus, with $P_e$ the even projection, (1) gives
$$
        Z_D(f)^2=
        \det\left[(L_D|_e)^{-1}P_e U L_D U^{-1}|_e\right].          \tag{2}
$$

To verify the two actions, let $K_{ij}=1/(x_i-x_j)$ off
the diagonal and zero on it. For $0\le n\le D+1$ we have
$$
 K\cos(n\theta)=\frac{x\cos(n\theta)}{2\sin^2\theta}
                  +(n-D)\frac{\sin(n\theta)}{\sin\theta}.
$$
For $n=0$ use $T_D''/(2T_D')$ at the zeros of the Chebyshev
polynomial $T_D$. For the other terms the average over $j$ of
$(T_n(x)-T_n(x_j))/(x-x_j)$ is $\sin(n\theta)/\sin\theta$ for
$x=\cos\theta$, by the Chebyshev recurrence and the vanishing
cosine means. At $x=x_i$ restore the diagonal derivative.
Now
$A=\operatorname{diag}(s^2) K+x\mathbf1^t-\operatorname{diag}(x)$
and $B=-\operatorname{diag}(s)K\operatorname{diag}(s)$.
Use $2\sin\theta\sin(n\theta)=\cos((n-1)\theta)-\cos((n+1)\theta)$
in the odd action. The two trigonometric recursions give exactly
the displayed $L_D$, including the endpoint modes.

## 3. Passing to low frequencies

On all integer Fourier modes write
$$
 L e_n=\tfrac12\big(\operatorname{sgn}(n+1/2)e_{n+1}
                    -\operatorname{sgn}(n-1/2)e_{n-1}\big)
       =(\cos\theta\,\Pi_0+i\sin\theta\,J)e_n,
$$
where $\Pi_0$ extracts the constant term and $J e_n=\operatorname{sgn}(n)e_n$.

At each fixed total degree $k$ in the coefficients of $f$,
$$
           P_e U L_D U^{-1}|_e - L_D|_e
$$
is supported in the first $2kN+4$ rows and columns for large
$D$. In that block it is exactly the corresponding perturbation
for $L$. Indeed the odd commutators with $f$ do not contribute.
Locally in frequency away from zero the coefficients of $L_D$
are affine, including through the wrap at $D$. A first commutator
of such a tridiagonal matrix with a Laurent multiplication has
constant diagonals and a second commutator vanishes. Near frequency
zero the difference $L_D-L$ itself has affine coefficients.
This proves both assertions by the finite bandwidth of $f$ and
the iterated commutator formula.

Take an even block size $b>2kN+6$ fixed. For $D>b$ the
upper $b$ square block of $(L_D|_e)^{-1}$ is the inverse of
the upper $b$ square block of $L_D|_e$. In orthonormal coordinates
the remaining tridiagonal skew matrix is invertible since it is
of even size with nonzero off-diagonal entries. Its inverse is
skew too, hence has zero diagonal, so the single link to the
first block gives zero Schur correction. The same conclusion
holds in the indicated unnormalized basis. Thus (2) through
degree $k$ has a limit given by the first $b$ modes using $L$,
since its finite leading block is also invertible.

## 4. Factorization of the limiting determinant

The even Laurent polynomial $F=P_e U L U^{-1}p$ for an even
input $p$ satisfies $F(0)=-F(\pi)$ in the angular variable, since
$f$ is odd. Interpret this assertion and the following operators
coefficientwise in $f$. Write $a=P_{\ge0} U^{-1}p$ for the
nonnegative Fourier part and $a_0=[a]_0$. The inverse of $L$ on
this output is
$$
       (L|_e)^{-1}F=a_0+J\frac{F-\cos\theta\,a_0}{i\sin\theta}.
$$
Indeed $F(0)=a_0$, and dividing by $i\sin\theta$ here gives an
odd Laurent polynomial. The formula gives a genuine polynomial
inverse on every column of the perturbation. Thus using this
inverse to compute the determinant gives exactly the finite-block
limit above through each fixed order, by enlarging $b$ to contain
these polynomial solutions.

For even inputs use coordinates $p=p_0+\sum_{j>0}p_j(e_j+e_{-j})$.
Since $JU^{-1}p=2a-U^{-1}p-a_0$, the positive coordinates of
$(L|_e)^{-1}F$ are those of
$$
              Ua-(Ua)^*+
           \left(\frac{\cos\theta(\cosh f-1)}{i\sin\theta}
                       -\sinh f\right)a_0 .
$$
The last term is a shear of the unchanged constant coordinate.
Again its coefficients are Laurent polynomials. It contributes
determinant one. It remains to compose the two maps
$$
          p\longmapsto a,\qquad
          a\longmapsto\left(a_0,
                 \big([Ua-(Ua)^*]_j\big)_{j>0}\right).             \tag{3}
$$


Let $g=\sum f_n e_n/(2i)$ and $w=-g-g^*$. Then $f=g-g^*$,
$U=\exp w\,\exp(2g)$ with $w$ even. Let $T(b)$ be the Toeplitz
matrix of multiplication by $b$ compressed to nonnegative modes.
For even $b$ let $E(b)$ denote multiplication on even functions
using coordinates $([p]_0,(2[p]_j)_{j>0})$. Use $O(b)$ for
multiplication on odd functions in coordinates $([p]_j)_{j>0}$.
For Laurent polynomials these agree with the corresponding
Toeplitz matrices away from a finite corner.

The algebraic transpose of the first map in (3) sends an analytic
polynomial $d$ to
$$
           \left([Ud]_0,\big([Ud]_j+[Ud]_{-j}\big)_{j>0}\right)
$$
since $U^{-1}=U^*$. This is exactly
$\exp E(w)\exp(2T(g))$ by factoring off the even multiplier after
analytic multiplication. The second map in (3) equals
$\exp(0\oplus O(w))\exp(2T(g))$ since for $d=e^{2g}a$ one has
$d_0=a_0$ and $Ua-(Ua)^*=e^w(d-d^*)$. Consequently
we want the determinant of
$$
      \exp(0\oplus O(w))\,\exp(2T(g))\,
                 \exp(2T(g^*))\,\exp(E(w)^t).                    \tag{4}
$$
The output shear is supported on a finite corner to each
order. The product (4) is the identity plus such a corner, since
its four Laurent symbols multiply to one.

## 5. Evaluating the determinant

Write $A_i$ for the four exponents of (4), in order from left
to right. Insert a scalar $t$ multiplying them all. The sum
$\sum_i A_i$ and all commutators $[A_i,A_j]$ have finite support.
The logarithm of the determinant is
$$
 t\,\operatorname{Tr}\left(\sum_i A_i\right)
    +\frac{t^2}2\sum_{i<j}\operatorname{Tr}[A_i,A_j].
$$
In fact, differentiate the product and multiply by its inverse
on the right. Each summand is the conjugate of $A_j$ by its
preceding factors. At order zero we take the trace after
summing, at order one we get the indicated commutators, and
every further term is a commutator with a finite matrix, of
trace zero. All traces of the logarithmic derivative can be
taken in sufficiently large finite blocks at each order.

The linear term is zero since the two multipliers have diagonals
$-w_{2j}$ and $w_{2j}$ for $j>0$, with the constant entries zero.
For commutator traces one can discard finite corners, leaving
the symbols $w,2g,2g^*,w$. All terms involving $w$ cancel.
For the remaining term use the unilateral shift to get
$$
   4\operatorname{Tr}[T(g),T(g^*)]=-4\sum_{n>0} n g_n^2.
$$
Taking the square root in (2) with constant term one gives
$$
             \lim_{D\to\infty}\log Z_D(f)
              =-\sum_{n>0} n g_n^2=\tfrac14\sum_{n>0}n f_n^2      \tag{5}
$$
coefficient by coefficient. This proves the Gaussian assertion
by the method of moments, since the Gaussian is moment determinate.

## 6. Uniform bounds on a shrinking strip

To move the nodes by the exterior map we will need an exponential
change of measure involving all Fourier modes. For the rest of the
proof $s\asymp(\log D)^{-1/100}$. Use a real or complex odd $f$
analytic on $|\Im\theta|\le\rho=s/32$ with supremum $A$. Write
$S(f)=\sum n f_n^2/4$. We prove the following two estimates, uniformly
for large $D$:
$$
 \begin{aligned}
 Z_D(f)&=\exp S(f)\big(1+O(D^{-1/2})\big)
                     &&\text{for }A\le\sqrt{\log D},\\
 \log Z_D(f)&\le S(f)+\delta s^2 A^2+C_\delta s^{-4}
                     &&\text{for real } f,\quad \delta>0 .         \tag{6}
 \end{aligned}
$$
Here and below constants in $O$ may be increased for any
fixed comparison constants in the assumption on $s$.

### The infinite matrix

Use orthonormal coordinates $1,(e_j+e_{-j})/\sqrt 2$ on the even
space. Let $N$ be the normalized infinite operator of §4 including
the shear, so $P_e U L U^{-1}|_e=(L|_e)N$. Define
$H=\operatorname{diag}(\sqrt2,1,1,\ldots)$, and denote the even
multiplier by $w$ in orthonormal coordinates by $E_0(w)$. Then
$$
   N=(I+u e_0^t)\exp(0\oplus O(w))H^{-1} W H\exp E_0(w),
 \qquad W=\exp(2T(g))\exp(2T(g^*)).                                \tag{7}
$$
Indeed the change from positive coordinates to orthonormal
ones is $\sqrt2 H^{-1}$, as is the change from orthonormal
to sum coordinates. The even multiplier in orthonormal coordinates
is symmetric under transpose. The column $u$ is the shear from §4
after changing coordinates and $u_0=0$.

The operator $N-I$ is trace class. More precisely,
$$
            |(N-I)_{jk}|\le s^{-C} e^{CA-cs(j+k)},\qquad
            \|N^{-1}\|\le C e^{C(1+A)/s}.                           \tag{8}
$$
For the entry estimate return to §4 before factoring.
The positive coordinates before adding the shear can be
obtained from $P_o U J U^{-1}p$ by restoring the term
$\sinh(f)a_0$ there, where $P_o$ is odd projection. The
identity $U J U^{-1}-J=U[J,U^{-1}]$ forces one convolution
to cross frequency zero. Fourier coefficients of $U^{\pm1}$
are bounded by $e^{A-\rho|j|}$, giving (8) by summing the
geometric tails. The constant row and the one-column terms
composed with that row have the same bound. For division by
$\sin\theta$ use the horizontal edges of the strip with
$|\sin\theta|\ge\sinh\rho$ and removability at zero and $\pi$.
For the inverse use (7), $\sum |f_n|\le C A/s$ and
$(I+u e_0^t)^{-1}=I-u e_0^t$.

It follows that $\det N=\exp(2S(f))$. In fact (8) gives
local analyticity in trace norm for $N-I$ on scaling $f$,
and one can first use §5 for trigonometric polynomials, then
analytic continuation in the scaling parameter and then
approximation on a smaller strip.

### Control of large singular values

For real $f$ the two outer multipliers in (7) are unitary
since $w$ is even and purely imaginary. Write $T=\exp(2T(g))$,
analytic multiplication on the Hardy space. Then $W=TT^{-\dagger}$
where $\dagger$ is Hilbert adjoint, since $g_n$ are imaginary.
Also $T^\dagger T\ge TT^\dagger$ since the adjoint is compressed
conjugate multiplication. Hence
$$
     W^\dagger W=T^{-1}T^\dagger T T^{-\dagger}\ge I,\qquad
                 \det(W^\dagger W)=e^{4S(f)} .
$$
For the determinant, put $V=2T(g)$ and use
$W^\dagger W=e^{-V} e^{V^\dagger} e^V e^{-V^\dagger}$.
The trace computation of §5 gives
$\operatorname{Tr}[V^\dagger,V]=4\sum n|g_n|^2$.
Here the commutator is trace class by the exponential Fourier
bounds, or directly by counting entries of the Hankel matrix
for the discarded negative modes. The differentiation applies
to an actual determinant since the product differs from the
identity by a trace-class operator, analytically under scaling.
For instance integrate the derivative of conjugation twice to
express the error in commuting two exponentials in terms of
their additive commutator.

For any leading compression $N_b$ of size $b$ this proves
$$
              \sum_{j=1}^b\log^+ s_j(N_b)
                         \le 2S(f)+C(1+A)/s,                       \tag{9}
$$
with $s_j$ denoting singular values. Indeed the left side is
the log of the largest exterior power norm, hence subadditive
on products and nonincreasing under orthogonal compression.
For $W$ every exterior power has norm at most $e^{2S(f)}$
by the spectral theorem and $W^\dagger W\ge I$.
The two $H$ factors and the shear cost at most the stated
error since each can have at most one singular value above one.

## 7. Finite determinant comparison

Set $M_D=P_e U L_D U^{-1}|_e$ and $L_D'=L_D|_e$. For
$A\le s^{-2}\sqrt D$ take $b$ the least even integer above
$C_1 s^{-1}(A+\log D)$ for a sufficiently large absolute
$C_1$. Thus $b<D/2$ for large $D$. Write $\iota$ for inclusion
of the first $b$ coordinates and $L_b$ for the leading $b$
section of $L|_e$. We have
$$
     M_D=L_D'+\iota L_b(N_b-I)\iota^\dagger+E_D,\qquad
                         \|E_D\|\le D^{-30}.                        \tag{10}
$$

Here are localization details. In the even compression one
can average the two conjugations by $U$ and $U^{-1}$ by
reflection. Truncate both multipliers to Fourier degree
$\lfloor b/10\rfloor$. The error in either finite or infinite
conjugation is bounded by $C s^{-C}e^{CA-csb}$ by the
coefficient bound of §6. This works on the grid by unitarity
of its signed shifts. Away from zero lift the indices to a
consecutive interval avoiding the jump of the affine coefficients,
including through the seam at $D$. On the whole line the affine
operator is a Laurent multiplication plus
$$
  -\frac{W_1\mathcal D+\mathcal D W_1}{2D},\qquad
   W_1=i\sin\theta,\qquad\mathcal D e_n=n e_n .
$$
Averaging the two exact conjugations leaves this operator
unchanged since the derivative term added is linear in $f'$.
For input at distance more than $b/10+2$ from zero we can
use this identity on the affine extension and restore the
truncations there. The same exponential error estimate holds
per column because the coefficient growth off the interval is
at most linear in the discarded shifts. For inputs closer to
zero split off this linear part and use $L$ for the remaining
operator, with all truncated paths contained within the first
$b$ absolute frequencies. The same argument localizes the
infinite perturbation. Summing these errors costs at most a
polynomial factor in $D$. Finally replacing the leading section
of $(L|_e)(N-I)$ by $L_b(N_b-I)$ costs another exponentially
small error by (8). This proves (10).

The skew tridiagonal $L_D'$ has subdiagonal entries
$l_j=(1-(j+1/2)/D)/2$ multiplied by $\sqrt2$ at $j=0$.
Reordering by parity gives a bidiagonal block with diagonal
$l_{2j}$ and superdiagonal $-l_{2j+1}$. Its inverse entries
are products of ratios $l_{2j+1}/l_{2j}\le1$ times one
reciprocal diagonal. Hence $\|(L_D')^{-1}\|\le C D^2$
and either leading inverse, finite or limiting, has norm
$O(b)$. By the Schur argument of §3 the leading block of the
inverse equals the inverse of the leading block.

Set $F_b=\iota^\dagger(L_D'+E_D)^{-1}\iota L_b$. This differs
from $(\iota^\dagger L_D'\iota)^{-1}L_b$ by $O(D^{-26})$.
In particular
$$
       \|F_b^{-1}-I\|\le C b^2/D,\qquad
                \left|\log|\det F_b|\right|\le C b^2/D.
$$
Use the $O(b/D)$ difference between leading tridiagonal
sections for the first bound, and for the second take the
product of the even subdiagonal entries squared in the
unperturbed determinant ratio. The inverses of the two factors
are polynomially bounded so the $D^{-26}$ error is harmless.
The determinant lemma now gives
$$
  Z_D(f)^2=\det(I+(L_D')^{-1}E_D)
               \det F_b\,\det(N_b+F_b^{-1}-I).                      \tag{11}
$$

For $A\le\sqrt{\log D}$ we have $b=D^{o(1)}$ and
$\|N^{-1}\|\le D^{o(1)}$. Extend $N_b$ by the identity.
By (8) the trace norm of the truncation error is at most $D^{-20}$
on increasing $C_1$. The trace norm of the added perturbation
$F_b^{-1}-I$ is $O(b^3/D)$. Factoring out $N$ thus gives the
first estimate of (6) since $\det F_b=1+O(b^3/D)$ here.
The square root has the required sign by continuity along the
segment from zero to $f$, with the same relative bound.

For real $f$ in the whole range of (10), use (9) in (11).
Each singular value increases by at most $C b^2/D$,
so the log absolute determinant increases over the bound
in (9) by at most $C b^3/D$, even when small singular values
occur. Thus
$$
                \log Z_D(f)\le S(f)+C(1+A)/s+C b^3/D .
$$
This implies the second estimate of (6) on this range by
Young's inequality and $s^{-7}/\sqrt D\to0$.

### Larger real sources

The discrete circular unitary ensemble on the $2D$ roots of $-1$ assigns each $D$-subset probability $|\Delta|^2/(2D)^D$ by Fourier orthogonality. The conditioning event of one per conjugate pair has probability at least $2^{-D}$ because the alternating subset of all roots of $z^D=i$ alone has that probability. Hence for real $f$,
$$
 \log Z_D(f)\le D\log2+\log\det\left[\frac1{2D}
       \sum_{\zeta^{2D}=-1}\zeta^{j-k}|e^{g(\zeta)}|^2\right]_{0\le j,k<D}.
$$
Here $|e^g|^2=e^f$ on the circle. For any analytic $H(z)=\sum_{n\ge0}H_n z^n$ and $r=e^{1/D}$ inside its radius, Cauchy–Schwarz on each residue class modulo $2D$ gives
$$
 \frac1{2D}\sum_{\zeta^{2D}=-1}|H(\zeta)|^2
 \le (1-r^{-4D})^{-1}\sum_n |H_n|^2 r^{2n}.
$$
Apply this to $H=e^g p$ for all polynomials $p$ of degree below $D$. By the Gram determinant bound and extracting $r^j$ from the monomials, the log determinant above is at most
$$
 -D\log(1-r^{-4D})+D(D-1)\log r+\sum_{k\ge1}k |g_k|^2 r^{2k}.
$$
The final inequality here is the elementary strong Szegő upper bound on the continuous Gram determinant for $|e^{g(rz)}|^2$. Indeed expand the exterior product of $z^j e^{g(rz)}$ in monomial wedges. The squared coefficients sum over partitions of length at most $D$ of the squared Schur functions under the specialization $p_k=k g_k r^k$, by the complete symmetric function generating series and the Jacobi–Trudi determinant. Extending the sum to all lengths gives $\exp(\sum k |g_k|^2 r^{2k})$ by the Cauchy identity. All steps may first be taken in a radial formal variable and then summed by nonnegativity.

From the strip bound,
$\sum k|g_k|^2(r^{2k}-1)\le C A^2/(D s^3)$.
Thus for $A>s^{-2}\sqrt D$ the additional terms cost at
most $\delta s^2 A^2$ for all sufficiently large $D$. This
finishes the proof of (6).

## 8. From the circle to the actual orbit polynomial

Let $X$ be the exterior inverse of $Q^{1/D}$ from Spin §2.
Use the real symmetric Grunsky matrix $C$ of $X(Rw)/R$,
$$
 \log\frac{X(Rw)-X(Rv)}{R(w-v)}
   =-\sum_{n,k>0}\frac{C_{nk}}{\sqrt{nk}}w^{-n}v^{-k} .
$$
The logarithm is zero at infinity in either argument. We have
$$
 C=\Lambda C_0\Lambda,\qquad \Lambda_{nn}=e^{-sn/2},
 \qquad \|C_0\|\le1,\qquad C_{11}=1/(8R^2).                       \tag{12}
$$
Indeed $C_0$ is the corresponding matrix at radius $\sqrt R$,
which is in the chart for large $D$. For the contraction, if
$F$ is the normalized exterior map at that radius, take the
degree $n$ polynomial in $z$ given by $-\sqrt n$ times the
coefficient of $v^{-n}$ in $\log((F(v)-z)/v)$. At $z=F(w)$
it has expansion $w^n/\sqrt n+\sum_k(C_0)_{kn}w^{-k}/\sqrt k$.
By Green's formula the integral of the squared derivative of
any finite linear combination of these polynomials over the
enclosed domain with measure $dA/\pi$ equals
$\|v\|^2-\|C_0v\|^2$ for the coefficient vector $v$.
Finally the first column is $C_{n1}=\sqrt n\,b_n R^{-n-1}$ for
$X(w)=w+b_0+\sum b_n w^{-n}$, and $b_1=1/8$ by Spin §5.

Set $\xi_n=Y_n/\sqrt n$ where $Y_n$ are the sine variables
from the circle calculation. On the same sign strings let
$\mu_X$ use the images $X(R e^{i\epsilon_j\theta_j})$ and
$\mu_0$ the circular nodes, both with weight $|\Delta|^2$.
Then exactly
$$
 \frac{d\mu_X}{d\mu_0}=\mathrm{const}\cdot\exp(\xi^t C\xi),
     \qquad\Im L=d^t\xi,\qquad d=R(I-C)e_1 .                       \tag{13}
$$
Indeed take twice the real part of the Grunsky logarithm
summed over unordered pairs. The cosine sums are fixed, and
the omitted diagonal has fixed real part. This leaves the stated
quadratic in the sine sums. The second identity is the Laurent
expansion of $X$.

Throughout the rest of this section keep just the first
$K=\lceil 20(\log D)/s\rceil$ modes, denoting the sections by
the same letters. The omitted error in either exponent in (13)
is $o(1)$ uniformly over sign strings by (12),
$|\xi_n|\le D/\sqrt n$ and Cauchy–Schwarz. We will compare real
moment generating functions, so these errors cost a relative
$1+o(1)$ and the normalizing factors are positive.

### A Gaussian integral at varying radius

Take a standard real Gaussian vector $p$ in $\mathbb R^K$.
Using the positive and negative spectral parts of $C_0$ define
$$
   z=\big((C_0)_+^{1/2}+i(C_0)_-^{1/2}\big)p,\quad
   W^2=\sum_{n\le K}e^{-sn/2}|z_n|^2,\quad
   f_n=\frac{\sqrt2 e^{-sn/2} z_n+t d_n}{\sqrt n} .
$$
Here $t$ is any fixed real number and the $f_n$ are sine
coefficients. Since $\mathbb E_p zz^t=C_0$, the expectation
of $\exp(\xi^t C\xi+t d^t\xi)$ under $\mu_0$ is
$\mathbb E_p Z_D(f)$. The complex Gaussian integral is
absolutely convergent for fixed $D$ since there are finitely
many sign strings.

For the strip of §6 we have
$$
 A\le C_t s^{-1/2}(1+W),\qquad
 S(\Re f)\le\tfrac12 e^{-s/2} W^2+C_t(1+W).
$$
The first bound uses Cauchy–Schwarz and (12) on the column
$d$. Here $\Re f$ denotes taking real parts of the coefficients.
Hence for a sufficiently small fixed $\delta$ in (6), both
$|Z_D(f)|$ and $|\exp S(f)|$ are at most
$$
                  \exp\big((1/2-cs)W^2+C_t s^{-4}\big).
$$
We used $|Z_D(f)|\le Z_D(\Re f)$ and absorbed the linear term
into a small multiple of $sW^2$ and an $O_t(s^{-1})$ constant.
The real quadratic form $W^2$ in $p$ is positive semidefinite
of norm at most one and trace $O(1/s)$ by (12) and the spectral
construction. Thus
$$
           \mathbb E_p\exp\big((1/2-cs/2)W^2\big)\le e^{C/s^2},
$$
by diagonalizing and using $-\log(1-x)\le x/(1-x)$.
On $A>\sqrt{\log D}$ we have $W^2\ge c_t s\log D$, so the
contribution of this range to either integral is at most
$\exp(C_t s^{-4}-c_t s^2\log D)$. On the remaining range use
the relative bound in (6), giving absolute integrated error
$O(D^{-1/2}\exp(C_t s^{-4}))$. In particular
$$
                \mathbb E_p Z_D(f)
                   =\mathbb E_p\exp S(f)+o(e^{-B/s})                \tag{14}
$$
for every fixed $B>0$.

### The surviving coefficient

The right integral of (14) is elementary. It equals
$$
      \det(I-C)^{-1/2}
             \exp\left(\tfrac14 t^2 d^t(I-C)^{-1}d\right).
$$
Indeed write $\exp S(f)$ as an expectation of the linear
exponential on an independent real Gaussian with covariance
$I/2$, then integrate first over $p$. The interchange is
absolutely convergent since the real cross term has operator
norm at most $\|\Lambda\|<1$ in standard Gaussian coordinates.
The real Gaussian integral that remains has quadratic matrix
$I-C>0$. Its value at $t=0$ is at least $e^{-B/s}$ for some
fixed $B$, since $\|C\|_1\le\operatorname{Tr}\Lambda^2=O(1/s)$
in trace norm.

Taking the ratio to the integral at zero is therefore justified
by (14). The exponent simplifies exactly, even with the cutoff,
$$
        d^t(I-C)^{-1}d=R^2(1-C_{11})=R^2-1/8.
$$
This proves convergence of the real moment generating functions
to $\exp(7t^2/32)$. Bounded exponential moments on each real
compact interval give convergence of the moments as well.

The condition of one choice from each pair is crucial to (13).
Without it the cosines fluctuate too and the tilt has a complex
phase. This proof makes no assertion about the restricted model
at the faster approach $s\asymp D^{-1/2}$ of Spin §5.
[Exact tests](check_disk.py) compare enumeration with the
Pfaffian and the limiting determinant with (5) through order eight.
No Lean verification is claimed here.
