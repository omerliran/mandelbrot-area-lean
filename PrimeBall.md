# Two shifts and one large prime

Informal mathematics, December 28. This comparison works directly with
the [shifted root sum](CollisionRoots.md). Unlike the approach with
[cyclotomic orders](Horizontal.md), it needs no selected Frobenius
class. It uses ordinary integer vectors of polynomial radius, the
same vectors for both shifts. There is an explicit signed bias in the
largest prime factors of two resultants. All the smaller primes
together make a vanishing contribution. In §7 a fixed shear removes
the signed weight. In §8 a growing shear gives a leading term of
exactly two and its first correction determines the area.

This calculation was motivated by the [swarm discussion](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:af49abc183a0416a794ff3a30b30319cd96c656de6a9a12c64a251e09e2eda4a)
about comparing two estimates for the same arithmetic quantity,
as in [Rubinstein's outline](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf).
Here that quantity is a log norm averaged over an integer ball.

I have no independent evaluation of the large-prime bias. In particular
this is not a finite expression for the area. The proof uses standard
algebraic number theory and complex analysis and does not require a
hypothesis about zeros of zeta functions.

## 1. The finite calculation

Put $P_0(c)=c$, $P_{j+1}=P_j^2+c$, $D=2^m$ and

$$
 B_j=\prod_{\ell:\,\operatorname{bit}_\ell j=1} P_\ell,\qquad
 F_r=3P_m+r,\qquad r\in\{D^2,2D^2\}.
$$

Take $T=D^{500}$ and average **uniformly** over $z\in\mathbf Z[i]^D$
in the closed Euclidean ball of radius $T$. Let

$$
 A_z=\sum_{0\le j<D/2} B_{2j}(D z_{2j}+c z_{2j+1}),\qquad
 H(z)=T^{-2}\sum_{0\le j<D/2} (|z_{2j}|^2-|z_{2j+1}|^2).
$$

For $z\ne0$ form the positive integer

$$
 n_r(z)=3^{2(D-\deg A_z)}|\operatorname{Res}(F_r,A_z)|^2.
$$

Let $\Pi_r(z)$ be the largest prime factor of $n_r(z)$ if it exceeds
$L=(T/D^{80})^{2D}$, and one otherwise. Set $\Pi_r(0)=1$.
For sufficiently large $D$ there can be at most one prime factor
above that threshold, even counting multiplicities. Any such prime
is $1$ modulo four. My formula, in units of $\pi$, is

$$
 \boxed{\displaystyle
 \frac{|M|}{\pi}=
   \lim_{m\to\infty}\frac{D^2(D+1)}{4}
       \mathbb E\,H(z)\left(\log_2 \Pi_{D^2}(z)
                          -\log_2 \Pi_{2D^2}(z)\right).}                 \tag{1}
$$

For an entirely rational version, replace each $\log_2 p$ by
$(\operatorname{bitlength}(p^{D^5})-1)/D^5$. The change on the right
before taking the limit is $O(D^{-2})$. This is a finite counting
formula at each step up to the indicated error. I make no claim as to
the practicality of enumerating the ball.

## 2. The integral and the norm

Write $R=r/3$, let $b$ be a root of $F_r$ and $K=\mathbf Q(i,b)$.
The reciprocal polynomial is Eisenstein at 3 over the Gaussian
integers. Indeed 3 is inert, $3\nmid r$, and $P_m$ is monic with
zero constant term. Hence $[K:\mathbf Q]=N=2D$. The elements $3b^j$
for $j<D$ are integral. At places above 3, valuation normalized by
$v(3)=1$ gives $v(b)=-1/D$ by the leading term. Elsewhere $b$ is
integral. Consequently

$$
       n_r(z)=|N_{K/\mathbf Q}(3A_z(b))|
                 =\prod_{F_r(\beta)=0}|3A_z(\beta)|^2
$$

by the resultant formula. This never vanishes for $z\ne0$ since
$B_j$ is monic of degree $j$ and $F_r$ is irreducible.

Temporarily use **continuous** uniform volume on the same ball and
denote this expectation by $\mathbb E_0$. If $\ell$ is any nonzero
complex linear row and $S$ is the diagonal alternating sign matrix
starting with $+1$, then

$$
   \mathbb E_0 H(z)\log|\ell z|^2
        =\frac{\ell S\ell^*}{(D+1)\ell\ell^*}.                         \tag{2}
$$

Indeed scale to the unit ball. The squared radius has mean $D/(D+1)$.
The log of the radius and all constant terms drop out by trace zero.
On a random unit direction let $x$ be the squared projection onto
the direction of $\ell^*$. It has density $(D-1)(1-x)^{D-2}$ on
$(0,1)$, as follows by normalizing independent complex Gaussians.
Conditional averaging of the complementary direction gives a factor
$(Dx-1)/(D-1)$ multiplying $\ell S\ell^*/(\ell\ell^*)$.
Integrating this factor against $\log x$ gives $1/D$ by parts.

The rows for $3A_z(\beta)$ consist of pairs proportional to
$(D,\beta)$ because $B_{2j+1}=cB_{2j}$. Thus for
$J_r=\sum_{F_r(\beta)=0}|\beta|^2$,

$$
 \begin{aligned}
 (D+1)\mathbb E_0 H\log n_r
   &=\sum_{F_r(\beta)=0}\frac{D^2-|\beta|^2}{D^2+|\beta|^2}\\
   &=D-2J_r/D^2+O(D^{-3}).
 \end{aligned}                                                        \tag{3}
$$

Here $|\beta|\le3$ for large $D$, by the escape estimate. The point of
the factor $D$ in the even coordinates is to make the discarded
fourth-order terms small enough **in the sum**, without approximating
the angular distribution of the roots.

## 3. Geometry of the coefficient lattice

All bounds below hold for large $D$. Use the Euclidean coordinates
$z$ on $\mathbb C^D$ with the embedding $z\mapsto 3A_z(b)$ on the
Gaussian lattice. Denote the image of that lattice by $\mathcal L$
in the ring of integers $\mathcal O_K$.

For a root $\beta$ and $j<m$, iterating backwards gives
$|P_j(\beta)|\le 2 R^{2^{j-m}}$. Indeed $|\beta|\le 2R^{1/D}$, since for $|\beta|\ge2$ each
orbit modulus grows at least by squaring and dividing by two.
So with $x=R^{2^{j+1-m}}$ the backward step uses
$2x+|\beta|\le4x$. In particular
$|B_i(\beta)|\le D R\le D^3$ for $i<D$. Write
$V=(B_j(\beta))_{\beta,j}$. Both $\|V\|$ and $\|V^{-1}\|$ are at most
$D^5$. For the inverse, the [binary pairing](Reflect.md) gives

$$
 \sum_{F_r(\beta)=0}
       \frac{B_i(\beta)B_j(\beta)}{\beta P_m'(\beta)}
        =\mathbf1_{i+j=D}-R^{-1}\mathbf1_{i=j=0}.
$$

In the constant coefficient at infinity, adding $R$ to $P_m$ makes
no difference since the numerator degree is at most $2D-2$.
Dividing by $c$ adds just the residue at zero shown here.
Consequently the entries of column $\beta$ of $V^{-1}$ are
$-R/(\beta P_m'(\beta))$ at zero and
$B_{D-j}(\beta)/(\beta P_m'(\beta))$ at $j>0$.

To justify the derivative bound, all critical values of $P_m$ have
modulus at most two. For a regular radius above two the polynomial
sublevel set is connected, since each component contains a zero and
all zeros lie in the connected $M$ inside that set. It has no holes
by the maximum principle. Riemann–Hurwitz on the proper map to the
disk accounts for every finite critical point. Take radii decreasing
to two. Thus on the disk of radius $R/2$ centered at $-R$ each inverse
branch is holomorphic and bounded by 3 by escape, giving
$|P_m'(\beta)|\ge R/6$ by Cauchy. Also $|\beta|\ge1/4$ by the usual
trapping disk. This proves the claimed bounds.

The evaluation matrix in our coordinates is $V$ followed on its right
by the diagonal scalings 3 or $3D$. Its norm is at most $D^8$.
The real determinant gives the covolume of $\mathcal L$ in the
$D$ complex embedding coordinates over the specified embedding of $i$.
For an integral basis of the ring of integers the corresponding
covolume is $2^{-D}\sqrt{|\operatorname{disc} K|}\ge2^{-D}$. Indeed
changing real and imaginary rows to the two conjugate rows multiplies
the absolute determinant by $2^D$. This gives

$$
 [\mathcal O_K:\mathcal L]\le D^{9N},\qquad
                n_r(z)\le (T D^9)^N=:Y\quad (0<\|z\|\le T).         \tag{4}
$$

For any nonzero integral ideal $\mathfrak a$ of norm $h$, the
coefficient lattice

$$
  \Lambda=\{z\in\mathbf Z[i]^D:3A_z(b)\in\mathfrak a\}
$$

has index $h'$ between $h/D^{9N}$ and $h$, equal to $h$ when $h$ is
coprime to the index in (4). Its covering radius satisfies

$$
                  \rho(\Lambda)\le D^{25}(h')^{1/N}.                   \tag{5}
$$

In fact the lattice is stable under multiplication (on the field side)
by $i$ and by each $3D B_j(b)$. The product $B_j B_k$ expands integrally
in the monic binary basis through index $2D-2$. For $j'\ge D$ in
this range one reduces $B_{j'}=P_m B_{j'-D}$ using $P_m(b)=-r/3$.
Clearing the possible factor 3 and the different coordinate weights
costs only $3D$. These multipliers are integral, so also preserve
ideal membership.

Their operator norms on coefficients are bounded by $D^{20}$ by the
matrix estimates above, since they act diagonally on evaluations.
Take a nonzero shortest vector, of norm at most $2\sqrt N (h')^{1/N}$
by the pigeonhole principle on an integer cube. Apply all $D$
multipliers and include the $i$ multiples of the results. These $N$
lattice vectors are independent over the reals since multiplication
by a nonzero field element is invertible and the $B_j$ form a basis.
Half the sum of their norms bounds the covering radius, proving (5).

## 4. Uniform passage to integer points

We first show that replacing continuous by discrete expectation in
(3) costs $O(D^{-10})$ even after multiplication by $D+1$.
On the unit ball write $z=T w$. Each squared linear form in the norm
can be normalized to a unit row $\ell$ without changing either
signed mean, since $\mathbb E H=\mathbb E_0 H=0$. At zero set the
weighted product to zero in the discrete sum. There is no other
discrete zero on this ball. Each normalized log
$\log|\ell w|^2$ at nonzero lattice points has modulus
$O(N\log(TD))$ by $n_r\ge1$ and the upper bound $T D^8$ per linear
form in unscaled coordinates.

Truncate the log from below at $2\log\delta$, $\delta=D^{-30}$.
The continuous volume fraction where $|\ell w|\le x$ is at most
$D x^2$, by slicing the complex unit ball. On the scaled lattice the
corresponding fraction at $x=\delta$ is $O(D\delta^2)$. Indeed the
cubes around those points lie in the ball of radius $1+\sqrt N/T$
with tube radius $\delta+\sqrt N/T$, and the full lattice count times
the cube volume is at least the volume of the ball of radius
$1-\sqrt N/T$. Thus the discrete truncation error is
$O(N D\delta^2\log(TD))$ per form, and the continuous error is
$O(D\delta^2)$ by integrating the volume bound.
The truncated weighted log has Lipschitz constant $O(1/\delta)$ on
the doubled ball. Its lattice error by the same cubes is
$O(N^{3/2}/(T\delta))$, including the boundary layer and the
normalization by the count. These bounds suffice after summing
the $D$ forms.

## 5. Cancellation before the last prime

Use ordinary natural logs. Expand $\log n_r$ for each nonzero vector
as the sum of $\log N\mathfrak p$ over prime ideal powers
$\mathfrak p^k$ dividing $(3A_z(b))$. Denote the norm of a power by
$h=p^{fk}$ with $f$ the residue degree. Only $h\le Y$ are needed by
(4). We may include the zero vector in each finite weighted count
since $H(0)=0$. Write $I(\mathfrak a)=\mathbb E H\,\mathbf1_\Lambda$.

**Small powers.** For $h\le L$, (5) gives
$\rho(\Lambda)/T\le D^{-55}$. Hence

$$
    |I(\mathfrak a)|\ll
        \frac{D^{27}}{T}(h')^{1/N-1}.                                \tag{6}
$$

Indeed tile by nearest-point cells of volume $h'$ contained within
distance $\rho$ of their sites. The integral of $H$ over the whole
ball is zero. On the doubled ball its Lipschitz constant is at most
$4/T$. The boundary layer has relative volume $O(N\rho/T)$ since
$N\rho/T=o(1)$. Divide by the ordinary lattice count, comparable
to ball volume by §4. This proves (6) with an absolute constant.

At primes not dividing $[\mathcal O_K:\mathcal L]$ we have $h'=h$.
Here the total absolute error after **each signed count** is bounded by

$$
 \ll D^{27-80}\sum_{N\mathfrak p^k\le L}
                  \frac{\log N\mathfrak p}{N\mathfrak p^k}
 \ll D^{-53} N\log^2(2L).
$$

For the second bound sum by rational primes, use $\sum_{\mathfrak p\mid p} f\le N$,
and majorize by the corresponding sum over integers.
There are $O(N\log D)$ exceptional rational primes by (4). For
each, the total weight of powers below the cutoff is at most
$N\log L$. Bound (6) by $O(D^{27}/T)$ there. In particular the small
powers together give $O(D^{-20})$ even if each signed count is
multiplied by a different scalar of modulus at most one.

**Large powers.** For $L<h\le Y$ the upper bound by cell volumes is

$$
  |I(\mathfrak a)|\ll (1+\rho/T)^N/h'\le D^{45N}/h .
$$

Here $(h')^{1/N}/T\le D^9$ and $h/h'\le D^{9N}$ by (4).
The part with $fk\ge2$ therefore costs at most

$$
 \ll N D^{45N} L^{-1/4}
                  \sum_{p}\sum_{j\ge2}(\log p)p^{-3j/4},
$$

since each possible $j=fk$ fixes $k$ for any one prime ideal.
The double sum converges, and $D^{45N} L^{-1/4}=D^{-60N}$.

The remaining terms have $h=p>L$ and $f=k=1$. Since
$L^2>Y$, there is at most one such term for a given $n_r(z)$,
counting all prime ideals. Conversely any rational prime above $L$
dividing that integer must occur this way. The residue field contains
a square root of $-1$ and hence $p\equiv1\bmod4$. We have proved

$$
             \mathbb E H\log n_r
                  =\mathbb E H\log\Pi_r+O(D^{-20}).                    \tag{7}
$$

This argument requires neither a density estimate for large prime
factors nor any interchange of a period limit with a prime limit.

## 6. Identification and the open calculation

By (3), §4 and (7), the right side of (1) before taking its limit is

$$
                     \frac{J_{2D^2}-J_{D^2}}{2\log 2}+O(1/D).          \tag{8}
$$

For completeness, put $dm=dA/\pi$ and integrate on $|c|<4$.
For monic polynomials with all roots in this disk the difference of
their log integrals is half the difference of their root sums of
squared moduli when degrees agree. This follows by integrating
$\log|c-\beta|$ on concentric circles. Thus (8) uses the integral
of $\log|(P_m+2R)/(P_m+R)|$ with $R=D^2/3$.
It tends to $m(M)\log2$.

Indeed on $M$ the integrand tends uniformly to $\log2$. At each
escaping point $|P_m|$ eventually grows at least doubly exponentially,
so the integrand tends to zero. There is a fixed bound off the preimages
of the disks centered at $-R,-2R$ of radii $R/4,R/2$, respectively.
Each preimage has area tending to zero by pointwise convergence of
its indicator, and is contained in $|c|<4$. On one such target disk
the absolute log is bounded by a constant plus the negative log
of the normalized distance to its center. The sum of squares of
absolute inverse derivatives is subharmonic there by §3. Its radial
means increase, so weighting by the decreasing negative log costs at
most its disk average $1/2$ times the unweighted integral. By change
of variables the latter integral is precisely the vanishing area.
This proves (1).

## 7. Remove the weight by a single integer shear

There is also a version with **no angular weight** and a fixed,
unimodular change of variables. Set
$C_r(g)=\mathbb E\log_2\Pi_r(gz)$, always drawing $z$ uniformly in
the original ball. Extend the definition of $\Pi_r$ using the very
same cutoff $L$ on transformed vectors. Apply $g$ to every column
$(z_{2j},z_{2j+1})^t$ separately. Let
$\Delta C(g)=C_{2D^2}(g)-C_{D^2}(g)$. For

$$
             S=\begin{pmatrix}1&i\\0&1\end{pmatrix}
$$

one has

$$
      \boxed{\displaystyle
       \frac{|M|}{\pi}=\lim_{m\to\infty}\frac{2D^2}{3}
                       \big(\Delta C(I)-\Delta C(S)\big).}            \tag{9}
$$

The upper bound $Y$ still holds. We used $D^8$ for the norm of
the evaluation matrix and left a factor $D$ to spare in (4).

In fact for any fixed $g\in\mathrm{SL}_2(\mathbf Z[i])$,

$$
 (\log 2)\big(C_r(g)-C_r(I)\big)=
    \sum_{F_r(\beta)=0}
        \log\frac{\|(D,\beta)g\|^2}{\|(D,\beta)\|^2}
             +O_g(D^{-10}).                                          \tag{10}
$$

In place of (2) use unitary invariance on the ball. The integral
of a difference of two log squared linear forms is just the log of
the ratio of squared row norms. The rest of the factors in the rows
cancel because the same $g$ acts on every pair. The truncation
argument of §4 applies term by term, omitting the same origin in
both sums. The discrete constant from normalizing the rows now
comes with the proportion of nonzero vectors, which differs from
one by less than $D^{-20}$ for large $D$.

For each small prime power compare the **ordinary** counts of
$\Lambda$ and $g^{-1}\Lambda$. These have the same index $h'$,
and covering radii bounded by (5) up to a fixed factor, since the
matrix and its inverse have bounded norms. Their main volumes agree.
The same boundary-layer proof gives (6) for the difference, with the
same zero-vector cancellation. The large-power estimate in §5 applies
separately. This proves (10).

At $g=S$ the ratio in (10) is
$(2D^2+2D\Im\beta+|\beta|^2)/(D^2+|\beta|^2)$.
Average the log over $\beta$ and $\bar\beta$. The odd orders in $1/D$
cancel. The average is

$$
         \log2 +\frac{\Re(\beta^2)-3|\beta|^2}{4D^2}
                    +O(D^{-4}),
$$

uniformly on $|\beta|\le3$. The power sum $\sum\beta^2$ does not
depend on $r$ by Newton's identities for $D>2$. Subtract the two
shifts and use (8) to obtain (9).

A useful check on the missing term is that **every** fixed $g$ gives

$$
  \lim_{m\to\infty}\frac{D^2}{2}\big(\Delta C(I)-\Delta C(g)\big)
       =\left(1-\frac1{\|g_{1,\cdot}\|^4}\right)\frac{|M|}{\pi}.
                                                                         \tag{11}
$$

Here $g_{1,\cdot}$ is the first row. To allow the cubic terms in
the general expansion, we justify the extra cancellation next.

Write $\mathcal D=\partial_c\partial_{\bar c}$ and
$V_m=\log|(P_m+2R)/(P_m+R)|$, $R=D^2/3$.
The proof in §6 gives $V_m\to(\log2)\mathbf1_M$ in local $L^1$.
For any smooth compactly supported $\varphi$ we have

$$
 \sum_{F_{2D^2}(\beta)=0}\varphi(\beta)
       -\sum_{F_{D^2}(\beta)=0}\varphi(\beta)
                       =2\int V_m\mathcal D\varphi\,dm.                \tag{12}
$$

In particular the difference for **every** fixed monomial
$\beta^j\bar\beta^k$ is bounded, using a cutoff on a disk containing
the roots. For $\log\|(1,w)g\|^2$ the coefficient of $w\bar w$
at zero is $|\det g|^2/\|g_{1,\cdot}\|^4$. Pure terms of degree less
than $D$ cancel by Newton's identities. The mixed cubics cost
$O_g(D^{-3})$ in the difference by (12), and the fourth-order
error costs the same by counting the roots. Taking $w=\beta/D$
in (10) gives (11).

Thus even the whole family of unweighted comparisons (11) has
an explicit common profile up to **one scalar**. In particular all
lower unitriangular shears give zero at this scale, while the first
upper shear in (9) has a nonzero limit. Uniformly replacing the
large-prime counts by their main lattice volumes would give zero for
both and would contradict the main cardioid alone.

## 8. An exact calibration and the first correction

To see a known **nonzero** value in the same prime experiment, change
only the shear. For $h=D^2$ use $U_h=\begin{pmatrix}1&0\\h&1\end{pmatrix}$.
Then

$$
 \boxed{\displaystyle
 \Delta C(U_{D^2})-\Delta C(I)=
        2-\frac{2}{D^2}\frac{|M|}{\pi}+o(D^{-2}).}                   \tag{13}
$$

Indeed (10) still holds. The row norm bound follows directly from
$|B_j(\beta)|\le D^3$ and the coefficients $D+h\beta,\beta$.
The lattice covering bound grows by a factor at most $2D^2$. In (6)
one may replace $D^{27}$ by $D^{30}$, and in the large-power bound
$D^{45N}$ by $D^{48N}$, with room to spare in the error.

For each $\beta$ we have $|\beta|\ge1/4$, so the numerator of the log
in (10) satisfies

$$
 \log\|(D,\beta)U_h\|^2=
                  2\log h+\log|\beta+1/D|^2+O(D^{-4}).
$$

The sum of the second term is exactly $2\log|P_m(-1/D)+R|$.
Since $|P_m(-1/D)|\le2/D$ by induction, the difference of the
numerator sums is $2\log2+O(D^{-3})$. In the denominator sums
it is $(J_{2D^2}-J_{D^2})/D^2+O(D^{-3})$. This gives (13).

If desired, (9) and (13) can use only ordinary counts with two
extra integer coordinates of polynomial size. For $p=1$ or any one
of the allowed primes take $K_0=D^{25}$, $J=D^{534}$, $V=D^{600}$,
and count

$$
 C(p)=\#\{(j,l)\in\mathbf Z^2:\ K_0\le j\le J,\quad
           1\le l\le V,\quad jl\le V,\quad j^N<K_0^N p\}.
$$

Then $C(p)/V=(\log p)/N+O(D^{-25})$, by summing $1/j$ up to the
strict cutoff $K_0p^{1/N}\le J$ and bounding the floor errors by
$J/V$. The same count with $j<2K_0$ in place of the final power
inequality gives $C_0/V=\log 2+O(D^{-25})$. Replace each
$\log_2 p$ by $N C(p)/C_0$ with uniform error $O(D^{-23})$.
The auxiliary count is independent of the critical dynamics.

The outstanding calculation is a signed difference of **large**
prime-factor statistics. Equation (13) computes its leading term
but the next coefficient still needs an independent evaluation.
An approach using only (11) as linear equations between different
fixed shears also leaves the common scale undetermined.

## 9. The surviving count as a single congruence

For (9) or (13), each $C_r(g)$ can equivalently be computed by
summing over ordinary primes $L<p\le Y$, $p\equiv1\bmod4$. For each
choice of $i$ in $\mathbf F_p$ and each $b\in\mathbf F_p$ satisfying
$3P_m(b)+r=0$, take the fraction of **nonzero** vectors in the ball
satisfying

$$
        \sum_{j<D/2} B_{2j}(b)(D,b)\,
                   g\binom{z_{2j}}{z_{2j+1}}=0\pmod p.               \tag{14}
$$

Use the full ball count as denominator, multiply each fraction by
$\log_2 p$, and add. The resultant criterion gives the equivalence.
If a prime divides the Gaussian resultant after a choice of $i$,
then the two polynomials have a common factor modulo $p$.
The degree of that factor is a lower bound for the valuation of the
resultant at the corresponding Gaussian prime, by the corank of the
Sylvester matrix modulo that prime. Here there can be just one
choice of $i$ and the degree must be one, by $p^2>Y$. The converse
follows by evaluating at a common root. The argument also applies
when the degree of the second polynomial drops upon reduction, since
the first polynomial has invertible leading coefficient.

[Exact algebra checks](check_prime_ball.py) test integral multiplication
and the norm formula for both shifts through degree eight, the angular
normalization in (2) through dimension 64, and the shear coefficient
in (9). Four small examples also check the unique linear factor for
primes larger than the square root of the corresponding norm.
These checks do not estimate the limiting prime statistic.
