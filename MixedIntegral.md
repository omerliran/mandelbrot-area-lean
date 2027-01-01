# One real pole of a mixed Laplace integral

1 January 2027. Informal proof. Put $dm=dA/\pi$, $P_0(c)=c$, $P_{n+1}(c)=P_n(c)^2+c$ and
$$
     P=P_n,\qquad Q=P_n/c,\qquad d=2^n,\quad e=d-1,\quad D=d+e,\qquad n\ge1.
$$
Here $Q$ is a polynomial. The mixed product
$$
           Z=P\overline Q=c|Q|^2,\qquad |Z|=|F|,\qquad
           F=PQ=P_{n+1}/c-1
$$
has just the argument of the parameter at every nonzero value. Consider the integral
$$
              K_n(T)=\int_{\mathbb C}\frac{dm(c)}{1+Z(c)/T},
                            \qquad T>1024 .                          \tag{1}
$$
This is the resolvent kernel obtained by Laplace integration of $\exp(-s Z/T)$ against $e^{-s}ds$ and meromorphic continuation in the scalar argument. We use (1) directly. The original real Laplace integral is not convergent at all parameter points.

**Results.** There is just one pole in the plane. It is real, simple in real coordinates and integrable in absolute value. If $T_n\to\infty$ and $\log T_n/D\to0$, then
$$
                (1+Z/T_n)^{-1}\ \longrightarrow\ \mathbf1_M
                       \quad\text{in }L^1(dm) .                      \tag{2}
$$
The integral therefore tends to $a=|M|/\pi$. The exact finite-degree value is a primitive at the real pole on $P(x)Q(y)=-T$. The primitive has mean zero on a specified circle. For $n\ge2$ its differential is a nonzero holomorphic differential on the compact curve. The normalization matters even when the derivative at the real pole tends to zero.

In §4 we recover the entire boundary series continuously in one angular variable from this primitive. The calculation uses a uniform estimate on the unwanted pairs of indices. It isolates the part still needed from the single real point and gives no independent value for $a$.

## 1. The single pole

All roots of $P,Q,F$ lie in $M$, and
$$
         |P|\le2,\qquad |Q|\le8,\qquad |F|\le16
                       \quad\text{on }M.
$$
For $Q$ use division outside $|c|<1/4$ and the maximum principle in that disk, which lies in $M$. For each polynomial the corresponding closed sublevel is connected. Indeed every open sublevel component contains a zero, the closed sublevel is the closure of the open one, and $M$ is connected. At every higher regular value the boundary is a single smooth Jordan curve since a bounded complementary component is excluded by the maximum principle. There can be no critical point in the exterior. For example a conformal map of that exterior from the exterior disk conjugates the polynomial, after rescaling the output, to a power since the only pole is at infinity. This proves in particular the univalence assertions for the inverse coordinates below.

On the negative real line write $c=-r$. For $r\le2$ with $r\ge0$ we are in $M$. On $r>2$, $P_1(-r)/r=r-1>1$ increases strictly with positive derivative, and $P_{j+1}(-r)/r=r(P_j(-r)/r)^2-1$ preserves both properties. Thus there is precisely one solution to
$$
             r\,Q(-r)^2=T,\qquad r>2 .
$$
Since $\arg Z=\arg c$ and the radial derivative of $|Z|$ is positive here, (1) has exactly the asserted simple pole at $-r$. It is locally integrable since the absolute value of the reciprocal distance is integrable in the plane. At infinity the decay is of order $|c|^{-D}$ with $D>2$.

## 2. Convergence through a moving pole

More generally, if $T=T_n\to\infty$ and $(\log T)/D\to b\ge0$, the kernels converge in $L^1$ to the indicator of $\{G\le b\}$, where $G$ is the Green function of $M$ with pole at infinity. This holds pointwise almost everywhere. For $c\notin M$,
$$
           D^{-1}\log |F(c)|=D^{-1}(2\log|P(c)|-\log|c|)
                        \longrightarrow G(c).
$$
Every positive level of $G$ is a null curve. On $M$ use $|F|\le16$ also when $b=0$.

For $|c|\ge4$ repeated squaring gives $|P|\ge2(|c|/2)^d$, hence $|F|\ge2(|c|/2)^D$. Thus outside a large fixed disk we have a common integrable bound, and inside the disk only
$$
                 \mathcal S=\{|\log(|F|/T)|\le\log2\}
$$
requires attention. Its indicator tends to zero almost everywhere. We show the uniform estimate
$$
 \int_{\mathcal S}\frac{dm(c)}{|1+Z/T|}
      \ \le\ C\int_{|\log(|F|/T)|<2}
                      (1+\log^-|\Im c|)\,dm(c),                     \tag{3}
$$
with $\log^- u=\max(0,-\log u)$ and $C$ allowed to depend on the fixed disk. The right side tends to zero by dominated convergence.

Use $w=\log(F/T)$ locally. Cover the rectangle $|\Re w|\le\log 2$, $0\le\Im w\le2\pi$ by finitely many disks of radius $1/8$ centered there. Take all inverse branches $c(w)$ on each concentric disk of radius $1/2$. These exist, are univalent and for the same disk have disjoint images by §1. Write $\delta$ for the modulus of the inverse derivative at a disk center. By Koebe distortion on the smaller disk, $|c'(w)|\asymp\delta$. The image of the larger disk contains a disk about each $c(w)$ in the smaller one of radius $c_0\delta$. On a still smaller constant fraction of this image disk the forward derivative is $O(1/\delta)$ by distortion of the inverse map back to $w$.

Consequently, with absolute constants,
$$
          |\Im c(w)|\ \gtrsim\ \delta\,\mathrm{dist}(\Im w,\pi\mathbb Z).
$$
Indeed if $|\Im c|$ is small enough compared with $\delta$, project $c$ to the real line in that disk and use reality of $F$. Otherwise the bound follows from the bounded distance on the right. On the smaller disk this gives
$$
       |1+Z/T|\ \gtrsim\ |\Re w|+|\Im c(w)|
              \ \gtrsim\ |\Re w|+\delta\,\mathrm{dist}(\Im w,\pi\mathbb Z).
$$
Here $|Z|/T=e^{\Re w}$ and $Z/|Z|=c/|c|$. Integrating first in $\Re w$ now costs at most $C\delta^2(1+\log^-\delta)$ in the original measure. If $|\Im c|\le\delta$ anywhere in the smaller disk, the image of that disk has $|\Im c|\le C\delta$ throughout by distortion. Its contribution is therefore bounded by a constant times the right integrand of (3) integrated on this image. Otherwise use the actual minimum $h\ge\delta$ of $|\Im c|$ on the closed smaller disk in place of $\delta\,\mathrm{dist}(\Im w,\pi\mathbb Z)$. The same conclusion follows with $h$ in the logarithm since $|\Im c|\le C h$. Bounded multiplicity proves (3).

## 3. Exact value by deformation

Use the inverse germs tangent to the identity
$$
 P(X(z))=z^d,\quad Q(Y(v))=v^e,\qquad
 X(z)=\sum_{j\le1} a_j z^j,\quad Y(v)=\sum_{k\le1} b_k v^k .
$$
For $-r$ as in §1 put
$$
     R^d=P(-r),\qquad S^e=-Q(-r),\qquad R,S>0,\qquad R^d S^e=T .
$$
We have $R^d>2$ and $S^e>8$. Indeed if $r\le9$ use $-Q(-r)=\sqrt{T/r}$, and for $r>9$ use $-Q(-r)\ge r-1$. Thus §1 gives $X(-R)=Y(-S)=-r$. Define for complex $\tau$ near the imaginary axis
$$
 \mathcal L_n(\tau;T)=
         \sum_{\substack{j,k\le1\\jk\ne0,\ dk\ne ej}}
        \frac{jk}{dk-ej}\,a_j b_k\,(-R)^j(-S)^k\exp((dk-ej)\tau).
                                                                    \tag{4}
$$
The denominators have absolute value at least one. There is no missing term at $dk=ej$, since for $jk\ne0$ this forces $j$ to be a nonzero multiple of $d$, impossible with $a_j\ne0$ by the constant sum of the inverse branches. We claim the exact formula
$$
                          \boxed{K_n(T)=\mathcal L_n(0;T).}          \tag{5}
$$

### Moving the integration surface

First fix $n$ and take $T$ sufficiently large depending on $n$. In $\mathbb C^2$ consider the closed holomorphic form away from its pole curve
$$
       \frac i{2\pi}\frac{dx\wedge dy}{1+P(x)Q(y)/T}.
$$
The integral on $x=r u,\ y=r\bar u$ for $u\in\mathbb C$ is (1). We replace that surface, on $|u|\ge3/4$, by
$$
                 x=X(Ru),\qquad y=Y(S\bar u).                       \tag{6}
$$
Extend inside with a smooth radial cutoff on $1/2<|u|<3/4$, retaining the original surface for $|u|\le1/2$. Interpolate linearly between the two surfaces. Dividing their coordinates by $r$, all intermediate maps tend in $C^1$ on compact sets to $(u,\bar u)$ as $r\to\infty$. In fact $R/r,S/r\to1$, using fixed $n$. Since $T/r^D\to1$, the denominators tend in $C^1$ to $1+u^d\bar u^e$, which has a single transverse zero at $u=-1$. Every intermediate map hits the same point $(-r,-r)$ there. Thus the denominators have no additional zero on compact sets for large $r$, by the uniform derivative bound away from degeneracy near $-1$. At infinity $|x|,|y|$ are comparable to $r|u|$ uniformly, so there are no other zeros there either.

Apply Stokes' theorem to the homotopy with a disk of radius $\epsilon$ removed about $-1$ and with $|u|<L$. The small cylinder contributes $O_T(\epsilon)$ since both tangential derivatives of the homotopy there are $O_T(\epsilon)$ and the denominator is bounded below by a constant times $\epsilon$. The outer cylinder contributes $O_T(L^{2-D})$. Both tend to zero. This proves invariance with the one moving-surface intersection fixed.

### Integrating at the new boundary

For $|u|<1$ expand in $(-P(x)Q(y)/T)^\ell$, $\ell\ge0$. This is valid on the entire patch since the modulus is $|u|^D$ in (6) and is strictly less than one on the remaining compact inner patch. First truncate at $|u|=\rho<1$ close to one. A polynomial primitive of $P^\ell$ pulled back via $X(z)$ has expansion, up to its constant,
$$
                 \sum_{j\ne0}\frac{j a_j}{j+d\ell} z^{j+d\ell}.
$$
Terms with zero denominator vanish before integration. Pair this primitive with $Q(y)^\ell\,dy$ on $|u|=\rho$ by Stokes' theorem. The matching condition is $j+d\ell=k+e\ell$, or $k-j=\ell$. It gives (4) at $\tau=0$ for these pairs, multiplied by $\rho^{2(dk-ej)}$, since $j+d\ell=dk-ej$. In particular $(-1)^\ell=(-1)^{j+k}$.

For $|u|>\rho>1$ expand in negative powers with coefficients $-(-1)^\ell$ for $\ell<0$. Again $k-j=\ell$. The radial factor including the sign is
$$
               -2\int_\rho^\infty t^{j+k+D\ell}\frac{dt}{t}
                         =\frac{\rho^{2(dk-ej)}}{dk-ej}.
$$
Here $j+d\ell<0$. Both expansions pass to $\rho=1$ by absolute convergence of the two Laurent series with their derivatives on slightly larger annuli. On the integral side use local integrability at the single transverse zero. This proves (5) for sufficiently large $T$.

Finally both sides are real analytic on $T>1024$. On the integral side use a small fixed disk around the unique transverse pole at a chosen $T_0$. Near its center, take $z=1+Z(c)/T$ as real analytic coordinates for nearby $T$. Integrating over a fixed small disk in $z$ gives an analytic function of $T$ by the locally uniform analytic Jacobian and the integrable factor $1/z$. The annular difference has a regular integrand and analytic moving boundary. For instance the image of a sufficiently small circle under the inverse coordinate map is a radial graph about the original center for $T$ close to $T_0$, by its invertible linear approximation. Integrate between the two radial graphs. Off the original disk uniform analytic domination is immediate, including at infinity. This finishes (5).

### The part fixed by the pole

With $z=-R e^{-e\tau}$, $v=-S e^{d\tau}$, $x=X(z)$ and $y=Y(v)$, the curve satisfies $P(x)Q(y)=-T$. Equations (4) and (5) specify the primitive
$$
 d\mathcal L_n=zX'(z)vY'(v)\,d\tau
          =\frac{P(x)}{P'(x)}\,dy=-\frac{Q(y)}{Q'(y)}\,dx .          \tag{7}
$$
Its mean along $0\le\Im\tau\le2\pi$, $\Re\tau=0$, is zero. Thus the pole gives the evaluation point. The normalization involves the whole loop. For $n\ge2$ (7) is holomorphic on the compact curve in $\mathbb P^1\times\mathbb P^1$. There are no simultaneous finite critical points by §1, and either expression can be used locally. At $y=\infty$ the coordinate $x$ approaches a simple root of $P$ to order $e$ in $1/y$, giving a differential of order $e-2$. At $x=\infty$ the order is $d-2$ by the other expression. These points are smooth since $P,Q$ have simple roots, as follows from $P'\equiv1$ modulo two and $Q(0)=1$. Thus the differential, which is nonzero, has no global meromorphic primitive.

For $P=c^d$, $Q=c^{d-1}$ the only term is $j=k=1$ and (5) gives $K=T^{2/D}$, also immediate from angular integration. For the actual first step $P=c^2+c$, $Q=c+1$ only $k=1$ survives. In (7) integrate $-(y+1)dx=T\,dx/P(x)$ with the primitive tending to zero as $x$ goes to infinity on this branch. This gives
$$
                         K_1(T)=T\log\frac{r}{r-1}.
$$
Indeed the primitive $\ T\log(x/(x+1))$ has zero mean on the loop by analyticity at infinity.

## 4. Which pairs survive?

Let $\Psi(w)=w+\beta_0+\sum_{m\ge1}\beta_m w^{-m}$ denote the inverse exterior coordinate of $M$. For instance take $T=d$. More generally suppose $T\ge c_0 d$ with a fixed $c_0>0$ and $\log T=o(d)$. We claim, uniformly in real $t$,
$$
       \boxed{\displaystyle
       \mathcal L_n(it;T)\ \longrightarrow\
                  e^{it}-\sum_{m\ge1}m\beta_m^2 e^{-imt}.}           \tag{8}
$$
Even the sum of absolute values of the terms in (4) with $j\ne k$ goes to zero. Meanwhile $\partial_\tau \mathcal L_n(0;T)\to0$. Thus evaluation using only the limiting derivative at the pole would miss the entire value there.

To prove the estimate, $r\to2$ by escape of every fixed real parameter $<-2$. Hence
$$
      R^d=\sqrt{Tr},\quad S^e=\sqrt{T/r},\qquad R,S\to1.
$$
For each fixed $m\ge1$, $a_{-m},b_{-m}\to\beta_m$. For $a_{-m}$ this follows from stabilization. For $b_{-m}$, the inverse coefficient formula uses precisely the same reversed polynomial $H_n(u)=u^d P(1/u)=u^e Q(1/u)$ with exponent $m/e$ in place of $m/d$. At fixed order the coefficients of $d^{-1}\log H_n$ stabilize by the quadratic recurrence, and $d/e\to1$.

The area theorem and §1 give
$$
 \sum_{m>0}m a_{-m}^2\,2^{-2m/d}\le 2^{2/d}-a,\qquad
 \sum_{m>0}m b_{-m}^2\,8^{-2m/e}\le 8^{2/e}-a .
$$
Take exterior levels decreasing to the displayed ones if necessary. Since $\sum m\beta_m^2=1-a$, both sums have uniformly small tails as the lower cutoff goes to infinity, by subtraction of a fixed prefix. This proves (8) on the diagonal by Cauchy–Schwarz.

Set $h=(\log T)/(3d)$, so $R/2^{1/d}$ and $S/8^{1/e}$ both exceed $\exp(h)$ eventually. Write $A_j=|j a_j|R^j$ and $B_k=|k b_k|S^k$. The preceding two estimates imply
$$
       \|A\|_2+\|B\|_2=o(h^{-1/2}),\qquad
       \|A\|_1+\|B\|_1=O(h^{-1}).
$$
Indeed $hm\exp(-2hm)$ is bounded and tends to zero at fixed $m$, and $\sum m\exp(-2hm)=O(h^{-2})$. The $\ell^1$ tails beyond $d^2$ have an additional factor $O(\exp(-hd^2/2))$, using half the exponential weight before Cauchy–Schwarz. Thus their total contribution in (4) is negligible even with the denominator replaced by one.

For $|m|=|dk-ej|\ge d/2$ the remaining matrix $1/|m|$ has row and column sums $O((\log d)/d)$, by the respective spacings $d,e$. Thus this part costs $o((\log d)/(dh))=o(1)$ by the norm bound. For $0<|m|<d/2$ write $\ell=k-j$. Off the diagonal
$$
           j=m-d\ell,\quad k=m-e\ell,\qquad \ell\ge1 .
$$
Indeed negative $\ell$ would contradict $j\le1$. Both indices are negative of magnitude at least $d/3$ for large $d$. Set $V=T/16$, $u=\log(RS/(2^{1/d}8^{1/e}))$. Then $ud/2=(\log V)/2+O((\log T)/d)$. In the product of the two energy arrays with entries $\sqrt{|j|}|a_j|2^{j/d}$ and $\sqrt{|k|}|b_k|8^{k/e}$ we must insert a factor bounded at fixed $\ell$ by
$$
            C d\ell V^{-\ell}
                 \max_{1\le b\le d/2}\frac{\exp(ub)}b
                        \le C'\ell V^{-\ell}(d+\sqrt V).
$$
Use convexity of $ub-\log b$ for the maximum. At each $\ell$ apply Cauchy–Schwarz to these two energy tails of norms $o(1)$. Summing over $\ell$ gives $o(d/T+1/\sqrt T)$, finishing (8).

Finally let $p_j(r)=P_j(-r)$ and $l_j=p'_j/p_j$ for $j\ge1$. For $r\ge2$ one has $l_{j+1}\ge2l_j$ since
$$
        l_{j+1}=2l_j+\frac{2r l_j-1}{p_j(r)^2-r},\qquad
        l_1=1/r+1/(r-1).
$$
At $r=2$, $l_{j+1}=4l_j-1/2$. It follows that $l_n(r)/d\to\infty$ along the indicated moving poles. Indeed bound it below by $l_j(r)/2^j$ at each fixed $j$ and use $r\to2$ first. The factors of (7) at zero have absolute values $d/l_n(r)$ and $e/(l_n(r)-1/r)$, both tending to zero.

At $t=0$ the limit in (8) is the classical area theorem again. Although all the other index pairs have disappeared in absolute sum, the surviving diagonal remains to be evaluated.

## 5. An expansion directly at the sublevel of the next iterate

The comparison can be made without separating inverse coefficients. Here $T\to\infty$, $L=\log T=o(D)$, with **no lower bound** on the growth relative to $d$. Set
$$
      A(L)=m\{|F|\le e^L\}=m\{|P_{n+1}/c-1|\le e^L\}.
$$
For the inverse germ $C$ satisfying $F(C(w))=w^D$, write
$$
 \begin{aligned}
      x_\phi(s)&=C(\exp(s/D+i\phi)),\\
      \theta_\phi(s)&=\arg x_\phi(s)\in[-\pi,\pi],\\
      \sigma_\phi(s)&=2D |x_\phi'(s)|^2,\qquad
      B_{2k}(\theta)=2\sum_{h\ge1}
                        \frac{(-1)^{h-1}\cos(h\theta)}{h^{2k}} .
 \end{aligned}
$$
Use $\langle\cdot\rangle$ for the normalized angular integral in $\phi$. These level variables are defined for $s>\log16$ and $\langle\sigma(s)\rangle=A'(s)$ by change of variables. The first correction is
$$
 K_n(T)= A(L)+\frac{d}{dL}
    \left\langle \sigma(L)\left(\frac{\pi^2}{6}-\frac{\theta(L)^2}{2}\right)\right\rangle
                  +o(L^{-4})=A(L)+o(L^{-2}).                        \tag{9}
$$
All derivatives act at fixed $n$. In particular this directly compares the complex kernel with a real sublevel of the next critical polynomial divided by its parameter.

More precisely, there are positive absolute $c_0,c_1,C_1$ such that for $0\le J\le c_0 L$,
$$
 \begin{aligned}
 K_n(T)-A(L)
   &=\sum_{k=1}^{J}\frac{d^{2k-1}}{dL^{2k-1}}
              \left\langle\sigma(L) B_{2k}(\theta(L))\right\rangle+E_J,\\
 |E_J|&\le C_1\left(A'(L)(2J+1)!(C_1/L)^{2J+1}
                                       +e^{-c_1 L}\right).           \tag{10}
 \end{aligned}
$$
One can obtain an exponentially small error by taking $J$ a sufficiently small fixed positive fraction of $L$. The functions inside the derivatives have their own dependence on the angular distribution, which this procedure does not determine.

### Angular control near the pole

Suppress $\phi$ in this paragraph. The function $x(s)$ is univalent in $|s-L|<L/2$ by §1 and $L=o(D)$. There $1/4\le |x|\le4$ for large $n$ by the disk and escape bounds. Its reflection $y(s)=\overline{x(\bar s)}$ has the same properties. Put
$$
       \nu(s)=\sqrt{x(s)/y(s)},\qquad \nu(L)=e^{i\theta(L)} .
$$
This is analytic and gives $e^{i\theta(s)}$ on the real diameter. We claim that for $|s-L|<c_2 L$ with an absolute $c_2>0$,
$$
         |\nu(s)-\nu(L)|\le C_2\frac{|s-L|}{L}\,|1+\nu(L)|.          \tag{11}
$$
The same holds for $\nu^{-1}$.

Indeed set $\delta=L |x'(L)|$, which is bounded by Cauchy's estimate. On $|s-L|<L/4$, both $x'$ and $y'$ are $O(\delta/L)$ by Koebe distortion. If $|\Im x(L)|\ge c_3\delta$ with a sufficiently small absolute $c_3$, this proves (11) since $|1+\nu(L)|\ge|\Im x(L)|/4$. Otherwise the image of the disk of radius $L/8$ contains $\overline{x(L)}$ by the quarter theorem. By reality and injectivity of $C$ there is a real $v$ with $|v|<L/8$ and $y(L)=x(L+iv)$, since the two inputs to $C$ have the same modulus. Thus $y(s)=x(s+iv)$ for $|s-L|<L/8$. Distortion gives $|v|=O(L|\Im x(L)|/\delta)$. It follows that $|x(s)-y(s)|\le C|\Im x(L)|$ in this disk. Apply the derivative estimate on a smaller disk to $x/y-1$ and use the bounds on the square root and its reciprocal. This proves (11), including the real-axis cases.

### Pairing the two radii

The integral (1) is real by conjugation. Put
$$
        g(u,\theta)=\Re\frac1{1+\exp(u+i\theta)},\qquad u>0 .
$$
The real part at $-u$ is $1-g(u,\theta)$. Put $H_u(s)=\sigma(s)g(u,\theta(s))$. In the complex variable $s$, continue this as
$$
     2D x'(s)y'(s)\frac12
         \left(\frac1{1+e^u\nu(s)}
                 +\frac1{1+e^u/\nu(s)}\right).
$$
Take $\rho=c_4 L$ with a sufficiently small absolute $c_4>0$. Uniformly on $|s-L|\le\rho$ this is analytic and bounded by
$$
              C\sigma(L) e^{-u}/\min(u,1).
$$
In fact at the center the square of the first denominator after dividing by $e^u$ is, in absolute value,
$(1-e^{-u})^2+e^{-u}|1+\nu(L)|^2$. This bounds the denominator away from zero relative to $\min(u,1)+|1+\nu(L)|$. Thus (11) controls both denominators throughout the disk. The derivative factors satisfy the required estimate by distortion.

The regions $|F|\le e^{L-\rho/2}$ and $|F|\ge e^{L+\rho/2}$ contribute only $O(e^{-c L})$ to $K_n(T)-A(L)$ for an absolute $c>0$. Use the pointwise bound $2 e^{-|\log|F|-L|}$ for the difference there, with value zero at $F=0$. For the outer tail integrate on unit intervals of $\log |F|$ using $A(s)\le C\exp(2s/D)$ by the elementary escape bound. The central difference is
$$
       \int_0^{\rho/2}\left\langle
                        H_u(L+u)-H_u(L-u)\right\rangle\,du .         \tag{12}
$$
Taylor expansion keeps only odd powers. The integrated absolute remainder after degree $2J$ is bounded by
$$
      C A'(L)\int_0^\infty
              \frac{e^{-u}}{\min(u,1)}(u/\rho)^{2J+1}\,du
                  \le C' A'(L)(2J+1)!\rho^{-2J-1}.
$$
This also shows why a singularity at one angle gives no difficulty in the difference.

Extend each retained Taylor term to $0<u<\infty$. The tails cost $O(A'(L)e^{-c'L})$ together if $2J\le\rho/8$ by the same Cauchy estimate. Indeed $(u/\rho)^j\le\exp(u/8)$ for $0\le j\le\rho/8$. For real $\theta$,
$$
   \frac{2}{(2k-1)!}\int_0^\infty u^{2k-1}g(u,\theta)\,du
                     = B_{2k}(\theta)
$$
by the geometric series and absolute summability after integrating. The Cauchy estimate just proved justifies putting the derivatives outside both integrals, giving (10). Finally $A'(L)=o(1/L)$. To see this, the area theorem gives
$$
          A(s)=\exp(2s/D)-\sum_{m\ge1} m c_m^2 \exp(-2ms/D),
          \qquad c_m=[w^{-m}] C(w).
$$
Thus $A'(L)$ is bounded above by $2\exp(2L/D)/D+2(A(L)-A(L/2))/L$, since the other derivative terms decrease. Both areas tend to $a$ by escape and bounded convergence. The same derivative bounds used in (12) give an $O(A'(L)/L)$ first term. The elementary Fourier series $B_2(\theta)=\pi^2/6-\theta^2/2$ on $[-\pi,\pi]$ completes (9).

## 6. A single rational coefficient formula

In fact the critical polynomial alone gives every coefficient of (1) by one finite convolution. Set $U=(P Q)^{1/D}$ using the root tangent to the identity at infinity. Thus $c=C(U)$ and at the real pole $U=-T^{1/D}$. Then
$$
       K_n(T)=\sum_{m\ge-2}\gamma_m\,(-T^{1/D})^{-m},\qquad
       \gamma_{D l}=0\quad(l=0,1,2,\ldots).                         \tag{13}
$$
For $D\nmid m$ let $v=m/D$, $h_j=[u^j]H_n(u)^v$. We have
$$
       \boxed{\displaystyle
          \gamma_m=\frac{v}{2D}\sum_{j=0}^{m+2}
                \frac{h_j h_{m+2-j}}
                   {(j-1-m/2)^2-v^2/4}.}                            \tag{14}
$$
For example $\gamma_{-2}=1$. The missing harmonics in (13) say that on summing this primitive over the entire diagonal fiber $F(c)=-T$, with the indicated inverse branches, one gets **zero**.

Here are details about convergence. Use $p=P^{1/d}$ and $q=Q^{1/e}$ with the same convention and put
$$
       V(c)=\sum_{\substack{j,k\le1\\jk\ne0,\ dk\ne ej}}
                 \frac{jk\,a_j b_k}{dk-ej}\,p(c)^j q(c)^k .
$$
For $|F(c)|>1024$, $c$ is outside the sublevels $|P|\le2$ and $|Q|\le8$. Indeed $|c|>1/4$ and $|P|^2=|c||F|$. If $|c|\le 16$ then $|Q|^2=|F|/|c|>64$. If $|c|>16$ use the elementary escape bound from §2. Thus the sum converges locally normally and $V(C(U))$ is holomorphic for $|U|>1024^{1/D}$, with a pole of order two at infinity. Equation (5) gives (13) at the physical point.

For the calculation write $\operatorname{res}$ for extraction of $c^{-1}$. With $v=m/D$ also at integral $v$, change coordinates to obtain
$$
      \gamma_m=\frac1D \operatorname{res}
             V(c) P^v Q^v\left(\frac{P'}P+\frac{Q'}Q\right).
$$
For each retained pair the derivative of $P^{v+j/d}Q^{v+k/e}$ has residue zero since the leading exponent is integral. In this term we can replace the logarithmic derivative in parentheses by
$$
                   \frac{dk-ej}{d(ev+k)} \frac{P'}P .
$$
There is no division by zero. If $ev+k=0$ then $D\mid m$ by coprimality, and $k$ would be zero or a negative multiple of $e$ with $b_k=0$. The Cauchy denominator cancels. Using $\sum_j j a_j p^j=d P/P'$ leaves
$$
      \gamma_m=\frac1D\operatorname{res} P^v I_v,\qquad
       I_v=Q^v\sum_k\frac{k b_k}{ev+k}q^k,\qquad I_v'=Q^v.           \tag{15}
$$
The same omissions apply. When $v$ is a nonnegative integer, $I_v$ is a polynomial primitive and the residue vanishes. Otherwise the fractional power at infinity fixes the additive constant,
$$
                       I_v=\sum_{j\ge0}
                          \frac{h_j c^{ev+1-j}}{ev+1-j}.
$$
Here $P=cQ$ is essential. Integration by parts gives
$$
          \operatorname{res}P^v I_v
            =\operatorname{res}c^v I_v'I_v
            =-\frac v2\operatorname{res} c^{v-1} I_v^2 .
$$
The paired indices must sum to $m+2$ and the two denominators multiply to $v^2/4-(j-1-m/2)^2$. This proves (14).

For fixed $m>0$ one sees directly why the same area survives. The $h_j$ have limits by stabilization of $d^{-1}\log H_n$ and $dv\to m/2$. The prefactor vanishes, and only when $m=2l$ is even can a denominator tend to zero. At $j=l+1$ its contribution is
$$
          -\frac1l\left([u^{l+1}]H_n(u)^{2l/D}\right)^2
                         \ \longrightarrow\ -l\beta_l^2 .
$$
One cannot infer boundary convergence just from the fixed-index assertion. Sections 2–5 establish convergence separately. The [exact checks](check_mixed_integral.py) compare (4) and (14) after expanding back into powers of $1/c$ for the first five levels, the explicit logarithm and three other polynomials.

### The remaining condition

The cancellation of the Cauchy denominator in (15) works even for general monic $P=cQ$ of the same degrees. In particular (13)–(15) as identities of formal germs, including the entire family of zero harmonics, hold without the specific law $Q_{n+1}=1+cQ_n^2$. The critical recurrence gives the common next level $F$ in (9) and the exact recursion $H_{n+1}=H_n^2+u^{2d-1}$ in (14). A finite evaluation would still have to use this extra information to sum the surviving terms.

## 7. Canceling the errors at a common Green level

Use $q=2d$, $h=L/q$, $L\to\infty$, $h\to0$, and let $B(h)=m\{G\le h\}$ as in [LaplaceStep §5](LaplaceStep.md#5-what-the-limit-remembers). Put
$$
  z_\phi(h)=\Psi(e^{h+i\phi}),\qquad
  \Sigma_\phi(h)=2|\partial_h z_\phi(h)|^2,\qquad
  b=\log|z_\phi|,\qquad\theta=\arg z_\phi\in[-\pi,\pi].
$$
Then $\langle\Sigma\rangle=B'$. The first correction in this coordinate is
$$
 K_n(e^L)=B(h)+\frac{\langle\Sigma b\rangle}q+o(L^{-2}),
 \qquad
 2K_{n+1}(e^{2L})-K_n(e^L)=B(h)+o(L^{-2}).                         \tag{16}
$$
The same cancellation works for $I_n(e^{-L})$, with $-\gamma B'(h)$ in place of $\langle\Sigma b\rangle$ by [the expansion there](LaplaceStep.md#5-what-the-limit-remembers). Here $\gamma$ denotes Euler's constant. Indeed $h^j B^{(j)}(h)\to0$ for each fixed $j\ge1$ by dominated convergence in the exterior area formula.

In fact for either sequence $Y_n(L)=K_n(e^L)$ or $Y_n(L)=I_n(e^{-L})$, and any integer $J\ge0$,
$$
 \begin{aligned}
     w_{r,J}&=\prod_{\substack{0\le i\le J\\ i\ne r}}
                        (1-2^{i-r})^{-1},\\
  \left|\sum_{r=0}^J w_{r,J}Y_{n+r}(2^rL)-B(h)\right|
       &\le C(J+1)!(C/L)^{J+1}2^{-J(J+1)/2}.
 \end{aligned}                                                       \tag{17}
$$
Here and below $C$ may increase between bounds. The estimate is uniform when $L$ is sufficiently large and $h$ sufficiently small. Increasing the depth while preserving $h$ removes the explicit angular terms. Passing from $B(h)$ to $B(0)$ remains a separate problem.

### Changing the cutting coordinate

For the mixed integral the coefficients in powers $q^{-j}$ for $j\ge1$ are
$$
  \partial_h^{j-1}\left\langle\Sigma
       \left(\frac{b^j}{j!}+
       \sum_{1\le k\le j/2}
              B_{2k}(\theta)\frac{b^{j-2k}}{(j-2k)!}\right)
                       \right\rangle.                               \tag{18}
$$
The remainder after $J$ terms is $O((J+1)!(C/L)^{J+1})$. To prove this, use $s=qG(c)$ on each external ray, $x(s)=z_\phi(s/q)$ and $\sigma(s)=\Sigma_\phi(s/q)/q$. On a complex disk $|s-L|<cL$ the analytic continuations of $\sigma$ and $b$ satisfy
$$
       |\sigma(s)|\le C\sigma(L),\qquad |b(s/q)|\le C .
$$
We use reflection in the real axis of the $s$ variable for conjugate factors. The bounds follow by distortion and the upper and lower bounds on $|x|$ used above, taking $c$ small. As in §5 the analytic continuation of $B_{2k}(\theta(s/q))$ is bounded uniformly in $k$ on a smaller such disk. Indeed the relative estimate there for $1+\nu$ uses only univalence, reality of the inverse map and those bounds on $|x|$, all valid for $\Psi$. The integral of the paired kernel with the extra factor $u^{2k-1}/(2k-1)!$ has bounded absolute value since the kernel is $O(e^{-u}/\min(1,u))$. The single exceptional angle can be omitted in integration.

By $P_n(\Psi(w))=w^d+O(|w|^{1-d})$ the sharp coordinate is
$$
      u=\log|F|=s-b_*(s),\qquad b_*(s)=b(s/q)+O(e^{-c'L})
$$
with analytic error on a disk of this type. This follows by taking the logarithm near one of $P_n(x(s))e^{-s/2-id\phi}$ and adding the reflected logarithm. The map has positive real derivative and an analytic inverse $s=s(u)$ on a smaller disk with $s(u)-u=O(1)$ by Cauchy's estimate and contraction. For real $u$ there, this cut is the only one along the ray. Indeed $|P_n(x)|\le C e^{s/2}$ for $s$ below the disk, with $|x|\ge1/4$. Above the disk $|P_n(x)|\gtrsim e^{s/2}$ and $|x|\lesssim e^{s/q}$. All of $M$ lies on the inside.

Thus $A(L)-B(h)$ is the angular mean of $\int_L^{s(L)}\sigma(s)\,ds$. The weighted level densities in (10) are invariant under this change of coordinates, since both formulas are derivatives of the area with the same angular weight in the parameter plane. In detail for a weight $H(\arg c)$ one differentiates $\int_{|F|\le e^u}H(\arg c)\,dm$ first along the original rays and then along the Green rays. The new density is the mean of $f(s(u))s'(u)$ with $f(s)=\sigma(s)H(\arg x(s))$.

For an antiderivative $\mathcal F'=f$ the inversion formula is
$$
   \mathcal F(s(u))-\mathcal F(u)
         =\sum_{l\ge1}\frac{\partial_u^{l-1}(f(u)b_*(u)^l)}{l!}.
$$
Indeed insert a scalar multiplying $b_*$ in the inverse equation. For bounded $b_*$ and a disk of radius proportional to $L$ this is the convergent Lagrange inversion series at scalar one. For the sharp cut use $H=1$. For the term of index $k$ in (10) use $H=B_{2k}$, keep $\mathcal F(u)$ as well and differentiate $2k$ times. The total index is $j=l+2k$. This gives (18) after dropping exponentially small errors.

Here are bounds for the truncation. On a smaller disk Cauchy estimates bound each term **before** the $2k$ derivatives by $C\sigma(L)L(C/L)^l$, including $l=0$ if the primitive is taken zero at the center. After differentiation the cost factor is $(2k)!(C/L)^{2k}$. For $2k\le J$ the tail $l>J-2k$ is therefore bounded by $C\sigma(L)L(2k)!(C/L)^{J+1}$. Average using $\langle\sigma(L)\rangle=B'(h)/q=O(1/L)$. Replacing $b_*$ by $b$ on the retained terms costs $O(e^{-c''L})$ for $J\le c_0 L$ with sufficiently small $c_0$, by the same estimates with an additional $l C^l e^{-c'L}$. Also $A'(L)=O(B'(h)/q)$ by the inverse derivative bound, so the remainder in (10) at $\lfloor J/2\rfloor$ satisfies the required bound. An exponential error is absorbed using $e^{-x}\le (J+1)! x^{-J-1}$. The second coefficient in (18) divided by $q^2$ is $o(L^{-2})$ since $h B'(h)\to0$. This proves the mixed assertion of (16).

### The ordinary heat integral and the interpolation

By [LaplaceStep (8)](LaplaceStep.md#5-what-the-limit-remembers) the ordinary case has the same expansion structure with coefficients
$$
        \frac{B^{(j)}(h)}{j!}\int_0^\infty e^{-y}(\log y)^j\,dy .
$$
Indeed the exterior series for $B$ is bounded absolutely for complex arguments in $|z-h|<h/2$. When $|\log y|\le L/4$, Taylor expansion in $\log y/q$ gives a remainder bounded by $C(2|\log y|/L)^{J+1}$. For larger $|\log y|$ use the same bound with a larger constant inside the power for the Taylor polynomial by a geometric sum. The actual shifted value with argument truncated below at zero is bounded by $C(1+y)$ and the latter region has exponentially small integral with this weight. The absolute logarithmic moments are bounded by $C j!$ by splitting at one and substituting $y=e^{-x}$ on the lower part. This proves the factorial remainder estimate.

For either expansion the terms of index $j$ are bounded by $C j!(C/L)^j$. Thus even in the mixed case one can extend the rough remainder bound to every $J>c_0 L$ by bounding the sum up to $J$ by $C\sum_{j\le J}(C J/L)^j$ and using $(J+1)!\ge ((J+1)/e)^{J+1}$ with larger constants. No convergence at fixed $L$ of the series of corrections is required.

Finally the coefficients of $q^{-j}$ are independent of the depth at fixed $h$. Lagrange interpolation at zero from the nodes $2^{-r}$ gives the weights of (17), annihilating these powers for $1\le j\le J$. Since $\prod_{l\ge1}(1-2^{-l})>0$,
$$
   |w_{r,J}|\le C2^{-(J-r)(J-r+1)/2},\qquad
   \sum_{r=0}^J |w_{r,J}|2^{-r(J+1)}
             \le C'2^{-J(J+1)/2}.
$$
This proves (17). The absolute sum of the interpolation weights is bounded independently of $J$.
