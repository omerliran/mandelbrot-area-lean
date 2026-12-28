# A conjugate equation with an ordinary linear root sum

Informal mathematics for review, December 28. Let $P=P_m$ where $P_0(z)=z$, $P_{j+1}(z)=P_j(z)^2+z$, and put $D=2^m$, $a=|M|/\pi$ and $dm=dA/\pi$. Consider
$$
  T=D^3,\qquad A=D,\qquad
  (A+z)P(z)=T\omega(A+\bar z),\qquad |\omega|=1.                   \tag{1}
$$
Delete $-A$. For large $m$ the remaining solutions are $D$ distinct points, denoted by $Z(\omega)$. The following estimate holds for every target angle at once.
$$
  \boxed{\displaystyle
     A\left(\sum_{z\in Z(\omega)} z+\frac D2\right)
                  =m\{|P|\le T\}+O(1/D)\ \longrightarrow\ a .
  }                                                                  \tag{2}
$$
Thus just the **first** power suffices if we allow one conjugate term in the equation. No estimate for the gap between $m\{|P|\le T\}$ and $a$ is asserted by the $O(1/D)$ here.

There is also an ordinary univariate resultant whose unit circle roots select these solutions without using a label at a second parameter. One fixed rule for the phase works in all degrees. The count of unit circle roots admits a topological calculation. The moment of these roots in (2) does not follow from their count. The final section gives a version with only the unweighted first powers of the unit circle roots from two resultants.

## 1. An exact circular average

In fact we work with $D\le A\le D^2$ and $D^3\le T\le2D^3$. Put $L=\{|P|\le T\}$. As reviewed in [UnitLogs §1](UnitLogs.md), the critical values of $P$ have modulus at most two. Let $\gamma(t)$ parameterize $\partial L$ by
$$
                    P(\gamma(t))=Te^{it}.
$$
This is a single curve with $t$ of period $2\pi D$, traced once counterclockwise. It extends analytically to $|\Im t|\le b=\log(T/3)$. This follows by continuation on the simply connected strip through the regular values, and the full cycle follows from the monic behavior at infinity. On the strip $|\gamma|<3$ for large $D$, since $|z|\ge3$ implies $|P(z)|\ge 2(|z|/2)^D$. In particular $|\gamma'|\le C/b$ on its midline by Cauchy.

Off $-A$, (1) forces $z$ onto $\partial L$. With $\omega=e^{i\theta}$ the remaining condition is
$$
      \Theta(t)= t+2\arg(A+\gamma(t))=\theta\pmod{2\pi}.
$$
Use the branch with values of the argument in $(-\pi/2,\pi/2)$. We have $\Theta'(t)=1+O(1/(Ab))>0$. This gives the exact count.

For a polynomial $h$ define $S_h(\theta)=\sum_{z\in Z(e^{i\theta})}h(z)$, and take the normalized angular mean. Then
$$
     \boxed{\displaystyle
     \langle S_h\rangle=\sum_{P(x)=0}h(x)
                         +\int_L\frac{h'(z)}{A+\bar z}\,dm(z).
     }                                                               \tag{3}
$$
Indeed integrate $h(\gamma(t))d\Theta(t)/(2\pi)$ through one period. The $dt$ part gives the polynomial trace by residues. The rest is
$$
        \frac1{2\pi i}\oint_{\partial L} h(z)
         \left(\frac{dz}{A+z}-\frac{d\bar z}{A+\bar z}\right).
$$
The first term vanishes since $-A$ is outside. The second gives (3) by Stokes' formula.

For a nonzero Fourier index $k$, integration by parts gives
$$
      \widehat S_h(k)=\frac1{2\pi ik}\int_0^{2\pi D} e^{-ikt}
             \left(\frac{A+\gamma^*(t)}{A+\gamma(t)}\right)^k
             h'(\gamma(t))\gamma'(t)\,dt,
        \qquad \gamma^*(t)=\overline{\gamma(\bar t)}.                \tag{4}
$$
Shift the integral to $\Im t=-\operatorname{sgn}(k)(b-1)$. The vertical sides cancel, the rational factor before taking its power and its reciprocal have modulus at most two, and $|\gamma'|\le C$ by Cauchy. Thus, for each fixed $h$,
$$
   |\widehat S_h(k)|\le C_h D (6e/T)^{|k|}/|k|,\qquad
   \sup_\theta|S_h(\theta)-\langle S_h\rangle|\le C_h D/T .
$$

Take $h(z)=z$. The first Newton sum of $P$ is $-D/2$ since squaring doubles the next-to-leading coefficient at each step after $P_1$. This proves (2) for $A=D$. The area convergence uses dominated convergence on the fixed disk. Points of $M$ have $|P|\le2$ and outside, $D^{-1}\log|P|$ tends to the positive escape potential. No hypothesis on the area of the boundary is needed.

## 2. Selecting the solutions in an ordinary polynomial

Put
$$
    B(y;s,u)=\operatorname{Res}_z\left(P(z)-T\omega y,\
                  yP\big(y(z+A)-A+s z+u\big)-T\bar\omega\right),
               \qquad B(y)=B(y;0,0).
$$
The degree of $B$ is $D^2+2D$ and the leading coefficient is $(T\omega)^D$. Indeed, as $y\to\infty$, all $D$ roots in the first factor satisfy $z^D\sim T\omega y$, so each factor in the resultant product is asymptotic to $T\omega y^{D+2}$. The constant coefficient is $(-T\bar\omega)^D$.

For positive rational $T,A$ in our ranges, take
$$
          \omega=\exp(2\pi i/(16D^3)).
$$
Then $B$ has exactly $D$ unit circle roots, all simple. They give (1) bijectively, with
$$
  y=\frac{A+\bar z}{A+z},\qquad
       \boxed{\displaystyle z=\frac{\partial_s B(y;0,0)}
                                    {\partial_u B(y;0,0)} .}         \tag{5}
$$
The potentially large order of $\omega$ is just a convenient way to rule out accidental matches. In each degree only finitely many target angles need exclusion.

To prove this, if $|y|=1$ and $B(y)=0$, there are $z,w$ satisfying
$$
     P(z)=T\omega y,\qquad w=y(z+A)-A,\qquad P(w)=T\bar\omega/y.
$$
Then $z'=\bar w$ satisfies $P(z')=P(z)$ and $|z'+A|=|z+A|$. If $z'=z$ we have (1). Suppose instead that $z'\ne z$. The quadruple $(z,z',u,v)$ with $u=\bar z,v=\bar z'$ is a common zero of
$$
 \begin{aligned}
  P(z)-P(z')&=0,\qquad P(u)-P(v)=0,\\
  P(z)P(u)&=T^2,\qquad (A+z)(A+u)-(A+z')(A+v)=0 .
 \end{aligned}                                                       \tag{6}
$$
We first show this is an isolated complex solution.

The first three equations locally give a smooth complex curve over $q=P(z)$, since all four points map to the regular circle of radius $T$. Restrict to $q=Te^{it}$ on a neighborhood of the chosen $t$. With a choice of initial label, the last equation there is the equality
$$
          |A+\gamma(t)|=|A+\gamma(t+2\pi k)|,\qquad 0<k<D.
$$
It does not hold identically. Indeed the first Fourier coefficient of $|A+\gamma(t)|^2$ on its full period $2\pi D$ is nonzero. Use the expansion of the exterior inverse of $P^{1/D}$,
$$
 \gamma(t)=r e^{it/D}-\tfrac12+\tfrac1{8r}e^{-it/D}+\cdots,\qquad
                      r=T^{1/D}.
$$

Here choose the label at angle zero on the positive real axis. The three displayed terms follow by inverting $(z^2+z)^{1/2}$ at infinity, since replacing that function by $P^{1/D}$ changes it by $O(z^{-2})$. Thus the coefficient in question has modulus at least $A(r+1/(8r))-9$ by $|\gamma|<3$. A nontrivial cyclic shift cannot preserve it. This proves isolation by real analyticity followed by complex analyticity on the local curve.

By the affine Bézout bound for isolated zeros, the number of isolated solutions of (6) is at most $D\cdot D\cdot 2D\cdot 2=4D^3$, allowing components of positive dimension elsewhere. These isolated points are algebraic and form a Galois invariant set over $\mathbb Q$. Hence
$$
           \omega=\frac{P(z)(A+z)}{T(A+v)}
$$
has degree at most $4D^3$. This contradicts the degree $8D^3$ of the prescribed phase, since $D$ is a power of two.

Every unit circle root therefore comes from a matching $z$ in (1), and conversely. Two different matching points at the same $y$ would produce a quadruple in (6), again impossible. Locally write $z=z(y)$ for the single matching branch. At the unit root, both $|z'(y)|=T/|P'(z)|$ and $T/|P'(w)|$ are bounded by $C/b$ by §1. Thus
$$
   \frac d{dy}\big(yP(y(z(y)+A)-A)\big)
     = P(w)+yP'(w)(z+A+yz'(y))\ne0 .
$$

All other factors in the defining product for $B$ are nonzero. This proves simplicity. The same product rule shows that the $u$ derivative is nonzero, since the matching factor contributes $y P'(w)$. Its $s$ derivative contributes $z y P'(w)$, giving (5).

## 3. Only unit circle first powers

Set $A=D^2$, keep the prescribed $\omega$ in §2, and now let $T$ vary between $T_0=D^3$ and $2T_0$. For each of the two endpoints set
$$
             U(T)=\sum_{B(y)=0,\ |y|=1} y.
$$
Then
$$
   \boxed{\displaystyle
      \frac{A^2}{2\log 2}\Re\big(U(T_0)-U(2T_0)\big)
      =\frac{1}{\log 2}\int_{T_0}^{2T_0}m\{|P|\le r\}\frac{dr}{r}
                                         +O(1/D)\ \longrightarrow\ a.
    }                                                                \tag{7}
$$
All input polynomials are over an explicit cyclotomic field. There is no derivative or match of lists in (7).

Indeed (5) gives
$$
       A^2(1-\Re y)=\frac{2A^2(\Im z)^2}{|A+z|^2}
                    =2(\Im z)^2+O(1/A).
$$
Each such $z=\gamma(t)$ differs from the unperturbed $x=\gamma(\theta+2\pi j)$ for its angle label $j$ by $O(1/(Ab))$, by §1. Thus
$$
         A^2(D-\Re U(T))=J(T,\theta)-\Re\sum_{P(x)=T\omega}x^2+O(D/A),
             \qquad J(T,\theta)=\sum_{P(x)=T e^{i\theta}} |x|^2.
$$
The pure second power sum cancels between the two values of $T$ by Newton's identities for $D>2$. This reduces the assertion to a [shifted root calculation](AngularError.md).

For completeness $J(T,\theta)$ differs from its angular mean by $O(D/T)$ since for $k\ne0$ one can shift the Fourier integral of $\gamma(t)\gamma^*(t)e^{-ikt}$ exactly as in (4). Also
$$
     T\partial_T\langle J(T,\cdot)\rangle
       = 2\Re\frac1{2\pi i}\oint_{\partial L}\bar z\,dz
       =2m(L)
$$
by $T\partial_T\gamma(t)=\gamma'(t)/i$. This proves (7) including the constant.

## 4. An integer test on the circle

The following change of coordinates can check individual small phases. It is not needed to guarantee the phase in §2. Put $\omega=i$, $y=(1-iu)/(1+iu)$, $z=-A+r(1+iu)$ and write
$$
        G(r,u)+iH(r,u)=(1+iu)P(-A+r(1+iu))-iT(1-iu).
$$
Here $G,H$ have real coefficients. With $d=D^2+2D$ the exact identity is
$$
        (1+iu)^d B(y)=(-2i)^D\operatorname{Res}_r(G,H).             \tag{8}
$$
Indeed making the affine substitution for $z$ in the two polynomials for $B$ contributes $(1+iu)^{D^2}$. Scaling each equation by $1+iu$ contributes $(1+iu)^{2D}$. The two resulting polynomials are $G+iH,G-iH$, which gives the factor on the right by the transformation rule for two forms of degree $D$.

The [exact checks](check_shear.py) use integers $A,T$ and compute the resultant on the right without the scalar. They test its degree, the specialization at $u=\pm i$, squarefreeness and the number of real roots by Descartes subdivision over the integers. Full degree checks $B(-1)\ne0$ and squarefreeness rules out any nonmatching real solution of the resultant. Indeed a nonreal common root in $r$ would come with its conjugate, so the Sylvester matrix would have nullity at least two.

At $D=4,8,16$ the test gives $D$ simple real roots in all three cases $(A,T)=(D,D^3),(D^2,D^3),(D^2,2D^3)$. At $D=2$ there are two cases with four real roots. Those two have $-A$ inside the sublevel, increasing the winding number by two, so the hypotheses used for the large degrees do matter. No claim about $\omega=i$ in all large degrees is required.

[Two integer coefficients](TwoCoefficients.md) bypasses the phase choice entirely via a different determinant on all pairs of ordinary roots. Both approaches still require a limiting evaluation.
