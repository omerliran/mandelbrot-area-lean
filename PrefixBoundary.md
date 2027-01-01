# The Laplace series at all rational phases

1 January 2027. Informal argument. Write $a_p$ for the normalized area of the period-$p$ attracting locus and $a=|M|/\pi=\sum_p a_p$ using [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). For the unmasked [prefix trace](PrefixArea.md#5-summing-the-whole-grid), put
$$
      W(z)=\sum_{n\ge1} T_n z^n
           =\sum_{m\ge1} m H_m\frac{z^m}{1-z^m},\qquad
        H_m=-\sum_{V:p_V=m}\overline{g_V(1)}\,g'_V(1).
$$
These are absolutely convergent on $|z|<1$. In particular $\mathcal T(x)=W(e^{-x})$ gives the area by (4) of that note. We characterize the other leading singularities, and rule out a finite linear closure using dilations, as well as any algebraic differential equation of order at most **two** for $W$. The obstruction concerns this function. It says nothing about transcendence of the coefficient $a$ at $z=1$.

## 1. The singularities

For every root $\xi$ of exact order $d$ put
$$
                 A_d=\frac1d\sum_p \gcd(d,p)a_p .
$$
With $\Theta=z\,d/dz$, for $x\downarrow0$ locally uniformly on $\Re u>0$ and every integer $j\ge0$ we have
$$
  \boxed{\displaystyle
      \frac{x^{j+1}}{\log(1/x)}
             (\Theta^j W)(\xi e^{-xu})
                   \longrightarrow \frac{j! A_d}{u^{j+1}}.}         \tag{1}
$$
In particular every root of unity is singular since $A_d\ge3/(8d)$ from the main component. The unit circle is a natural boundary. Also $A_d\to0$ as $d\to\infty$ by dominated convergence with the summable areas.

Use the uniform cosine estimate [LinearPhase (4)](LinearPhase.md#1-the-result), replacing the conjugated root by the conjugated center at a cost $O(a_m)$ as in PrefixArea (14). In particular
$$
  \Delta_m=H_m-\frac1m\sum_{p\mid m}p a_p,\qquad
  \sup_\beta\left|\sum_{m<X}(1-m/X)\Delta_m\cos(m\beta)\right|
                                                     =o(\log X).    \tag{2}
$$
For noninteger $X$ interpolate after multiplication by $X$. The same estimate holds for $e^{-xm}$ in place of the triangular weight, with $X=1/x$, by [triangular integration](PrefixArea.md#5-summing-the-whole-grid). More generally it holds for $g(xm)$ if $g$ is twice continuously differentiable at and above zero with the function and first two derivatives exponentially decaying, uniformly under common bounds.

In $xW(\xi e^{-xu})$ the kernel multiplying $H_m$ is
$$
               h_\omega(y)=\frac{y}{\omega^{-1}e^{uy}-1},
                   \qquad y=xm,\quad\omega=\xi^m.
$$
For $d\mid m$ the kernel has value $1/u$ at zero. The indicator of that set is an average of $d$ cosines. Thus the error in this part is $o(\log(1/x))$ uniformly on compact $u$-sets. In the model term write $m=pk$. Resonance restricts $k$ to multiples of $d/\gcd(d,p)$. For fixed $p$ the corresponding harmonic sum divided by $\log(1/x)$ tends to $\gcd(d,p)/(du)$ by truncating at $xpk\le1$ and using the bounded derivative near zero and exponential tail. The normalized sums are bounded uniformly in $p$ so summing against $a_p$ gives $A_d/u$.

For $\omega\ne1$ the model contribution before division is $O(1)$, since $|h_\omega(y)|\le C y e^{-c y}$ and $\sum_{k\ge1}xpk\, e^{-cxpk}/k\le C$. For the error the projection onto a general residue class needs sines too. Choose $0<c'<c$ and extend $g(y)=e^{c'y}h_\omega(y)$ by zero to $y\le0$. This is continuous with an integrable piecewise second derivative and a possible jump in its first derivative. Therefore
$$
    g(y)=\int_{\mathbb R}\widehat g(t)e^{ity}\,dt,\qquad
                    |\widehat g(t)|\le C/(1+t^2)
$$
uniformly on compact $u$-sets. For any real $\beta$,
$$
 \sum_{m\ge1}\Delta_m h_\omega(xm)e^{im\beta}
       =2\int\widehat g(t)\sum_{m\ge1}\Delta_m e^{-c'xm}
                              \cos(m(\beta+xt))\,dt .
$$
Indeed the second exponential has coefficient $g(-xm)=0$. By (2) with exponential weights, this is $o(\log(1/x))$ uniformly in $\beta$. Finite Fourier inversion on the residue classes proves (1) for $j=0$. Differentiate in $u$ by local uniform holomorphic convergence to obtain the rest.

At squarefree $P$ the coefficients have the exact identity
$$
            \sum_{d\mid P}\mu(d)A_d
               =\frac{\varphi(P)}{P}
                              \sum_{p:\gcd(p,P)=1}a_p .            \tag{3}
$$
Indeed the coefficient of $a_p$ factors over primes $l\mid P$ with factor $1-\gcd(p,l)/l$. For $P$ the product of the primes through $N$ the final sum tends to $a_1=3/8$. The unknown unfiltered number $A_1$ still occurs on the left.

## 2. Dilation and rotation equations

For any finite list of distinct positive integers $r$, the functions $1$ and
$$
                \Theta^j[W(z^r)],\qquad 0\le j\le J
$$
are linearly independent over $\mathbb C(z)$. Clear denominators in a relation and take the highest derivative order with a nonzero coefficient polynomial $P_r$. At a primitive $d$-th root, (1) at that order gives
$$
             \sum_r P_r(\xi)\,A_{d/\gcd(d,r)}/r=0 .
$$
The factor $1/r$ is independent of the derivative order because the derivative acts on the composite. For every sufficiently large $d$, $\varphi(d)$ exceeds the degree bound, giving this equality as a polynomial identity in place of $\xi$.

Let $Q$ be the least common multiple of the indices and include all missing divisors $r\mid Q$ with zero coefficients. Take a large prime $l\nmid Q$ and use $d=l D$ for all $D\mid Q$. The matrix $M_{D,r}=A_{lD/\gcd(D,r)}$ on these divisors is nonsingular. Indeed with $w_p=a_p\gcd(p,l)/l$,
$$
   D M_{D,r}=\sum_p w_p\gcd(D,rp)
       =\sum_{h\mid D}\varphi(h)\sum_{e\mid h}
          \left(\sum_{p:\,h/\gcd(h,p)=e} w_p\right)
                                      \mathbf1_{\{e\mid r\}}.
$$
Use $\gcd(D,rp)=\gcd(D,r)\gcd(D/\gcd(D,r),p)$ prime by prime. This factors the scaled matrix into the two divisor incidence matrices with an intervening triangular matrix. Its diagonal entries $\varphi(h)\sum_{p:\gcd(h,p)=1}w_p$ are strictly positive since $w_1>0$. This forces all leading coefficients to vanish.

The same linear independence holds separately for $1$ and $\Theta^j[W(\omega z)]$ at distinct roots of unity $\omega$. Write $\omega=e^{2\pi i h/Q}$, filling in missing twists by zero. Evaluate the leading coefficient identity at $\xi=e^{2\pi i k/Q}\xi_l$ for all primitive $l$-th roots $\xi_l$ with $l$ a sufficiently large prime coprime to $Q$. Again this gives polynomial identities by the degree bound. Reversing the columns gives the matrix
$$
       M_{k,h}=A_{lQ/\gcd(Q,k-h)}
          =\frac1Q\sum_p w_p\gcd(Q,p(k-h)).
$$
For fixed $p$ expand the gcd as $\sum_{d\mid Q}\varphi(d)\mathbf1_{d\mid p(k-h)}$. Each indicator matrix is positive semidefinite since it tests equality of residue classes. The term at $p=1,d=Q$ is a positive multiple of the identity.

## 3. Nonlinear equations through order two

We claim that $W,\Theta W,\Theta^2 W$ are algebraically independent over $\mathbb C(z)$. The simpler leading-term test alone has a degeneracy here. For instance $W\Theta^2 W$ and $2(\Theta W)^2$ have the same leading term at every rational phase. We will use a derivative of an auxiliary ratio to handle all such cancellations at this order.

Assume a polynomial relation, clearing denominators to get polynomial coefficients in $z$. Assign weights $1,2,3$ to $W,\Theta W,\Theta^2 W$ respectively. Take the largest weight $w$ present. At fixed weight group terms by total degree $b$. Their sum at that weight is
$$
    \sum_b W^b \left(\frac{\Theta W}{W}\right)^{w-b}
        P_b\!\left(z,\frac{W\Theta^2W}{(\Theta W)^2}-2\right).       \tag{4}
$$
The exponent $k$ of $\Theta^2W$ determines the monomial within a fixed $w,b$ and contributes $(X+2)^k$ to $P_b(z,X)$. Thus at least one $P_b$ is nonzero. Write $P_b(z,X)=\sum_k c_{bk}(z)X^k$.

Take $\xi$ outside the finite zero set of the nonzero $c_{bk}$, put $x=e^{-t}$, $z=\xi e^{-x}$, and set
$$
   f(t)=x W(z),\qquad r(t)=f'(t)/f(t),\qquad Y(t)=f(t)/(1+r(t)).
$$
By (1) we have $f\sim A_d t$, $f'=o(t)$, $f''=o(t)$. For example $x^2\Theta W=f+f'$ and $x^3\Theta^2W=2f+3f'+f''$. Thus $Y\sim A_d t$ and the ratios are defined for large $t$. The exact identity
$$
           \frac{W\Theta^2 W}{(\Theta W)^2}-2
               =\frac{r'-r-r^2}{(1+r)^2}=-\frac{Y'}f
$$
also gives $Y'=o(t)$. Multiply the original equation by $x^w/(1+r)^w$ and replace $z$ in its coefficients by $\xi$ at an exponentially small cost. The lower weights have an extra factor $x$ or smaller, up to polynomial growth. We get
$$
  \sum_{b,k} (-1)^k c_{bk}(\xi)\,Y^b f^{-k}(Y')^k
                                      =O(e^{-t}t^{C}).             \tag{5}
$$

We give the detail justifying that $Y'$ must be bounded, since knowing only $Y(t)\sim A_d t$ would not imply this. After collecting powers of $Y'$, each nonzero coefficient in (5) is asymptotic to a nonzero constant times $t^{v_k}$, where $v_k=\max_{b:c_{bk}\ne0}(b-k)\ge0$. For $|Y'|\ge1$ the largest term must be within a fixed factor of a second term, since the error is exponentially small. If there is only one term, this range is impossible for large $t$.

Consequently $|Y'|$ is bounded or comparable to $t^\beta$ for one of finitely many positive $\beta=(v_k-v_l)/(l-k)$. These ranges are disjoint for large $t$ and continuity forces the same range eventually. In the growing case divide (5) by $t^{\max_k(v_k+\beta k)}$. The bounded quantity $Y'/t^\beta$ approaches the zero set of a nonzero polynomial, the limit after this division. Since it is continuous and bounded away from zero, it tends to a single nonzero complex constant. Integration contradicts $Y\sim A_d t$.

In the bounded case put $v=\max_k v_k$ and divide (5) by $t^v A_d^v$. This gives
$$
         \sum_{b-k=v}(-1)^k c_{bk}(\xi)(Y')^k\longrightarrow0.
$$
Again the polynomial is nonzero, and either it has no roots, an immediate contradiction, or continuity forces a single limiting value. By integration that value must be $A_d$. It follows that the nonzero polynomial
$$
                   B(z,T)=\sum_{b-k=v}(-1)^k c_{bk}(z)T^k
$$
vanishes at $(\xi,A_d)$ for every root of unity except at most finitely many. For all sufficiently large $d$ the primitive $d$-th roots outnumber the degree in $z$. Hence $B(z,A_d)$ vanishes identically in $z$. There are infinitely many distinct $A_d$ since they are positive and tend to zero. This contradiction proves the claim.

The result also excludes any second-order algebraic differential equation in ordinary derivatives since the two lists of derivatives are related by an invertible triangular transformation over $\mathbb C(z)$. The argument uses only the first three derivatives counting order zero, and gives no exclusion of higher-order nonlinear equations. It also does not exclude the possibility that the single coefficient $A_1$ has a finite expression even if the entire function admits no such equation.
