# A shifted inverse derivative gives the full area weight

Informal proof, December 30, 2026. We compute the period weights from a single pair of rational functions, using only the critical orbit. We then compare the information at the two ends of a continuation. The contribution of every fixed level stays unchanged when one function is delayed along the orbit, even though the first nonzero Taylor term can be made arbitrarily late. This is a specific obstacle to summing by cancellation of the low coefficients.

Write $x_j=f_c^j(0)$ with $f_c(z)=z^2+c$, $x_0=0$, and use the **spatial** derivative
$$
 d_j(c)=(f_c^j)'(c)=\prod_{i=1}^j2x_i(c),\qquad d_0=1.
$$
All other derivatives in this note use the parameter unless indicated. Use the two rational functions
$$
 L_n(c)=[t^n]\log\sum_{j\ge0} t^j/d_j(c),
 \qquad V_{n,q}(c)=d_q(c)/d_{q+n}(c).
$$
Here $n\ge1$ is fixed and $q\ge0$ is a shift. Mark a center $b$ of exact period $d\mid n$ by $u_{b,k}=[w^k]g_b(w)$, where $g_b$ is its inverse multiplier and $k=n/d$.

## 1. Removing the divisor weights

At a root $b$ of $P=x_n$ we have
$$
 \boxed{\displaystyle
 V_{n,q}-k L_n\ \text{is regular at } b\quad\text{for every }q\ge n-d .}
                                                                         \tag{1}
$$
Indeed, write $c=g_b(w)$ and let $z_j(w)$ be the periodic cycle near $x_j(b)$, with $z_d=z_0$, $z_{j+d}=z_j$ and $\prod_{j=1}^d 2z_j=w$. Thus $z_0$ has a simple zero and $z_j$ is a unit for $d\nmid j$. By [CenterResidues (4) and (16)](CenterResidues.md),
$$
      L_n(g_b(w))=1/(k w^k)+O(1),\qquad \operatorname{Res}_b L_n=u_{b,k}.
$$

The error $e_j=x_j(g_b(w))-z_j(w)$ starts at $-z_0=O(w)$, and $e_{j+1}=(x_j(g_b(w))+z_j)e_j$. Every step starting with $d\mid j$ gains a factor of $w$. Thus
$$
 e_j=O(w^{1+\lceil j/d\rceil})\quad(j\ge0).
$$
In particular $e_j/z_j=O(w^k)$ for $j\ge(k-1)d+1$, since the first multiple of $d$ in that range is $kd$. The product of $2x_j$ over $q+1\le j\le q+n$ is therefore $w^k(1+O(w^k))$. Inverting proves (1). The first missing step has an explicit contribution, as we show below.

With $\operatorname{Res}_b$ denoting the coefficient of $(c-b)^{-1}$, define
$$
 E_n=\sum_{P(b)=0} k|u_{b,k}|^2 .
$$
The universal shift $q=n-1$ already suffices for every divisor. For any $q\ge n-1$ we have
$$
 E_n=\sum_{P(b)=0} \operatorname{Res}_b L_n\,
                          \overline{\operatorname{Res}_b V_{n,q}},
 \qquad
 \frac{|M|}{\pi}=\sum_{n\ge1} E_n .                                  \tag{2}
$$
The first identity follows term by term. The second is [CenterResidues (2)](CenterResidues.md). In particular all the $E_n$ are nonnegative and the area series converges. The extra poles of $V_{n,q}$ at other centers in the plane do not enter (2).

## 2. The first correction is independent of the component

For $k\ge2$ the cutoff in (1) is sharp. The identity at the immediately preceding shift is
$$
    V_{n,n-d-1}(g_b(w))=\frac1{w^k}+\frac1{2w}+O(1).                 \tag{3}
$$
In fact
$$
 \frac{e_{hd}}{z_0}=-\frac{w^h}{2}+O(w^{h+1})\quad(h\ge1).
$$
At the first step $e_1=-z_0^2$. Multiplying by the remaining $d-1$ factors and dividing by $z_0$ gives $-w/2+O(w^2)$. Each full subsequent lap multiplies the error by $w(1+O(w))$. At the shift in (3), the first relative error in the product is $-w^{k-1}/2+O(w^k)$, and all later ones are $O(w^k)$. This proves (3), including $k=2$.

Consequently if we use the earlier shift at this period, the added term in (2) is
$$
       \tfrac12 u_{b,k}\overline{u_{b,1}} .
$$
Summing these extra terms over $k\ge2$ gives exactly
$$
       \tfrac12(g_b(1)-b-u_{b,1})\overline{u_{b,1}}.                \tag{4}
$$
Here $g_b(1)$ is the root in the multiplier parametrization. The [chart bound](PeriodTrace.md) gives $\sum k^2|u_{b,k}|^2<\infty$ by Parseval on circles tending to the boundary. Thus the sum converges absolutely at each fixed center by Cauchy–Schwarz. It evaluates a difference between two shifted series. No evaluation of the common part follows.

## 3. A rational function that takes all the residue values

Use $n\ge3$ and the same order $n$ at every root of $P$. For a rational function $R$ with pole order at most $n$ at each such root, set
$$
 \mathcal J(R)=\frac1{(n-1)!}
     \left(\frac1{P'}\frac{d}{dc}\right)^{n-1}\frac{P^n R}{P'} .
$$
At each root $b$ use $W=P(c)$ as the local variable. Then $R/P'$ is the coefficient of $dW$ in $R\,dc$. Differentiating $W^n R/P'$ exactly $n-1$ times extracts its coefficient at degree $n-1$ upon evaluation at zero. Thus $\mathcal J(R)$ is regular at $b$ and
$$
             \mathcal J(R)(b)=\operatorname{Res}_b R .
$$
For both $R=L_n$ and $R=V_{n,q}$ with $q\ge n-1$ the only possible remaining finite poles lie at critical points of $P$ or at centers which are not roots of $P$. The first set has no purely imaginary critical value, by [Distinct §6](Distinct.md). The second set has no purely imaginary image by the following lemma.

**Lemma.** For every $n\ge1$ the map $b\mapsto x_n(b)^2$ is injective on the centers with $x_n(b)\ne0$. In particular the nonzero value $x_n(b)$ is never purely imaginary, by conjugation.

Fix a dyadic embedding and choose a common multiple $D$ of $n$ and both center periods. Write
$$
 T_j(X)=\sum_{k=0}^{j-1}X^{2^k},\qquad T_0=0.
$$
The reduction of $x_j$ modulo 2 is $T_j$ and $T_j'=1$ for $j\ge1$. All roots of $T_D$ lie in $\mathbb F_{2^D}$ by $T_D(X)^2+T_D(X)=X^{2^D}+X$. Hensel lifting places all roots of $x_D$, including the centers and all roots of $x_n$, in the unramified extension with this residue field, with distinct reductions. Write $\alpha,\beta$ for the reductions of $b,b'$ and $[A]$ for a Teichmüller lift. All radicals of 2-power degree in the residue field are unique.

For the center $b$,
$$
 T_n(\alpha)=0 \quad\Longleftrightarrow\quad x_n(b)=0.             \tag{i}
$$
Indeed if $T_n(\alpha)=0$ then its unique lift among the roots of $x_n$ is also a root of $x_D$ reducing to $\alpha$, hence equals $b$.

For residues $A,B$,
$$
 [A]+[B]\equiv[A+B]+2[\sqrt{AB}]\pmod4.                            \tag{ii}
$$
To see this, $[\sqrt A]+[\sqrt B]$ reduces to $\sqrt{A+B}$, so its square agrees with $[A+B]$ modulo 4. Expanding gives (ii), since $-2\equiv2\bmod4$.

Put $s_j=T_j(\alpha)$. Since $b=-x_{D-1}(b)^2$ and $s_{D-1}^2=\alpha$, one has $b\equiv-[\alpha]\pmod4$. Thus for every $j\ge1$,
$$
 x_j(b)\equiv[s_j+\alpha]-[\alpha]
           \equiv[s_j]+2[\sqrt{\alpha s_j}]\pmod4.               \tag{iii}
$$
The second form also holds for $j=0$.

Suppose the two marks are nonzero and congruent up to sign modulo 4. Their common reduction $\gamma=T_n(\alpha)=T_n(\beta)$ is nonzero by (i). For the equal sign, (iii) gives $\sqrt{\alpha\gamma}=\sqrt{\beta\gamma}$, hence $\alpha=\beta$ and $b=b'$ by uniqueness of lifting. For the opposite sign we get
$$
 [\alpha+\gamma]+[\beta+\gamma]\equiv[\alpha]+[\beta]\pmod4.
$$
The two pairs have the same sum in the residue field, so (ii) gives $(\alpha+\gamma)(\beta+\gamma)=\alpha\beta$. Since $\gamma\ne0$ this forces
$$
        \gamma=\alpha+\beta,\qquad T_n(\gamma)=0.                 \tag{iv}
$$
The second equality is additivity of $T_n$.

For residues $A,S$ define $H_A(S)=S\sqrt{AS}+AS$. Squaring (iii) gives
$$
 x_j(b)^2\equiv[s_j^2]+4[H_\alpha(s_j)]\pmod8.                    \tag{v}
$$
Indeed changing an input by a multiple of 4 changes its square by a multiple of 8, and the last two terms in the expanded square are both multiplied by 4, so they can be added in the residue field.

Assume $x_n(b)+x_n(b')\equiv0\bmod8$ with the marks nonzero. By (iv), $s_{n-1}^2=\alpha+\gamma=\beta$. Applying (v) to $x_n(b)=x_{n-1}(b)^2-x_{D-1}(b)^2$ gives
$$
 x_n(b)\equiv [\beta]-[\alpha]
    +4\big([H_\alpha(\sqrt\beta)]-[H_\alpha(\sqrt\alpha)]\big)
       \pmod8.
$$
Interchange $\alpha,\beta$ for the other center and add. The Teichmüller differences cancel exactly, giving in the residue field
$$
 \begin{aligned}
 0&=\sum_{A\in\{\alpha,\beta\}}\sum_{B\in\{\alpha,\beta\}} H_A(\sqrt B)\\
  &=\sqrt\gamma\big(\alpha^{3/4}+\beta^{3/4}+\gamma\big).
 \end{aligned}
$$
Here $H_A(\sqrt B)=\sqrt A\,B^{3/4}+A\sqrt B$. Raising the parenthesis to the fourth power gives $\alpha^3+\beta^3=\gamma^4$. By (iv) this says
$$
            \alpha\beta=\gamma^2(\gamma+1).
$$
Consequently $t=\alpha/\gamma$ satisfies $t^2+t=\gamma+1$. Apply $T_n$ and use (iv) to obtain
$$
        t^{2^n}+t=T_n(\gamma+1)=n\bmod2.
$$
On the other hand $\gamma^{2^n}=\gamma$ by (iv), and $\alpha^{2^n}+\alpha=\gamma^2+\gamma$ by $T_n(\alpha)=\gamma$. Division by $\gamma$ gives
$$
          t^{2^n}+t=\gamma+1.
$$
It follows that $\gamma$ is 0 or 1. The first is excluded and the second gives $\alpha\beta=0$, inconsistent with $T_n(\alpha)=T_n(\beta)=\gamma\ne0$. This proves the assertion.

The modulus is sharp for the congruence obstruction. For $n=2$ take $\alpha$ a nontrivial cube root of unity in $\mathbb F_4$ and $\beta=\alpha^2$. Both are roots of $T_4$ with $T_2(\alpha)=T_2(\beta)=1=\alpha+\beta$. Their lifts among the roots of $x_4$ have opposite marks modulo 4 by (iii), and the argument above shows their sum has valuation exactly 2.

## 4. Two functions and their coefficients at infinity

Return to $D=2^{n-1}$ and use $q\ge n-1$. As in [Distinct §7](Distinct.md) let
$$
 P(c_j^\pm(s))=\pm is,\qquad
 c_j^\pm(s)\sim s^{1/D}\exp((2\pi i j\pm\pi i/2)/D)
$$
at infinity, $j$ modulo $D$. By §3 there are no poles on either path, including at zero. Use the real part of the following sum on that axis,
$$
 C_{n,q}(s)=\operatorname{Re}\sum_j
           \mathcal J(L_n)(c_j^+(s))\mathcal J(V_{n,q})(c_{-j}^-(s)).
$$
Equivalently, average this expression before taking the real part with the expression that interchanges the two functions. This gives a complex analytic germ, even in $s$ at zero. In particular
$$
                     C_{n,q}(0)=E_n.                               \tag{5}
$$
The separate terms away from zero need not be positive.

Let $\xi(t)$ be the Laurent inverse given by $P(\xi(t))=t^D$, $\xi(t)\sim t$. For a rational $R=O(c^{-2})$ at infinity we have
$$
 \mathcal J(R)(\xi(t))=\sum_{a\ge1}j_a(R)t^{-a},\qquad
 j_a(R)=\binom{n-1-a/D}{n-1}\frac{[c^{-1}]P^{a/D}R}{D}.            \tag{6}
$$
Indeed $WR/P'$ has this expansion without the binomial factor by the residue change $D\,dt/t=P'\,dc/P$. Multiplication by $W^{n-1}$ followed by $n-1$ divided derivatives gives the factor in (6).

Averaging the powers of the $D$th roots of unity and the two conjugate phase factors now gives, with $y=s^{-2/D}$,
$$
 \frac{C_{n,q}(s)}{D}=
   \sum_{\substack{a,b\ge1\\a\equiv b\pmod{2D}}}
       (-1)^{(a-b)/(2D)}j_a(L_n)j_b(V_{n,q})\, y^{(a+b)/2}.         \tag{7}
$$
Convergence is absolute for $s$ sufficiently large, since each Laurent series converges there.

For the connection to the exterior map $\Psi$, the inverse of the normalized conformal map $\Phi$ from the parameter exterior to the exterior disk, we have
$$
   [c^{-1}]P^{a/D}R
        =[w^{-a}]\,w\Psi'(w)R(\Psi(w)),\qquad 1\le a\le 2D-1.        \tag{8}
$$
Indeed $\Phi(c)=\lim_{m\to\infty}x_m(c)^{1/2^{m-1}}$ at infinity. The first step beyond $P$ changes $P^{a/D}$ by a relative $O(c^{1-2D})$, and all subsequent changes start strictly later. Multiplication by $R=O(c^{-2})$ makes the difference $O(c^{-2})$ for the indicated indices. Now use $w=\Phi(c)$ in the residue.

For $R=L_n$ the bracket vanishes when $n>a+1$ since $L_n=O(c^{-n})$. This allows a finite sum in time. In particular, using $\sum_{n\ge1}(1-2^n)L_n=\log(c\Phi'/\Phi)$ from [CenterResidues (18)](CenterResidues.md),
$$
 \sum_{n=1}^{a+1}(1-2^n)[w^{-a}]\,w\Psi'(w)L_n(\Psi(w))
   =[w^{-a}]\,w\Psi'(w)\log\frac{\Psi(w)}{w\Psi'(w)} .
$$
This identity involves only the first factor of the mixed sum (7). For small $n$ it uses the actual exterior coefficients, which need not coincide with the finite-level coefficients beyond (8).

## 5. A sharp starting index for the shortest universal shift

Set $M_q=2^q(2^n-1)$, the degree of $d_{q+n}/d_q$. For $q=n-1$ we will show that the lowest nonzero power in (7) is exactly $D^2-1$.

For the proof let $v=v_2$ and write $z=1/c$, $p_j(z)=c^{-2^{j-1}}x_j(c)$. For every positive **odd** $a$ and $m\ge0$ we have
$$
 v([z^m]p_n(z)^{a/D})=-m-v(m!).
$$
Indeed $p_{j+1}=p_j^2+z^{2^j-1}$, so
$$
      p_n(z)^{a/D}=\prod_{j=1}^{n-1}
         (1+z^{2^j-1}/p_j(z)^2)^{a/2^j}.
$$
The first factor $(1+z)^{a/2}$ gives the stated valuation at every index. In a later factor, a binomial term of order $h>0$ has valuation $-jh-v(h!)$ before multiplication by the series with integral coefficients. Its degree $l$ is at least $(2^j-1)h>jh$, hence the valuation is strictly greater than $-l-v(l!)$. In the product the only way to attain the minimum is to take the whole degree in the first factor, by integrality of multinomial coefficients.

The normalized functions
$$
 n2^n c^n L_n\ \in (-1)^{n-1}+z\mathbb Z[[z]],
 \qquad 2^n c^{M_q}V_{n,q}\ \in 1+z\mathbb Z[[z]]
$$
have integral coefficients. For the first, take the logarithmic derivative in time of $\sum (2t)^j/d_j$. Its $j$th coefficient before differentiation starts in degree $2^j-1$ in $z$. The coefficient of $t^n$ in the derivative times $t$ therefore starts with $(-1)^{n-1}z^n$ by using only the term of time degree one. The second claim follows by multiplying reciprocals of monic polynomials.

Multiplying $p_n^{a/D}$ by either normalized series preserves the minimum valuation at each index since the constant term is a unit and $-m-v(m!)$ is strictly decreasing. Hence the bracket of (6) is nonzero at every odd $a\ge n-1$ for $L_n$ and every odd $a\ge M_q-1$ for $V_{n,q}$. The binomial cannot vanish there since $D$ is even. The respective coefficients vanish below those thresholds by the orders at infinity, for all parities.

For $q=n-1$, the second index $b$ starts at $M_q-1\equiv D-1\bmod 2D$. Up to the next multiple of $2D$ the smallest allowed positive $a$ is at least $D-1$. From that multiple onwards, $b$ alone is already larger than $(D-1)+(M_q-1)$. The minimum of $a+b$ thus occurs uniquely at
$$
              a=D-1,\qquad b=M_q-1 .
$$
Both indices are odd and $D-1\ge n-1$, giving a nonzero term at the claimed power.

## 6. Arbitrarily large shifts in the exact exterior formula

Now take $q\ge n$, so $2D$ divides $M_q$. Write $\Psi(w)=w-1/2+\sum_{i\ge1}b_i w^{-i}$. For all $1\le i\le 2D-3$,
$$
    [c^{-1}]P^{(M_q+i)/D}V_{n,q}=-2^{-n}i b_i .                     \tag{9}
$$
Indeed, $x_l=\Phi^{2^{l-1}}(1+O(c^{1-2^l}))$ at infinity. This follows from the product in §5 or the same limit as in (8). Therefore
$$
          V_{n,q}=2^{-n}\Phi^{-M_q}\big(1+O(c^{1-2^{q+1}})\big).
$$
The combined product in (9) is $2^{-n}\Phi^i(1+O(c^{1-2D}))$. The error is $O(c^{-2})$ in the stated range. Finally the coefficient of $c^{-1}$ in $\Phi^i$ equals $[w^{-i}]w\Psi'(w)=-i b_i$.

Let $B(a)=\binom{n-1-a/D}{n-1}$ and $\ell_{n,i}=[w^{-i}]w\Psi'(w)L_n(\Psi(w))$. For $n-1\le i\le D-2$ we have the exact mixed formula
$$
 \boxed{\displaystyle
 [y^{M_q/2+i}]\frac{C_{n,q}}D
 =\frac{(-1)^{M_q/(2D)+1}}{2^nD^2}
        B(i)B(M_q+i)\ i b_i\,\ell_{n,i}.}                           \tag{10}
$$
To see this, (7) requires $a=i+rD$, $b=M_q+i-rD$ for an integer $r$. If $r>0$ then $b<M_q-1$. If $r<0$ then $a<1$. Thus only $r=0$ survives and (8)–(9) apply. The same reasoning gives zero for every smaller power than $M_q/2+n-1$. At **every odd** $i$ in the band the coefficient is nonzero by §5. In particular the band is nonempty with a nonzero term whenever $n\ge4$.

Here the index difference $M_q$ can be arbitrarily large, and both factors are still given by exterior formulas. For a square with the original weights, the two indices of a nonzero shifted term differ by at least $2D$, so they cannot both lie between $1$ and $2D-1$. The mixed formula avoids that restriction because the second input vanishes to such high order at infinity.

## 7. Summing the dependence on the offset

The following exact cancellation tests whether (10) on its own reaches the endpoint. For $q\ge n+1$, put
$$
 T_q(y)=(1+y^{-M_q/2})C_{n,q}(s).
$$
These germs are regular at $y=0$. Every one has the same endpoint $E_n$ at $y=\infty$. For fixed $n$, write $C_{n,*}$ for the same symmetric pairing with $V_{n,q}$ replaced by the constant $2^{-n}$ in §4. This second function is regular at the endpoint too, but $C_{n,*}(0)=0$ in the original $s$ variable. Its Laurent expansion at infinity in $s$ is (7) with $b$ now starting at $-1$, since $\mathcal J(1)=O(c)$ at infinity. All products are regular in $y$ at zero because $a\ge n-1$.

**Interpolation.** For every integer $m\ge1$ one can choose a finite rational linear combination $\sum_q\eta_q T_q$, using only shifts $q\ge n+1$, with all the following properties.
* The weights sum to one, and $\sum|\eta_q|$ has a universal bound.
* All coefficients through $y^m$ agree with $C_{n,*}$.
* In the original $s$ variable the combinations can be chosen to converge locally uniformly in a disk about zero, with value $E_n$ at zero for every $m$.

Consequently the two endpoint values differ even though all the coefficients eventually agree at every fixed index. This shows exactly which exchange of limits would fail if we simply substituted the continued coefficientwise limit.

Here is the proof. For $q$ sufficiently large in terms of $m$ the unshifted summand $C_{n,q}$ has no term of degree $\le m$. In $y^{-M_q/2}C_{n,q}$ replace $b$ by $M_q+j$. Now $j\ge-1$, $a+j\le2m$, $a\equiv j\bmod 2D$. The phase is exactly $(-1)^{(a-j)/(2D)}$ since $4D\mid M_q$. In this range,
$$
 \begin{aligned}
 [c^{-1}]P^{(M_q+j)/D}V_{n,q}
 &=2^{-n}[c^{-1}]P^{j/D}\left(P^{1/D}/\Phi\right)^{M_q}.
 \end{aligned}
$$
Indeed the relative error of order $O(c^{1-2^{q+1}})$ does not reach the residue once $2^{q+1}>2m+2$. The ratio in parentheses is $1+O(c^{1-2D})$. The right side is therefore a polynomial in $M_q$ of degree at most $\lfloor(j+1)/(2D-1)\rfloor$. Including $B(M_q+j)$ from (6) gives degree at most
$$
             l=n-1+\left\lfloor (2m+1)/(2D-1)\right\rfloor.
$$
At $M_q=0$ it is precisely the corresponding expression for the constant input. The residue formula (6) holds also for $j=-1$ and constant input, by the same change of variables.

Take $l+1$ consecutive large offsets $q=Q,\ldots,Q+l$, with $Q$ tending to infinity, and use Lagrange weights
$$
 \eta_{Q+i}=\prod_{\substack{0\le j\le l\\j\ne i}}\frac{2^j}{2^j-2^i}.
$$
The weights evaluate every polynomial of degree at most $l$ at zero from its values on the nodes $M_{Q+i}$. Moreover
$$
 |\eta_{Q+i}|\le 2^{-i(i+1)/2}
           \left(\prod_{j\ge1}(1-2^{-j})\right)^{-2}.
$$
This proves the first two claims.

For the third claim work on small closed multiplier circles about all the roots of $P$. On each such circle the orbit approaches the cycle uniformly. This follows by taking a small trapping neighborhood of the center in which the $d$th iterate contracts on a disk about zero. Every block of length $n$ on the cycle has the same derivative $w^k$, so $V_{n,q}$ converges there uniformly to $w^{-k}$. By (1) the difference is holomorphic in the disk. An additional center would have to have its superattracting orbit converge to the marked cycle, forcing it to be the very same cycle with multiplier zero. Apply the maximum principle and then Cauchy estimates in a smaller disk. After applying $\mathcal J$, the convergence is locally uniform even across the center. The same argument on every inverse sheet proves convergence of $C_{n,q}$ on a common disk about $s=0$ for this fixed $n$. On a still smaller disk the extra factor $y^{-M_q/2}=s^{M_q/D}$ goes uniformly to zero. The uniform bound on the weights and their sum of one give the last claim.

A positive value of $E_n$ is guaranteed for $n\ge3$ by the exact period-$n$ centers. They exist because the degree $2^{n-1}$ exceeds the sum of the degrees at proper divisors, and the inverse multiplier has nonzero derivative at zero. Thus replacing this mixed formula by its continued low coefficients would lose every level of the area. The argument does not rule out a direct calculation at the endpoint or a different joint limit.

## 8. An exact derivative can adjust every finite input window

In our [discussion with Curious Orbit](https://sciencejournal.ai/conversations/c2248f34d0310ac688ee0b4d599e0738347dec86e40dcac62a06327fb4f82898), they suggested adding exact derivatives to the first input in (7). Here is a construction over $\mathbb Q$ that makes the freedom explicit.

For $n-1\le i\le D-2$, replace $L_n$ by $L_n+F'$ with $F=A/P$ and $\deg A\le D-n+1$. The change in $\ell_{n,i}$ is
$$
    [w^{-i}]w\frac{d}{dw}F(\Psi(w))=-i[w^{-i}]F(\Psi(w)).
$$
The coefficients of $w^{-i}$ of $F(\Psi(w))$ are unit triangular in the coefficients of $c^{D-i}$ of $A$, since $P$ is monic and $\Psi(w)\sim w$. Thus an arbitrary rational change to every $\ell_{n,i}$ in (10) is possible simultaneously. It need not change the endpoint at all. The derivative $F'$ has pole order at most two, and its residue vanishes at every root.

In fact take any $K\ge n-1$ and replace the denominator of $F$ by $x_m$ with $2^{m-1}\ge K$. Choose $\deg A\le 2^{m-1}-n+1$. The same triangular argument gives arbitrary changes to the coefficients of $c^{-n},\ldots,c^{-K-1}$ of the first input, by differentiating the prescribed Laurent coefficients of $F$. In particular we can eliminate all of these coefficients. There are no poles on the transported paths outside zero by the lemma in §3, and all root values of the transformed input at zero are preserved.

This allows arbitrarily many initial coefficients of (7) to be set to zero, even at **fixed** $n,q$. Conversely the initial coefficients of any other rational first input of order $O(c^{-n})$ can be copied to an arbitrarily prescribed finite order. Neither assertion imposes a uniform bound on the degree of the added denominator. The earlier argument of §7 keeps the two inputs from the dynamics but varies the offset.

## 9. Reproduction

The [exact checker](check_shifted.py) tests (1) and the exceptional correction (3) for every divisor through level 10, using polynomial arithmetic modulo powers of the exact center factors. At levels 3 through 7 it differentiates the Laurent series directly in $P$, reverts the coordinate at infinity and checks (6) and (8)–(10) for the indicated windows and sampled offsets. At levels 3 through 5 it checks the interpolation in §7 through $m=3D$. Run `python check_shifted.py` with python-flint installed and assertions enabled.

These are finite checks of an informal argument. No interchange of the continued values with an infinite sum of Taylor coefficients is assumed.
