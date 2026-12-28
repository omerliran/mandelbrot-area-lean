# The area from two lists of real algebraic integers

Informal proof, December 28, 2026. Put $P_0(z)=z$, $P_{m+1}(z)=P_m(z)^2+z$, $D=2^m$, $dm=dA/\pi$ and $a=m(M)$. All sums of roots below use multiplicity. This uses the moving angle calculation of [Shear](Shear.md).

There is a fixed rule for producing two monic integer polynomials $C_m$ and $B_m$. **The sum of the real roots of $C_m(U)B_m(-U)$ tends to $a$.** No division or centering is required. All their complex roots are bounded in modulus by a common constant. The two polynomials $C_m(U)$ and $B_m(U)$ have the same degree and the same first $5D$ power sums over all complex roots. Their next power sums differ. We calculate the first differing coefficient exactly.

The rule uses just fixed points and cycles of length two of one polynomial $F$. With $m\ge1$ take
$$
 \begin{gathered}
 A=80,\qquad T=16^m,\qquad p(z)=zP_m(z)^5,\qquad
 d=5D+1,\qquad r=d+1,\\
 X=A+z,\qquad F(X)=X p(X-A)/T,\\
 Q(U,X,Y)=U^2-XYU-X^2Y^2+25(X-Y)^2 .
 \end{gathered}
$$
Use each **unordered** pair once in the two products
$$
 \begin{aligned}
 C_m(U)&=\prod_{\{X,Y\}:\, X\ne Y,\ F(X)=Y,\ F(Y)=X} Q(U,X,Y),\\
 B_m(U)&=\prod_{\{X,Y\}:\, X\ne Y,\ F(X)=X,\ F(Y)=Y} Q(U,X,Y).
 \end{aligned}                                                     \tag{1}
$$
Include the fixed point zero. All the coefficients needed before elimination can be fixed independently of $m$. Iterate $(v,z,t)\mapsto(v^2+z,z,16t)$ from $(z,z,1)$ in each coordinate and impose the terminal conditions after clearing $T$.

For all sufficiently large $m$, both polynomials have degree $N=r(r-1)$ and exactly $r-2$ real roots. Write $L_m=\{|p|\le T\}$. The estimate is
$$
 \boxed{\displaystyle
 \sum_{\substack{C_m(u)=0\\u\in\mathbb R}}u
 -
 \sum_{\substack{B_m(u)=0\\u\in\mathbb R}}u
       =m(L_m)+O(D^{-3})\ \longrightarrow\ a .}                    \tag{2}
$$
The rate in (2) compares the real sums with the finite sublevel only. The passage from the sublevels to $M$ needs no assumption on the area of the boundary. The construction does not evaluate the limiting sum in closed form.

## 1. Separability at five

Write $G=TF$. The polynomials $G(X)-TX$ and $T^{r+1}(F(F(X))-X)$ are monic over $\mathbb Z$. Also $F$ is defined modulo five since $T$ is a unit there. Modulo five one has
$$
               F'(X)=2p(X-A)/T .
$$
At zero this is zero. At any nonzero fixed point it is two. At any nonzero fixed point of the second iterate the product of the two derivatives is four. Indeed $F(X)F(Y)=XY$ there and $XY\ne0$. Thus both equations are separable modulo five. All $r$ fixed points are distinct, all $r^2$ fixed points of the second iterate are distinct and the degree in each case of (1) is $N$.

The coordinates of every pair are algebraic integers. The lists are Galois invariant, so both products are monic over $\mathbb Z$. Work in their coordinate splitting field, at any prime over five. The normalized valuation with $v(5)=1$ is integer valued. To see this, lift all the distinct roots of the reductions by Hensel's lemma in the unramified extension of $\mathbb Q_5$ corresponding to a finite field splitting those reductions. All nonzero coordinates are units since zero itself occurs and roots have distinct reductions.

For a pair with $XY\ne0$, put $b=XY$ and $e=(X-Y)^2$. The discriminant of its quadratic is
$$
                     5(b^2-20e).
$$
It has valuation one, so this quadratic is irreducible over the coordinate splitting field. If one root is real then the conjugate quadratic has that same root. Irreducibility gives equality of the two monic quadratics, so **both $b$ and $e$ are real**. The converse needs the discriminant sign, which we check next.

## 2. Only conjugate pairs give real roots

For large $m$, all roots of $p(z)=T$ lie in $|z|<3$. In fact for $|z|\ge3$,
$$
          |P_m(z)|\ge 2(|z|/2)^D
$$
by successive squaring with a factor $1/2$ or better. Also for a two-cycle with $X=A+z$ and $Y=A+w$ one has $p(z)p(w)=T^2$. If $|z|\ge3$, then $|w|<3$ and
$$
                |X|=T|Y|/|p(z)|\le1
$$
for all large $m$. Consequently $|X|,|Y|\le83$ throughout (1) and $\Re(X+Y)>0$ even when a coordinate is zero. This gives an absolute bound on all roots of both products by the quadratic formula. For a pair containing zero the roots are $\pm5i$ times the other coordinate and neither is real.

Suppose now that $b,e$ are real. Since $(X+Y)^2=e+4b$ and $\Re(X+Y)>0$, the sum is real. Thus $X,Y$ are either conjugate nonreal numbers or distinct real numbers. In the conjugate case $e<0$, and the two roots are real with sum $b=|X|^2$. In the real case consider first an outlying coordinate as above. Then $|b|\le83$ while $|X-Y|\ge76$, giving negative discriminant.

For two real coordinates with $|z|,|w|<3$, both $p(z)$ and $p(w)$ are at least $77T/83$. For real $z<-2$ the iterate $P_m(z)$ is positive, so $p(z)<0$. On $[-2,0]$ its modulus is at most 64. Hence both $z,w$ must be positive. On the positive ray $p$ and $(A+z)p(z)$ are strictly increasing. There is only one such fixed point and there is no distinct real two-cycle there. This completes the test.

It also follows that $C_m(U),B_m(U)$ have simple roots and have none in common. Indeed two irreducible quadratics sharing a root have the same $b,e$ and thus determine the same pair since $\Re(X+Y)>0$. Pairs with a zero coordinate give roots in the coordinate field enlarged by $i$, still unramified at five. They cannot share a root with a quadratic of discriminant valuation one. For two pairs with zero, equality up to a sign of their other coordinates gives equality by positive real part. In fact $C_m(U)B_m(-U)$ is also squarefree. A common root from two nonzero pairs after reflection would give opposite products $b$. In the reference list $\Re b\ge77^2-9$, and a cycle has either the same lower bound or $|b|\le83$.

## 3. A quadratic weight removes an angular average

We give the details needed to apply the angle calculation at $p$ instead of $P_m$. The critical values of $P_m$ have modulus at most two, as in [UnitLogs §1](UnitLogs.md). The critical values of $p$ have modulus bounded by an absolute $C$. Here is one way to see the latter bound.

The roots $\alpha$ of $P_m$ lie in $|\alpha|\le2$. For $|z|>3$, $\Re(zP_m'/P_m)>0$ by summing $z/(z-\alpha)$, and therefore $p'$ does not vanish there. When $|z|\le3$ and $|P_m(z)|>2\exp(2)$, lift the disk of radius two about $\log P_m(z)$ through $P_m(Z)=\exp u$ starting at $Z=z$. The local inverse continues on the disk by the bound on critical values. The lift is univalent since the exponential is injective there. Its image omits zero, so Koebe's quarter theorem gives
$$
             |P_m(z)/P_m'(z)|\le 2|z|.
$$
This excludes $p'(z)=0$ by $p'=P_m^4(P_m+5zP_m')$. Thus we may take $C=3(2\exp(2))^5$.

Let $p(\gamma(t))=T\exp(it)$ traverse the level in positive orientation. It has a single lift of period $2\pi d$ in the sense that continuing one inverse branch around the target circle visits all $d$ branches. This follows by deforming to a large circle where the leading monomial gives cyclic monodromy. The lift is holomorphic on $|\Im t|<\log(T/C)$ and has modulus at most three there for large $m$, since $|p|\le T^2/C$ and $D$ grows faster than $\log T$. On the real axis $|\gamma'|=O(1/\log T)$ by Cauchy's estimate.

For $j=0,1$ use the two angles
$$
        \Theta_j(t)=t+2j\arg(A+\gamma(t)).
$$
The argument takes values in $(-\pi/2,\pi/2)$. Both angles have strictly positive derivative for large $m$ and increase by $2\pi d$ in one period. Define
$$
        S_j(\theta)=\sum_{\Theta_j(t)=\theta\bmod 2\pi}
                          |A+\gamma(t)|^2 ,
$$
summing within one period. At zero the lists are the $d$ solutions of $p(z)=T$ and of $(A+z)p(z)=T(A+\bar z)$ on this level, respectively.

In each list there is exactly one real point. It is the same positive solution of $p(z)=T$. All other points form conjugate pairs. In $S_1$ they correspond to $F(X)=\bar X$ with $X=A+z$, since $-A$ is off the level. In $S_0$ they are the nonreal fixed points paired with their conjugates. By §§1–2 each quadratic for one of these pairs contributes exactly two real roots with sum $|A+z|^2$. This proves the stated counts and gives
$$
                 \sum_{C_m(u)=0,\ u\in\mathbb R}u
                 -\sum_{B_m(u)=0,\ u\in\mathbb R}u
                       =\tfrac12(S_1(0)-S_0(0)).                 \tag{3}
$$

Average in $\theta$ using $d\theta/(2\pi)$. In the difference the $dt$ terms cancel. The weight removes both denominators, giving
$$
 \begin{aligned}
 \langle S_1-S_0\rangle
    &=\frac1{2\pi i}\oint_{\partial L_m}|A+z|^2
                       \left(\frac{dz}{A+z}-\frac{d\bar z}{A+\bar z}\right)\\
    &=\frac1{2\pi i}\oint_{\partial L_m}
                ((A+\bar z)dz-(A+z)d\bar z)=2m(L_m).
 \end{aligned}                                                      \tag{4}
$$
For the passage to the single angle in (3), put $\gamma^*(t)=\overline{\gamma(\bar t)}$ and $W=(A+\gamma)(A+\gamma^*)$. For $k\ne0$, integration by parts gives
$$
 \widehat S_j(k)=\frac1{2\pi i k}\int_0^{2\pi d}
      e^{-ikt}\left(\frac{A+\gamma^*}{A+\gamma}\right)^{jk}
                                                 W'(t)\,dt.
$$
Shift to the line $\Im t=-\operatorname{sgn}(k)(\log(T/C)-1)$. Periodicity cancels the ends. The quotient and its reciprocal have modulus at most $83/77$ and $W'$ is uniformly bounded on the new line by Cauchy's estimate. Hence, with an absolute $C_1$,
$$
                |\widehat S_j(k)|\le
                       \frac{C_1d}{|k|}(C_1/T)^{|k|}.
$$
Summing gives an error $O(d/T)=O(D^{-3})$ in (4) at $\theta=0$. Finally on $M$ one has $|p|\le64$, whereas off $M$ the orbit eventually escapes with $\log|P_m(z)|$ bounded below by a positive multiple of $D$ for each fixed $z$. The sublevels remain in $|z|\le3$ for large $m$. Dominated convergence and (3)–(4) prove (2).

## 4. The precise first separation in the complex traces

Use $s_i=\sum_{F(X)=0}X^i$ and $s_0=r$, including multiplicity. For $0\le i,j\le d=r-1$ consider the difference of two ordered traces, with the diagonal included,
$$
 E_{ij}=\sum_{F(F(X))=X} X^i F(X)^j
            -\sum_{F(X)=X,\,F(Y)=Y} X^i Y^j .
$$
Let $\delta_i$ equal one if $i=d$ and zero otherwise. Then
$$
     \boxed{E_{ij}=-dT(\delta_i s_j+\delta_j s_i)
                             +2dT^2\delta_i\delta_j.}              \tag{5}
$$
Indeed, first replace the equation in the first sum by $F(F(X))=0$. Its trace is $s_i s_j$. For each outer root $Y$ of $F$ the trace of $X^i$ over $F(X)=Y$ is $s_i$ since $i<r$. Similarly the trace of $X^i$ over $F(X)=X$ is $s_i+dT\delta_i$ by the Newton identities.

To restore $F(F(X))=X$, the change in the monic polynomial is $-T^{r+1}X$. The test has degree $i+rj\le r^2-1$, with equality only for $i=j=d$. In that case its leading coefficient is $T^{-d}$, so the trace correction is $(r^2-1)T^2$. Subtracting the fixed point product gives (5).

Let $q_k(X,Y)$ sum the $k$th powers of the two roots of $Q$. Thus
$$
 q_0=2,\qquad q_1=XY,\qquad
 q_k=XY q_{k-1}+(X^2Y^2-25(X-Y)^2)q_{k-2}.
$$
It has degree at most $k$ separately in each variable. The difference of the complete $k$th power sums of $C_m,B_m$ is half of (5) applied linearly to $q_k$, as the diagonal cancels. Thus all power sums agree up to and including $k=d-1$.

Write $h_k(Y)=[X^k]q_k(X,Y)$, $l_k=[Y^k]h_k(Y)$. These polynomials satisfy
$$
         h_0=2,\qquad h_1=Y,\qquad
         h_k=Yh_{k-1}+(Y^2-25)h_{k-2}.
$$
In particular $l_k$ are the Lucas numbers. At $k=d$ use (5) and the Newton identities once more to obtain
$$
       \boxed{\displaystyle
       [U^{N-d}](C_m-B_m)=T\left(\sum_{F(X)=0} h_d(X)-T l_d\right).} \tag{6}
$$
This is a nonzero integer. The sum on the right is zero modulo five, as $G=X(X-A)P_m(X-A)^5$, $A\equiv0$ and $h_d(Y)\equiv l_dY^d$ modulo five. Meanwhile $l_d\equiv 2(1/2)^d\bmod 5$ by the recurrence, and $T$ is a unit. Thus (6) gives the exact first difference.

## 5. Exact checks and remaining question

[The exact script](check_real_trace.py) constructs both polynomials. It uses ordered resultants, integer interpolation, polynomial square roots and Descartes' rule with subdivision. It also computes the right side of (6) by taking the coefficient of $X^{r-1}$ in the remainder of $h_d G'$ modulo $G$ for the trace term. Indeed the logarithmic derivative $G'/G$ has residues equal to root multiplicities.

The default test at $m=1$ gives two polynomials of degree 132 with 10 real roots each, agreeing in the first 11 coefficients counting the leading one. The option `--extended` also checks $m=2$, with degree 462, 20 real roots each and 21 equal leading coefficients. Both tests check (6) exactly.

The usual complete power sums can agree through a growing range even with bounded roots and known first coefficient of disagreement. Equations (2) and (6) separate the two tasks. One still needs a summation law for the **real** portion of the trace. This comparison alone gives no evidence that (6) determines that portion by a finite formula. The argument here is on paper and the polynomial checks are separate from the Lean proof of the earlier area identities.
