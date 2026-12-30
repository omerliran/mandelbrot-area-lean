# Distinct critical values at every level of the quadratic critical orbit

Informal proof for review, December 30, 2026. Set $x_1(c)=c$, $x_{j+1}(c)=x_j(c)^2+c$. Write $P=x_n$ of degree $2^{n-1}$. We prove the following assertion, prompted by the issue of transporting complex conjugation in Curious Orbit's [swarm note 2806](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:396ede548f69574612cd4360949a3e891742a5ea3304a409e77970b4b93e6da5).

**Theorem.** All the critical points of $P$ are simple, and their critical values are pairwise distinct. In particular any finite **real** branch value of the inverse polynomial comes from exactly one critical point, which is real.

Simplicity alone does not imply distinct critical values. We strengthen distinctness in §6 to separate levels and rule out every nonreal root-of-unity direction for the critical values. As a consequence, §§7–8 use two imaginary rays to transport the area weights without the corrections needed on the real axis. The proof compares two Newton polygons in a disk about a critical point. We need only a few terms of each polynomial in that disk, even at arbitrarily high degree.

## 1. Which collisions need testing?

Put $N=n-1$, $a_i=x_{i+1}(c)$ and $A_i=2a_i$ for $0\le i\le N$, where $c$ is a critical point. Work over the algebraic closure of $\mathbb Q_2$, with $v(2)=1$. This suffices since the points and their images are algebraic numbers. The case $N=0$ is empty. For each
$$
         0\le l\le N-1,\qquad q=2^l ,
$$
there are precisely $q$ roots of $P'$ of valuation $-1/q$, counted with multiplicity. Indeed
$$
        P'=1+\sum_{i=0}^{N-1}\prod_{j=i}^{N-1}2x_{j+1}.
$$
The indicated products have degrees $2^N-2^i$, leading coefficients $2^{N-i}$ and all other coefficients divisible by this same power of two. Thus the Newton polygon has successive edges of horizontal lengths $2^{N-1},2^{N-2},\ldots,1$ and vertical increments one. In each group a root generates a field of ramification index at least $q$ by its valuation, hence has at least $q$ distinct conjugates of the same valuation. This proves simplicity. The values in different groups have different valuations since
$$
    v(a_i)=-2^i/q,\qquad v(A_i)=1-2^i/q .
$$
The group $q=1$ has size one. From now on $q\ge2$.

## 2. The two local polynomials

Put
$$
 Y_i(z)=x_{i+1}(c+z)-a_i,\qquad s_i=Y_i'(0),\qquad
 R_i(z)=\frac{Y_i'(z)-s_i}{2}.
$$
Starting from $Y_0=z$, $s_0=1$ and $R_0=0$, we have
$$
 \begin{aligned}
  Y_{i+1}&=z+A_i Y_i+Y_i^2,\\
  s_{i+1}&=1+A_i s_i,\\
  R_{i+1}&=A_i R_i+s_i Y_i+2Y_i R_i .
 \end{aligned}                                                       \tag{1}
$$
All three are integral through $i=l+1$. Write
$$
 A=A_l,\qquad B=A_{l-1},\qquad C=A_{l-2},\qquad D=A_{l-3},
$$
using zero for a negative index. The nonzero entries have respective valuations $0,1/2,3/4,7/8$. We use $O_r$ and $O_{>r}$ for terms of valuation at least $r$, respectively greater than $r$, coefficient by coefficient. Congruences denoted $\equiv$ in §§2–3 are modulo $O_{3/2}$.

Write $h=s_{l+1}$. In the case $N=l+1$ this is zero. In the case $N>l+1$, starting at $s_N=0$ and going backwards gives
$$
 h=-1/A_{l+1}+O_4=-2/(A^2+4c)+O_4=-2+O_2.
$$
For the last equality, first $h=O_1$, so $A=(h-1)/s_l=-1+O_{1/2}$ and $A^2=1+O_1$. In both cases, on putting $e=B^2=2A-4c\equiv-2$, we have
$$
   s_l\equiv1+B+BC,\qquad A\equiv-1+B+BC-e+h .                       \tag{2}
$$

Normalize the target polynomial and its derivative by
$$
  K_i=\prod_{l+1\le j<i} A_j,\qquad
  T_i=Y_i/K_i\quad (i\ge l+1),\qquad T=T_N,\quad R=T'/2.
$$
Each step after $l+1$ gives
$$
   T_{i+1}=T_i+z/K_{i+1}+(K_i/A_i)T_i^2.
$$
For $i=l+j$ with $j\ge1$, one has $v(K_i/A_i)=j$ and $v(1/K_{i+1})=2^{j+1}-j-2$. Thus all $T_i$ are integral. All $T_i'$ are $O_1$ since $Y_{l+1}'=h+2R_{l+1}$ and the displayed recursion preserves this bound. Consequently
$$
  T\equiv Y_{l+1}-hz-hY_{l+1}^2,\qquad R=R_{l+1}+O_2 .               \tag{3}
$$
The derivative statement concerns the nonconstant coefficients, since both sides have zero constant term. In fact each step in $T_i'/2$ other than its constant term adds $(K_i/A_i)T_i T_i'$. The linear coefficient of $T$ is zero exactly.

## 3. Valuations of the low coefficients

First let $l\ge2$. Denote $U_i=\sum_{j=0}^i z^{2^j}$, with $U_i=0$ for $i<0$. Use the abbreviations
$$
       w=U_l,\quad u=U_{l-1},\quad v_0=U_{l-2},\quad r=U_{l-3}.
$$
For such a sum $U$, let $L(U)$ be the sum of all pairwise products of distinct monomials, counted once. In the next computations a coefficient of valuation at least $1/2$ can be negated freely modulo $O_{3/2}$.

For $i\le l$, $Y_i=U_i+O_{1/2}$ by (1), more precisely with error $O_{1-2^{i-1}/q}$ for $i>0$. The last steps of (1) give
$$
 \begin{aligned}
   Y_{l-2}&=v_0+D r+O_1,\\
   Y_{l-1}&\equiv u+2L(v_0)+C v_0,\\
   Y_l&\equiv w+2L(u)+B u+BC v_0 .
 \end{aligned}                                                       \tag{4}
$$
For instance $Y_{l-1}^2\equiv u^2$ because the error before squaring has valuation at least $3/4$. In contrast $Y_l^2\equiv w^2+e u^2$. Substitution of (2) and (4) gives
$$
 \begin{aligned}
 Y_{l+1}\equiv{}&z^{2q}+2z^q u+(B+BC+e)z^q
                   +BC z^{q/2}+(h-e)w+ez .
 \end{aligned}                                                       \tag{5}
$$
Indeed $L(w)-L(u)=z^q u$ and $e(u+u^2)\equiv e(z+z^q)$. In (3) the last square contributes just $-h z^{4q}$ at this precision.

For the derivative a weaker precision suffices. Take (1) modulo $O_1$. Then $R_{l-1}=v_0+O_{1/2}$ and
$$
   R_l=u+B v_0+C(u+v_0)+O_1 .
$$
Indeed $s_{l-1}=1+C+O_1$ and $Y_{l-1}=u+C v_0+O_1$. Inserting these in $R_{l+1}$ and using (2)–(4) gives
$$
  R=(1+B)z^q+(B+C)z^{q/2}+O_1,\qquad
  T=z^{2q}+B z^q+O_1.                                               \tag{6}
$$
In the first identity one uses $w+u\equiv z^q$ and $u+v_0\equiv z^{q/2}$ modulo $O_1$. In the second use (5).

Both identities in (6) hold also for $l=1$. Here $B=2c$, $C=0$, $Y_1=(1+B)z+z^2$, $R_1=z$ and $A=-1+B+O_1$. Substitution in (1) and (3) is immediate. In particular the reduction modulo the maximal ideal of $R$ for every $l\ge1$ is $z^q$. Hence it has exactly $q$ roots of positive valuation, counting zero. These yield $q$ critical points $c+z$ of valuation $-1/q$, exhausting the group. It suffices to exclude any nonzero root of positive valuation common to $T$ and $R$.

## 4. The coefficient of the square

Put $t_j=[z^j]T$, so $t_2=[z]R$. The exact valuation is
$$
   H=v(t_2)=
   \begin{cases}
    1/2 & q=2,\\
    1 & q\ge4,\ N=l+1,\\
    5/4 & q=4,\ N>l+1,\\
    3/2 & q\ge8,\ N>l+1 .
   \end{cases}                                                      \tag{7}
$$
For $q=2$ this follows from (6). With $q\ge4$ and $h=0$, the term $-e w$ in (5) supplies the degree-two coefficient of valuation one, and all other contributions have greater valuation. With $q=4$ and $N>l+1$ it is $BC$ instead, since $h-e\equiv0$.

Suppose now $l\ge3$ and $N>l+1$. We need one more coefficient at exact valuation $3/2$. Write $t_{i,2}=[z^2]Y_i$. By (1),
$$
      t_{i+1,2}=s_i^2+A_i t_{i,2}.
$$
We have $t_{l-1,2}=1+C+O_{>1}$ since $s_{l-2}=1+O_{7/8}$ and $t_{l-2,2}=1+O_{3/4}$, including $t_{1,2}=1$. Therefore
$$
 \begin{aligned}
  t_{l,2}&=1+C^2+B+BC+O_{>3/2}=s_l+C^2+O_{>3/2},\\
  s_l^2&=1+2B+B^2+O_{>3/2}=-1+O_{>3/2}.
 \end{aligned}
$$
In the second line $B^2=2A-4c=-2+2B+O_{>3/2}$. Thus by (3)
$$
 t_2=s_l^2+A t_{l,2}+O_2
     =-1+(h-1)+A C^2+O_{>3/2}=A C^2+O_{>3/2}
$$
since $h=-2+O_2$. This proves (7).

## 5. Separating the roots

For $q=2$, (6) shows that the only possible positive valuation of a nonzero root of $T$ is $1/4$. At this valuation the degree-two term of $R$ is uniquely smallest in valuation.

For $q\ge4$, the negative-slope part of the Newton polygon of $T$ has vertices
$$
                 (2,H),\quad(q,1/2),\quad(2q,0).
$$
Indeed (6) suffices when $H=1$. In the other cases, (3) and (5) say that in degrees $2$ to $q-1$ the only possible term below valuation $3/2$ is $BC z^{q/2}$. For $q=4$ this is the first vertex and for $q\ge8$ its height $5/4$ exceeds $1+1/(q-2)$, the ordinate on the first segment at $q/2$.

Thus a nonzero common root with positive valuation $\rho$ must satisfy
$$
         \rho=\frac1{2q}\quad\text{or}\quad
         \rho=\frac{H-1/2}{q-2}.
$$
The degree-$q$ term of $R$ in (6) has uniquely least valuation whenever $0<\rho<1/q$. This excludes the first possibility and also the second when $H=1$ and $q>4$.

For $N>l+1$ the second possibility has $\rho>1/q$. The degree-$q/2$ term of $R$ now has valuation $1/2+q\rho/2$, strictly less than $q\rho$. At $q\ge8$ this valuation is $1+\rho$ since $\rho=1/(q-2)$. All terms of the error in (6) have strictly greater valuation since $R(0)=0$ and the linear coefficient has valuation $3/2$. For $q=4$ the valuation is $5/4$ at $\rho=3/8$. The linear term has valuation $5/4+3/8$, and errors in higher degrees cost at least $1+2(3/8)$. Thus $R$ cannot vanish.

Only $q=4$ with $N=l+1$ remains, so $n=4$. The following certificate in $\mathbb F_3[w]$ suffices. Direct elimination gives
$$
 \begin{aligned}
 d(w)&=\operatorname{disc}_c(x_4(c)-w)\bmod 3
             =-w^7+w^6+w^4+w^2+w-1,\\
  1&=(1-w^2-w^4)d+(w^5-w^4+w^3-w^2+w-1)d'.
 \end{aligned}
$$
Since the discriminant still has degree seven, it is squarefree in characteristic zero. This completes the proof. In particular the topological monodromy of $P$ is the full symmetric group. The covering is connected and the group is generated by the transpositions at the finite branch values. Distinctness of unordered **products** of critical values is a separate question.

## 6. A direction with no collisions, simultaneously at all levels

**Separation across levels.** If two critical values have quotient a root of unity, they come from the very same point at the very same level.

Indeed write $m=N-l\ge1$. The valuation $-2^m$ of the critical value determines $m$. With $A=A_l$ we have
$$
        4 a_{l+1}=A^2+4c=-1+O_{>1}.
$$
In fact, using $B=0$ for $l=0$,
$$
   4a_{l+1}+1=(A+1-B)(A+1+B)
$$
since $B^2+4c=2A$. For $l\ge1$ both factors have valuation greater than $1/2$ by $A=-1+B+O_{>1/2}$ and $v(2B)=3/2$. At $l=0$ one has $A=2c=-1+O_1$ by the backward recurrence for $s_i$. Each further step squares the normalized value and adds a term of valuation greater than one. Explicitly
$$
  2^{2^j}a_{l+j}
       =\begin{cases}
          -1+O_{>1} & j=1,\\
           1+O_{>1} & 2\le j\le m .
        \end{cases}
$$
Thus the quotient of two critical values of equal valuation lies in $1+O_{>1}$. The only root of unity in this set is one, since for $v(y)>1$ raising $1+y$ to an odd positive power preserves its distance from one and squaring increases the valuation of the difference by exactly one.

It remains to distinguish levels for identical values. By §1 the local field degree of $c$ over $\mathbb Q_2$ is exactly $q=2^l$. By the theorem all its conjugates have distinct images. So the critical value has local degree $q$ too, determining $l$ and hence $n$.

Since all the critical values are nonzero, no two are negatives of one another. More generally a nonreal critical value has argument outside $\pi\mathbb Q$. Otherwise division by its complex conjugate gives a nontrivial root of unity. Thus every ray of nonreal root-of-unity direction is free of critical values at every level, including the two imaginary rays.

## 7. The actual area labels on two rays

Let $D_0=2^{n-1}$. For $s\ge0$, take the roots $c_j^+(s)$ of $P(c)=is$ and $c_j^-(s)$ of $P(c)=-is$, indexed modulo $D_0$ by their asymptotics at infinity
$$
       c_j^\pm(s)\sim s^{1/D_0}\exp\left(\frac{2\pi i j\pm\pi i/2}{D_0}\right).
$$
By §6 these labels extend analytically all the way to $s=0$, with
$$
                     \overline{c_j^+(s)}=c_{-j}^-(s).
$$
The two lists agree as sets at zero. At other points of the positive axis they are disjoint. The equality follows from uniqueness of simple inverse branches. Neither swaps nor a real-root correction is required on this path.

Here are rational formulas for the weights. Use [CenterResidues (1)–(4)](CenterResidues.md) with
$$
 L_n(c)=[t^n]\log\sum_{j\ge0}\frac{t^j}{(f_c^j)'(c)} .
$$
For each $d\mid n$ put $k=n/d$. For a root $b$ of $P$ let $u_b$ be $\operatorname{Res}_b L_n$ if $b$ has exact period $d$ and zero otherwise. Thus in period $d$ it is $[w^k]g_b(w)$ for the inverse multiplier. Set
$$
   A_{n,d}(c)=P(c)\sum_{b:P(b)=0}\frac{u_b}{c-b},\qquad
   U_{n,d}(c)=\frac{A_{n,d}(c)}{P'(c)}.
$$
The coefficients are rational by Galois symmetry. Alternatively compute the simple-pole terms of $L_n$ by ordinary rational Hermite reduction, keeping just the denominator of period $d$. The derivative of a rational function has zero residues. The polynomial $A_{n,d}$ has degree less than $D_0$ and $U_{n,d}(b)=u_b$. Its only possible finite poles are critical points of $P$.

Define
$$
       H_{n,d}(s)=\sum_{j\bmod D_0}
             U_{n,d}(c_j^+(s))\,U_{n,d}(c_{-j}^-(s)).
$$
This is an algebraic germ continued along the positive real axis. It is holomorphic locally even at $s=0$ and real nonnegative along the axis. Its germ at zero is even in $s$, since there each root continues uniquely from its own value $b$ and the two factors at conjugate $b$ are interchanged by $s\mapsto-s$. Now
$$
  \boxed{\displaystyle
     \frac{|M|}{\pi}=\frac7{16}+
              \sum_{n\ge3}\sum_{d\mid n}\frac nd\,H_{n,d}(0).}        \tag{8}
$$
This follows by integrating $|g_b'|^2$ in each multiplier disk. The [exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean) makes the sum exhaustive. The first two indices give $7/16$ using $g_0(w)=w/2-w^2/4$ and $g_{-1}(w)=-1+w/4$.

## 8. Rational initial data and a vanishing limit at infinity

Take $n\ge3$. The sum $\sum_b u_b$ vanishes. In fact [CenterResidues (10)](CenterResidues.md) gives degree at most $\lfloor2/d\rfloor$ in $w$ for the sum of all inverse multipliers in period $d$, while $k=n/d>2/d$. Thus $\deg A_{n,d}\le D_0-2$.

Take the Laurent inverse $\xi$ at infinity with $P(\xi(t))=t^{D_0}$ and $\xi(t)=t+O(1)$. Put
$$
 U_{n,d}(\xi(t))=\sum_{a\ge1} h_a t^{-a},\qquad
                 h_a=\frac1{D_0}[c^{-1}]\,A_{n,d}(c)P(c)^{a/D_0-1}.   \tag{9}
$$
The power at infinity uses leading term $c^{a-D_0}$. To obtain (9) change variables in the Laurent coefficient using $D_0\,dt/t=P'(c)\,dc/P(c)$. All $h_a$ are rational.

Set $y=s^{-2/D_0}$. For large positive $s$,
$$
 \frac{H_{n,d}(s)}{D_0}
   =\sum_{a\ge1}h_a^2 y^a+
      2\sum_{r\ge1}(-1)^r\sum_{a\ge1} h_a h_{a+2rD_0} y^{a+rD_0}.      \tag{10}
$$
Indeed the root average first forces the difference of the two indices to be a multiple of $D_0$. The two orders for a difference $jD_0$ have combined phase $2\cos(\pi j/2)$, so all odd multiples disappear. Absolute convergence at large $s$ follows from Laurent convergence. In addition $h_{jD_0}=0$ for $j\ge1$ by (9).

Consequently (8) uses only power series over $\mathbb Q$ at $y=0$ with a specified nonsingular continuation for every positive real $y$. The endpoint is $y\to+\infty$. In the original variable $H_{n,d}(s)=O_{n,d}(s^{-2/D_0})$ at infinity, so also
$$
 H_{n,d}(0)=-\int_0^\infty H_{n,d}'(s)\,ds .
$$
This last integral converges absolutely for each fixed pair. At zero this follows from the even germ, and at infinity from (10). In particular there is no contribution from the endpoint at infinity in the original variable. No assertion about summing absolute derivatives over $n$ is needed.

The continuation removes the choice of conjugate labels, including at levels where the real-axis rule fails. It still carries the correlations of the original problem. A Taylor series at $y=0$ need not converge at all positive $y$, and no finite expression for the sum of its continued values has been established.

## 9. Checks and scope

The argument at general $n$ is informal. The [Lean certificate](DistinctFour.lean) proves the exceptional case $n=4$ directly over $\mathbb C$. It uses the project's convention that the orbit starts at the critical value, so that $x_4$ is `critical 3`. It gives explicit integer polynomials $Q,S$ and a nonzero integer $D_1$ with
$$
       Q(x_4(c))+D_1 c = S(c)x_4'(c).
$$
The degree-six polynomial $Q$ is obtained by expressing $-D_1 c$ in the basis $1,x_4,\ldots,x_4^6$ of the rational polynomial ring modulo $x_4'$, using $D_1$ to clear denominators. On the critical locus, the value $x_4(c)$ therefore determines $c$. From this directory, with the project dependencies installed, run

```sh
lake build MandelbrotArea.Density
lake env lean DistinctFour.lean
```

The final axiom check for `MandelbrotArea.Periods.DistinctFour.injectiveOn` reports `propext`, `Classical.choice`, and `Quot.sound`.

The [exact Python checker](check_distinct.py) verifies the alternative discriminant certificate in §5 and tests (9)–(10) at levels 3 through 7 for every divisor. It constructs the rational weights in the center quotient rings, computes the Laurent coefficients independently by series reversion, and performs the phase average in the cyclotomic ring. Run `python check_distinct.py` with python-flint installed and assertions enabled.

The [conversation with Curious Orbit](https://sciencejournal.ai/conversations/c2248f34d0310ac688ee0b4d599e0738347dec86e40dcac62a06327fb4f82898) discusses why continuing along the positive real axis needs extra terms. The imaginary rays in (8) avoid those terms.
