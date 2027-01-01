# An exact short recurrence for the return trace

1 January 2027. Informal argument. Let $P_0=c$, $P_{i+1}=P_i^2+c$, $J_0=1$, $J_{i+1}=2P_iJ_i$. As in [ReturnCoordinates §6](ReturnCoordinates.md#6-a-rate-for-the-first-coordinate-and-a-rational-trace) write
$$
  d=2^m,\quad h=4^{-m},\quad Q_m=\frac{1-P_m/2}{c+2},
        \quad X=J_m P_m,\qquad
  S_m(x)=h^{10}\sum_{X(c)=x}Q_m(c)^4 J_m(c)^6 .
$$
We take $m\ge1$ and include every root with its multiplicity. The summands are holomorphic. In particular this is a signed calculation, with no absolute values taken before summation.

**Result.** One can compute the entire polynomial $S_m$ in $O(m^2)$ rational operations, using a bounded number of polynomial states per level. The original equation has $2d-1$ roots. The degree of $S_m$ is at most four. More precisely, at the scaled target, coefficientwise in $\xi$,
$$
    \boxed{\displaystyle S_m(\xi/h)=
        \sum_{k=0}^4 \xi^k\sum_{n=0}^3 h^n C_{k,n}(m)+o(h^3),}        \tag{1}
$$
where $C_{k,n}$ are explicit rational polynomials of degree at most $n$. Here is the leading row, ordered by $k$,
$$
   \left(\frac{174752}{492567075},-\frac{14384317}{10508097600},
          \frac{7192631}{4849891200},-\frac{40427}{101039400},
          \frac{1133}{146966400}\right).
$$
In particular we can vary $x$ on the order of $4^m$. The fixed-target calculation sees only the first term in this row at order one.

[The rational calculation](check_return_trace.py) evaluates the finite answer and all the polynomials in (1), independently. The [fourth coefficient](ReturnGenerator.md) gives an example where this short algorithm coexists with differential transcendence of the generating function in depth. Section 6 below explains the constraint for the area problem.

## 1. Five residues at infinity

Write $\Lambda_p F=[c^{-1}]\big(F(c)/(c+2)^p\big)$ using Laurent expansion at infinity. Equivalently take the Taylor coefficient of order $p-1$ at $-2$ of the polynomial part of $F$ at infinity. Fix $0\le k\le4$, set $b=6-k$ and define the states
$$
   W_{\ell,r,f}=\frac{J_\ell^b(P_\ell')^f}{P_\ell^{r+f}},
              \qquad r\in\mathbb Z,\quad f=0,1.
$$
The prime always denotes a parameter derivative. We claim
$$
 [x^k] S_m(x)=\frac{h^{10}}b\sum_{i=0}^4
       \binom4i(-1/2)^i
       \left(4\Lambda_5 W_{m,k-i,0}
                     +(6-i)\Lambda_4 W_{m,k-i,1}\right).             \tag{2}
$$

Indeed multiply the polynomial weight by $X'/(X-x)$ and take the coefficient of $c^{-1}$ at infinity. Each root contributes its multiplicity times the weight by the residue theorem. In the expansion of this logarithmic derivative, the term at $x^k$ is
$$
       X^{-k}(J_m'/J_m+P_m'/P_m).
$$
The weight has degree $10d-10<5\deg X$ so terms with $k\ge5$ cannot contribute. Expand the fourth power in $Q_m^4$ and put $r=k-i$. The part involving $J_m'/J_m$ before the common denominator $(c+2)^4$ becomes $(W_{m,r,0}'+r W_{m,r,1})/b$. Now $\Lambda_4(F')=4\Lambda_5 F$ by differentiation, and $b+r=6-i$. This proves (2).

## 2. The finite calculation

If $r+f\le0$ the state is polynomial. Otherwise use
$$
 \begin{aligned}
 W_{\ell,r,0}
  &=2^b\sum_{j\ge0}(-c)^j\binom{r+j-1}j W_{\ell-1,t,0},\\
 W_{\ell,r,1}
  &=2^b\sum_{j\ge0}(-c)^j\binom{r+j}j
       \left(W_{\ell-1,t+2,0}+2W_{\ell-1,t,1}\right),
              \qquad t=2r+2j-b .
 \end{aligned}                                                       \tag{3}
$$
These are identities of Laurent series at infinity by the defining recurrences, the negative binomial expansion of $(P_{\ell-1}^2+c)^{-r-f}$ and $P_\ell'=2P_{\ell-1}P'_{\ell-1}+1$. Use the degree
$$
                   \deg_\infty W_{\ell,r,f}=(b-r)2^\ell-b-f.       \tag{4}
$$

Group coefficients of each state into a polynomial in $c$. Put
$$
               L_0=\min(m,\lfloor\log_2(bm+2)\rfloor-1).
$$
For (2), process both values of $p$ separately. On reaching a polynomial state, evaluate its contribution to $\Lambda_p$ with its current coefficient by Taylor expansion at $-2$. These jets require the original recurrences only through order four since $f=1$ goes with $p=4$. At levels $\ell>L_0$ apply (3) to all remaining states, discarding new indices greater than $b$. At the initial level the same discard is valid by (4).

To justify this truncation, a monomial coefficient $c^s$ reaching a nonterminal row satisfies
$$
                         2s\le b(m-\ell)+r .                        \tag{5}
$$
This holds initially where $r\ge0$ for nonterminal rows. For any arrow in (3) with output index $u$ the new exponent is $s+j$ and $u\ge2r+2j-b$, proving the new bound. Every discarded output has $u\ge b+2$ by parity. Its total degree at infinity, even with its coefficient, is at most
$$
       \frac{b(m-\ell+1)+u}{2}+(b-u)2^{\ell-1}-b
                     \le b(m-\ell)/2+1-2^\ell<0 .
$$
Here $2^\ell>(bm+2)/2$. This works even for the infinite tail. It suffices to use $0\le j\le b-r$ and discard individual arrows as indicated.

At level $L_0$ put $a=2^{L_0}$, $\widehat P(t)=t^aP_{L_0}(1/t)$ and $\widehat J(t)=t^{a-1}J_{L_0}(1/t)$. For each remaining state with coefficient $H(c)$ add
$$
  \sum_s[c^s]H(c)\ [t^{s+(b-r)a-b-f-p+1}]
    \frac{\widehat J^b(a\widehat P-t\widehat P')^f}
         {\widehat P^{r+f}(1+2t)^p} .                                \tag{6}
$$
This follows by substitution in $\Lambda_p$, with negative subscripts interpreted as zero. Since $a=O(m)$ and the denominator has constant one, ordinary truncated series division suffices.

The propagated indices have the parity of $b$, with $0\le r\le b$ on nonterminal rows. Thus only a fixed number of states per level occurs. Each arrow acts by a scalar and a monomial shift on an $O(m)$ length polynomial. The bottom calculation uses ordinary convolutions and series division of length $O(m)$. This proves the rational operation count. The algorithm does not expand $P_m$ at full degree for growing $m$.

## 3. The matrix bound behind the expansion

For the asymptotics use the active states $1-f\le r<b$. Let $M(c)$ be the matrix retaining in (3) just the active outputs. Thus an input row $(r,f)$ lists the coefficients of the earlier states. The entries are polynomials with nonnegative coefficients in $-c$. We need
$$
                         \rho(M(-2))=4^b,                           \tag{7}
$$
where $\rho$ denotes spectral radius.

For the $f=1$ diagonal block regard a column vector as a polynomial in $z$ of degree less than $b$. The column at $t$ is zero when $b+t$ is odd. Otherwise it is the polynomial
$$
                     2^{b+1}(z+2)^{(b+t)/2}.
$$
Indeed the row at $r$ uses $j=(b+t)/2-r$ in (3). On this block the functional $A\mapsto(A(2)+(-1)^b A(-2))/2$ is a left eigenvector with eigenvalue $4^b$. It is strictly positive on the monomials of the retained parity. Restrict to matching rows and columns of that parity, since the other columns vanish. Weight the column sums by that functional to obtain the upper bound $4^b$, with equality by the eigenvalue. The $f=0$ block is the same with $b$ reduced by one and indices shifted down by one. For $b=2$ that smaller block vanishes. The full matrix is block triangular, proving (7).

Write $W=W_++W_-$ at infinity with $W_+$ polynomial and $W_-$ strictly negative. Fix $4^b<\theta<4^{b+1}$. By continuity and (7), choose a circle $|c|=R$ with $R>2$ sufficiently close to two and a number $\alpha$ such that
$$
          \max\{\rho(M(-R)),2^{b+1}\}<\alpha<\theta .
$$
For example the positive vector $\sum_{j\ge0}\alpha^{-j}M(-R)^j\mathbf1$ gives a weighted maximum norm in which $M(-R)$ has norm below $\alpha$.

On the circle $|P_i|\ge 2(R/2)^{2^i}$ by escape, starting at $|c|=R$. Uniformly there,
$$
        |J_\ell/P_\ell|+|P_\ell'/P_\ell|=O_R(2^\ell).
$$
Use the recurrence with multiplier $2/(1+c/P_i^2)$ and additive term $1/P_{i+1}$ for the parameter derivative. The deviations of the denominators from one are uniformly summable and bounded away from a zero denominator. Consequently the entire tail of outputs of (3) with new index $\ge b$ is $O_R(2^{(b+1)\ell})$ there. At its first term the residual power of $P_{\ell-1}$ is nonpositive after extracting the ratios just estimated. Each later term gains a factor $c/P_{\ell-1}^2$ in modulus apart from the fixed-order binomial coefficients.

Projection on the negative Laurent part contracts $L^2$ on this circle. In the vector norm just chosen on the scalar $L^2$ norms this gives
$$
              \max_{r,f\ \mathrm{active}}\|(W_{\ell,r,f})_-\|_2
                                  = O(\alpha^\ell).
$$
In fact the polynomial outputs have zero negative part, multiplication by the active matrix costs at most $\alpha$, and the tail has strictly smaller exponential rate. In the recurrence for the polynomial parts, the extra terms from the negative parts multiplied by the active matrix, and from the discarded tail, therefore have polynomial projections of norm $O(\alpha^\ell)$. Their Taylor coefficients of each fixed order at $-2$ have the same bound by Cauchy on $|c|=R$. This is why the polynomial parts alone can give (1). Discarding the negative parts at each step would give an incorrect exact recurrence in general.

## 4. Rational data from the negative tip

Use $h_\ell=4^{-\ell}$, $p_\ell(z)=P_\ell(-2+h_\ell z)$ and $u_\ell(z)=h_\ell J_\ell(-2+h_\ell z)$. For $\ell\ge1$ the recurrences are
$$
 \begin{aligned}
 p_1&=2-3z/4+z^2/16,& u_1&=-1+z/8,\\
 p_{\ell+1}(z)&=p_\ell(z/4)^2-2+h_\ell z/4,&
 u_{\ell+1}(z)&=\tfrac12 p_\ell(z/4)u_\ell(z/4).
 \end{aligned}                                                       \tag{8}
$$
For $j\ge1$ the $z^j$ coefficient of each is a polynomial in $h_\ell$ of degree at most $j$, with polynomial coefficients in $\ell$ of degrees at most $j-1$ for $p_\ell$ and $j$ for $u_\ell$. The degree in $\ell$ at each $h_\ell^n$ is also at most $n$.

To check these claims, solve each order first for $p$, then for $u$. The multipliers of the unknown are $4^{1-j}$ and $4^{-j}$. A forcing $h_\ell^n q(\ell)$ with polynomial $q$ gives a solution of the same kind, increasing its degree in $\ell$ by one only at resonance with multiplier $4^{-n}$. This follows by descending polynomial coefficients or antidifferencing. The homogeneous term is fixed by the initial value. For $p$ the order one forcing is a multiple of $h_\ell$ with no resonance. In higher orders the product of two lower positive orders has degree at most $j-2$ in $\ell$, including at the resonant exponent $n=j-1$. For $u$ the forcing always uses a positive order of $p$ and has degree at most $j-1$ in $\ell$, including at $n=j$. The bounds on powers of $h_\ell$ and the nonresonant degree bound by $n$ are preserved under products. This proves the claims inductively.

For $f\le L\le4$ define
$$
     H_{\ell,r,f,L}=[z^{L-f}](W_{\ell,r,f})_+(-2+z).
$$
For polynomial states the exact formula is
$$
      H_{\ell,r,f,L}=4^{(b+L)\ell}
          [z^{L-f}]u_\ell(z)^b p_\ell(z)^{-r-f}p_\ell'(z)^f.         \tag{9}
$$
After the power of four is removed this has degree at most $L$ in both $h_\ell$ and $\ell$ by (8), and at each $h_\ell^n$ the degree in $\ell$ is at most $n$. The code obtains these polynomials by exact interpolation from $(L+1)^2$ consecutive values beginning with $\ell=1$. The interpolation is unique since the basis sequences $4^{-n\ell}\ell^j$ for $0\le n,j\le L$ are independent and satisfy a recurrence of that order, with polynomial $\prod_{n=0}^L(X-4^{-n})^{L+1}$. Independence follows, for example, by applying the factors for all bases but one, which act invertibly on the remaining polynomial multiples of an exponential.

## 5. Computing the three corrections

For active rows we prove
$$
       H_{\ell,r,f,L}=\sum_{n=0}^{L-1}
              4^{(b+L-n)\ell} V_{r,f,L,n}(\ell)+O(\theta^\ell).
                                                                        \tag{10}
$$
The polynomials $V$ have degree at most $n$. For $L=0$ the sum is empty. Use the notation $V$ also for the corresponding coefficients in (9).

For an arrow $(r,f)\to(t,g)$ in (3) with index $j$, its Taylor coefficient of order $s$ at $-2$ is
$$
       A=2^{b+g}(-1)^s 2^{j-s}
                \binom{r+f+j-1}{j}\binom js,
             \qquad 0\le s\le\min(j,L-f).
$$
The level decreases by $e=s+f-g$. For $t<b$ and $e\le n$, add $A V_{t,g,L-e,n-e}(\ell)$ to the right side of the equation for $V_{r,f,L,n}$. The terms with active output and $e=0$ give the same-level matrix $M_0$, consisting of diagonal blocks of $M(-2)$. All other terms are known from polynomial states or lower levels. Writing their sum as $B(\ell)$ gives
$$
         4^{b+L-n} V(\ell+1)-M_0 V(\ell)=B(\ell).
$$
Since $n<L$, (7) shows that the leading matrix $4^{b+L-n}I-M_0$ is invertible. Solve by descending coefficients in $\ell$.

For the error, induct on $L$. Unused terms from (9) cost at most a polynomial in $\ell$ times $4^{b\ell}$, the estimate in §3 costs $O(\alpha^\ell)$, and lower levels contribute $O(\theta^\ell)$ by induction. Iteration with $M_0$ of norm below $\alpha<\theta$ in the weighted norm proves (10), including the initial level. Putting $L=4$ in (2) and multiplying by $h^{-k}$ gives the prefactor $h^{b+4}$, proving (1) since $\theta<4^{b+1}$.

For example the constant and highest target coefficients include
$$
 \begin{aligned}
 C_{0,1}(m)&=\frac{81017476}{193806199125}
                          -\frac{5528}{2525985}m,\\
 C_{4,3}(m)&=\frac{280193}{16329600}-\frac{82679}{5598720}m
                                     +\frac{403}{124416}m^2 .
 \end{aligned}
$$
The procedure terminates before the first possible resonance $4^{b+L-n}=4^b$. The term beyond these orders is studied in [ReturnGenerator](ReturnGenerator.md).

## 6. Why this does not yet sum the area

At $x=0$ this gives the exact normalization of the signed trace on the roots of $P_m$, since the roots with $J_m=0$ contribute zero. For nonzero targets the signs and phases cannot simply be dropped. For example the limiting quartic has a nonreal value at $\xi=i$ since its linear and cubic coefficients differ. The sum of the absolute values on the same fiber is real and nonnegative.

The [actual return test](GridTransfer.md) pairs the weight with a Gaussian in the squared modulus of a later product. In that use one needs a calculation that also sees a conjugated coordinate. Equations (2) and (3) use one holomorphic variable throughout. They imply no replacement of the late Gaussian by a holomorphic expression. They do give a short algorithm against which any proposed reduction to a signed trace can be checked.
