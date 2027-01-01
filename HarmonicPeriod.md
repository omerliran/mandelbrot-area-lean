# Selecting conjugate two-cycles

1 January 2027. Informal. Here we test whether the harmonic sum in [HarmonicTrace](HarmonicTrace.md) can be evaluated by symmetric elimination. For $P_0(z)=z$, $P_{n+1}=P_n^2+z$ let
$$
   d=2^n,\qquad Q_*=P_n,\quad Q_m=P_n-P_m\quad(1\le m<n).
$$
Fix $p=-d$, and for any one $Q$ on this list put
$$
     F(z)=p+(z-p)Q(z)/R,\qquad
     D(Q,R)=d\left(\sum_{F(z)=\bar z}z-\sum_{F(z)=z}z\right).
$$
All sums are over distinct points. We give an exact real root selection rule. We then prove the generic lower bound
$$
  \boxed{\displaystyle
   \left[\mathbb C(R)\left(\sum_{j\in J}a_j(R) D(Q_j,R)\right):
                 \mathbb C(R)\right]\ge\left(\binom{d}{2}\right)^{|J|}}              \tag{1}
$$
for nonempty sublists $J$ and arbitrary nonzero $a_j\in\mathbb C(R)$. Take germs on a real interval $4<R<C$ with $C$ fixed and $n$ sufficiently large. The conclusion concerns the functions of $R$. It gives no degree lower bound at an individual rational target or in the limit.

## 1. Selection using real roots

For real $R\ne0$ the polynomial $F$ has real coefficients. Any solution of $F(z)=\bar z$ is a root of $F(F(z))=z$. It is either a real fixed point or a point of a two-cycle whose two distinct members are conjugate. Conversely all those points work.

For example take real algebraic $R$ and use the following procedure in the real coefficient field it generates.

1. Form the monic squarefree part of $F\circ F-z$ and divide out the monic squarefree part of $F-z$. The resulting $E$ keeps exactly the primitive two-cycles. Put $h=\deg E/2$.
2. In the quotient by $E$ form $s=z+F(z)$ and $t=zF(z)$. If $h>0$, choose a nonnegative integer $b$ for which the monic squarefree part $A$ of the characteristic polynomial of multiplication by $w=s+bt$ has degree $h$. Such a choice exists among $0,\ldots,\binom h2$. The pair $(s,t)$ distinguishes unordered pairs, so each collision excludes at most one choice.
3. Compute $S,T$ of degrees below $h$ with $S(w)=s,\ T(w)=t$ modulo $E$ by linear algebra. They exist by interpolation on the $h$ separate pairs and uniqueness gives coefficients in the original field. For $h=0$ skip this step and the pair sum.
4. Add to the sum of the distinct real fixed points the quantity
$$
          \sum_{\substack{A(x)=0,\ x\ {\rm real}\\ S(x)^2<4T(x)}} S(x).
$$
This is exactly $\sum_{F(z)=\bar z}z$. Indeed a real label gives a pair invariant as a set under conjugation by separation, and the negative discriminant selects those exchanged by conjugation. The calculation requires no tracking of nearby roots. The ordinary sum can be found by the squarefree part of $F-z$.

Dropping the real selection does not work. Generically the sum over the roots of $F\circ F-z$ is $(d+1)(p-d/2)$ by the first two coefficients. The ordinary fixed sum is $p-d/2$. Neither complete trace records the selected displacement.

## 2. Separate critical values of the shifted polynomials

There is a substantial factorization at target zero,
$$
      P_n-P_m=P_{n-m-1}^2\prod_{i=0}^{m-1}(P_{n-m+i}+P_i).
$$
This follows by successive differences of squares. For the moving fiber we will instead find an independent transposition on each root list.

Take $n\ge3$. For $b=2^l$, $l\ge1$, put
$$
           A_l(X)=2^bP_l(X/2),\qquad U_l=A_l'/b .
$$
Both are monic integral with
$$
             A_l\equiv X^b,\qquad U_l\equiv X^{b-2}(X+1)\pmod2 .
$$
Indeed $A_1=X^2+2X,\ U_1=X+1$ and $A_{l+1}=A_l^2+2^{2b-1}X,\ U_{l+1}=A_l U_l+2^{2b-l-2}$. For index $m$ in our list and $e=2^m$ the corresponding pair for $Q_m$ is
$$
       A^{[m]}=A_n-2^{d-e}A_m,\qquad U^{[m]}=U_n-2^{d-e+m-n}U_m .
$$
For $*$ omit the subtractions. All have the same reductions for the given $n$.

Fix a valuation $v$ extending the $2$-adic one to algebraic numbers, $v(2)=1$. Each $U^{[j]}$ has a single unit root $u_j$, simple and reducing to one, by reduction of the monic factorization. Thus $Q_j'$ has a simple root $u_j/2$ of valuation $-1$, the others having larger valuation. By monicity and integrality the corresponding critical value $T_j=Q_j(u_j/2)$ has valuation $-d$ and no other critical point of that polynomial has a value of this valuation.

These $T_j$ are distinct. By the unit divided difference of $U_n$ at the two roots reducing to one,
$$
     v(u_m-u_*)\ge d-e+m-n.
$$
Since $A_n'(u_*)=0$, Taylor expansion bounds the valuation of $A_n(u_m)-A_n(u_*)$ below by $2(d-e+m-n)>d-e$. Here $d-e>2(n-m)$ for $1\le m<n$, $n\ge3$. But $A_m(u_m)$ is a unit, so $v(T_m-T_*)=-e$, distinguishing all choices. This algebraic distinction also holds for the complex branch values. A small loop about $T_j$ gives a transposition on list $j$ and fixes the other ordinary root lists.

## 3. Primitivity

Every $Q_j$ is indecomposable over $\mathbb C$. If $Q_j=A\circ B$ with $b=\deg B=2^l$ and $k=d/b$ both greater than one, normalize both factors to be monic with the degree $k-1$ coefficient of $A$ zero. Then $B$ is the polynomial part of $Q_j^{1/k}$ at infinity on the monic branch. Since
$$
    P_n=P_l^k+O(z^{d-2b+1}),\qquad
                 \deg(Q_j-P_n)\le d/2,
$$
$B=P_l+\text{constant}$. The first expansion follows by iterating the squaring recurrence. In particular $P_l'$ divides $Q_j'$.

Let $\xi$ be the root of $P_l'$ of valuation $-1$. The derivative recurrence gives $P_{l+1}'(\xi)=1$, and for $i\ge l+1$,
$$
        v(P_i'(\xi))=i-l-1-(2^i-2^{l+1}).
$$
These valuations strictly decrease, because $v(2P_i(\xi))=1-2^i$. For $1\le i<l$, solving backwards gives $v(P_i'(\xi))=2^i-1>0$. In particular $P_n'(\xi)\ne0$ and $P_n'(\xi)\ne P_m'(\xi)$ for all eligible $m$, a contradiction. This also explains the exclusion of $m=0$, where the fiber does separate by a square root.

The monodromy of $Q_j(z)=R$ is transitive by irreducibility and primitive by indecomposability. Here is a proof of the second assertion. If a nontrivial block of size $b$ contains $z$, its symmetric coefficients are fixed by the stabilizer of $z$, hence belong to $\mathbb C(z)$. They are integral over $\mathbb C[z]$ and thus polynomials. The coefficient of order $i$ has degree at most $i$ by root growth at infinity. Each takes the same value at all $b$ roots of the block by transitivity and the block property. All those with $i<b$ are therefore constant. The block polynomial has the form $B(Z)-B(z)$ for a monic $B$ of degree $b$. It divides $Q_j(Z)-Q_j(z)$ over $\mathbb C(z)$. Expand $Q_j(Z)$ in the basis $1,Z,\ldots,Z^{b-1}$ over $\mathbb C[B(Z)]$. Reduction modulo the block polynomial forces all positive-index coefficients to vanish, giving the excluded decomposition.

In a primitive group the graph of all conjugates of a transposition is connected, since the components form blocks. The resulting transpositions generate $S_d$. This proves full symmetric action. Loop projections remain surjective when finitely many further branch values are avoided.

## 4. A loop fixing every primitive two-cycle

It remains to prove that a loop at $R=T_j$ does not move the primitive two-cycles of **any** list. At this target rescale $X=2z$, $B=2p$, $C=2^d T_j$. The map for any one list becomes
$$
    f(X)=B+(X-B)A(X)/C,\qquad
    f'(X)=\frac{A(X)}{C}(1+dL(X)),\qquad L(X)=\frac{(X-B)U(X)}{A(X)},
$$
with $A=A^{[l]}, U=U^{[l]}$ for that list. Now $C$ is a unit reducing to one, $B$ is nonunit, and periodic points are integral since the polynomial is integral with unit leading coefficient. At $B$ the multiplier is a nonunit. Other fixed points satisfy $A(X)=C$, and a primitive cycle $X,Y$ satisfies $A(X)A(Y)=C^2$. All these points except $B$ are units by the reduction of $A$.

No fixed point has multiplier $-1$, since $d$ is divisible by four and $L$ is integral at units. Thus the primitive factor $(f\circ f-X)/(f-X)$ has no root in common with $f-X$ even at a multiple fixed point. Indeed at a fixed point its value is $1+f'$ by divided differences.

At a multiple primitive root the product of the two multipliers would be one, or
$$
               L(X)+L(Y)+dL(X)L(Y)=0 .                              \tag{2}
$$
On units $L(X)$ reduces to $1+1/X$. Hence $X$ and $Y$ have equal residues. From $f(X)=Y$ they must reduce to one since $d$ is a power of two. Both $L$ values have positive valuation. From (2), $v(L(X)-L(Y))>1$. But the divided difference of $L$ at two such points is a unit by reduction at one. Thus $v(X-Y)>1$.

Now $A(X)/C=(Y-B)/(X-B)$ gives $v(f'(X)-1)>1$. For the integral polynomial $f$, the divided difference at $X,Y$ agrees with $f'(X)$ to valuation greater than one. But the cycle makes that divided difference $-1$, contradicting $v(2)=1$. Thus the primitive factor is squarefree at the loop center and all its roots are stationary under the loop. In particular it is generically squarefree.

## 5. Counting conjugates

Conjugate each loop of §2 by all available continuations. By §3 the group contains the full symmetric group on each ordinary list separately, fixing all the other lists and every primitive two-cycle pointwise by §4. At the real base target take a point avoiding the finitely many branch values. There are exactly two real roots of $Q_j=R$ by the real-symmetric exterior coordinate of HarmonicTrace §1, in which the target roots form a regular $d$-gon with two real vertices. Also $p$ is a distinct fixed point. Thus the selected ordinary contribution besides $p$ is a sum of two of the $d$ ordinary roots. The primitive contribution stays fixed under the independent permutations just obtained.

Different two-element subsets give different sum germs. For example if two sums agree with disjoint pairs, transpose one differing index with an unused one and subtract. Pairs with a shared entry are immediate. Nor can differences from different lists cancel. If they did, each weighted difference would be invariant under the corresponding full symmetric group by holding the other lists fixed. Averaging that difference over its own group gives zero, forcing it to vanish already. This proves (1) by counting distinct conjugates.

Thus even though many choices of the lower time give the same synchronized area limit, their dependence on the moving target is not eliminated by taking finite rational linear combinations. The proof does not preclude an asymptotic cancellation specific to one target.
