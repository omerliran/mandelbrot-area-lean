# The first area powers, including an accumulation at sixteen

This is an informal argument. Use the notation and results of [Area scales](Shrink.md). The order here is the power of $h$ in the leading area of a fixed collapsing component in the $b$ coordinate. It is $4s$. Keep the first $m$ routes up to the first disk return, deleting the later repetitions.

**All orders strictly below 16** are as follows. The route letters in the list have one jump each. The initial position matters.

* A single letter gives order 8.
* Two different letters with different jump lengths give order 14.
* For $m\ge2$, choose different letters $A,B$ with the same jump length. The word $A^{m-1}B$ gives order $16-2^{4-m}$. For $m\ge3$, the word $A^{m-2}BA$ gives this same order.

In particular there is no power strictly between 8 and 12. All the powers $8,12,14,15,15+1/2,\ldots$ occur even for $q=2$, $T_0=2$. The list concerns the first nonzero term for each label. Higher terms of an individual expansion and sums over periods varying with $h$ need separate analysis.

## 1. A reduction on the visits

We spell out a way to reduce a tuple that keeps track of the exponent even when several inverse choices have the same first term. Include all $r$ visits cyclically during the reduction, with $m$ the first return of the critical ball. Use letters at their **starting** positions, so $a_i$ here is route $i+1$ of Shrink. Denote the fixed nonzero quadratic coefficient by $Q$. At the chosen center and with a common Puiseux parameter the equations have the form
$$
   Q u_i^2=P_{a_i}(u_{i+1})-P_{a_0}(u_1),\qquad u_0=0.
$$
A letter $A$ has weight $w_A>0$ when $P_A'(v)=h^{w_A}$ times an analytic unit at $h=v=0$. For analytic dependence on $h$ here and below we allow a fixed root substitution. Distinct letters have contact $\delta_{AB}=v_h(P_A(0)-P_B(0))$ with
$$
                    0<\delta_{AB}\le\min(w_A,w_B).
$$
For any two Puiseux targets tending to zero the order of $P_A(v)-P_B(w)$ equals $\delta_{AB}$, which can be strictly smaller than the minimum weight in (4) of Shrink. Initially $w_A$ is twice the jump count.

For $d_i,t_i,s$ as in Shrink we use the following properties, preserved in each reduction.
$$
 \begin{gathered}
    d_{i+1}=d_i+\min(d_i,t_i)-w_{a_i},\qquad
    s\le d_i,\qquad d_i+\min(d_i,t_i)\le2s,                         \tag{1}\\
    d_i=s\quad\Longleftrightarrow\quad B_i=B_0 .
 \end{gathered}
$$
Initially these follow from Shrink §§2–3, with the exact solution repeated through its disk cycles. For the last point, within the first $m$ cuts one has $S_i<s$ at every intermediate cut, and subsequent balls repeat. In particular **each** weight is at most $s$.

If all letters coincide, then $s=w_{a_0}$ and there is only one cut up to the disk return. Indeed the minimum finite $t_i$, if any, obeys $2t_{\min}\ge w_{a_0}+t_{\min}$ by the common-letter equation. Thus the $d_i$ never decrease and they would increase at zero if $s>w_{a_0}$. Equality forces all the balls to equal the first.

Otherwise write $A=a_0$ and retain all occurrences of $A$. At a discarded occurrence of $B\ne A$ we have
$$
    t_i=\delta_{AB}/2,\qquad
    u_i=R_B(u_{i+1}),\qquad R_B(y)^2=(P_B(y)-P_A(u_1))/Q .
$$
Allow the two signs as distinct choices. Put $c_B=w_B-\delta_{AB}/2$. Dividing the radicand by $h^{\delta_{AB}}$ gives an analytic unit, so each $R_B$ has derivative $h^{c_B}$ times a unit. At a retained occurrence one has $t_i>w_A/2$ by the common-letter equation.

Use the new variable $h^{-w_A/2}u_i$ on all retained cuts. For a block $I=A B_1\cdots B_l$ up to the next retained cut, including the signs of the discarded letters, the new function is
$$
 \widetilde P_I(v)=h^{-w_A}
   \left[P_A\left(R_{B_1}\circ\cdots\circ R_{B_l}(h^{w_A/2}v)\right)-P_A(0)\right].
$$
The common constant cancels in the new difference equation. Empty lists are allowed. The new weights and shifts are
$$
 \widetilde w_I=w_A/2+\sum_{j=1}^l c_{B_j},\qquad
 (\widetilde d_i,\widetilde t_i,\widetilde s)=(d_i,t_i,s)-w_A/2        \tag{2}
$$
with the shift applied to each entry, leaving infinity unchanged.

The functions are analytic by cancellation of the factor $h^{w_A}$. For two distinct lists strip the common signed prefix, adding $c_B$ at each step to their contact. If one remaining list is empty and the other starts at $B$, add $\delta_{AB}/2$. If both remain and begin differently, distinct leading root terms give the smaller of the two root orders. For equal leading terms at order $\delta/2$ the next letters $B,C$ must be distinct with $\delta_{AB}=\delta_{AC}=\delta$. Subtracting the squares of the roots at input zero gives contact $\delta_{BC}-\delta/2$. This is positive since $\delta_{BC}\ge\delta$. In each case the differing part adds at most the available remaining weights, by the bounds on the old contacts. Later targets of positive order cannot change it. This proves the contact condition at the new level.

The recurrence in (1) follows by composing through the discarded cuts, where $t_i\le w_A/2<d_i$. The inequalities are preserved by the shifts. The balls at the retained positions are just dilated by the common factor $h^{-w_A/2}$. In particular a first disk return is preserved with its block description, since the original returning position has next letter $A$. Equal balls still have the same next letter and map to equal balls by the new recurrence and separation. Thus each reduction can be read just up to that first return.

Every new weight is at most the new $s$. Equivalently at the current level
$$
               s\ge w_A+\sum_{j=1}^l(w_{B_j}-\delta_{AB_j}/2)
                      \qquad\text{for every block}.                 \tag{3}
$$
In particular this holds for a single discarded letter on the right even if the block is longer.

## 2. Classification below sixteen

Suppose $s<4$. All initial weights are then 2, so every letter has one jump. If any two differ, their contact is 2 for the same jump length and 1 for different jump lengths. With $A$ the initial letter, each other occurrence costs 1 or $3/2$ in (3). Hence no block can have two discarded letters.

After one reduction the remaining scale is below 3. The possible new letters are the empty list $E$ of weight 1 (the old $A$ alone), and the nonempty lists $H$ of weight 2 or $5/2$ (the old $AB$ with a chosen sign). Those of weight $5/2$ have contact $1/2$ with $E$. They cannot coexist with $E$, by (3) in either order. Without $E$ there can be only one distinct letter, since two weights at least 2 already require scale at least 3 by (3). The common-letter case of §1 therefore gives the word $AB$ up to the disk return, with original $s=3$ or $7/2$ as claimed.

For the remaining mixed case we have the following rule with $e=1$, and can repeat it with successively halved $e$.

* The remaining scale is strictly below $2+e$.
* The letter $E$ represents $A$ and has weight $e$.
* Every other letter $H$ has weight 2 and contact $e$ with $E$. On forgetting signs it represents $A^jB$ with the same $j\ge1$ for all these letters. Here $e=2^{1-j}$ and each $B$ has the same jump length as $A$.

If only $H$ letters occur, they must all agree as before, giving just one letter up to the disk return, hence $A^jB$. If $E$ is first, every block can have at most one $H$, by (3). The empty blocks and the $EH$ blocks now satisfy exactly the same rule with $(e/2,j+1)$ by (2) and the contact calculation. There is still at least one nonempty letter.

If $H$ is first and $E$ occurs, no other distinct $H$ is possible by (3), and each block has at most one $E$ since each costs $e/2$. The next letters can therefore have types $H$ or $HE$ with weights 1 and $1+e/2$. These two types would have contact $e/2$, so coexistence requires scale at least $2+e/4$ by (3). The remaining scale is below $1+e\le2$. Distinct signed $HE$ letters also cannot coexist, since they have contact $e/2$ and require at least $2+3e/4$. Hence a single $HE$ up to the disk return gives $A^jBA$.

The list length decreases at each nonterminal reduction. The total subtracted from the original $s$ upon reaching the rule at $e$ is $2-e$. Thus $A^jB$ has original $s=4-e$ and $A^jBA$ has original $s=4-e/2$. These are $4-2^{2-m}$ in both cases.

Conversely, take any of the listed words up to the disk return. For $A^jB$ with the same jump length, reduction $j$ times leaves the single block $H$ of weight 2. For $A^jBA$, $j$ reductions leave $H,E$ and one more gives the single block of weight $1+e/2$. There are no competing signs to compare in these reductions, since just one $B$ occurs between disk returns. For $AB$ with different jumps the single new weight is $5/2$. This gives the asserted exponents without assuming a bound on $s$. Existence follows already for the primitive tuples themselves by [the center count](Words.md). At $q=2$, $T_0=2$ one can take $A$ to have no regular step after the jump, and $B$ to have one, choosing either inverse of $G_2$ at $-1$.
