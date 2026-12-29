# Summing arbitrarily many repetitions

Informal argument, December 29, 2026. Continue the expansion of [BinaryResidues](BinaryResidues.md). We sum the terms with just one selected level and a fixed excess over the number of complete returns. For each level and positive excess the answer is **algebraic**. One specific family, with the pairs omitted, gives a strictly positive algebraic number of degree eight.

## 1. Repetitions with a fixed excess

Fix $p\ge3$, $i=p-1$, $q=2^{-p}$ and $G=P_{p-1}$. Write $w=1-4q$ and
$$
       r_m=\frac{(w)_m}{m!},\qquad
       \mathcal H_L(z)=\frac{(1-z)^{-w}-\sum_{m<L}r_m z^m}{z^L}.
$$
The last function is regular at zero with series $\sum_{j\ge0}r_{L+j}z^j$ on $|z|<1$. It is algebraic since $w$ is rational.

Fix an excess $d\ge1$ and retain precisely the selections at $h=kp+s$, $0\le s<p$, $k\ge1$ with
$$
                j_i=k+d,\qquad j_l=0\quad(l\ne i).
$$
Their multiplicity is **unbounded**. The excess $d$ is the multiplicity left at a primitive center of period $p$ after cancelling the $k$ complete returns in the numerator. For $j_i\le k$ the denominator would divide the numerator identically, so all nonzero terms for a pure repetition with $j_i\ge2$ are in one such family.

Set
$$
 V_{v,s}=\prod_{0\le l<s} P_{vp+l},\qquad
 U_v=V_{v,p}/G,\qquad
 W_v=\sum_{s<p}2^{-s}V_{v,s}.
$$
These are polynomials. The following congruences are exact at the actual parameter,
$$
 V_{v+1,s}-V_{v,s}\equiv0\pmod{G^{v+2}},\qquad
 U_{v+1}-U_v\equiv0\pmod{G^{v+1}}.                                  \tag{1}
$$
Indeed let $z_m=f_c^m(0)$ so $G=z_p$. Since $f_c^p$ is even, $G$ divides all $z_{vp}$ including $z_0=0$. The first difference $z_p-z_0$ equals $G$ and each subsequent block adds a factor $G$ by factoring the difference of squares. Thus $G^{v+1}$ divides $z_{(v+1)p}-z_{vp}$. Applying $f_c^{l+1}$ for any $l\ge0$ adds at least one more factor $G$, proving (1).

Define the linear functional $\mathscr R_d$ on $\mathbb C[c]/G^d$ by $\mathscr R_d(C)=[c^{-1}]C/G^d$. Equivalently it is the coefficient of degree $d\deg G-1$ in the canonical representative. By BinaryResidues (5), the entire discounted contribution of the chosen family is
$$
          \sum_{k\ge1} q^k r_{k+d}\mathscr R_d
                  \left(c^{k+d-1}W_k\prod_{v<k}U_v\right).           \tag{2}
$$
Put $K=\max(1,d-1)$. Keep the finite terms $k<K$. The **whole remaining tail** of (2) equals
$$
 \boxed{\displaystyle
   q^K\mathscr R_d\left(
       c^{K+d-1}W_K\prod_{v<K}U_v\ \mathcal H_{K+d}(qcU_K)\right).
 }                                                                   \tag{3}
$$
By (1) the factors $U_v,W_v$ stabilize from $v=K$ on in the finite algebra. At a root $b$ of $G$ of period smaller than $p$, $U_K(b)=0$ since an entire $p$-block has more than one zero. At a primitive root $b$,
$$
           \rho_b=qbU_K(b)=qb\prod_{l=0}^{p-2}P_l(b)
$$
has modulus strictly less than one. Indeed $P_{(K+1)p-1}/G\equiv1\bmod G$ by (1), and the cycle is bounded by two with $|b|<2$. Thus powers of $qcU_K$ decay geometrically up to fixed polynomial factors, by taking the jets of order below $d$ at the roots. This proves absolute convergence of (2) and (3). The evaluation needs only algebraic numbers, extracting the branch of $(1-z)^{-w}$ analytic at zero on the unit disk. For $d=1$ proper divisors vanish since $U_0(b)=0$, and (3) simplifies to
$$
 \boxed{\displaystyle
      \sum_{b:p}\frac{W_0(b)}{G'(b)}
                \left(\frac{(1-\rho_b)^{-w}-1}{\rho_b}-w\right).}      \tag{4}
$$
Here $b:p$ denotes exact period $p$. This sums all the repetitions with excess one $k+1$ at site $i$. Its $k=1$ part is included in the $1/30$ family of BinaryResidues §4, and should not be counted twice.

## 2. Absolute summability in $p$ at excess one

The family (4) can be subtracted from the spatial sum jointly over all sites. The convergence holds even before summing the center residues or the terminal lengths $s$. For a primitive center put $D_b=\prod_{l=0}^{p-2}2P_l(b)$ and $\tau_b=G'(b)/D_b$. Then
$$
    \rho_b=\frac{b D_b}{2^{2p-1}},\qquad
    |\rho_b|\le\frac1{\sqrt2},\qquad
    \sum_{s<p} 2^{-s}|V_{0,s}(b)|\le p.
$$
The middle bound uses $P_{p-2}(b)^2=-b$, so that one of the normalized orbit factors has modulus at most $1/\sqrt2$. Because $0<r_m\le1$, the absolute sum at fixed $p$ is bounded by
$$
 \sum_{b:p}\frac{p}{|G'(b)|}\frac{|\rho_b|}{1-|\rho_b|}
    \le C p\,2^{-p}\exp(C\log^2 p).                                  \tag{5}
$$
Here we use the center estimate on $1/|\tau_b|$ from [ReciprocalBounds (2)](ReciprocalBounds.md) and the count at most $2^{p-1}$. This is summable. To combine (4) with the $11/30$ subtotal, omit $k=1$ in (4), equivalently subtracting $r_2\rho_b$ inside the parentheses. This gives a family of infinitely many algebraic values with geometric decay in $p$. We do not obtain a finite expression for their sum over $p$.


## 3. One strictly positive algebraic subtotal of degree eight

For a concrete finite evaluation strictly beyond $11/30$, take $p=3,d=1$ in §1, excluding $k=1$ to avoid overlap with BinaryResidues §4. This means only index $i=2$ selected with multiplicity $k+1$ in rows $h=3k,3k+1,3k+2$, for **every** $k\ge2$. Put
$$
 L(X)=X^3+2X^2+X+1,\qquad
 r_b=(b^2+1)/8,\quad V_b=(3+b-b^2)/4 \qquad (L(b)=0).
$$
Since $G=cL$, reducing $\rho_b$ and $W_0(b)$ modulo $L$ in (4) gives the exact subtotal
$$
 \boxed{\displaystyle
 \Delta=\sum_{L(b)=0}\frac{V_b}{bL'(b)}
     \left(\frac{(1-r_b)^{-1/2}-1}{r_b}-\frac12-\frac38r_b\right).
 }                                                                   \tag{6}
$$
The square roots use positive real part. Thus the revised subtotal is $11/30+\Delta$, with the remaining selections still unresolved.

**Positive sign.** The real root is $b=-x$, $7/4<x<9/5$. Then $V_b<-7/16$, $-7<bL'(b)<0$ and $r_b>1/2$. The expression in parentheses is the positive series starting with $5r_b^2/16$, giving more than $5/1024$ from this root. At the nonreal roots, $|b|=1/\sqrt x$ and $|r_b|=|b|^{5/2}/8<1/15$. Also $|V_b|\le5/4$, $|bL'(b)|>1$ by $|L'(b)|^2=23/L'(-x)$ from the discriminant $-23$. Since the Taylor multipliers from degree two on are no larger than $5/16$, the two nonreal roots together contribute in absolute value at most $2(5/4)(5/16)/(15\cdot14)<5/1024$. Therefore $\Delta>0$. There is no claim of a bound for $S_1$.

**Degree.** The cubic $L$ is irreducible by the rational root test. In its splitting field $F$ set $u_b=1-r_b=(7-b^2)/8$. Then
$$
       U=\prod_{L(b)=0}u_b=223/512
$$
by evaluating $-L(\sqrt7)L(-\sqrt7)$. The three $u_b$ are independent modulo squares in $F$. To see this it suffices by conjugacy to check $u=u_{-x}$, $U$ and $U/u$. All three are positive in the real cubic field $K=\mathbb Q(-x)$, and $F=K(\sqrt{-23})$. A positive element of $K$ square in $F$ is already square in $K$, by squaring in this quadratic basis. For $u$ and $U$ the cubic norms $U$ and $U^3$ are nonsquares. For $U/u$, reduce modulo five at the simple root $b=1$ of $L$. The value $223/(64(7-b^2))$ reduces to $2$ modulo five, a nonsquare. This reduction is legitimate because $7-b^2$ is invertible in $\mathbb Z_{(5)}[b]$ by its norm $223$. If a square root in $K$ required a denominator divisible by five, clear the least power of five. Its square reduces to zero in $\mathbb F_5[X]/L$, a ring without nilpotents since $5\nmid23$. This contradicts minimality.

It follows that adjoining the three square roots permits independent sign changes. Indeed an element of a field $E$ becoming a square in $E(\sqrt v)$ belongs to one of the two square classes $1,v$ in $E$, as seen by squaring in the quadratic basis. Applying this observation successively gives degree eight over $F$. The eight sign choices in (6) give eight distinct values, since all the radical coefficients are nonzero and individual sign changes isolate any one of them in a putative linear relation over $F$. Conversely the monic polynomial over these eight values has rational coefficients by invariance under signs and permutations of the three roots. Thus $\Delta$ has degree exactly eight over the rationals. The subtotal is in the prescribed algebraic grammar, but it does not show that the full answer is algebraic or give a constraint on its degree.

## 4. Accounting for overlap

When combining this calculation with [ThreeFactors](ThreeFactors.md), also remove the $k=2$ term in $\Delta$. Its value is
$$
 \frac{5}{16}\frac1{64}\left(-3+\frac52+\frac74\right)=\frac{25}{4096}.
$$
Indeed the three corresponding residues for $p=3$, $h=6,7,8$ are $-3,5,7$. Thus a subtotal including every term with at most three factors and this infinite family is
$$
                   \frac{11}{30}+S_{1,3}+\Delta-\frac{25}{4096}.
$$
The weights, residues and arithmetic for the degree calculation have [finite checks](check_binary_residues.py). Absolute convergence here applies to the stated families only. A separate [grouping](BinaryResidues.md#5-keeping-the-multiplicities-together) handles the whole projection.
