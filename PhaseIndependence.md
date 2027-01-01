# Independence by varying one family of grids

1 January 2027. Informal. We prove the following strengthening of [PhaseMeasure](PhaseMeasure.md). For **all distinct time characters** $\chi$, the functions
$$
             B_\chi(R),\ B_\chi'(R),\ B_\chi''(R),\ldots
$$
are jointly algebraically independent over the field of meromorphic germs at $R=2$. Thus no finite algebraic differential system over that field can impose even one nontrivial polynomial identity on these functions. We first state a somewhat wider choice of coefficient fields.

The result concerns the target variable. It does not exclude a finite evaluation at a point or a finite expression for $a=m(M)$. In particular the argument still works with **any common nonzero multiplier** on the tip mass. The estimates below use the joint exceptional-set result through PhaseMeasure (10).

## 1. Passing to the atomic functions

We can take coefficients in the complexification of any Hardy field of real analytic germs at $R=2^+$ containing the variable and real constants. Here we only use that the real field is closed under differentiation and every nonzero germ is eventually nonzero. Ratios then have extended real limits by eventual monotonicity. This includes the real meromorphic field. See also [TipStieltjes §5](TipStieltjes.md#5-real-gamma-and-zeta-as-coefficient-functions).

Work with $C_\chi=B_\chi/R$. It suffices to consider derivatives of orders at least four. Indeed if there is a relation, choose a minimal nonempty subfamily whose derivatives taken together are dependent. For one function occurring essentially in the relation, its derivatives are algebraically dependent over the differential field of all derivatives of the others. Pick such a relation of minimal order and then minimal degree in its highest derivative. The partial derivative in that highest argument is nonzero on the germs by minimality. Differentiation expresses every higher derivative rationally over this field with finitely many derivatives of the one function adjoined.
If there are $m$ functions, their derivatives through order $K$ therefore have transcendence degree at most $(m-1)(K+O(1))+O(1)$ over the original field. Here each differentiation needs at most one further derivative of the other functions. This contradicts independence of the $m(K-3)$ derivatives from order four to order $K$ for large $K$.

For any finite list under discussion take $N+1$ divisible by all character orders, $h=4^{-N}$. From PhaseMeasure (10),
$$
 N h^{p-4} C_\chi^{(p-1)}(2+Ths)
       \longrightarrow (-1)^{p-1}(p-1)!a T^{2-p} G_{\chi,p}(s),
          \qquad p\ge5,\quad s>0 ,
$$
where $T=3\pi^2/8$ and $G=G^+$ in that paper. A monomial with exponents $e_{\chi,p}$ has weight $w=\sum (p-4)e_{\chi,p}$ and degree $d=\sum e_{\chi,p}$. For its coefficient $A(2+x)$ consider
$$
              A(2+x)x^{-w}\big(\log(1/x)\big)^{-d}.                \tag{1}
$$
First suppose the coefficient field contains $\log x$. Divide a putative relation by an eventually largest absolute real or imaginary part of (1) among its nonzero terms. At $x=Ths$ all resulting ratios in (1) have limits, at least one nonzero. Since $\log(1/(Ths))/N\to\log4$, the limiting equation is a nonzero formal polynomial over $\mathbb C(s)$ in the $G_{\chi,p}$, vanishing for $s>0$. In fact the coefficient of a surviving monomial is a nonzero constant times $s^w$.
There is no loss in adjoining $\log x$. A polynomial in $\log x$ over the real field is either identically zero as a germ or has eventual fixed strict sign. Divide by its leading coefficient and differentiate. Since the derivative has lower polynomial degree, induction gives a constant germ or eventual strict monotonicity for the monic polynomial's value. Fractions of such germs form a differential field with the required properties.

We will prove independence of the $G_{\chi,p}$ over $\mathbb C(s)$. Explicitly, write $L_\chi$ for the order of $\chi$ and $b_r=(2\cdot4^{r-1}+1)/3$ for $r\ge2$. Then
$$
   G_{\chi,p}(s)=
     \sum_{\substack{r\ge2,\ j\in L_\chi\mathbb Z\\q\ge1\ {\rm odd}}}
       \frac{\chi(r)\, y^4\,2^{-4j}}{b_r^2(s+y^2)^p},
       \qquad y=\sqrt{b_r}\,q2^{-j}.                                \tag{2}
$$
These functions are holomorphic on the plane cut along the nonpositive ray. A polynomial relation with denominators cleared holds throughout that region.

## 2. The limiting random variables

Write uniquely
$$
                   b_r=g_r t_r^2
$$
with $g_r$ squarefree and $t_r$ positive. Both are odd. For each distinct $g=g_r$, take an independent uniform system $X_g$ of real residues modulo the positive rationals. This means $X_g\bmod u$ is uniform on $[0,u)$ for each positive rational $u$, with consistent reduction from multiples. Such a system exists by choosing on common multiples, or by the following explicit model.

Choose an independent uniform real part $u_0\in[0,1)$ and a Haar integer $Z$ in the profinite integers $\widehat{\mathbb Z}$. Equivalently choose independent uniform base-$l$ digits at each prime $l$, and use the Chinese remainder theorem for the residues. Reduce $u_0+Z$ first at an integer multiple of a given modulus and then at that modulus.

Use all **signed odd** integers $q$ in the following definition.
$$
 W_{\chi,p}=
  \sum_{r\ge2}\frac{\chi(r)}{b_r^2}
   \sum_{k\in L_\chi\mathbb Z}2^{4k}
     \sum_{q\ {\rm odd}}
       \big(i+\sqrt{g_r}\,(t_r 2^k q-X_{g_r})\big)^{-p}.             \tag{3}
$$
Here $X_{g_r}$ is used modulo $t_r2^{k+1}$, and the sum is unchanged by choice of representative.

For an explanation of convergence, fix $1/5<\delta<1/4$ so that $p\delta>1$. A grid with spacing $2D=2\sqrt{b_r}2^k$ has expected sum of the absolute kernels raised to $\delta$ at most $C_p/D$, by integrating over one period. For $k\ge0$ use $|\sum a_j|^\delta\le\sum |a_j|^\delta$ and sum the bounds
$$
             C_p b_r^{-2\delta-1/2}2^{(4\delta-1)k}.                \tag{4}
$$
For $k<0$ the deterministic sum of absolute kernels is at most $C_p(1+D^{-1})$ by comparison with an integral. Multiplying by $b_r^{-2}2^{4k}$ gives a summable bound in $r,k$. In particular (3) converges absolutely almost surely.

## 3. Zooming at a random location

Choose $x$ uniformly on $[1,2]$. Let $m$ tend to infinity through common multiples of the finitely many orders considered, put $\epsilon=2^{-m}$ and $s_m=-x^2+2ix\epsilon$. We claim joint convergence in distribution, including $x$,
$$
        (2x)^p\epsilon^{p-4}G_{\chi,p}(s_m)
                     \ \Longrightarrow\ x^4 W_{\chi,p},              \tag{5}
$$
where the limit variables (3) are independent of $x$.

Outside $1/2\le y\le3$ the scaled sum is $O_p(\epsilon^{p-4})$ by absolute comparison with (2) at one. Inside this interval set $k=m-j$ so that $L_\chi\mid k$. A summand becomes
$$
    \frac{\chi(r)y^4 2^{4k}}{b_r^2}
          \left(i+\frac{y+x}{2x}
               \left(\sqrt{b_r}2^kq-\frac{x}{\epsilon}\right)\right)^{-p}.
$$
For fixed $r,k$, $x/(\epsilon\sqrt{g_r})$ modulo $t_r2^{k+1}$ gives the grid position. Any finite collection of these positions converges jointly to the residues of $X_g$ with the stated common dependence for equal $g$. Indeed take a common rational multiple for each $g$. Any nonconstant torus character has nonzero frequency by rational independence of $1/\sqrt g$ for distinct squarefree $g$, so integrating against any continuous function of $x$ kills it in the limit. The rational independence follows by taking the distinct sign characters in the multiquadratic field generated by the square roots of the primes involved. The prime square classes are independent by unique factorization.

Within bounded distance of $x/\epsilon$ in the rescaled grid, $y\to x$, and after translation all nearby signed odd indices appear. At fixed $r,k$ the discarded part can be bounded uniformly by the summable kernel tail on that fixed-spacing grid. This proves (5) for finitely many grids.

The deterministic bound for $k<0$ in §2 still applies up to an absolute factor depending on $p$. For $k\ge0$ a grid meeting the retained interval has $D\le3/\epsilon$. Integrating the $\delta$ power of the absolute kernels over $x/\epsilon\in[1/\epsilon,2/\epsilon]$ and dividing by the interval length costs at most $C_p(1/D+\epsilon)\le C'_p/D$ by periodic comparison. Thus (4) still suffices. Truncation and Markov's inequality prove the full joint convergence.

In a putative relation among (2) with polynomial coefficients give each variable weight $p-4$. Retain the terms of largest weight $w$ by multiplying the relation by $\epsilon^w$. From (5) the leading polynomial evaluated at
$$
             (x^4(2x)^{-p}W_{\chi,p})_{\chi,p}
$$
with coefficients evaluated at $-x^2$ vanishes almost surely. Independence from $x$ allows us to fix a value avoiding the finitely many coefficient zeros. We have obtained a nonzero polynomial over $\mathbb C$ vanishing almost surely on the vector $W$.

## 4. Changing only distant binary digits

Fix one squarefree part $g$. Let $H\to\infty$ through common multiples of the orders. In $X_g=u_0+Z$ keep the real part, all odd-prime digits, and the lowest $H$ binary digits. Replace the higher binary digits by independent copies. Keep all other $X$ unchanged and write $\widetilde W$ for the new vector. It has the same law as $W$.

Write $A$ for the residue of $Z$ in $[0,2^H)$, and put
$$
          U_H=(u_0+A)/2^H,\qquad S_H=(Z-A)/2^H\in\widehat{\mathbb Z}.
$$
The quotient is well-defined, and $S_H$ has independent uniform components at two and at the odd primes. It is independent of $U_H$, which is uniform on $[0,1)$. In fact, conditionally on $A,u_0$, the higher binary digits are fresh and the odd part undergoes an invertible affine change. The new $\widetilde S_H$ has the same odd part and a conditionally independent binary part.

For $S=(S_2,S_o)$ with binary part $S_2$ and odd part $S_o$, almost surely for every integer $a'$ we have finite $v(a')=v_2(a'+S_2)$. Set
$$
   L_{\chi,g}(a',S)=
       2^{4v(a')}\mathbf1_{L_\chi\mid v(a')}
        \sum_{\substack{r:\,g_r=g\\t_r\mid (a'+S_o)}}
                      b_r^{-2}\chi(r).
$$
The divisibility in the sum is an odd-modulus congruence. Define for $U\in(0,1)$
$$
  J_{\chi,p,g}(U,S)=\sum_{a'\in\mathbb Z}
     \frac{L_{\chi,g}(a',S)}{(\sqrt g\,(a'-U))^p}.                   \tag{6}
$$

For almost every $S$ the series defines a meromorphic function of $U$ with poles confined to the integers. In fact $\mathbb E\,2^{4\delta v(a')}$ is bounded independently of $a'$ by the geometric distribution. Since $\sum b_r^{-2}<\infty$ and $p\delta>1$, the tail is absolutely normally convergent off the integers almost surely by the same fractional power estimate as before.

We claim that jointly with $W$,
$$
  2^{(p-4)H}\big(W_{\chi,p}-\widetilde W_{\chi,p}\big)
     \ \Longrightarrow\
   J_{\chi,p,g}(U,S)-J_{\chi,p,g}(U,\widetilde S),                  \tag{7}
$$
where $U,S,\widetilde S$ have the same joint law as $U_H,S_H,\widetilde S_H$ and are **independent of the limiting $W$**.

For the formula, grids $k<H$ are unchanged: their moduli $t_r2^{k+1}$ use at most the first $H$ binary digits. At $k=H+v$ the translated grid after division by $2^H$ consists of $a'-U_H$ with integer $a'$ such that
$$
     a'+S_H\equiv t_r 2^v \pmod{t_r 2^{v+1}}.
$$
Indeed this describes all translates by the signed odd multiples of $t_r2^v$. The congruence says precisely that the binary valuation is $v$ and $t_r$ divides the odd part. Since the order divides $H$, its required divisibility of $k$ reduces to divisibility of $v$. Thus the scaled difference is exactly the right-hand difference of (7) with the current random inputs and $i2^{-H}$ added to $\sqrt g(a'-U_H)$ in each denominator. These regularized sums tend to (6) almost surely when the inputs are held fixed.

For independence, first retain finitely many original grids, which for this $g$ depend only on $u_0$ and $Z$ modulo $2^b D$ with $D$ odd and $b$ fixed. Given these data the integer $A$ is uniform in an arithmetic progression of step $2^b$ in $[0,2^H)$. For any fixed odd multiple $D'$ of $D$ one may condition also on $Z$ modulo $D'$ without changing that fact. As $H$ grows, $U_H$ and $A\bmod D'$ tend jointly to independent uniforms. This is uniform over the conditioning data by splitting the arithmetic progression into its $D'$ residue classes. Multiplication by the inverse of $2^H$ permutes odd residues, so the same independence holds for $U_H$ and $S_H\bmod D'$. The two binary tails are already independent of all these data and each other. This proves the asserted joint convergence for finitely many original grids and finite congruences in (7), with the analogous statement for an arbitrary finite set of odd moduli by taking a common multiple.

To pass to the sums, the original grids have the uniform truncation bounds in §2. In (6) the tails at large $|a'|$ are uniformly small in probability by the fractional power estimate, also with $i2^{-H}$ present. At finitely many $a'$ one can restrict the valuations to a fixed finite range and $U_H$ away from zero and one, with arbitrarily small excluded probability. Then truncate the absolutely summable $b_r^{-2}$ series, leaving only finite congruences and continuous dependence on the real residue. This proves (7) including independence.

## 5. The span of the differences

Suppose a nonzero polynomial $P$ of minimal total degree vanishes on $W$ almost surely. Take the smallest active index $p$. Subtract $P(\widetilde W)$ from $P(W)$, multiply by $2^{(p-4)H}$ and apply (7). All higher-index changes and terms at least quadratic in the changes tend to zero in probability, by tightness of the scaled changes. It follows that
$$
       \sum_\chi \frac{\partial P}{\partial W_{\chi,p}}(W)
              \big(J_{\chi,p,g}(U,S)-J_{\chi,p,g}(U,\widetilde S)\big)
                 =0\quad\text{almost surely}.
$$
By independence and countability of the possible $g$, fix almost any vector $W$ and write $d_\chi$ for the displayed partial derivatives. For each $g$ the formula holds for almost every triple of the other inputs.

For almost every $S,\widetilde S$ we have a meromorphic identity in $U$ by (6). Read the coefficient of $U^{-p}$ at zero. This gives
$$
       \sum_\chi d_\chi L_{\chi,g}(0,S)
        =\sum_\chi d_\chi L_{\chi,g}(0,\widetilde S).
$$
For almost every shared odd part this holds for every pair of binary valuations, each pair having positive probability. Compare valuation zero with a positive common multiple of all orders. Every divisibility indicator is one in both cases and the powers of two differ. Thus
$$
          \sum_{\substack{r:\,g_r=g\\ t_r\mid S_o}}
                 b_r^{-2}\sum_\chi d_\chi\chi(r)=0 .
$$
This is continuous in the odd profinite integer $S_o$, by absolute uniform convergence and continuity of every finite congruence test. Hence it is zero everywhere by full support. Set $S_o=t_r$ and $g=g_r$. The earlier terms have smaller $t$ for this fixed squarefree part and hence smaller $b$. Induction gives
$$
                     \sum_\chi d_\chi\chi(r)=0\quad(r\ge2).
$$
Independence on a common period gives $d_\chi=0$ for all active characters. Thus the partial derivatives at the smallest active index vanish almost surely, contradicting minimality since at least one is a nonzero polynomial of smaller degree. This proves the independence of (3), of (2), and finally of all the indicated derivatives of the $B_\chi$.

The proof uses both the weights of a return copy and the distinct **odd** expansion factors $b_r$ of the subsequent iterates. The odd congruences let us separate different expansion factors with the same squarefree part without any assumption about squarefreeness of the sequence itself.
