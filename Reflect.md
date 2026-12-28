# A binary change of basis and its inverse

Informal proof, 28 December 2026. This concerns an alternative operator for the [shifted root sum](CollisionRoots.md). At every positive height it is explicitly similar to a normal operator. A single reflection identity gives both the inverse and a polynomial bound for its coefficients. We give the calculation on ordinary two-sided sequences. The [exact checks](check_reflect.py) include the reflection formula, the sparse rows and a comparison with Lagrange inversion through binary depth seven. The signed crossing formula below still leaves the mixed norm to evaluate.

Let $P_0(c)=c$, $P_{m+1}=P_m^2+c$. Write
$$
 B_k(c)=\prod_{j:\,\operatorname{bit}_j k=1}P_j(c),\qquad B_0=1.
$$
This is a monic polynomial of degree $k$. The following is the basic identity. For $D=2^m$, $0\le i,j<D$ take the constant coefficient at infinity,
$$
 \boxed{\qquad
     [c^0]\ \frac{B_i(c)B_j(c)}{P_m(c)}
                         =\mathbf 1_{i+j=D}.\qquad}                 \tag{1}
$$
Indeed at $m=0$ it is zero. If neither index has its highest possible bit, degree gives zero. If exactly one does, use
$$
            \frac{P_{m-1}}{P_m}=\frac1{P_{m-1}}-
                                      \frac{c}{P_{m-1}P_m}.
$$
After multiplying by the two reduced polynomials, of total degree at most $D-2$, the second term has strictly negative degree. Induction handles the first. If both indices have that bit use $P_{m-1}^2/P_m=1-c/P_m$. Again the second term has negative degree. The first gives a nonzero constant only when both reduced indices vanish.

For instance, using $1\le i,j<D$, at the nonzero roots of $P_m$ one gets
$$
 \sum_{P_m(b)=0,\ b\ne0}
              \frac{B_i(b)B_j(b)}{b P_m'(b)}
                         =\mathbf 1_{i+j=D}.                        \tag{2}
$$
All the roots are simple since $P_m'\equiv1$ modulo two. This time take residues after dividing (1) by $c$, the apparent pole at zero being removable. Inverting this finite identity is easy to see directly from
$$
 \sum_{i=1}^{D-1} B_i(x)B_{D-i}(y)
                      =\frac{yP_m(x)-xP_m(y)}{x-y}.
$$
Indeed split according to the least nonzero bit of $i$. Terms with that bit in position $v$ give $P_v(x)P_v(y)\prod_{v<j<m}(P_j(x)+P_j(y))$. This gives the displayed formula by the recurrence. At $x=y=b$ a root, the value is $bP_m'(b)$. At a conjugate pair of distinct roots it vanishes.

## 1. The change of basis

Use the exterior maps $w=\Phi(c)$, $c=\Psi(w)$ of $M$, normalized at infinity, so that
$$
      \Psi(w)=w-\frac12+\sum_{n=1}^\infty b_n w^{-n},\qquad
      G(c)=\log|\Phi(c)|.
$$
Use $S e_k=e_{k+1}$ on $\ell^2(\mathbb Z)$ and the unitary involution $J e_k=e_{-k}$. The transpose $A^t$ is in the coordinate basis, without conjugation. Write $A^\sharp=J A^t J$. For $r\ge0$ put
$$
      g_r(k)=[w^{k-r}] B_k(\Psi(w)) \quad(k\ge0).
$$
This is periodic in $k$ with period $2^m$ whenever $2^m>r$. Indeed $P_j(\Psi(w))=w^{2^j}+O(1)$ at infinity. The bits at $j\ge m$ have no effect. Extend $g_r$ by that periodicity to all integer $k$.

At any height $u>0$ define
$$
       T_u=\sum_{r\ge0} e^{-ru} S^{-r}\operatorname{diag}g_r,
       \qquad H(w)=\frac{w\Psi'(w)}{\Psi(w)}.
$$
The sum converges in operator norm. In fact
$$
              \sup_k |g_r(k)| \le 2r \qquad(r\ge1).
$$
Take the least $D=2^m>r$ and use $0\le k<D$. On shrinking the exterior contour onto $M$, the limsup of the supremum of $|B_k|$ is at most $2^m$, since the critical orbit on $M$ has modulus at most two. This proves the bound by the Laurent coefficient formula. Likewise $H$ is holomorphic for $|w|>1$, regular at infinity with $H(\infty)=1$, and is nonvanishing there. Its square root with value one at infinity is holomorphic there as well. Functions of $e^u S$ below are given by their absolutely convergent Laurent series.

We have
$$
  \boxed{\quad T_u^{-1}=T_u^\sharp H(e^u S),\qquad
   U_u^\sharp U_u=U_u U_u^\sharp=I,\quad
       U_u=H(e^u S)^{1/2}T_u.\quad}                                  \tag{3}
$$
For the proof take the $(j,i)$ entry of $T_u^\sharp H(e^u S)T_u$. Below the diagonal the entry vanishes. Otherwise, with $r=i-j\ge0$, translate the indices by a common multiple of a period for all the coefficients through $r$ so that $1\le j\le i$. Take $D=2^m>i$. By periodicity we can represent $-j$ by $D-j$. The entry, with its factor $e^{-ru}$ removed, is
$$
 \begin{aligned}
 [w^D]\ H(w) B_{D-j}(\Psi(w)) B_i(\Psi(w))
   &=[c^0]\ \Phi(c)^{-D} B_{D-j}(c)B_i(c)\\
   &=[c^0]\ \frac{B_{D-j}(c) B_i(c)}{P_m(c)}
      =\mathbf 1_{i=j}.
 \end{aligned}
$$
The first equality is a change of variables with $H(w)\,dw/w=dc/c$. The second uses $\Phi(c)^D=P_m(c)+O(1)$ and total degree below $2D$. The last is (1). All the matrices in this triangular product have diagonal one. The same calculation gives a two-sided inverse since multiplication on each finite index interval agrees with ordinary triangular matrix multiplication there. Finally $S^\sharp=S$, proving (3).

One can also bound the coefficients of $T_u^{-1}$ polynomially. For $H(w)=\sum_{r\ge0}h_r w^{-r}$,
$$
            h_r=[c^0]\Phi(c)^r=F_r(0),
$$
where $F_r$ is the Faber polynomial. In fact $|h_r|\le C\sqrt{r}$ for $r\ge1$. To see this, write
$$
 \log\frac{\Psi(w)}{w}=-\sum_{r\ge1}\frac{h_r}{r}w^{-r}.
$$
Here $\Psi(w)/w$ is bounded away from zero, since $M$ contains a disk about zero and the ratio tends to one at infinity. Its Dirichlet integral on the exterior disk is finite by the area theorem. Thus the logarithm also has finite Dirichlet integral, giving $\sum_{r\ge1}|h_r|^2/r<\infty$. In (3) this gives the uniform bound $O((1+r)^2)$ on the inverse coefficient at displacement $-r$, after factoring out $e^{-ru}$, by Cauchy–Schwarz.

## 2. The operator

For $D_j=2^j$ and $j\ge1$ let $R_j e_k=e_{k+1-D_j}$ when $D_j\mid k+1$, zero otherwise. Put
$$
   Y_u=e^u S\left(I-\sum_{j\ge1}e^{-(D_j-1)u} R_j\right).
$$
This is a norm convergent expression for $u>0$. For every index $k\ge0$ one has
$$
          c B_k=B_{k+1}-
               \sum_{j\ge1:\,D_j\mid k+1} B_{k+2-D_j}.
$$
In carrying a set of initial one bits, use $P_h^2=P_{h+1}-c$. The subtraction for a carry of length $j$ is $cB_{k+1-D_j}=B_{k+2-D_j}$ since $k+1-D_j$ is even. Consequently
$$
          \boxed{\qquad U_u Y_u U_u^{-1}=\Psi(e^u S).\qquad}       \tag{4}
$$
Indeed the $k$th column of $T_u$ is the Laurent expansion of $e^{-ku}B_k(\Psi(e^u w))$ for $k\ge0$. Multiplication by $\Psi(e^u w)$ gives exactly the indicated rule. At every fixed displacement only finitely many diagonals enter, with periodic coefficients, so this proves $T_uY_u=\Psi(e^u S)T_u$ on all columns. The remaining factor commutes with the normal operator.

There is also a direct finite connection. For a nonzero scalar $t$ take the quotient by $P_m(c)-t$. In the weighted basis $e^{-ku} B_k$, $0\le k<D=2^m$, multiplication by $c$ is the finite compression of $Y_u$ plus $t e^{-(D-1)u} e_0 e_{D-1}^*$. Its characteristic polynomial is $P_m(c)-t$. At $|t|=e^{Du}$ the closing edge has the same modulus as each forward edge.

## 3. A sparse source for the squared coefficients

Write $\langle f\rangle$ for the constant coefficient of $f(w)$ at infinity. Set $m_k=\langle B_k(\Psi)\rangle$. One entire row of $T_u$ is simple.
$$
 m_0=1,\quad m_{d-1}=-(1-1/d)\ (d=2^j,\ j\ge1),\quad
                      m_k=0\ \text{otherwise}.                     \tag{5}
$$
To see this, take $D=2^m>k$. From $\Phi^D=P_m+O(1)$ and the change of variables at infinity,
$$
 m_k=[c^0]\, B_k(c)\frac{c\Phi'(c)}{\Phi(c)}
     =[c^0]\, B_k(c)\frac{cP_m'(c)}{D P_m(c)} .
$$
By induction,
$$
        cP_m'=D P_m-\sum_{j=1}^m(D-D/2^j)B_{D+1-2^j}.
$$
Use the derivative of the recurrence, noting that multiplication by $P_m$ sets bit $m$ on the lower indices. Thus (5) follows from (1). Equivalently $m_k$ is the average of $B_k$ over the roots of $P_m(c)-t$ for **every** scalar $t$ if $k<D$. Indeed replacing $P_m$ by $P_m-t$ in the denominator changes no constant coefficient. Here roots are counted with multiplicities.

Put $s_k=\langle(\Psi+1/2) B_k(\Psi)\rangle$. By the multiplication rule and (5), the only nonzero entries are
$$
   \boxed{\quad s_1=\tfrac14,\qquad
     s_{d-2}=-1+\tfrac1d,\quad s_{d-1}=1-\tfrac1{2d}
                  \quad (d=2^j,\ j\ge2).\quad}                      \tag{6}
$$
Indeed at positive even $k$ only $m_{k+1}$ can contribute. At odd $k$ a contributing carry has $k+3=2^h+2^j$ with $h,j\ge1$ and $2^j\mid k+1$, forcing $h=1$ or $j=1$. Check $k=1$ separately since the two cases coincide. Thus $s_{2k}=-s_k$ for odd $k>1$.

For every polynomial $Q$,
$$
 \left\langle(\Psi+\tfrac12) Q(\Psi)\right\rangle
     =\sum_{n\ge1}(n+1)b_n[w^n]Q(\Psi).
$$
Subtract $w\Psi'$ in the first factor. The subtracted term contributes zero by taking a polynomial primitive of $Q$. With $Q=F_n$ the polynomial part of $\Phi^n$, the relation $F_n(\Psi)=w^n+O(w^{-1})$ gives
$$
       (n+1)b_n=\sum_{k=1}^n s_k [B_k]F_n,\qquad
       [B_k]F_n=[c^0]\,\frac{B_{D-k}(c)\Phi(c)^n}{P_m(c)}
             \quad(1\le k\le n<D=2^m).                             \tag{7}
$$
The notation $[B_k]$ means the coordinate in the monic binary basis. Equation (1) proves the second identity, since the negative Laurent tail cannot contribute. In particular the normalized area $a=|M|/\pi$ satisfies
$$
      1-a=\sum_{n\ge1}\frac{n}{(n+1)^2}
                  \left(\sum_{k=1}^n s_k [B_k]F_n\right)^2.
$$
This has a sparse input, but the inverse basis change in (7) matters. Omitting it would give a deficit greater than $9/16$ already on the terms indexed by $d-2,d-1$ for $d=4,8,\ldots$ since
$$
 \sum_{d=4,8,\ldots}
 \left(\frac{d-2}{d^2}+\frac{d-1}{d^2}(1-\tfrac1{2d})^2\right)
 \ge \tfrac13+(7/8)^2(\tfrac12-\tfrac1{12})>\tfrac9{16}.
$$
The main cardioid and the period-two disk give $a\ge7/16$.

## 4. A single entry with a known right hand side

Let $G_u=T_u^*T_u$, a strictly positive invertible operator. For $u>0$ define
$$
       v_u=e^u e_{-1}+\sum_{k\ge1}e^{-ku}s_k e_k .
$$
The normalized area at height $u$, namely $a(u)=|\{G\le u\}|/\pi$ with $G$ extended by zero on $M$, is
$$
             \boxed{\qquad a(u)=e^u (G_u^{-1}v_u)_{-1}.\qquad}      \tag{8}
$$
Indeed in the Fourier coordinate $\zeta$ of $S$ write $w=e^u\zeta$, $F=\Psi(w)$, and identify $e_j$ with $\zeta^j$. Then $T_u e_0=e_0$ and
$$
              v_u=T_u^*(\overline F+\tfrac12)e_0 .
$$
For nonnegative indices this is (6), by reality of the coefficients. At negative indices the leading coefficient of $F$ and triangularity leave just the indicated term at $-1$. Using (3) and $T_u e_1=e^{-u}F$, we find
$$
 \begin{aligned}
 e^u(G_u^{-1}v_u)_{-1}
   &=e^u\left(T_u^\sharp H(e^u S)(\overline F+\tfrac12)e_0\right)_{-1}\\
   &=\int_{\mathbb T} w\Psi'(w)(\overline F+\tfrac12)\,dm_{\mathbb T}(\zeta)
     =e^{2u}-\sum_{n\ge1} n b_n^2 e^{-2nu}=a(u).
 \end{aligned}
$$
Here $m_{\mathbb T}$ is circle probability. The index $(-1,0)$ also has a direct interpretation. If $P$ projects onto the nonnegative indices, then
$$
                 [P,Y_u]=e^u e_0 e_{-1}^*.
$$
Indeed a carry from a nonnegative column cannot reach a negative index, and no backward step goes from a negative index to a nonnegative one. Thus (8) is the trace of $[P,Y_u]$ times the adjoint of $Y_u$ in the metric $G_u$. Using the ordinary adjoint in its place would give $e^{2u}$.

The right hand side of the linear system is now explicit without an exterior coefficient. The normalizing transformation in (4) also has a finite algebraic rule per diagonal. This differs from the [multiplier pencil](BinaryPencil.md) where we estimate the spectrum using a tensor product. One still needs a finite evaluation of the indicated entry as $u\downarrow0$. The similarity in (4) holds at each positive height. We have not assumed that it stays bounded, or taken an inverse of a limiting operator, at height zero.
