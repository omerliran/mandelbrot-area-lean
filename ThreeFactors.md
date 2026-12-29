# Three factors at once

Informal mathematics, December 29, 2026. Use the expansion and notation of [BinaryResidues](BinaryResidues.md). Let $S_{1,3}$ be the part of $S_1$ with $m=3$, counting multiplicities. We reduce it to five values of **one** analytic function.

For $0<|z|<1/2$ take $c=-1/z$. Set
$$
 F_0=1,\qquad F_j=\prod_{i=1}^j(1-c/P_i)=\frac{cC_j}{P_j},\qquad
 D(z)=\sum_{j\ge1} z^j F_j F_{j-1}^2,\qquad
 B(z)=\frac{D(z)}{z^2}-\frac1z-2-5z+\frac{2z^2}{1-z}.
$$
The functions $F_j$ are regular at zero as functions of $z$, with value one. The orbit escapes locally uniformly on $|c|>2$, so the products converge locally uniformly to $H_0=c\Omega_0$, including at infinity. The series defining $D$ is normally convergent. Here is the reduction:
$$
 \boxed{\displaystyle
 S_{1,3}=-\frac{99727387}{967557120}
  +\frac23 B(1/8)-\frac{40}{21} B(1/16)
  +\frac43 B(1/32)+\frac{40}{93} B(1/64)
  -\frac{32}{63} B(1/128).}                                        \tag{1}
$$
This is a reduction to special values, with no finite evaluation yet. $S_{1,3}$ is a contribution to one projection. In particular it does not give the area.

## 1. The possible rows

Write $Q_p=P_{p-1}$ for $p\ge1$. The only patterns to consider select either three copies of $Q_p$, or two copies of $Q_p$ and one copy of $Q_q$ with $q\ne p$, where selected indices have $p,q\ge3$. For the pure triple we need $p\le h<3p$. In the mixed case we need $h\ge\max(p,q)$. When $h\ge2p$, the two factors $Q_p,Q_{2p}$ in $C_h$ already clear the double because $Q_p$ divides $Q_{2p}$. Thus the only mixed possibility there is $q=2p$, and at $h\ge3p$ the factor $Q_{3p}$ clears that case too.

For $0\le s<p$, consider $h=p+s$. Write $G=Q_p$ and $d=2^{p-1}$. The congruence $P_{p+l}\equiv P_l\bmod G^2$ from [the pair calculation](BinaryResidues.md#4-all-pairs) gives the pure residue
$$
                  [c^{-1}]\,\frac{c^2 C_{p-1} C_s}{G^2}
                    =-2\mathbf1_{s=p-1}.                              \tag{2}
$$
Indeed the degree is $2^s-d$, at most $-2$ unless $s=p-1$. In that case the integrand equals $H_0^2/H_{p-1}^2=1-2/c+O(c^{-2})$.

In the mixed case put $r=q$ if $q<p$, $r=q-p$ if $q>p$. Cancel the singleton in $C_{p-1}$ in the first case and in the last $s$ positions of $C_h$ in the second. Reducing the last positions modulo $G$ and replacing $C_{p-1}/G$ by $\Omega_0$ then gives
$$
 L_{s,r}=\Lambda(c^2 C_s/Q_r).
$$
The replacement error has degree at most $2^s-2^{r-1}+1-2d<-1$. For $s=0$ no allowed $r$ contributes, by degree. For $s=1$ the only allowed nonzero entry is $L_{1,1}=1$. For $s\ge2$ the entire row is
$$
 L_{s,r}=2\mathbf1_{r=1}-\mathbf1_{r=2}
   -(1+2\mathbf1_{s\ge3})\mathbf1_{r=s}
   -2\mathbf1_{r=s+1}.                                               \tag{3}
$$
To verify, carry twice in the binary basis of BinaryResidues with $N=2^s$:
$$
 c^2 C_s=B_{N+1}-B_N+C_s+
       2\sum_{j=2}^sB_{N-2^j+1}-\sum_{j=2}^sB_{N-2^j+2}.
$$
The first carry is $c C_s=P_s-c\sum_{j=1}^s B_{N-2^j}$. In the second use $c^2=P_1-c$ and $P_1 B_{N-2}=P_s-c\sum_{j=2}^s B_{N-2^j}$. Apply BinaryResidues (1) with denominator $B_{2^{r-1}}$. In the first sum only $j=s$ and, when present, $j=s-1$ survive. In the last sum only $j=s$ survives. This gives (3) including the overlap at $s=2$.

## 2. Two returns

For $h=2p+s$, $0\le s<p$, both the triple and the exceptional mixed selection $q=2p$ give
$$
           K_{p,s}=[c^{-1}]\,\frac{c^2 C_{p-1}^2 C_s}{G}.
$$
For the triple, cancel one $G$ and use $Q_{2p}\equiv G\bmod G^2$. For the mixed case cancel $Q_{2p}$ directly. In both cases reduce the other factors modulo $G$ by periodicity.

Set $T_s=-[c^{-1}]c^3 C_s\Omega_0^2$. Then
$$
 K_{p,s}=T_s-6\mathbf1_{s=p-1}-\mathbf1_{p=3,\ s=1}.                    \tag{4}
$$
Indeed
$$
 \frac{C_{p-1}^2}{G}=C_{p-2}^2-\frac{c C_{p-2}^2}{G},\qquad
 \frac{C_{p-2}^2}{G}=\frac{\Omega_0^2}{H_{p-1}^2(1-c/G)}.
$$
The first polynomial drops out. The term defining $T_s$ has degree $2^s\le d$, so the $H_{p-1}^{-2}$ correction and powers $(c/G)^k$ with $k\ge2$ have degree below $-1$. The first power gives degree $2^s+1-d$. For $s<p-1$ this reaches $-1$ only at $(p,s)=(3,1)$, contributing $-1$. For $s=p-1$ it gives $-[c^{-1}]c^4\Omega_0^3/H_{p-1}=-6$ by $H_0=1-c^{-1}+c^{-2}-2c^{-3}+O(c^{-4})$. The same expansion gives $T_0=-3$, $T_1=6$.

## 3. One generating function

Write $d_n=[z^n]D(z)$. We claim
$$
        T_s=d_{s+2}+2\quad(s\ge2),\qquad
        B(z)=\sum_{s\ge2} T_s z^s .                                   \tag{5}
$$
To prove this put $I_j=z^{j+2}P_j^2 F_j^3$ with $c=-1/z$, so $I_0=1$. Then
$$
 I_j-I_{j-1}=z^j F_j F_{j-1}^2+z^{j+2}P_{j-1}^4 F_{j-1}^3.
$$
This follows by substituting $P_j=P_{j-1}^2+c$ and $F_j/F_{j-1}=1-c/P_j$. The last term is a polynomial in $1/z$, since $P_{j-1}^4 F_{j-1}^3=c^3 C_{j-1}^3 P_{j-1}$ is a polynomial divisible by $c^{3j+1}$. Thus $I_j$ has the same strictly positive powers of $z$ as the first $j$ summands of $D$.

Since $C_s=P_s\Omega_0/H_s$, for $s\ge2$ we get
$$
 T_s=-[c^{-1}]P_s H_0^3=[z]P_s H_0^3,\qquad
 P_s H_0^3=(P_{s-1}^2+2/z)F_{s-1}^3+O(z^{2^s-2}).
$$
The error in dropping $H_s^{-1}$ in the first identity is $O(c^{1-2^s})$. For the second identity expand $(1-c/P_s)^3$ and use the same bound on $H_s-1$. The term $P_{s-1}^2 F_{s-1}^3$ contributes $[z^{s+2}]I_{s-1}=d_{s+2}-10$. The omitted summands $s,s+1,s+2$ give $6,3,1$ respectively since $F_j=(1-z)^{-1}+O(z^3)$ for $j\ge1$. The term $2 F_{s-1}^3/z$ gives $12$. Finally $d_1,d_2,d_3=1,2,5$, proving (5).

## 4. Summing the weights

At $y=2^{-p}$ define
$$
 A_2(y)=(1-2y)(1-4y),\qquad A_3(y)=A_2(y)(1-4y/3),\qquad
 A(y)=A_3(y)+A_2(y)(1-4y^2)=\sum_{i=0}^4 a_i y^i .
$$
Thus $A_2,A_3$ are the weights for a double or triple at $p$, and $A$ is the combined weight for (4). A singleton at $q$ has weight $1-4\cdot2^{-q}$.

On $p\le h<2p$ the pure triple contributes $-4y^2 A_3$ by (2). For the mixed selection sum (3) over $3\le q<p$ and $p<q\le p+s$, with the singleton weight. The result after summing with $2^{-s}$ is
$$
 \begin{aligned}
 E(y)&=\tfrac12(1-2y)-\tfrac12 y
    +\sum_{s=3}^{p-1}2^{-s}(-5-3y+12(1+y)2^{-s})
    +\sum_{s=2}^{p-2}2^{-s}(-2+4\cdot2^{-s})\\
     &=-7/6+16y-94y^2/3-16y^3 .
 \end{aligned}
$$
Here the first two terms account for $q>p$ at $s=1,2$. The first sum combines $q=p+1,p+2,p+s,s$, and the last sum is $q=s+1$. Thus the mixed contribution in this range is $y A_2 E$.

At $2p\le h<3p$ the $T_0,T_1$ terms cancel because $T_0+T_1/2=0$. The two corrections in (4) contribute $-12 y^3 A$ and $-\mathbf1_{p=3} A(1/8)/128$. Summing the polynomial
$$
              y A_2 E -4y^2 A_3-12 y^3 A
$$
over all $p\ge3$ and adding the exceptional correction gives the rational constant in (1). The remaining sum is
$$
 \sum_{s\ge2}2^{-s} T_s\sum_{p>s}4^{-p}A(2^{-p})
   =\sum_{i=0}^4 \frac{a_i}{2^{i+2}-1} B(2^{-i-3}).
$$
The sums can be interchanged absolutely by (5), since the largest argument is $1/8$. The earlier rows are also absolutely summable by (2) and (3). This proves (1).

[Exact polynomial checks](check_binary_residues.py) include the exceptional correction, the generating function, the geometric sums and the simultaneous contribution of all patterns at selected rows.
