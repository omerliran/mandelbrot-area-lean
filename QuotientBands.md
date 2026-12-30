# A signed form on the critical algebra

Informal proof for review, December 30, 2026. Put $P=P_n$ where $P_0(z)=z$, $P_{n+1}=P_n^2+z$, $d=2^n$, $H=P'$, $dm=dA/\pi$, $a=m(M)$. Denote the parameter inverse map by $\Psi(v)=v+b_0+\sum_{j\ge1}b_j v^{-j}$. We use $[v^j]$ for Laurent coefficients at infinity.

For fixed $R>8$ put $U_t=\{|P|<t\}$,
$$
 \mathcal B_R(f,g)=\int_{U_R} f\bar g\,dm
          -\frac R{2\pi}\int_{\partial U_R}
                            \frac{f\bar g}{|H|}\,|dz|,
   \qquad
 \epsilon_n=m(U_{2R}\setminus M)\longrightarrow0 .
$$
Let $F,G$ be **any** functions holomorphic on $U_{2R}$ and bounded there by one, allowed to vary with $n$. Let $r,r_G$ be their interpolating polynomials at the critical points with multiplicities. Thus
$$
        F=r+H Q,\qquad \deg r<d-1,\qquad Q\text{ holomorphic on }U_{2R},
$$
and similarly for $G$. For polynomial $F$ this is ordinary division by $H$. There is no bound on the degree of $F$.

We claim, uniformly in these two functions,
$$
 \boxed{\displaystyle
       \mathcal B_R(r,r_G)=\int_M F\bar G\,dm+O_R(\sqrt{\epsilon_n}).} \tag{1}
$$
The boundary subtraction in (1) is part of the formula. The proof will only show smallness of the quotient $Q$ and its derivative in the indicated norms. Multiplication by $H$ can be expensive.

Write the coefficients of the two differentials in exterior coordinates as
$$
       x_k=[v^{k-1}]r(\Psi(v))\Psi'(v),\qquad
       y_k=[v^{k-1}]r_G(\Psi(v))\Psi'(v).
$$
Define a thinner error term $\tau_n=m(U_{2R}\setminus U_{R/2})$. It is summable in $n$, since the number of visits of an orbit to this annulus is bounded uniformly. For every $1\le K\le d/2$ we obtain
$$
 \boxed{\displaystyle
   \int_M F\bar G\,dm
       =\sum_{0<|k|\le K}\frac{x_k\bar y_k}{k}
           +O_R\!\left(\epsilon_n+\sqrt{\tau_n}
                                     +\frac{d\tau_n}K\right).}       \tag{2}
$$
In particular one can take $K=o(d)$ provided $d\tau_n=o(K)$. Here both signs of the index are needed. The formula applies with the **actual parameter map**, using the same Faber basis at every level.

## 1. A small quotient on the inside

All finite critical values of $P$ have modulus at most two by [the exterior covering](DerivativeList.md). Also $|P|\le2$ on $M$, and $P_n$ eventually escapes every fixed disk at each $z\notin M$. The sets $U_{2R}$ stay bounded, and are contained in $|z|<4$ for large $n$ by the escape estimate. In particular the critical points lie in $U_{R/2}$, so existence and uniqueness of both interpolants follow from ordinary Hermite interpolation. This gives $\epsilon_n\to0$. On the common disk a value above $R/2$ grows at least by a fixed factor at each subsequent step while in the annulus. Finitely many early indices do not affect summability of $\tau_n$.

Let $\chi$ be smooth, zero on $|w|\le R$ and one on $|w|\ge3R/2$. On the plane take
$$
             V=Q-\chi(P)F/H=(1-\chi(P))Q-\chi(P)r/H .
$$
Use the last expression outside the support of $1-\chi(P)$, taking the first term as zero there. It equals $Q$ on $U_R$ and equals $-r/H=O_n(1/z)$ outside $U_{2R}$. In particular
$$
       \bar\partial V=-(\bar\partial\chi)(P)\,\frac{\overline H}H\, F,
       \qquad \|\bar\partial V\|_\infty\le C_R .
$$
Here the expression is zero off the annulus, and on it $F$ is bounded independently of $n$. The Cauchy transform of this derivative gives $V$ since it vanishes at infinity. Integrating the absolute Cauchy kernel on a set of area $\tau_n$ costs at most $C\sqrt{\tau_n}$, by splitting at distance $\sqrt{\tau_n}$. Plancherel for the complex derivatives, or integration by parts with cutoff at infinity, now gives
$$
    \boxed{\displaystyle
       \|V\|_\infty+\|\nabla V\|_2=O_R(\sqrt{\tau_n}),\qquad
       \sup_{U_R}|Q|+\|Q'\|_{L^2(U_R)}=O_R(\sqrt{\tau_n}).}          \tag{3}
$$
The same construction with cutoff from $R/2$ to $R$ gives
$$
           \int_{\mathbb C\setminus U_R}|(r/H)'|^2 dm=O_R(\tau_n).
                                                                        \tag{4}
$$
The two different cutoffs allow the estimates to meet at exactly the same circle.

## 2. The mixed term has an exact formula

For any $Q,g$ holomorphic on a neighborhood of $\overline U_R$ we have
$$
          \boxed{\displaystyle
       \mathcal B_R(HQ,g)=-\int_{U_R}P Q'\,\bar g\,dm .}              \tag{5}
$$
Indeed integrate $\partial(P Q\bar g)$ on $U_R$. In the positive orientation $H\,dz=iP|H|\,|dz|/R$, so $-P\,d\bar z=i R H\,|dz|/|H|$. Thus
$$
        \int_{U_R}(P Q)'\bar g\,dm
          =-\frac1{2\pi i}\oint_{\partial U_R} P Q\bar g\,d\bar z
          =\frac R{2\pi}\int_{\partial U_R}
                     \frac{H Q\bar g}{|H|}\,|dz| .
$$
This proves (5), hence for the quotient in §1,
$$
                   \mathcal B_R(HQ,G)=O_R(\sqrt{\tau_n}).           \tag{6}
$$

## 3. Why the boundary subtraction works

Green's second identity with $|P|^2-R^2$ and $|Q|^2$ gives the exact formula
$$
   \boxed{\displaystyle
     \mathcal B_R(HQ,HQ)
             =-\int_{U_R}(R^2-|P|^2)|Q'|^2 dm=O_R(\tau_n).}          \tag{7}
$$
Indeed the normal derivative of the first function is $2R|H|$ and the two Laplacians are $4|H|^2$ and $4|Q'|^2$. The polarized estimate follows by Cauchy–Schwarz in (7).

Finally, $\mathcal B_R(F,G)=\int_M F\bar G\,dm+O_R(\epsilon_n)$. For the only nontrivial part, the boundary integral of $|dz|/|H|$ is bounded by $C\tau_n$. In fact
$$
       \int_{\partial U_R}\frac{|dz|}{|H|}
            =\int_{|w|=R}\sum_{P(z)=w}\frac1{|H(z)|^2}\,|dw| .
$$
The sum is subharmonic on the annulus $R/2<|w|<2R$, by local holomorphic inverse branches. Its area integral there is $\tau_n$ with normalized area, by change of variables. Apply the submean inequality on disks of fixed radius about $|w|=R$. Expanding in $r=F-HQ$ and using (6)–(7) proves (1), with error $O_R(\epsilon_n+\sqrt{\tau_n})$.

## 4. Keeping only the low frequencies

Write $Z$ for the exterior inverse for $\overline U_R$, normalized by $P(Z(v))=R v^d$ with positive leading coefficient. It extends across the unit circle by the exterior covering. Write
$$
        r(Z(v))Z'(v)=\sum_{k\le d-1} \xi_k v^{k-1},\qquad \xi_0=0 .
$$
The zero residue follows by taking a polynomial primitive. By exterior conformal invariance of (4),
$$
   -\frac{r(Z(v))}{H(Z(v))}=-\frac{1}{d R}\sum_{k\le d-1}\xi_k v^{k-d},
       \qquad
   \boxed{\displaystyle
            \sum_{k\le d-1}\frac{d-k}{d^2}|\xi_k|^2=O_R(\tau_n).}      \tag{8}
$$

On the other hand Green's formula for a primitive, followed by direct Parseval for the boundary term, gives
$$
    \boxed{\displaystyle
       \mathcal B_R(r,r)=\sum_{k\ne0,\ k<d}
                              \left(\frac1k-\frac1d\right)|\xi_k|^2.} \tag{9}
$$
Indeed the primitive has coefficient $\xi_k/k$ at $v^k$, and $|H(Z(v))Z'(v)|=dR$ on the unit circle. For $|k|>K$ the absolute weight in (9) is at most $d/K$ times the weight in (8). For $0<|k|\le K\le d/2$ the $1/d$ part costs at most $O_R(\tau_n)$ by (8).

Put $\rho=R^{1/d}$. By [ParameterBands §5](ParameterBands.md), $P(\Psi(\rho v))=R v^d+O_n(v^{1-d})$. Subtracting the two polynomial values and dividing by the divided difference, with leading degree $d-1$, gives
$$
                  Z(v)-\Psi(\rho v)=O_n(v^{2-2d}).
$$
For a primitive of $r$, of degree at most $d-1$, the difference after the two substitutions starts at most at $v^{-d}$. Thus $\xi_k=\rho^k x_k$ exactly whenever $k>-d$, $k\ne0$. On $0<|k|\le d/2$ the cost of replacing $|\xi_k|^2/k$ by $|x_k|^2/k$ is bounded by $C_R|\xi_k|^2/d$. Summing and using (8) proves (2) for $G=F$, and polarization gives the full assertion.

In particular one may take $K=\max(1,\lceil d\sqrt{\tau_n}\rceil)$ eventually, or any fixed positive fraction up to $1/2$ of $d$. The proof uses the signed expression through (9). It gives no uniform upper bound for the two parts of the low sum separately.

## 5. Matrix calculation and a sampling consequence

Write $e_i=(F_i^M)'/i$ in the parameter Faber system. Use the matrices of [GrunskyPencil §6](GrunskyPencil.md), $Z_d=(b_{j-i})_{i,j<d}$ and $X_d^M=P(Z_d)$. Let $\Gamma$ be the unnormalized parameter Grunsky matrix. For fixed $A(z,y)$ and $F=A(z,P)$, the coefficients in (2) satisfy
$$
     (x_i)_{1\le i<d}=A(Z_d,X_d^M)\mathbf e_1,\qquad
           x_{-k}=-k\sum_{i<d}\Gamma_{ki}x_i\quad(k>0).               \tag{10}
$$
Indeed the first vector represents $r$ in the monic basis $e_i$ of the quotient, with the first coordinate vector representing one. The identity
$$
          e_i(\Psi(v))\Psi'(v)=v^{i-1}-\sum_{k>0} k\Gamma_{ki}v^{-k-1}
$$
shows both claims. Thus for fixed $A,B$ one obtains the mixed moments of the actual critical orbit, to within (2) times a fixed constant, by matrices of size at most $d-1$ even for higher powers. For $A=B=1$ this reduces to the area theorem itself.

The uniformity in (1) also gives a sampling assertion without any polynomial hypothesis. If $F$ is holomorphic and bounded by one on $U_{2R}$ and vanishes on the critical points to their respective multiplicities, then
$$
                  \int_M |F|^2dm=O_R(\tau_n).                       \tag{11}
$$
In fact $F=H Q$, so $\mathcal B_R(F,F)\le0$ by (7), and the boundary cost is $O_R(\tau_n)$. Two bounded functions agreeing there have the corresponding bound on their squared distance. The estimate does not assert stability under small unweighted errors in the critical values.
