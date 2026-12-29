# Exact self-inversion for ordered root residues

Informal calculation for the [residue polygon](RadialTwist.md). Put $P=P_m$, $P_0=c$, $P_{j+1}=P_j^2+c$, $D=2^m=2n\ge8$, $T\ge64$, $Q=P+T$. Use the label $j=0,\ldots,D-1$ of the roots $z_j$ of $Q$ coming from arguments $(2j+1)\pi/D$ at infinity. Let $\lambda_j=T/P'(z_j)$, and
$$
    H_{jk}=-i\operatorname{sgn}(k-j),\qquad
    R_{jk}=(-1)^j\delta_{jk},\qquad J_{jk}=\delta_{j,D-1-k},
    \qquad V_{jr}=\lambda_j z_j^r\quad(0\le r<D).
$$
Here $J$ is the reversal matrix. The $H$ form has no projection in its definition, even in the last column of $V$. For target $-T$ the polygon convention uses edges $-\lambda_j$. Reversing every edge has no effect on the signed area.

## 1. A symmetric matrix and its inverse

Define real symmetric matrices
$$
        G=V^* H V,\qquad K=i V^{-1} R V^{-t}.
$$
Here $t$ denotes transpose. Reality follows from $JHJ=-H$, $JRJ=-R$ and $\bar V=JV$. Then
$$
       \boxed{\quad GKG=K^{-1}=-i V^t R V.\quad}                    \tag{1}
$$
Indeed $HRH=-R$. On the diagonal this is the sum of all other alternating signs. Off the diagonal the alternating signs strictly between $j,k$ contribute twice their sum with opposite sign relative to the sum without the endpoints, giving zero. Substitute $V^{-t}V^*=J$ and use $JH=-HJ$ to obtain (1). In particular, $(GK)^2=I$.

For $\log T=o(D)$ and $T\to\infty$, (6) and (8) of the polygon argument, with the phases rotated by $\pi/D$, give
$$
                    \pi G_{00}\longrightarrow a .
$$
For example no square-root correction is required in this normalization. The alternating matrix is a direct feature of the critical recurrence,
$$
                     i R_{jj}=\frac{P_{m-1}(z_j)}{\sqrt{T+z_j}},       \tag{2}
$$
using the branch positive on the positive axis. Indeed the two sides have the same square, and the sign follows by following the target from large negative real values. No root passes through $-T$, since $P_{m-1}(-T)\ne0$, and $|z_j|<T$ by the escape estimate for $T\ge64$.

Write $e(z)=(1,z,\ldots,z^{D-1})^t$. The polynomial kernel in (1) is
$$
 \begin{aligned}
   \mathcal K(z,v)=e(z)^tK e(v)
     &=\frac{Q(z)Q(v)}{T^2}\frac{S(z)-S(v)}{v-z},\\
   S(z)&=\sum_j\frac{iR_{jj}}{z-z_j}.
 \end{aligned}                                                       \tag{3}
$$
This follows by Lagrange interpolation since $(e(z)^tV^{-1})_j=Q(z)/(T(z-z_j))$. In particular $K$ is a divided difference with a numerator specified by the ordering of the two groups of roots.

## 2. The fixed-degree expansion

For this section hold $D$ fixed and send $T$ to infinity. Let $\psi$ be the inverse germ of $P^{1/D}$, $Y(w)=w\psi'(w)$ and define $F_r$ from this same coordinate, with $f_r=F'_r/r$. Then
$$
   \frac1{\psi(w)-z}=\sum_{r\ge1} f_r(z) w^{-r},
   \qquad w_j=T^{1/D}e^{(2j+1)\pi i/D},\qquad
   \lambda_j=-Y(w_j)/D .
$$
Since $w_j^n=\sqrt T i R_{jj}$,
$$
    \sqrt T S(z)=-D\sum_{a\ge0}(-T)^{-a} f_{n+aD}(z).
$$
It follows that
$$
         \sqrt T\,\mathcal K(z,v)
           =2\frac{P_{m-1}'(z)-P_{m-1}'(v)}{z-v}
                           +O_D(T^{-1})                              \tag{4}
$$
coefficientwise. Here $F_n=P_{m-1}$ by $P=P_{m-1}^2+z$. For $b\ge0$, the coefficient of $T^{-b}$ has monomials $z^{i-1}v^{j-1}$ only when $i+j\le n+bD$. On the top line its coefficient is
$$
    D(-1)^b\left(1-\mathbf1_{\{i>D\}}-\mathbf1_{\{j>D\}}
                                    +\mathbf1_{\{i>D,\ j>D\}}\right)
$$
for positive $i,j$ on that line. This follows from the leading term of each $f_r$ and the two factors from $Q/T$. In particular the only possible top lines are $i+j=n$ and $i+j=3n$.

In fact the basis $f_i(z)f_j(v)$ makes (4) exactly antidiagonal. Use
$$
           \frac{f_r(z)-f_r(v)}{z-v}
                       =\sum_{i+j=r,\ i,j\ge1} f_i(z) f_j(v)
$$
by multiplying the two generating functions. Then
$$
 \sqrt T\,\mathcal K(z,v)=
   D(1+P(z)/T)(1+P(v)/T)\sum_{b\ge0}
                  (-T)^{-b}\!\!\sum_{i+j=n+bD}f_i(z)f_j(v).          \tag{5}
$$
As a series at infinity the identity is coefficientwise in $T^{-1}$. After cancellation all rows have $i,j\le D$. If $N_{b,ij}$ denotes the coefficient in (5) with factors $T^{-b}f_i(z)f_j(v)$ then
$$
 \begin{aligned}
 N_{0,ij}&=D\mathbf1_{\{i+j=n\}},\\
 N_{1,ij}&=-D\mathbf1_{\{i+j=3n\}}
             -D\left(
                \mathbf1_{\{j<n\}}(D-i)\beta_{n-j,D-i}
               +\mathbf1_{\{i<n\}}(D-j)\beta_{n-i,D-j}\right)
                 \qquad(1\le i,j<D),                              \tag{6}
 \end{aligned}
$$
where terms with indices out of range are taken as zero. Define the symmetric coefficients by $F_i(\psi(w))=w^i+i\sum_{k>0}\beta_{ik}w^{-k}$, so $\beta_{i1}=[w^{-i}]\psi(w)$. Symmetry follows by expanding $\log((\psi(w)-\psi(t))/(w-t))$ near infinity in the two negative powers. Indeed
$$
 Y f_i(\psi)=w^i-\sum_{k>0}k\beta_{ik}w^{-k},
 \qquad
 P f_i=f_{D+i}-\sum_{k=1}^{D-1}k\beta_{ik} f_{D-k}.
$$
The second identity follows by matching the positive powers after multiplying the first by $P(\psi)=w^D$. This proves (6).

The right side of (1) is particularly simple at the first entry.
$$
  \sqrt T (K^{-1})_{00}
     =-\frac1{D^2}\sum_j w_j^nY(w_j)^2
     =-\frac1D[w^{-n}]Y(w)^2+O_D(T^{-1}).                          \tag{7}
$$
Here $n+2<D$. Also $Y$ agrees with the actual exterior $w\Psi'$ through degree $-n-1$ since $P(\Psi(w))=w^D+O(w^{1-D})$. Thus the right side at constant order uses the very same terms that occur in the rational [dyadic square sums](DyadicSquares.md).

## 3. Both antidiagonals survive

Project $H$ onto the complement of constants on both sides, obtaining $H_c$. Its eigenvalues on the Fourier vectors $(\exp(2\pi i jr/D))_j$ are $c_r=\cot(\pi r/D)$ for $1\le r<D$ and $c_0=0$, by taking the geometric sum. It satisfies
$$
              H_c R H_c=-R+R(\Pi_0+\Pi_n)
$$
where $\Pi_r$ projects onto the indicated Fourier mode. Indeed $c_r c_{r+n}=-1$ away from those two modes. Consequently for $G_c=V^*H_cV$,
$$
            (G_c K G_c)_{00}=(K^{-1})_{00}.                         \tag{8}
$$
In the proof of (1) the correction pairs the zero and alternating modes, and $\sum\lambda_j=0$ by partial fractions.

Evaluate $G_c$ in the real polynomial basis $f_i$, $1\le i\le D$, and use its first row
$$
   M_i=\lambda^*H_c\big(\lambda_j f_i(z_j)\big)_j .
$$
Here $M_D=0$ since $f_D=P'/D$. Set $L=T^{1/D}$, $u_a=[w^a]Y(w)$ and $v_{ib}=[w^b]Y(w)f_i(\psi(w))$. Then
$$
      M_i=\frac1D\sum_{\substack{a\le1,\ b\le i\\a\equiv b\bmod D}}
          c_{a\bmod D}(-1)^{(b-a)/D}u_a v_{ib} L^{a+b}.              \tag{9}
$$
This follows from $\lambda_j=-Y(w_j)/D$ and the eigenvalue relation. In particular for $1\le i<D$ the entire positive part at infinity is
$$
          \mathbf1_{\{i=1\}}\frac{c_1}{D}L^2
           -\mathbf1_{\{i>n\}}\frac{c_i u_{i-D}}{D}L^{2i-D}.          \tag{10}
$$
There is no constant, and
$$
       [L^{-2}]M_{n-1}=
             \frac1D(c_1u_{-1}\beta_{n-1,1}-c_{n-1}u_{-n-1}).
$$
Indeed in this last expression the two pairs $(a,b)$ are $(-1,-1)$ and $(-n-1,n-1)$. All these calculations use the actual degree $D$ inverse.

Take the constant coefficient in $L$ on the left of (8) after multiplication by $\sqrt T$, namely in
$$
                \sum_{b\ge0}\sum_{i,j<D}
                     L^{-bD}\,N_{b,ij}\,M_i M_j.
$$
Only $b=0,1$ can contribute by (10). For $b=0$ just the two pairs $(1,n-1),(n-1,1)$ give
$$
      \frac2D\left(c_1^2u_{-1}\beta_{n-1,1}-u_{-n-1}\right),         \tag{11}
$$
since $c_1 c_{n-1}=1$. For $b=1$, one needs either the pairs $(1,D-1),(D-1,1)$ or $i+j=3n$, both indices above $n$. The first two give
$$
              -\frac2D c_1^2 u_{-1}\beta_{n-1,1},
$$
and the others give
$$
             -\frac1D\sum_{k=1}^{n-1} u_{-k}u_{k-n}
$$
by taking $k=D-i$ and using $c_{D-k}c_{D-n+k}=1$.

The last two expressions and (11) add to exactly the first term in (7), with the coefficient of **every** product reproduced separately. Thus inserting (8) into the dyadic angular square sum at this order gives that same sum, with its original normalization. In particular it would be incorrect to discard $N_1/T$ before extracting the constant. The calculation holds at fixed $D$. No estimate uniform in a growing $D$ is inferred from this extraction.

The [exact checker](check_ordered_residues.py) tests (1) and (8) on rational conjugate pairs, the real-target convolution rule on symmetric vectors, and the two orders of (5)–(11) using the critical iterates through degree $32$. The last check forms the kernels in monomials, changes basis, and carries out the contraction in an exact cyclotomic field. It does not estimate the area.
