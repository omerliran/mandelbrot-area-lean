# Two coefficients and an exponential limit

Informal mathematics for review, December 28. We use only integer polynomial operations in the finite input. There is no maximization, matching, check of root signs or request to integrate a polynomial. The degree of the coefficient is explicit. The result has a useful feature for attempts at summation. The normalized slice of a polynomial tends to a single exponential on the **entire** finite $t$ plane.

Let $P=P_m$, $P_0(z)=z$, $P_{j+1}(z)=P_j(z)^2+z$, $D=2^m$, $T=D^3$, $N=D^2$, $a=|M|/\pi$, $dm=dA/\pi$. Take
$$
 K=mD^2,\qquad B=2N+1,\qquad q=N-D.
$$
Set $C_0(X)=2$, $C_1(X)=X$, $C_{j+1}(X)=X C_j(X)-9 C_{j-1}(X)$, so that
$$
      C_j(6\cos\theta)=2\cdot3^j\cos(j\theta).
$$
We take $m\ge1$, so $K$ is even. Make the polynomial
$$
    V(u,z,w)= 2u^B C_K(z+w)
           +(u^{B-1}+u^{B+1}) C_K((z-w)/i).
$$
It has integer coefficients by evenness.

Use the finite rank $N$ free algebra
$$
 R=\mathbb Z[t,u][z,w]/(P(z)-T,P(w)-T).
$$
Take the determinant of multiplication in that algebra and just one coefficient in $u$,
$$
 \boxed{\displaystyle
      L_m(t)=[u^{Bq}]\det_R\!\big(P'(z)(1+ V(u,z,w))+t T w\big).
 }                                                                  \tag{1}
$$
Here $\det_R$ is over the coefficient ring $\mathbb Z[t,u]$, on the basis $z^i w^j$, $0\le i,j<D$. In particular doubling in $C_j$ can take place modulo the two monic relations. We have $\deg_t L_m\le D$.

For large $m$, $L_m(0)>0$, and
$$
 \boxed{\displaystyle
      \frac{L_m(t)}{L_m(0)}\longrightarrow \exp(t a)
            \qquad\text{locally uniformly for } t\in\mathbb C .}    \tag{2}
$$
In particular, the ratio of **two integer coefficients** satisfies
$$
 \boxed{\displaystyle
     \frac{[t]L_m(t)}{L_m(0)}
                =m\{|P|\le T\}+O(D^{-2})\ \longrightarrow\ a .}     \tag{3}
$$
The estimate compares two quantities at the same finite depth. We do not obtain a rate for removing the exterior collar of $M$. At each fixed $j$ the corresponding ratio tends to $a^j/j!$. A finite evaluation of the first ratio in the limit would suffice for all of them. The argument does not provide such an evaluation.

## 1. The scale needed to separate roots

Write $X=\{x:P(x)=T\}$. All $D$ roots are simple by the critical value bound in [Shear §1](Shear.md), and for large $D$ all have modulus at most three. Set
$$
           v(x)=T/P'(x).
$$
Then
$$
   \max_{x\in X}|v(x)|=O(1/\log D),\qquad
   \sum_{x\in X}|v(x)|^2=o(1),\qquad
   \min_{x\ne y\in X}|x-y|\ \ge c\log D/D^2 .                      \tag{4}
$$
For the first estimate use the same strip as in Shear. For the second, take the disjoint inverse branches on $|P-T|<T/2$ over the target disk. The sum of their areas in $dm$ is at least $\frac14\sum |v(x)|^2$ by the mean value inequality on the parameterizations over that disk. All are contained in $T/2<|P|<2T$, in a bounded region with indicator tending pointwise to zero.

For the third estimate let $\psi$ be the normalized exterior map from $|w|>1$ to $|P|>2$. It has leading coefficient $2^{1/D}$ and $P(\psi(w))=2w^D$. At $|w|=r=(T/2)^{1/D}$ one has $|\psi'(w)|\ge c(r-1)$. Indeed apply the lower Koebe derivative bound on the disk to $1/\psi(1/z)$, using that $\{|P|\le2\}$ contains the disk of radius $1/4$. The input points on $|w|=r$ are equally spaced and their disks of radius $1/D$ are disjoint and contained in the exterior. The quarter theorem gives disjoint image disks of radii at least $c(r-1)/D$, proving (4).

In this normalization one more estimate is
$$
       \sum_{x\in X}\bar x\,v(x)=m\{|P|\le T\}+O(D/T).
                                                                        \tag{5}
$$
To check it use $\gamma(t)$ of [Shear](Shear.md), so $\gamma'(t)=iTe^{it}/P'(\gamma(t))$. The periodic sum with summand $\bar\gamma(t)\gamma'(t)/i$ over $t=\theta+2\pi j$, $0\le j<D$, has mean $m\{|P|\le T\}$ by Green's formula. Shifting each nonconstant Fourier integral in the strip by $\log(T/3)-1$ as in Shear (4) gives a total error $O(D/T)$ at angle zero.

## 2. Two linear forms in the two roots

In the product over $z,w\in X$ call a pair matched if $w=\bar z$. These $D$ pairs enter only in the proof. Write $I$ for the other $q$ pairs. Put
$$
     f_{zw}(s)=3^{-K}\big(C_K(z+w)+\cos(s) C_K((z-w)/i)\big)
                 =b_{zw}+d_{zw}\cos(s).
$$
On a matched pair, both arguments of $C_K$ belong to $[-6,6]$ and $|f_{zw}(s)|\le4$ for real $s$. On every pair in $I$,
$$
      \max(|b_{zw}|,|d_{zw}|)\ge\exp(c(\log D)^2).                  \tag{6}
$$
Indeed the imaginary parts of the two arguments, up to sign and order, are the two coordinates of $z-\bar w$. One has modulus at least $c\log D/D^2$ by (4). For that argument $X_0$ write $X_0=3(\xi+\xi^{-1})$, $|\xi|=e^\ell\ge1$.

Then $|\Im X_0|\le6\sinh\ell$ and $3^{-K}C_K(X_0)=\xi^K+\xi^{-K}$. This proves (6) by $K=mD^2$.

The product
$$
         W(s)=\prod_{(z,w)\in I} f_{zw}(s)
$$
is nonnegative for real $s$ and is not identically zero. This follows by pairing $(z,w)$ with $(\bar w,\bar z)$ in $I$. We need this precise noncancellation property because the coefficient in (1) will contain the mean of $W$.

Here is a uniform estimate for removing factors. Use normalized circle measure. For any trigonometric polynomial $g$ of degree at most $N$ and $f=b+d\cos s$ with $J=\max(|b|,|d|)>0$,
$$
      \|g\|_1\le \frac{C(N+1)^2}{J}\|f g\|_1.                     \tag{7}
$$
If $|d|\le J/2$ this follows pointwise. Otherwise $|f|<\epsilon J$ confines $\cos s$ to an interval of length at most $4\epsilon$. Its measure is at most $C\sqrt\epsilon$. Use $\|g\|_\infty\le(2N+1)\|g\|_1$ by Fourier inversion, and take $\epsilon=c_0/(N+1)^2$ small enough that the indicated set carries at most half the $L^1$ integral.

## 3. Extracting just one coefficient

Over $\mathbb C$ the determinant is the product of its values at $X^2$. Take out
$$
        C=(2\cdot 3^K)^q \left(\prod_{x\in X}P'(x)\right)^D>0 .
$$
Indeed the inner product here is a nonzero real number, and $D$ is even. In choosing $j$ factors $V$, the available degrees in $u$ range from $Bj-j$ to $Bj+j$. Thus only $j=q$ contributes in (1), giving also the bound on $\deg_t L_m$. The remaining constant term after removing $u^{Bq}$ is an angular mean. With $\rho_{zw}=w v(z)$ we have the exact identity
$$
   \frac{L_m(t)}C =
     \sum_{\substack{S\subset X^2\\ |S|=q}}
        \left\langle \prod_{(z,w)\in S} f_{zw}\right\rangle
                           \prod_{(z,w)\notin S}(1+t\rho_{zw}).      \tag{8}
$$
The term $S=I$ is
$$
        \langle W\rangle\,E(t),\qquad
        E(t)=\prod_{x\in X}(1+t\bar x v(x)).
$$
Fix $R>0$. For $|t|\le R$ and sufficiently large $D$ all factors $1+t\rho_{zw}$ have modulus between $1/2$ and $2$ by (4). For $S$ obtained by replacing $k$ members of $I$ with $k$ matched pairs, the absolute value of the mean in (8) is at most
$$
        \langle W\rangle\left(4 C_1 (N+1)^2 e^{-c(\log D)^2}\right)^k.
$$

Start with $\|W\|_1=\langle W\rangle$, remove the $k$ factors one at a time using (6) and (7), then insert the $k$ bounded factors. The remaining product in (8) has modulus at most $4^k |E(t)|$. Since at most $N^{2k}$ sets have this $k$, summation gives, uniformly on the disk,
$$
           \frac{L_m(t)}{C\langle W\rangle E(t)}
                          =1+O_R(e^{-c'(\log D)^2}).                \tag{9}
$$
In particular $L_m(0)>0$ eventually. The product $E(t)$ is nonzero there and
$$
       \log E(t)=t\sum_{x\in X}\bar x v(x)
                         +O_R\left(\sum_{x\in X}|v(x)|^2\right)
$$
with the branch continued from zero. Equations (4) and (5) now prove (2). For (3), use Cauchy's derivative estimate in (9) at zero and $E'(0)=\sum\bar x v(x)$ exactly.

There are two very different error estimates. The error from selecting $I$ by one coefficient is smaller than every power of $1/D$. The finite orbit error in (5) is $O(D^{-2})$. Neither estimates the difference between the finite sublevel area and $a$.

## 4. The other end of the coefficient list

The top coefficient has an elementary asymptotic even though the first coefficient still needs evaluation.
$$
  \boxed{\displaystyle
     \frac{[t^D]L_m(t)}{L_m(0)}
       =\frac{T^2}{D^D}
          \prod_{P'(b)=0}(1-P(b)/T)^{-1}
                \left(1+O(e^{-c(\log D)^2})\right)
       = \frac{T^2}{D^D}\left(1+O(D^{-2})\right).
  }                                                                  \tag{10}
$$
For the first equality take the coefficient of $t^D$ in (8). In the term $S=I$ this gives $\langle W\rangle\prod_{x\in X}\bar x v(x)$. Every $\rho_{zw}$ has modulus at least $c\log D/D^2$ by the same Koebe estimate as in (4), since $|w|\ge1/4$ and $|v(z)|=r|\psi'|/D$. Thus the loss in the product of $\rho$'s per replacement is at most polynomial and the error argument of (9) applies unchanged with a smaller $c$. Dividing by the estimate at zero leaves the product of the $D$ matched weights.

By Vieta and the resultant in the other order,
$$
     \prod_{x\in X} \bar x=-T,\qquad
     \prod_{x\in X} P'(x)=D^D\prod_{P'(b)=0}(P(b)-T)
$$
with multiplicities. This gives the stated sign and normalization. For the final estimate there are $D-1$ critical values counted this way and all have modulus at most two.

The product calculation loses the correspondence between the roots in the two factors. That correspondence matters for the first moment. For example, the same top asymptotic holds in the model $P(z)=z^D$, but the normalized linear coefficient in that model tends to one. Indeed the same argument applies to the disks and each matched weight is $T^{2/D}/D$. The full products are thus inadequate to extrapolate the first coefficient.

The [exact checks](check_two_coefficients.py) compute the complete polynomials $L_m(t)$ for $m=1,2$ in two ways. They use iterated resultants for (1) and independent interpolation of determinants of tensor multiplication matrices for (8), with the exact moments of $2\cos s$. This checks the coefficient rule at finite size. It does not test the asymptotic estimate.
