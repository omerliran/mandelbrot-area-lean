# A two-root difference with no cancellations in the count

Informal proof, December 27. Let $P_0(z)=z$, $P_{m+1}=P_m^2+z$, $P=P_m$, $D=2^m$, $dm=dA/\pi$ and $a=m(M)$. In the [shifted root comparison](CollisionDeterminant.md), the two targets are $D,D^2$. Here we take any $D\le R\le D^2$ and a single polynomial
$$
    L=16,\qquad d=LD+1,\qquad
    p(z)=p_R(z)=R^{-L}\int_0^z P(u)^L\,du .
$$
Count **distinct** complex solutions of
$$
                z-\overline{p(z)}=c.                                 \tag{1}
$$
The following assertions hold for all sufficiently large $m$, uniformly in $R$ in that range.

1. The image $\Gamma$ of $|P|=R$ under $h(z)=z-\overline{p(z)}$ is a simple closed curve with exactly $d+1$ ordinary cusps. Its interior $U$ contains $M$.
2. Equation (1) has exactly $d+2$ solutions on $U$ and exactly $d$ in the exterior of $\Gamma$. Hence the excess over $d$ is never negative off the curve.
3. With $K_R=\{|P|\le R\}$ the following are formulas for the same number.
$$
 \begin{aligned}
    B_m(R)&=m(U)
      =\frac12\int_{\mathbb C}\big(\#h^{-1}(c)-d\big)\,dm(c)\\
      &=\int_{K_R}(1-|P/R|^{2L})\,dm\\
      &=L\sum_{P(z)=R} z\,\overline{p(z)}+O(D^{-1/4}).
 \end{aligned}                                                       \tag{2}
$$
The last sum uses just the original $D$ roots at a **single real target**. For rational $R$ the region $U$ also agrees up to a null set with the negative set of one explicitly given rational polynomial in two real variables.
4. $B_m(R)>a$ and $B_m(R)\to a$. Thus, writing $J(Q)$ for the sum of squared root moduli including multiplicity,
$$
  \lim_m\frac{J(P-D^2)-J(P-D)}{2\log D}
    =\lim_m B_m(R)
    =\lim_m 16\sum_{P(z)=R}z\,\overline{p_R(z)} .
$$

The point of the power $L$ is to keep the two targets unchanged while controlling a polynomial primitive on the entire inner region. We give the estimates, since the usual local Jacobian test alone would allow additional pairs of roots. The common limit has not been evaluated in closed form.

## 1. The primitive and the inverse coordinate

The compact set $K_2$ is connected. Indeed it contains the connected set $M$ and every zero of $P$ lies in $M$. Each component of the open sublevel $|P|<2$ contains a zero by the minimum principle, and the closed sublevel is its closure. The same argument applies at every higher level. Consequently $K_r$ for $r>2$ is bounded by a single regular analytic Jordan curve. Here are details of the exterior coordinate used below. The complement of $K_2$ on the sphere is connected by the maximum principle and simply connected by connectedness of $K_2$. Mapping it to the exterior unit disk, the proper degree $D$ map $P/2$ becomes a power map since infinity is its only pole. With positive leading coefficient in the inverse coordinate,
$$
            P(F(w))=2w^D,\qquad F(w)=2^{1/D}w+O(1),\quad |w|>1 .
$$
All the sets $K_r$ for $r\le D^5$ lie in $|z|\le 4$ for large $D$, by orbit growth.

The crude estimate for the primitive at $r>2$, $r\le D^5$, is
$$
                  \sup_{K_r}|p_r|\le C D .                           \tag{3}
$$
On its boundary $|p_r'|=1$. The length of the boundary is at most $32D$, since each vertical or horizontal line meets it at most $2D$ times by the polynomial equation, and length is bounded by the sum of both coordinate variations. The bound on oscillation extends inside by the maximum principle applied to differences with a boundary value. Use $p_r(0)=0$.

Suppose $D^{1/4}\le r=|P(z)|\le D^3$. For $P(z)=r e^{i\theta}$ take the branch
$$
          f(v)=F\!\left(\exp((\log(r/2)+i\theta+v)/D)\right),
             \qquad f(0)=z,
$$
choosing the lift of $\theta$ accordingly. It is univalent for $|v|<\rho=(2/3)\log(r/2)$, with image in $|z|\le4$. We have
$$
     cD^{-2}\le |f'(0)|\le C/\log D,\qquad
        \operatorname{dist}(z,K_2)\ge\rho |f'(0)|/4.               \tag{4}
$$
For the lower bound, for any $x\in K_2$ apply the growth theorem on the disk to $2^{1/D}/(F(1/w)-x)$. This gives distance at least $2^{1/D}(1-|w|)^2/|w|$ at $w=\exp(-(\log(r/2)+i\theta)/D)$. On the disk of radius $\operatorname{dist}(z,K_2)$ about $z$, take a branch of $\log F^{-1}$, which has positive real part. Its real part at the center is $\log(r/2)/D$. The derivative estimate into the right half-plane gives $1/|f'(0)|\le 2\log(r/2)/\operatorname{dist}(z,K_2)$. This proves the lower bound. The two other bounds follow from Cauchy and Koebe.

Integrating radially gives, uniformly on this range,
$$
       p_r(z)=e^{iL\theta}\left(\frac{f'(0)}L+
                   O\left(\frac{|f'(0)|}{\log D}\right)\right)
                              +O(D r^{-L/2}).                        \tag{5}
$$
Indeed start the integral at $v=-(\log r)/2$, where $|P|=\sqrt r$, and use (3) rescaled to bound the starting value. The remaining integral is $e^{iL\theta}\int e^{Lv}f'(v)\,dv$ up to zero. On that segment $|f'(v)-f'(0)|\le C|v||f'(0)|/\log D$ by distortion on the disk of radius $\rho$ (the ratio of the segment length to the radius tends to $3/4$). This proves (5).

## 2. No additional pairs

For distinct $z,w$ in $K_R$ we prove the strict inequality
$$
                      |p(z)-p(w)|<|z-w| .                            \tag{6}
$$
Suppose it fails and choose $z$ with the larger $|p|$. Then $|z-w|\le2|p(z)|$. If $r=|P(z)|\le\sqrt D$, we have $|p(z)|\le CD^{-7}$ by (3) at $\sqrt D$. The segment cannot reach the level $|P|=D^{3/4}$, since by (4) and Koebe on $|v|<1$ at any such level point there is a disk of radius $cD^{-2}$ about it where $|P|\ge D^{3/4}/e$. This disk would contain $z$. Thus $|p'|<1$ on the segment, a contradiction.

Otherwise (4) and (5) at $r$, with $p=(r/R)^L p_r$, give
$$
            2|p(z)|\le(2/L+o(1))|f'(0)|<|f'(0)|/4.
$$
Here $D r^{-L/2}\le D^{-3}$. By Koebe on $|v|<1$ we have $w=f(v)$ with $0<|v|<1$. Along $0\le s\le1$ put
$$
       E(s)=(P(z)/R)^L e^{Lsv},\qquad V(s)=f'(sv)/f'(0).
$$
Both endpoints have $|E|\le1$ and hence so does the whole segment. Write brackets for the average on $[0,1]$. We have
$$
      |\langle E\rangle|\le1-c_L |v|^2,\quad
      \sup_s|E(s)-E(0)|\le L|v|,\quad
      \sup_s|V(s)-1|\le C|v|/\log D .                               \tag{7}
$$
To verify the first inequality replace the initial modulus by its maximal possible value $e^{-L\max(0,\Re v)}$. When $|\Re v|\ge |v|/2$ the average modulus loses at least $c_L|v|$ by integrating over the half farthest from the larger endpoint. Otherwise $|\Im v|\ge |v|/2$ and the mean square fluctuation is at least $c_L |v|^2$. Indeed it is half the double integral of $|E(s)-E(t)|^2$ and one can use the subregion $1/(4L)<s-t<1/(2L)$. On it the moduli at maximal initial value are bounded below by $e^{-L}$ and the angle difference has modulus between $|\Im v|/4$ and $1/2$. This proves the first bound, and differentiation and distortion give the others.

Now
$$
  \frac{p(w)-p(z)}{w-z}
       =\frac{\langle EV\rangle}{\langle V\rangle}
       =\langle E\rangle+O_L(|v|^2/\log D)
$$
by subtracting the two means in the covariance. This contradicts the supposed failure and proves (6). This estimate does not require the straight segment between $z,w$ to stay in $K_R$.

## 3. Geometry of the image and the count

It follows that $h$ is injective on $K_R$. Its Jacobian is $1-|p'|^2$, positive on the interior. Thus the image is the closure of the Jordan domain $U$, with boundary $\Gamma$. By (4) and (5), on $|P|=R$ the displacement has modulus less than $\operatorname{dist}(z,K_2)$. The straight homotopy of the boundary misses $K_2$, proving $K_2\subset U$ by the winding number. Moreover the displacement there is $O(1/\log D)$.

Parameterize the positively oriented boundary by $P(z(\theta))=R e^{i\theta}$ for a full interval of length $2\pi D$. Put $\psi=\arg z'(\theta)$ continuously along it. Then
$$
     \frac{d}{d\theta} h(z(\theta))
       =2i e^{-iL\theta/2}|z'(\theta)|\sin(\psi+L\theta/2).
$$
By distortion in (4), $|\psi'|=O(1/\log D)$. The total change in $\psi$ is $2\pi$, also seen from the exterior coordinate $F$ since $F'$ has winding zero. Hence the sine has exactly $LD+2=d+1$ simple zeros on the parameter circle. At each zero the curve has nonzero second derivative and the third derivative has a nonzero transverse component since the direction $i e^{-iL\theta/2}$ rotates at nonzero speed. These are ordinary cusps.

Off $\Gamma$ all solutions of (1) are regular and form a finite set by properness. Exactly one has positive Jacobian for $c\in U$ and none for $c$ in the exterior. The sum of the local signs is $-d$ by the leading term on a large circle. This proves the count. Even on the boundary there are at most $d^2$ solutions by applying the antiholomorphic map twice. Change of variables gives the first two equalities in (2). The strict lower bound follows since $M\subset K_2\subset U$ with $K_2$ compact. The sets $K_R$ contain $M$ and shrink into any neighborhood of it, by escape growth. Thus $a<B_m(R)\le m(K_R)\to a$.

## 4. The polynomial sign

For rational $R$ the coefficients of $p$ are real rational. Define
$$
   H_c(z)=p(p(z)+\bar c)+c-z,\qquad
   \mathcal D(c)=(-1)^d\prod_{H_c(z)=0}
                    (1-p'(p(z)+\bar c)p'(z)) .
$$
Take the product with multiplicity. This is a polynomial in $\Re c,\Im c$ by symmetry in the roots and the constant leading coefficient. To see the reality and the sign, use $g(z)=c+\overline{p(z)}$, so $H_c(z)=g^2(z)-z$. If the product is nonzero all roots are simple and $g$ acts on them as an involution. A two-element orbit contributes the absolute square of a nonzero number. A fixed point contributes $1-|p'(z)|^2$, the local Jacobian in (1). Thus outside the zero set the product including $(-1)^d$ is negative precisely on $U$.

It is nonzero for sufficiently large $|c|$ at each fixed $m,R$. Indeed a vanishing factor would force one of $z,g(z)$ to belong to $K_R$ since the product of the two derivative moduli is one. Call that point $w$. Then $g(w)=c+O_{m,R}(1)$, so $g^2(w)$ grows in modulus like a positive multiple of $|c|^d$, impossible. Therefore $\mathcal D$ has real coefficients, which are rational since they are in $\mathbb Q(i)$, and its zero set is null. This argument allows additional zeros from nonfixed pairs without assigning them an area.

## 5. From the curve to the roots at one angle

On $|P|=R$ one has $d\bar h=-p'\,dh$ since $|p'|=1$. Using the positive orientation of §3 gives
$$
 \begin{aligned}
  2\pi i\,B_m(R)
       &=\oint\bar h\,dh
         =\oint hp'\,dh
         =-\tfrac12\oint h^2\,d(p')
         =\oint z\overline p\,d(p').
 \end{aligned}
$$
The omitted term in $z^2$ is holomorphic and the one in $\overline p^{\,2}$ integrates by parts to $-2\oint\overline p\,d\bar z=0$. Thus $B_m(R)$ is the mean over $0\le\theta\le2\pi$ of
$$
           S(\theta)=L e^{iL\theta}\sum_{P(z)=R e^{i\theta}}
                                      z\,\overline{p(z)}.            \tag{8}
$$
We show the difference between $S(0)$ and its mean is $O(D^{-1/4})$.

In the strip $|\Im\theta|\le (3/4)\log D$ each inverse branch $z_j(\theta)$ is holomorphic on a neighborhood, since the effective radius is at least $D^{1/4}$. Extend (8) by using
$$
          z_j(\theta)\ \overline{p(z_j(\bar\theta))}
$$
for each summand. The result is holomorphic and periodic because a shift by $2\pi$ moves both lists by the same permutation. All points in both lists are bounded. For the second list put $r=R e^{\Im\theta}$, so $D^{1/4}\le r\le D^3$. The modulus of $e^{iL\theta}$ absorbs the scale factor $(r/R)^L$ in $p=(r/R)^L p_r$. Thus by (5) the strip bound is
$$
                    |S(\theta)|\le C\sum_j |f_j'(0)|+C D^2 r^{-8}
                                     \le C'\sqrt D .
$$
Indeed the $D$ inverse disks $f_j(|v|<1)$ over that target are disjoint since the exponential is injective on the unit disk. They stay in a bounded disk, so $\sum_j|f_j'(0)|^2\le C$ by Koebe. Shifting the Fourier integrals to the two edges gives the bound $C\sqrt D\,D^{-3|k|/4}$ on each coefficient of nonzero order $k$. Summing proves (2).

The count and the sign remove the need to select the conjugate pairing of roots in the last sum if one is willing to calculate a planar area instead. They do not supply that area by finite operations. In particular the sign of the fixed point product depends on the parameter, even though every two-element orbit gives a positive contribution.
