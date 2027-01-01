# The frequencies that survive a moving Laplace transform

Informal mathematics, 1 January 2027. In the signed moment of [OrbitSeam](OrbitSeam.md) the positive and negative frequencies have different limits. At exponentially growing centers one can compute their distributions separately, including the contribution of each fixed residue class. This identifies the exact cancellation in the signed moment.

Use $dm=dA/\pi$, $a=m(M)$, $\Psi(w)=w-1/2+\sum_{j\ge1} b_j w^{-j}$, and
$$
 \begin{aligned}
       \tau(v)&=-\Psi(-e^v)=\sum_{\ell\le1}\xi_\ell e^{\ell v},\\
       S(v)&=e^{2v}-\sum_{j\ge1}j b_j^2 e^{-2jv},\qquad S(0)=a .
 \end{aligned}
$$
Here $\xi_1=1,\ \xi_0=1/2,\ \xi_{-j}=(-1)^{j+1}b_j$. The function $S(v)$ is the normalized area enclosed by the exterior level of height $v$. For $v>0$,
$$
                   \frac12 S'(v)=\sum_{\ell\le1}
                                      \ell^2 \xi_\ell^2 e^{2\ell v}.
$$

Fix $t>0$. For the degree $d=2^n$ and leftmost critical value $y_*$ of $Y_n$ take
$$
      R=e^{dt},\qquad B=R+y_*,\qquad
      A_{n,t}(s)=A(s)\ \text{of OrbitSeam at this center}.
$$
For positive integers $k$, put $q_k=(\log k)/d$. As finite measures on $[0,\infty)$ we have weak convergence
$$
 \boxed{\begin{aligned}
   \sum_{k\ge1} k A_{n,t}(k)^2\delta_{q_k}
       &\ \longrightarrow\
         e^{2t}\delta_0+\mathbf1_{(0,t)}(q)\,\tau'(t-q)^2\,dq,\\
   \sum_{k\ge1} k A_{n,t}(-k)^2\delta_{q_k}
       &\ \longrightarrow\
         (e^{2t}-S(t))\delta_0+
                 \mathbf1_{(0,t)}(q)\,\frac{S'(t-q)}2\,dq .
 \end{aligned}}                                                       \tag{1}
$$
In particular the continuum part of the signed difference keeps exactly the **off-diagonal** products between distinct Laurent orders. Integrating the difference gives
$$
   \boxed{\displaystyle
        \lim_n\int_{\mathbb R} s A_{n,t}(s)^2ds
                 =\frac{S(t)+a}2+\int_0^t\tau'(v)^2dv .}              \tag{2}
$$
The integral of $\tau'^2$ is the contribution of the single inverse branch. We first prove the two total mass limits without locating the frequencies, then recover all of both measures by identifying coefficients. A mixed version is in §4.

## 1. Area of the full preimage

Let $K=\{z:|Y_n(z)-B|<R\}$. On $-M$ with $|z|<2$, eventually $z\in K$ by the same strict escape bound as for fixed $B$. Off $-M$, set $z=-\Psi(-e^{v+i\theta})$, $v>0$. On compact annuli,
$$
                 Y_n(z)=e^{d(v+i\theta)}(1+o(1))
$$
uniformly, by the escape product from $P_n$ onwards.
For $v>t$ the points are eventually outside. For $0<v<t$ the test is
$$
        \frac{\Re Y_n(z)}{|Y_n(z)|}>
                 \frac{|Y_n(z)|}{2B}+\frac{B^2-R^2}{2B|Y_n(z)|},
$$
with right side tending uniformly in angle to zero at fixed $v$. Hence the difference from $\mathbf1_{\{\cos(d\theta)>0\}}$ tends to zero in angular $L^1$. The latter indicators give half the integral against any continuous angular weight, by subdividing the circle into equal periods. Apply this to the Jacobian of the exterior chart and use dominated convergence in $v$, with the angular integral of the full Jacobian as majorant. All $K$ stay in a common large disk by the escape inequality. Thus
$$
                         m(K)\longrightarrow a+\frac{S(t)-a}2 .      \tag{3}
$$
This calculation includes the entire bounded-orbit part, without an assumption on the area of its boundary.

## 2. Area of the one inverse branch

Recall $U(z)=V(B+R z)$ and put $M_+=m(U(\mathbb D))$. We claim
$$
                            d M_+\longrightarrow
                                       \int_0^t \tau'(v)^2dv .       \tag{4}
$$
For $|y|$ bounded, the part of the disk $|y-B|<R$ contributes $O(d^{-4})$ to $M_+$ by the uniform derivative bound in [SeamArea §1](SeamArea.md#1-scaling-the-entire-inverse-disk). For larger $|y|=e^{dv}$ with $y=e^{dv+i\theta}$ and $|\theta|<\pi$ write
$$
       V(y)=\tau_n(v+i\theta/d),\qquad
       \tau_n(u)=X_n^0(e^u),\qquad Y_n(X_n^0(w))=w^d,\quad X_n^0(w)\sim w .
$$
Use the exterior branch for $|w|>2^{1/d}$. The identity follows by continuation from the positive ray. This map converges to $-\Psi(-w)$ on compact subsets of $|w|>1$, for example by (7) of OrbitSeam at $B=0$, with the tail bounded by the exterior area formula at radius $2^{1/d}$.

Here is a uniform bound at the lower end. For $v>(\log2)/d$ we have
$$
                          2\le \tau_n(v)\le\tau(v),
$$
since $Y_n(x)^{1/d}$ decreases to $-\Phi(-x)$ for $x>2$. The [tip estimate](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches) gives $\tau(v)-2=O(v^2)$. For $C/d\le v\le v_0$ with $C$ large fixed and $v_0$ small, $\tau_n$ is univalent in the disk of center $v$ and radius $v/2$. The lower distortion bound at $5v/4$ and the upper derivative bound at $v+i\theta/d$, $|\theta|\le\pi$, give
$$
            |\tau_n'(v+i\theta/d)|
                \lesssim|\tau_n'(v)|
                \lesssim \frac{\tau_n(5v/4)-\tau_n(v)}v\lesssim v.
$$
Take $C>4\pi$ so the inner points stay in a fixed fraction of the disk.

After removing $|y|\le e^C$, change variables to $v,\theta$. The integral for $d M_+$ uses
$$
           \mathbf1_{\{|e^{dv+i\theta}-B|<R\}}
                        |\tau_n'(v+i\theta/d)|^2\,dv\,d\theta/\pi .
$$
For $0<v<t$ the limiting angular interval is $|\theta|<\pi/2$, and for $v>t$ it is empty. The last estimate and compact convergence away from zero justify the limit (4).

## 3. Individual frequencies on the exponential scale

Write $x_k=[w^k]X(w)$, $v_j=[z^j]U(z)$ in the notation of OrbitSeam. For $j$ a positive integer put $q=(\log j)/d$. Uniformly when $q$ varies in a compact subinterval of $(0,t)$,
$$
 \boxed{\begin{aligned}
      (-1)^{j-1}dj\,v_j&=\tau'(t-q)+o(1),\\
      (-1)^{j-1}dj\,x_{\ell-jd}
             &=\ell\,\xi_\ell e^{\ell(t-q)}+o(1)
                    &&(\ell\le1\ \text{fixed}).
 \end{aligned}}                                                       \tag{5}
$$
To prove it use $\xi_k^{(n)}=[w^k]X_n^0(w)$, which stabilizes at $\xi_k$ for each fixed $k\le1$. The exterior area bound gives
$$
                |\xi_{-m}^{(n)}|\le2^{(m+1)/d}/\sqrt m
                                      \qquad(m\ge1).
$$
For the two coefficient calculations substitute into $X_n^0$ near $z=0$ and $w=\infty$ respectively.
$$
 \begin{aligned}
      U(z)&=X_n^0\big(B^{1/d}(1+Rz/B)^{1/d}\big),\\
      X(w)&=X_n^0\big(e^t w(1+B/(R w^d))^{1/d}\big).
 \end{aligned}
$$
The first substitution uses $B>2$ for large $n$. The second is Laurent inversion at infinity. The two exact formulas are
$$
 \begin{aligned}
       v_j&=(R/B)^j\sum_{k\le1}
                \xi_k^{(n)} B^{k/d}\binom{k/d}j,\\
       x_{\ell-jd}&=\sum_{p=0}^j
                \xi_{\ell-pd}^{(n)} e^{(\ell-pd)t}
                       \binom{\ell/d-p}{j-p}(B/R)^{j-p}.
 \end{aligned}                                                       \tag{6}
$$
The second holds once $\ell+d>1$. The binomial product gives for fixed $k$
$$
             (-1)^{j-1}dj\binom{k/d}j
                      =k\prod_{h=1}^{j-1}(1-k/(dh))
                      =k e^{-kq}+o(1).
$$
For $k=-m<0$ and $1\le i\le j$ the corresponding bound is
$$
                di\left|\binom{-m/d}i\right|
                          \le m\exp(m(q+1/d)).
$$
The factors $(R/B)^{\pm j}$ tend uniformly to one. Thus in the first sum after multiplying by $dj$ the negative tail is bounded by a summable sequence $C\sqrt m e^{-c m}$, since $q$ stays separated from $t$.
In the second sum the $p=0$ term gives the stated limit. For $1\le p<j$ take $m=pd-\ell$ and use $j/(j-p)\le p+1$. The total after scaling is bounded by
$$
                  C\sum_{p\ge1}(p+1)\sqrt{pd-\ell}\ e^{-c(pd-\ell)}=o(1).
$$
The term $p=j$ tends to zero even after multiplication by $dj$ by the factor $e^{(\ell-jd)t}$. This proves (5).

We verify that the three types of frequencies exhaust the norms. The positive side has $A_{n,t}(1)=-e^t$ and $A_{n,t}(dj)=-v_j$, with no other nonzero samples. On the negative side $A_{n,t}(-k)=(-1)^k x_{-k}$ for $k>0$. The terms at each fixed frequency converge by (7) of OrbitSeam, giving the indicated atoms when summed. In the ranges of (5) the normalized frequencies $\log(dj)/d$ and $\log(dj-\ell)/d$ differ from $q$ by $o(1)$. The weights in the two lines of (1) for those frequencies are
$$
          \frac{\tau'(t-q)^2+o(1)}{dj},\qquad
          \frac{\ell^2\xi_\ell^2 e^{2\ell(t-q)}+o(1)}{dj},
$$
respectively. The measures with masses $1/(dj)$ at $(\log j)/d$ converge to $dq$ on the compact subintervals by the harmonic sum. Any finite collection of different fixed $\ell$ gives disjoint lists for large $d$.

By (3), (4) and the two area formulas of OrbitSeam, the whole positive mass tends to $e^{2t}+\int_0^t\tau'^2$ and the whole negative mass tends to $e^{2t}-(a+S(t))/2$. These equal exactly the sums of the displayed atoms and integrals of the densities in (1). Thus the omitted positive weights on each side have arbitrarily small total in the limit, by first choosing a sufficiently long finite list of fixed frequencies and residue classes and a sufficiently large compact subinterval of $(0,t)$. This rules out an extra atom at either endpoint, intermediate scales and escape to infinite frequency in the logarithmic variable. It proves (1) and (2).

## 4. Two moving centers

Let $t,h>0$ and $m_0=(t+h)/2,\ \delta=|t-h|/2$. With the two transforms at the same depth,
$$
 \boxed{\begin{aligned}
    \lim_n\int_{\mathbb R} s A_{n,t}(s) A_{n,h}(s)\,ds
       &=\frac{S(m_0)+S(\delta)}2\\
       &\quad+\int_0^{\min(t,h)}\tau'(t-q)\tau'(h-q)\,dq .
 \end{aligned}}                                                       \tag{7}
$$
Indeed the continuous integral equals the integer sum by polarization of the Fourier calculation, since the gap and the smoothness assumptions apply also to the sum of the two boundary functions. Use (5) for the common intervals. By Cauchy–Schwarz, removing a small squared mass on either side creates an error tending to zero with that mass, since the total squared masses with the absolute frequency weight are bounded. Thus the fixed samples give $S(m_0)$ and the positive multiples of $d$ give the displayed integral. The remaining contribution is
$$
             -\frac12\int_0^{\min(t,h)}S'(m_0-q)dq
                  =\frac12(S(\delta)-S(m_0)).
$$

This proves (7), also for $\delta=0$ by the finite total mass in (1). For unequal centers $S(\delta)$ is given by an absolutely and geometrically convergent Laurent series. Its diagonal value still requires the endpoint.

## 5. A strict inequality for the selected ray

There is a test for a possible shortcut in (2). For almost every external angle define
$$
       J(\theta)=-\frac12+\int_0^\infty
         \left(|e^{u+i\theta}\Psi'(e^{u+i\theta})|^2
                        -e^{2u}+\tfrac14\cos(2\theta)\right)du .
$$
Joint absolute integrability follows from the exterior area formula on bounded annuli and $b_1=1/8$ at infinity. Angular averaging gives
$$
       \int_0^{2\pi} J(\theta)\frac{d\theta}{2\pi}
                    =-\frac12+\frac12\sum_{j\ge1} j b_j^2=-\frac a2 .
$$
But the single negative ray in (2) has
$$
       \boxed{\displaystyle
            J(\pi)\le -\frac18-\frac78\log(7/4)<-\frac12\le-\frac a2 .} \tag{8}
$$
Thus taking $t\to\infty$ in (2) and subtracting $e^{2t}-t/4$ leaves $a/2+J(\pi)$, strictly negative. Replacing the distinguished ray by its angular mean would give zero.

Here is a proof using the [chordal density](ChordalHeat.md), called $p$ in this section. On $[-2,2]$ the three needed integrals are
$$
          \int p=\frac78,\qquad
          \int\frac{p(x)}{2+x}dx=\frac12,\qquad
          \int\frac{p(x)}{(2+x)^2}dx=\frac12 .
$$
These are the mass and the left endpoint value and derivative. More explicitly $\Psi(W)=z-1/2-\int p(x)/(z-x)\,dx$ for $z=W+1/W$, and its slope in $z$ on the left tends to $3/2$ by the quadratic tip estimate and Cauchy's derivative bound. Take monotone limits. Write $r=e^u$, $q=1/r$ and
$$
    L=\tau'(u)-2\sinh u=2\sinh u
                    \int\frac{p(x)}{(2\cosh u+x)^2}\,dx,\qquad
    \Delta=e^u-\tau'(u)=q-L .
$$
With $h=(r-1)^2/r$, the three integrals give
$$
          0\le L/q\le(r^2-1)
              \min\left(\frac12,\frac1{8h},\frac7{8h^2}\right)\le2 .
$$
For the middle bound use $(h+2+x)^2\ge4h(2+x)$. Use the bounds in the displayed order for $1<r\le2$, $2\le r\le6$ and $r\ge6$. The second is $r(r+1)/(8(r-1))$ and the third decreases from a value less than two. Thus $|\Delta|\le q$.

Let $\varphi=\arccos(x/2)$. The linear part has the identity
$$
 \begin{aligned}
        D&=\int_0^\infty e^u(\Delta-q/8)\,du\\
         &=\int p(x)\int_0^1
                 \left(1-\frac{d}{dq}\frac{q}{1+xq+q^2}\right)
                                                   \frac{dq}{q}\,dx\\
         &=\frac38+\frac12\int
                  \big(\log(2+x)+\varphi\cot\varphi\big)p(x)\,dx .
 \end{aligned}
$$
At zero the expression in parentheses in the middle line is uniformly $O(q)$. Near one the derivative term is nonnegative and its integral in $x$ against $p$ is $L/q\le2$. Thus Fubini applies. Integrating by parts gives a boundary term $1-1/(2+x)$ and the integral of $(x+q)/(1+xq+q^2)$, using $\int_0^1dq/(1+xq+q^2)=\varphi/(2\sin\varphi)$.

Jensen for $-\log$ at the reciprocal of $2+x$ gives a lower bound $(7/8)\log(7/4)$ on the log integral. Also
$$
            \varphi\cot\varphi\ge
                  1-\frac43\tan^2(\varphi/2)
                  =1-\frac43\,\frac{2-x}{2+x}.
$$
Indeed for $v=\tan(\varphi/2)$ the left side is $(1/v-v)\arctan v$. Use $\arctan v\ge v-v^3/3$ when $v\le1$, and $\arctan v\le v$ when $v\ge1$. The right side integrates to $-5/8$ against $p$, so $D\ge1/16+(7/16)\log(7/4)$.

Finally $J(\pi)=-1/2-2D+\int_0^\infty\Delta^2du\le-2D$, since $\int_0^\infty q^2du=1/2$. This proves (8) as $\log(7/4)>3/7$.

The strict separation rules out the replacement even for the genuine quadratic sequence. It leaves open a different identity between the off-diagonal terms in (1) and the full energy. The [finite algebra checks](check_orbit_seam.py) test the inverse expansions independently of the limiting estimates.
