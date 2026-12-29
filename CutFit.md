# Approximation on the full system of radial cuts

Informal proof for review, 29 December 2026. Use the notation of [the cutoff estimate](PowerChange.md). We work with $s=\log |w|$ and $0\le\theta\le\pi$. At level $j\ge1$ put
$$
 d_j=2^{j+1},\qquad S_j=4r/d_j,\qquad
 \Theta_j=\{2\pi l/d_j:0<l<d_j/2\}.
$$
The set $\Theta_j$ includes all earlier angles. A slit at $\theta\in\Theta_j$ occupies $0\le s\le S_j$. Its full length is that for the **first** level containing the angle.

Fix a compact interval of positive lengths. Let $r\to\infty$ and let $J$ vary with $S_J$ in this interval. Thus $d_J$ is comparable to $r$ and $J=\log_2 r+O(1)$. For a sufficiently large absolute constant $B$ as below, choose
$$
                S_J/2+100B/d_J\le u\le S_J-100B/d_J .
$$
We construct a real odd polynomial $p(w)=\sum a_n w^n$ such that
$$
 \boxed{\begin{aligned}
     a_1&=1,\qquad \sum_{n>1}(1+n)|a_n|\le e^{-r},\\
     \log\deg p&\le\frac{(J-1)r}2+\frac{d_J}4(S_J-u)
                                               +O(\log^2 r).
 \end{aligned}}                                                     \tag{1}
$$
On each slit,
$$
         \Im(p(w)+p(1/w))=V(s)\sin\theta+e_\theta(s).               \tag{2}
$$
Here $V$ is a real Lipschitz function with $V(0)=0$ and
$$
 \begin{aligned}
    \frac12\int_0^\infty (V'(s)^2+V(s)^2)\,ds
                            &=e^{2u}-1+O(1/r),\\
    e_\theta(0)&=0,\qquad |e_\theta'(s)|\le e^{-r}.
 \end{aligned}                                                       \tag{3}
$$
Derivatives of Lipschitz functions are taken almost everywhere. The constants in all estimates may depend on the initial compact interval. The ideal profile follows $2\sinh s$ up to $u$ and $(e^{2u}-1)e^{-s}$ beyond it. A single choice of one negative power lets us round the corner with bounded derivative.

## 1. The conditions we will extend

Take $M=\lceil r\rceil$. We work downwards from $J$ to 1. Let $A>0$ be a bounded scalar to be specified at the first step. Put
$$
         E(p,s,\theta)=\sum_{n\ge1}a_n e^{ns}\sin(n\theta)
                                     -A e^{-s}\sin\theta .
$$
For real $s$ the sum before subtraction is $\Im p(e^{s+i\theta})$. The expression extends holomorphically in $s$. At stage $j$ the sine traces refer to $\theta\in\Theta_j$.

Choose constants $B,b$ from (8) of PowerChange, increasing $B$ to at least 2 and decreasing $b$ to at most 1. Put
$$
      \rho=10B,\qquad W=50B,\qquad T_j=S_j+W/d_j .
$$
The conditions for the stage-$j$ polynomial $p_j$ are as follows.

* On the true cuts, truncated if necessary at $S_j$, the functions $E(p_j,s,\theta)$ differ from $v(s)\sin\theta$ with error at most $(J-j+1)e^{-2r}$ in value and first derivative. This includes the shorter cuts of levels greater than $j$.
* There is an additional estimate for $\theta\in\Theta_j$ on a complex rectangle at the outer end,
$$
 \begin{gathered}
      |E(p_j,s,\theta)|\le \exp(-c L_j/(Md_j)),\\
     S_j-b/(Md_j)\le\Re s\le T_j-B/d_j,\qquad |\Im s|\le b/(Md_j) .             \tag{4}
 \end{gathered}
$$
Here $L_j$ is the first allowed size of a new power at stage $j$, with $L_j\ge r^{12}$.
* The sum of the absolute coefficients of $p_j-w$ weighted by $1+n$ is at most $(J-j+1)e^{-2r}$. The coefficient of $w$ stays one.

We use degree bounds $D_j\ge r^{12}$ with $\log D_j=O(r\log r)$. They will be specified below. In particular $\log D_j=o(L_l/(M^2d_l))$ uniformly for every pair of stages. The same convention applies to the upper endpoints $U_j$.

Here is the rule for changing a trace. At level $j$, with $d=d_j$, group the odd exponents $n$ by $n\equiv\pm k\bmod d$, $0<k<d/2$ odd. Use the sign $\sigma_n=1$ on the positive class and $-1$ on the negative class. Include the exponent $-1$ with coefficient $a_{-1}=A$, so that
$$
     E(p,s,\theta)=\sum_k \sin(k\theta)\,h_k(s),\qquad
     h_k(s)=\sum_{n\equiv\pm k}\sigma_n a_n e^{ns}
                  \qquad(\theta\in\Theta_j).                        \tag{5}
$$
Given a real outer bound $T$, apply PowerChange separately to each $k$, multiplying each exponential in $h_k$ by $H_n(T-s)$ for that class. The identity (2) there with $y=T-s$, multiplied by $e^{nT}$, adds only exponents $\lambda\equiv\pm k$ in $[L,U]$. Give each added coefficient the sign $\sigma_\lambda$ to put it back into the polynomial. Classes are disjoint and the term $A e^{-s}$ is unchanged. The same polynomial works for all the angles in (5).

## 2. Starting with the short cuts

Put $S=S_J$, $T=T_J$, $d=d_J$, $L=L_J=r^{12}$ and take $U=U_J$ given by
$$
        \log(U/L)=\frac{d(T-u)+(2-2/M)\log2}{4-2/M}.
$$
In particular $U\ge4L$ and the delay for $k=1$ is $\tau=T-u+O(1/L)$. Set $D_J=\lceil U\rceil$. With $F$ from PowerChange for this class put
$$
              A=e^{2T}F(1)/F(-1)=e^{2u+O(1/L)}
$$
by (3) there. Start with $p=w$ and use the change in (5). Only $k=1$ occurs. On angles $\Theta_J$ the new trace $E$ is $v_0(s)\sin\theta$, where
$$
        v_0(s)=e^s H_1(T-s)-A e^{-s} H_{-1}(T-s).                  \tag{6}
$$
By the choice of $A$, the terms involving $f(T-s)$ in its derivative cancel exactly. Indeed their common coefficient is
$$
                -e^T/F(-1)+A e^{-T}/F(1)=0 .
$$
Thus $|v_0|+|v_0'|\le C$ for $0\le s\le S$ by PowerChange (7).

For $s\le u-2B/d$ the sum of added absolute coefficients weighted by $(1+n)e^{ns}$ is bounded by $\exp(-c L/d)$ by PowerChange (12), absorbing the factor polynomial in $U$. This includes $s\le S/2$, hence covers all shorter cuts at every angle. In this part of the interval $v_0(s)=e^s-Ae^{-s}$ up to the same small error in value and derivative. On $u+2B/d\le s\le S$ both $v_0$ and its derivative are $O(\exp(-c L/(Md)))$ by the early estimate of PowerChange (8). The complex rectangle of (4) obeys that estimate as well by the margins in the choice of $u$ and $T$.

Now take $v=v_0$ on $|s-u|\le 2B/d$. For $s\le u-3B/d$ take $v=e^s-Ae^{-s}$ and for $s\ge u+3B/d$ take $v=0$. On the two remaining intervals blend the adjacent formulas by linear weights. This changes the values and derivatives from those of $v_0$ on $[0,S]$ by at most $C d\exp(-c L/(Md))$, using the exponential bounds on the overlaps. These facts establish all the starting conditions. At the end we will use
$$
                    V(s)=v(s)+(A-1)e^{-s}.
$$
This function equals $2\sinh s$ below the transition interval and $(A-1)e^{-s}$ above it. Across the interval of length $6B/d$ its values and derivatives are uniformly bounded. This proves the integral in (3) since $d$ is comparable to $r$, $A=e^{2u+O(1/L)}$ and
$$
  \frac12\int_0^u 4(\cosh^2 s+\sinh^2s)\,ds
       +\int_u^\infty(e^{2u}-1)^2 e^{-2s}\,ds
              =e^{2u}-1 .
$$

## 3. Passing to the next longer cuts

Suppose $p_{j+1}$ is constructed. Write $d=d_j$, $D=D_{j+1}$ and set
$$
       L=L_j=K_0 M^4 D,\qquad
       U=U_j=L\exp\left(\frac{2r+W-\rho+(2-2/M)\log 2}{4-2/M}\right),
                   \qquad D_j=\lceil U\rceil.
$$
We take a sufficiently large constant $K_0$ independent of the stage and $r$. In each class of (5) use these bounds and $T=T_j$. By (1) of PowerChange its change occurs about
$$
      s_k^*=T_j-\tau_k
              = S_{j+1}+\rho/d+O(1/L).                            \tag{7}
$$
Though the delays may depend on $k$, their discrepancies in (7) are $o(1/d)$.

### Controlling the individual coefficients

For $p_{j+1}=\sum a_n w^n$ and every $\theta\in\Theta_{j+1}$ we have
$$
       \int_0^{\exp S_{j+1}}
                    |\Im p_{j+1}(u e^{i\theta})|^2\,du/u\le C .   \tag{8}
$$
Up to radius one this follows by the coefficient bound of §1 and integration. Above one use $Ae^{-s}\sin\theta+v(s)\sin\theta$ plus the error there, on an interval of length at most $r$.

Here is an elementary consequence. For $s\le S_{j+1}+20B/d$, $s\ge0$, we have
$$
           \sum_{|n|\le D}|a_n| e^{ns}\le \exp(C_* D/d)             \tag{9}
$$
including $a_{-1}=A$. To see it, for each $n\ge1$ extract its signed class from the sine values as in (5), now on $\Theta_{j+1}$ with modulus $2d$. Discrete sine orthogonality uses weights of total absolute sum at most two. After rescaling $u$ to $(0,1)$, the Gram matrix of the powers $u^m$ with measure $du/u$ is $(1/(l+m))_{l,m}$. The Cauchy determinant divided by the determinant with row and column $n$ removed gives the squared norm of $u^n$ after projection off all the other powers. Therefore
$$
 |a_n|e^{nS_{j+1}}\le C\sqrt{2n}
       \prod_{\substack{1\le m\le D,\ m\equiv\pm n\bmod 2d\\m\ne n}}
                       \frac{m+n}{|m-n|}.
$$
For $m<2n$ bound the product by $C n^2 e^{Cn/d}$ as for PowerChange (11). For $m\ge 2n$ sum the logarithms using $2n/m+O(n^2/m^2)$. This costs at most $C+(2n/d)\log(D/n)+Cn/d$. Now use $n\log(D/n)\le D/e$ and $\log D=o(D/d)$. This proves (9) with $C_*$ independent of $K_0$ for sufficiently large $r$.

### The trace where the old and new powers meet

The whole interval $|s-s_k^*|\le B/d$ lies in the extra rectangle of the previous stage, with room for a complex disk of radius $\gamma/(Md)$ about every point, where $\gamma=\min(b/4,1/4)$. Indeed $d_{j+1}=2d$, and in units of $1/d$ the rectangle reaches $(W-B)/2$ past $S_{j+1}$, while the interval is centered at $\rho+o(1)$ and has half length $B$. The rectangle also includes the interval from $S_{j+1}$ up to that change. Since $\Theta_j\subset\Theta_{j+1}$, extracting a signed class in modulus $d$ from the previous traces by (5) gives the estimate
$$
            |h_k(s)|\le 2\exp(-c L_{j+1}/(Md_{j+1}))
$$
throughout the rectangle. Apply PowerChange (9)–(10) with $y=T_j-s$, using (9) for absolute coefficients at the point and the rectangle estimate for the complex neighborhood. This fixes a sufficiently large $K_0$. It makes the new function for each such class, including its first derivative, at most
$$
           C(1+\sqrt{dL})\left(e^{-c L_{j+1}/(Md_{j+1})}
                                                     +e^{-c L/(M^2d)}\right)
$$
in this interval. Since $\log L=O(r\log r)$ and $L_{j+1}/(Md_{j+1})\gtrsim r^{10}$, the error is smaller than $e^{-3r}$ for large $r$.

### Before and after the change in radius

On $0\le s\le s_k^*-B/d$ the sum of the added absolute coefficients in that class weighted by $(1+\lambda)e^{\lambda s}$ is bounded by
$$
          C(1+U)^5\exp(C_*D/d-c L/d)
                            \le \exp(-c' L/d).
$$
Use (12) of PowerChange, then (9) at $s_k^*$, increasing $K_0$ once more if necessary. This proves the absolute coefficient condition at zero and leaves **every** earlier trace, with derivative, essentially unchanged up to $S_{j+1}$. On the remainder of that range of $s$ above $S_{j+1}$, the old class and its derivative are already exponentially small by (4) and Cauchy. The small margin to the left of $S_{j+1}$ in (4) permits the derivative estimate there as well.

On $s_k^*+B/d\le s\le S_j$ use the early estimate of PowerChange (8) at $y=T_j-s$. For each exponent the extra factor $e^{n(s-s_k^*)}$ is covered by that estimate. Summing by (9) at $s_k^*$ gives
$$
       C(1+D+\sqrt{dL})\exp(C_*D/d-c L/(Md))
                              \le \exp(-c' L/(Md))
$$
for values and derivatives of the new class. The same argument applies on the entire new rectangle (4), since $\Re(T_j-s)\ge B/d$ there and the two real bounds are separated by $2r/d+O(1/d)$. The constants are uniform over the classes. Summing at most $d$ classes proves the new rectangle bound with a common smaller constant $c>0$. Above $S_{j+1}$ the desired profile is zero. On the real intervals the preceding three estimates together prove the trace requirement of §1, allowing $e^{-2r}$ additional error per stage. All increases of $K_0$ require only fixed constants independent of the stage and are made before the construction begins.

## 4. Conclusion

Take $p=p_1$. The coefficient bound allows replacement of $-e^{-s}\sin\theta$ by $\Im p_1(e^{-s-i\theta})$ with error at most $Je^{-2r}$ in value and derivative. Since $V(s)=v(s)+(A-1)e^{-s}$, the trace requirement from §1 now gives (2)–(3). Both terms compared in (2) vanish exactly at zero. The degree bounds obey
$$
 \log D_J=\frac{d_J}4(S_J-u)+O(\log r),\qquad
 \log D_j\le\log D_{j+1}+r/2+O(\log r)
$$
since $M=\lceil r\rceil$. They give (1) since $J=O(\log r)$. They also verify the coarse bounds on the degrees used during the proof.
