# Two fixed point traces at the multiplier collision

1 January 2027. Informal proof. We give a finite alternative to the inner limit of [PrefixArea (18)](PrefixArea.md#7-one-universal-rational-function-gives-the-single-target-area). Two ordinary power traces recover the unweighted multiplier derivative on a single iterate. They use only the polynomial at that iterate. There is an essential projection onto part of the poles. The resulting scalar is still a mixed pairing, and its factorial limit remains unevaluated.

## 1. Extracting the poles

Write $f_c(z)=z^2+c$. Fix $n\ge1$. Use $Q=f_c^n(z)-z$ and put
$$
           T_j(c)=\sum_{z:Q(z)=0}
                      (1-(f_c^n)'(z))^{-j},\qquad j=2,3 .
$$
These are rational in $c$, defined first at a generic parameter. For $d=2^n$ compute $M=(\partial_z Q)^{-1}\bmod Q$ over $\mathbb Q(c)$, using representatives of degree less than $d$. Then
$$
             T_2=[z^{d-1}]M,\qquad
             T_3=-[z^{d-1}](M^2\bmod Q).                          \tag{1}
$$
Indeed the highest coefficient of the polynomial interpolating any values at the roots of a monic $Q$ is their sum divided term by term by $\partial_z Q$. In particular the analogous first power trace is identically zero.

Write $T_2=U/V$ in lowest terms with monic $V$. Define
$$
        S=\gcd(V,V'),\qquad R=VS T_3,\qquad
        H=R\,U^{-1}\bmod S.
$$
Here the derivative is in $c$, $\gcd$ is monic, and $H=0$ when $S=1$. Otherwise choose $\deg H<\deg S$.

Denote by $\mathcal P_n(c,t)$ the monic squarefree part in $c$ over the target function field of the resultant of $Q$ and $(f_c^n)'-t$, as in [SingleTarget](SingleTarget.md). We claim that $S$ is squarefree, $R$ is a polynomial and
$$
 \boxed{\displaystyle
        \frac H S
           =\left.t\partial_t\log\mathcal P_n(c,t)\right|_{t=1}
           =\operatorname{PP}_{\operatorname{poles}T_2}(T_3/T_2).}    \tag{2}
$$
The last operation sums the principal parts at the specified finite poles, taking zero at infinity. The target specialization retains the analytic labels even at collisions.

Let $b$ run over the distinct zeros of $S$. With $dm=dA/\pi$ and $R_0>2$, the area formula reads
$$
     -\sum_{b}\bar b\,\frac{H(b)}{S'(b)}
       =\int_{|c|\le R_0} \frac H S\,dm
       =\sum_{p\mid n}a_p+o(1)                                   \tag{3}
$$
as $n\to\infty$, where $a_p$ is the normalized attracting area of period $p$. The first equality uses $\int(c-b)^{-1}\,dm=-\bar b$ over the disk. The second follows from [SingleTarget §5](SingleTarget.md#5-relative-error-and-the-whole-radial-transition) at one. The factorial limit equals $|M|/\pi$ by [joint nullity](swarm/exceptional/ZeroExceptional.lean). Only this limiting step uses the global area results.

## 2. Proof of the principal part identity

All finite poles of the power traces are parabolic parameters by simplicity away from multiplier one for the iterate. At $c=0$ direct summation for $z^d$ gives $T_2=1+1/(d-1)$, so the denominator of the quotient is a nonzero rational function.

Write $\Delta=c-b$. At a primitive root of period $p\mid n$ the two local branches at each of the $p$ cycle points have $n$-iterate multipliers $1\pm h\sqrt\Delta+O(\Delta)$ with $h\ne0$ by [the simple parabolic unfolding](RationalTurns.md#6-local-passage-and-normalization). Thus $T_2$ has a simple pole with leading coefficient $2p/h^2$. The possible terms of order $3/2$ in $T_3$ cancel and the quotient is regular.

At a satellite of period $m=pq\mid n$, let $\lambda$ denote the multiplier of the period-$p$ cycle, $\lambda(b)=\eta$ of exact order $q>1$, and put
$$
                         h=\frac np\frac{\lambda'(b)}\eta.
$$
The $p$ parent points have $n$-iterate multiplier $1+h\Delta+O(\Delta^2)$. At the $m$ newborn points the multiplier is $1-qh\Delta+O(\Delta^2)$ by the [contact law](RadialSum.md#the-cancellation-law). These exhaust the colliding points by the local multiplicity $q+1$ at each parent point, and there is only one parabolic cycle. Thus
$$
 \begin{aligned}
   T_2&=\frac{p(1+1/q)}{h^2\Delta^2}+O(\Delta^{-1}),\\
   T_3&=\frac{p(-1+1/q^2)}{h^3\Delta^3}+O(\Delta^{-2}),\\
   \operatorname{Res}_{b} T_3/T_2&=-\frac{q-1}{q h}
                                  =\frac mn(q-1)g'_V(1),
 \end{aligned}                                                     \tag{4}
$$
where $g_V$ is the child's inverse multiplier. In the logarithmic target derivative, the residue is minus the sum of the two label velocities. By [PrefixArea (21)](PrefixArea.md#72-why-the-coefficient-is-the-right-one) this is precisely (4). At primitive cusps the velocity vanishes. The target derivative vanishes at infinity by monicity.

It follows that $V$ has simple primitive factors and double satellite factors. Therefore $S$ consists of the satellite factors once, $R$ is polynomial, and $T_3/T_2=R/(US)$. Taking the remainder that defines $H$ subtracts a function regular at the zeros of $S$. The remaining proper rational function $H/S$ has exactly the required principal parts, proving (2).

For $n=2$, put $u=1-4c$. Then
$$
      T_2=\frac{4(u+2)}{u(u-4)^2},\qquad T_3=\frac{-24}{u(u-4)^3}.
$$
The quotient has an extra pole at $u=-2$ or $c=3/4$. Its partial fractions are
$$
         \frac{T_3}{T_2}=
             \frac1{4(c+3/4)}-\frac1{4(c-3/4)}.
$$
Only the first survives in (2). Thus the disk integral of the unprojected ratio is already twice the required $3/16$ at this iterate. No conclusion about the asymptotic effect of all extra poles follows from this example.
