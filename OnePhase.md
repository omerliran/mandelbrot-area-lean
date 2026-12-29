# A single irreducible equation and its critical values

Informal argument for review, December 29, 2026. Write $dm=dA/\pi$ and $a=m(M)$. Define the monic polynomials and the real numbers
$$
   P_0(c)=c,\qquad P_{m+1}(c)=P_m(c)^2+c,\qquad D=2^m,\qquad
   T=D+\frac13 .
$$
One equation of degree $D-1$ suffices. Use all the roots in
$$
 \boxed{\displaystyle
       a=-\lim_{m\to\infty}
               \sum_{P_m'(b)=-T}\frac{\overline{P_m(b)+Tb}}{P_m''(b)} .}   \tag{1}
$$
The equation is irreducible over $\mathbb Q$, all roots are simple and the finite answer is real algebraic. No matching of roots or tests on their orbits are needed. The proof does not use a boundary-area assertion. There is also no asserted finite evaluation of the limit.

## 1. A phase integral

Take $m\ge2$, $H=P_m+Tc$ and $R=H'$. In fact one may take any $T=N+1/3$ with $N$ a positive integer for the algebraic assertion. The polynomial
$$
                        3x^{D-1}R(1/x)
$$
is Eisenstein at $3$. Its leading coefficient is $3+3N+1$ since $P_m'(0)=1$. All its other coefficients are divisible by three and the constant $3D$ is not divisible by nine. This also proves simplicity.

For any centered disk containing all the roots of $R$ in its interior,
$$
             S_m(T):=\int_{\rm disk}\frac{\bar R}{R}\,dm
                 =-\sum_{R(b)=0}\frac{\overline{H(b)}}{P_m''(b)} .       \tag{2}
$$
Indeed apply Stokes with primitive $\bar H/R$ for $\bar\partial$ away from the roots. A small circle around $b$ contributes the indicated term with the minus sign from inner orientation. On the outer circle $\bar H$ has only nonpositive Fourier modes, and $1/R$ begins at degree $1-D\le -2$ at infinity. Thus the outer contribution vanishes. Conjugation symmetry gives reality. With the displayed $T=D+1/3$ we can use the disk of radius $4$. The zeros of $P_m$ lie in $M$ and those of $P_m'$ are in the radius-two disk by Gauss–Lucas. Thus $|P_m'(z)|\ge D\cdot 2^{D-1}$ for $|z|\ge4$.

There is an important distinction between (2) and a field trace. On removing the conjugation, the sum with the **same minus sign** is
$$
     -[c^{-1}]\frac{H(c)}{R(c)}.
$$
This follows by the residue theorem. It is a rational number determined by the top three coefficients. In fact $[c^{D-1}]P_m=D/2$ and $[c^{D-2}]P_m=D(D-2)/8$ for $m\ge2$, by squaring. Expansion of the quotient gives
$$
         H/R=c/D+1/(2D)-1/(4Dc)+O_m(c^{-2}).
$$
The holomorphic replacement tends to zero.

## 2. The main exterior term cancels on every circle

For any fixed $T>0$ with simple roots in (2), we can replace the disk there by a sufficiently large exterior level. Write $\Phi$ for the parameter uniformization at infinity, $\Psi=\Phi^{-1}$, $G=\log|\Phi|$ outside $M$ and $G=0$ on it. Write $M_\delta=\{G\le\delta\}$. Then
$$
               S_m(T)=\lim_{L\to\infty}\int_{M_L}\frac{\bar R}{R}dm .  \tag{3}
$$
For fixed $m$ this follows by applying Stokes on the new domain. On $w=e^{L+i\theta}$ its outer integrand is
$\overline{H(\Psi(w))}\Psi'(w)/R(\Psi(w))\,dw$.
The polynomial part of $H(\Psi(w))$ gives zero after conjugation and integration as before. The remaining part is $O_{m,T}(e^{-L})$ and $\Psi'/R(\Psi)=O_{m,T}(e^{-(D-1)L})$, which suffices.

Put $F(w)=H(\Psi(w))$. On an exterior circle the phase times the Jacobian is
$$
      \frac{\overline{R(\Psi(w))}}{R(\Psi(w))}|\Psi'(w)|^2
             =\Psi'(w)^2\frac{\overline{F'(w)}}{F'(w)}.
$$
The leading derivative term is $D w^{D-1}$. Replacing $F'$ by this term gives
$$
                  \Psi'(w)^2 e^{-2i(D-1)\theta}.                      \tag{4}
$$
Its integral in angle vanishes **exactly** for every $|w|>1$, since $\Psi'^2$ has no positive Laurent powers.

To bound the error, use the [exterior comparison](FixedTargetMoments.md#outside-the-mandelbrot-set)
$|P_m(\Psi(w))-w^D|\le3$ for $|w|>1$. Also $\Psi(w)-w$ is bounded there by the same comparison at $m=0$. By Cauchy's estimate, for $0<\eta\le1$ and $|w|\ge e^\eta$,
$$
         |\Psi'(w)|\le C/\eta,\qquad
               |F'(w)-D w^{D-1}|\le C(1+T)/\eta .
$$
For any nonzero complex $u,v$,
$|\bar u/u-\bar v/v|\le2|u-v|/|v|$,
by measuring the distance from $v$ to the line through $0$ and $u$. Thus the integrated absolute error relative to (4) on $|w|\ge e^\eta$ is bounded by
$$
       C\frac{1+T}{D\eta}\int_{|w|\ge e^\eta}
                   |\Psi'(w)|^2 |w|^{1-D}dm(w)
            \le C'\frac{1+T}{D\eta}e^{-(D-3)\eta} .                    \tag{5}
$$
For the last bound use finite area on $1<|w|\le2$, and boundedness of $\Psi'$ on $|w|\ge2$. This proves the same bound on the contribution to (3) from outside $M_\eta$.

## 3. An estimate at any target

For $T>0$ and $0\le r<\eta\le1$,
$$
 \boxed{\displaystyle
 |S_m(T)-m(M_r)|\le
  C\left(\frac{\sqrt D e^{Dr}}{T}
       +m(M_\eta\setminus M_r)+\frac{1+T}{D\eta}e^{-(D-3)\eta}\right).}   \tag{6}
$$
Take the integral definition of $S_m$ also at parameters with repeated roots. On $M_r$ the polynomial $P_m$ has modulus at most $4e^{Dr}$ by the comparison and the escape test. The area formula with multiplicity at most $D$ gives
$$
         \int_{M_r}|P_m'|^2dm\le16D e^{2Dr}.
$$
The phase differs from one by at most $2|P_m'|/T$. Use Cauchy–Schwarz and bounded area of $M_1$. The middle band contributes at most its area, and (5) handles the exterior. This proves (6).

In particular, whenever $T/\sqrt D\to\infty$ and $\log T=o(D)$, take $r=0$ and
$\eta=(\log(1+T)+2\log D)/D$. The band area tends to zero by continuity from above, proving (1). For the specific $T=D+1/3$ one has
$$
              |S_m(T)-a|\le m(M_\eta\setminus M)+O(D^{-1/2}).
$$

We can also compare directly to the two real polynomials in [ShiftPair](ShiftPair.md). Set $T_* = 2^{\lfloor D/\lfloor\sqrt m\rfloor\rfloor}$, $\delta=(\log T_*)/D$. Then
$$
    S_m(T_*+1/3)=m(M_\delta)+O(m^2/D).
$$
Indeed take $r=\delta-3\log D/D$ and $\eta=\delta+3\log D/D$. The area of the intervening band is $O(\delta^{-2}\log D/D)$ by the bound on $\Psi'$. The remaining errors in (6) are smaller. Thus the two approaches agree already at a positive height, up to the larger error from the shifted comparison. The rate of approach of the height's area to $a$ is a separate issue.

## 4. What the full angle average computes

The new list and the earlier [derivative list](DerivativeList.md) have exactly the same circular mean, including at small radii. Write $P=P_m$ and vary $\tau=re^{i\theta}$ with $r>0$. For each simple solution $P'(b)=\tau$ let
$$
      Y=\frac{P(b)}{\tau},\qquad C=Y-b,\qquad
      V=\frac{\tau}{P''(b)} .
$$
Use the two sums
$$
      S(\tau)=-\sum V\overline C,\qquad
      U(\tau)=\sum\overline b Y .
$$
Then $S(-T)=S_m(T)$ and $U(r)$ is the earlier list. Along an arc with simple roots we have $db/d\theta=i V$ and $dC/d\theta=-iY$. Consequently
$$
         \frac{d}{d\theta}\sum\overline b C=i(\overline S-U).         \tag{7}
$$
If the circle through $\tau$ hits critical values, split at those angles. At a critical value of local degree $j$ of $P'$, each local inverse is analytic in a $j$th root of the displacement. Its derivative has an integrable singularity of order $1-1/j$. The summed primitive in (7) is continuous because it is symmetric and includes multiplicities. Thus (7) integrates to zero over a full turn, with no assumption about how the roots are permuted.

For simple roots (2) gives, on any sufficiently large disk,
$$
         S(\tau)=\int
           \frac{1-\overline{P'}/\overline{\tau}}{1-P'/\tau}\,dm .
$$
The phase factor $\tau/\overline{\tau}$ is included here. Its modulus-one integrand justifies taking the angular mean inside. For fixed $x=P'(c)$, expand the denominator in $x/\tau$ when $|x|<r$ and in $\tau/x$ when $|x|>r$. In the first case the mean is $1-|x|^2/r^2$ and in the second case it is zero, with the equality set negligible. Therefore
$$
   \boxed{\displaystyle
    \langle U\rangle=\langle S\rangle=
                   \int_{\mathbb C}(1-|P'|^2/r^2)_+\,dm .}            \tag{8}
$$
This formula also gives the nonpositive Fourier coefficients of $S$. For integer $k\ge0$, insert $e^{ik\theta}$ on the left for $S$ and multiply the integrand on the right by $(P'/r)^k$.

Thus replacing the critical-value sum by the other list after angular integration recovers the same derivative sublevel. The pointwise proof at the much smaller single target in (1) avoids having to reconstruct that mean from a discrete sample, but still leaves its limiting mass open.


## 5. A rational function converging in area norm

The same roots give a rational function with rational coefficients. In this section take $T=D+1/3$, put $F(z)=z+P_m(z)/T$ and use the entire fiber
$$
   Q(w)=\sum_{F(z)=w}\frac1{F'(z)^2}
          =\sum_{F'(b)=0}\frac1{F''(b)(w-F(b))}.                    \tag{9}
$$
For regular $w$ the equality follows by taking residues of $1/(F'(z)(F(z)-w))$. The right side also shows that $Q$ has at most simple poles, even if some critical values coincide. The sum is invariant under permutations coming from field automorphisms. Its Laurent expansion starts with $-1/(4Dw^2)$, by the sums of $1/F''(b)$ and $F(b)/F''(b)$ from partial fractions and §1. Thus put
$$
                Q^*(w)=Q(w)+\frac1{4D(w^2-1)} .
$$
With $\eta$ as in §3,
$$
   \boxed{\displaystyle
   \|Q^*-\mathbf1_M\|_{L^1(\mathbb C,dm)}
          \le C\left(D^{-1/2}+m(M_\eta\setminus M)\right),\qquad
         \int Q^*\,dm=S_m(T)-\frac1{4D}.}                           \tag{10}
$$
In particular the physical area is recovered using rational functions only. This still requires a planar integral or its equivalent.

**Control on a fixed disk.** Write $P=P_m$. Choose a regular $R$ between $3$ and $4$ so that the perimeter of $K=\{|P|\le R\}$ is at most $C\sqrt D$. Indeed its average is the integral of $|P'|$ over $3<|P|<4$ by coarea. Apply Cauchy–Schwarz, bounded area and the degree bound on the integral of $|P'|^2$. We have $M\subset K\subset M_\eta$ for all large $m$ by (4) of [ShiftPair](ShiftPair.md).

Let $N_K$ be the number of solutions of $F(z)=w$ in $K$ counted with multiplicity. The argument principle gives
$$
      \int |N_K-\mathbf1_K|\,dm
            \le\frac1\pi\int_0^1\int_{\partial K}
                  \frac R T \left(1+\frac{|P'|}{T}\right)|dz|\,dt
            \le C\left(\frac{\sqrt D}{T}+\frac D{T^2}\right).       \tag{11}
$$
To see the first bound, sweep the positively oriented boundary along $z+tP(z)/T$. The change in winding number about a regular point off the two end curves is the signed number of preimages on the swept cylinder, by the boundary formula for degree. Its absolute value is bounded by the unsigned count. The area formula on the cylinder gives (11), since its Jacobian is bounded by the product of the two speeds. The second bound uses $\int_{\partial K}|P'|\,|dz|=2\pi RD$.

The contribution $Q_K$ of the same solutions to (9) satisfies
$$
   \int|Q_K-N_K|\,dm\le
      \int_K|1-F'(z)^2|\,dm
           \le C\left(\frac{\sqrt D}{T}+\frac D{T^2}\right).
$$
The first step uses $|F'|^2$ as the change-of-variables factor. The remaining terms on $|w|\le100$ cost at most $m(F^{-1}(\{|w|\le100\})\setminus K)$ by the same argument. For large $D$ the preimage lies in $|z|<4$ by the growth bound in [ShiftPair](ShiftPair.md) §2. Thus $|P|\le104T$ on it, so it lies in $M_\eta$ as well. This gives the asserted error in the fixed disk, since the added rational term has norm $O(1/D)$ there.

**Control up to infinity.** All critical values of $P$ have modulus at most two by the connected sublevel argument in [RealCycle](RealCycle.md#1-the-inverse-branches). If $F'(b)=0$ and $|P(b)|>2$, the inverse branch of $P$ through $b$ is univalent on the open disk of radius $|P(b)|-2$ centered at $P(b)$. Its derivative there at the center has modulus $1/T$ and its image omits zero. Koebe quarter gives
$$
                   |P(b)|-2\le 4T|b| .
$$
Thus $|F(b)|\le21$ in all cases by $|b|<4$. In particular $Q^*$ is analytic on $|w|>21$ and vanishes to order at least three at infinity. Its norm on $|w|\le100$ **outside** $|w|<30$ bounds its supremum on $|w|=60$ up to an absolute factor by the disk mean inequality. Apply the maximum principle to $w^3 Q^*(w)$ outside that circle and integrate $|w|^{-3}$. This proves the first half of (10).

Finally $\int_{|w|\le100}(w-v)^{-1}\,dm=-\bar v$ for $|v|<100$ by circular integration. The contribution of $Q$ on that disk is $S_m(T)$ by (9), while that of $1/(w^2-1)$ is $-1$. The integral of $Q^*$ on the complement vanishes by its Laurent expansion. This proves the last identity.
