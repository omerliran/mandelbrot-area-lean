# A rational character sum and its first two cusp corrections

Informal mathematics, 1 January 2027. The [single-mode inversion](OrbitCharacter.md) works for every positive integer shift. For a shift growing with the degree there is a simpler formula, with no rounding. It also gives explicit measurements of the area near the cusp $b=1/4$.

Let $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $d=2^n$, $N=n+1$, $dm=dA/\pi$ and $a=m(M)$. Write $\Psi(w)=w-1/2+\sum_{k\ge1}b_k w^{-k}$ and $\Phi=\Psi^{-1}$. Use the rational monic polynomial $Q_\ell=S_\ell/A_\ell$ from [OrbitCharacter (2)](OrbitCharacter.md#1-selecting-one-translate-difference), with constant fixed by $Q_\ell(b)=0$. At infinity take
$$
        z_{k,\ell}=-\frac1k[c^{-1}]Q_\ell(c)^{k/d},
                   \qquad 1\le k\le d-2 ,
$$
where the power starts with $c^k$. Then
$$
 \boxed{\displaystyle
      1-\sum_{k=1}^{d-2} k z_{k,d}^2
          = a+\sum_{k\ge d-1} k b_k^2+o(d^{-2})
          \quad\longrightarrow\quad a .}                            \tag{1}
$$
In particular the replacement error has a rate. The formula does not bound the remaining Laurent tail by that rate. Sections 3–5 isolate the correction terms without assuming any rate for the tail.

## 1. Exact coefficient comparison

In the notation of OrbitCharacter write
$$
 \begin{aligned}
       H(u)&=\sum_{r=1}^d B_r u^{-2r},\qquad
                     u^2=-1/(4(c-b)),\\
       D_\ell(u)&=\frac{H(\ell+u)+H(\ell-u)}{2H(\ell)}
                   =1+\eta_\ell u^2+\nu_\ell u^4+\cdots .
 \end{aligned}
$$
Define real Faber polynomials $F_k$ by
$$
                 \frac{\Psi'(w)}{\Psi(w)-x}
                           =\sum_{k\ge0} F_k(x)w^{-k-1}.
$$
In Laurent germs, $Q_\ell=P_n D_\ell+O(1)$ and $P_n=\Phi^d+O(c^{1-d})$. Therefore with $\alpha=k/d$,
$$
                  Q_\ell^\alpha=\Phi^k D_\ell^\alpha+O(c^{k-d}).
$$
Since $k-d\le-2$, the error cannot change the coefficient of $c^{-1}$. Changing variables to $c=\Psi(w)$ gives
$$
      [c^{-1}]\Phi^k=-k b_k,\qquad
      [c^{-1}]\frac{\Phi^k}{(c-b)^j}=\frac{F_k^{(j-1)}(b)}{(j-1)!}
                    \qquad(j\ge1).
$$
Consequently the difference is given by the finite identity
$$
  z_{k,\ell}-b_k=-\frac1k\sum_{j=1}^{k+1}
        \frac{(-1)^j}{4^j}[u^{2j}]D_\ell^\alpha\,
                                 \frac{F_k^{(j-1)}(b)}{(j-1)!}.       \tag{2}
$$
No fractional power has been taken across a zero of the polynomial. See [the exact checks](check_orbit_character.py) for a formal verification in low degrees.

## 2. Uniform error on the full indicated block

Take $\ell=d,2d,4d$. We first prove
$$
 \boxed{\displaystyle
    z_{k,\ell}-b_k=\frac{\eta_\ell}{4d}F_k(b)
              -\frac{1+9k/d}{32d\ell^4}F'_k(b)
              +O(N^2 d^{-13/2}),}                                    \tag{3}
$$
uniformly through $k=d-2$.

For $q_j=1/2-P_j(b)$, the identity $q_{j+1}=q_j-q_j^2$ gives $q_j\le1/(j+4)$. Thus $P_n'(b)$ lies between $N/3$ and $N$ by induction in $P_{j+1}'(b)=(1-2q_j)P_j'(b)+1$. For $|\epsilon|\le1/(4N^2)$ the differences $E_j=P_j(b+\epsilon)-P_j(b)$ satisfy
$$
            |E_{j+1}|\le |E_j|+|E_j|^2+|\epsilon|,\qquad
            |E_j|\le 2(j+1)|\epsilon|\quad(j\le n).
$$
The second estimate follows by induction. Cauchy's estimate therefore gives $|B_1|\asymp N$ and $|B_r|\le C N^{2r-1}$ for all $r$. Put $\kappa=B_2/B_1$. Expanding the quotients $\eta_\ell=H''(\ell)/(2H(\ell))$ and $\nu_\ell=H^{(4)}(\ell)/(24H(\ell))$ gives
$$
         \eta_\ell=3/\ell^2+7\kappa/\ell^4+O(N^4/\ell^6),
        \qquad \nu_\ell=5/\ell^4+O(N^2/\ell^6).                       \tag{4}
$$
For instance $H''(\ell)/2$ starts with $3B_1/\ell^4+10B_2/\ell^6$. The tails are bounded by differentiated geometric series.

On $|u|\le\ell/4$, $D_\ell$ differs from $((1+u/\ell)^{-2}+(1-u/\ell)^{-2})/2$ by $O(N^2/\ell^2)$. On a smaller fixed disk in $u/\ell$ take the logarithm zero at the origin. Cauchy's estimate for the uniformly bounded family $(D_\ell^\alpha-1)/\alpha$ there gives
$$
 \frac{D_\ell^\alpha-1}{\alpha}=\eta_\ell u^2+
        \left(\nu_\ell+\frac{\alpha-1}2\eta_\ell^2\right)u^4
                         +O(|u|^6/\ell^6)                            \tag{5}
$$
for $|u|=o(\ell)$.

We will integrate the right side against $w^k\Psi'(w)$ on $|w|=1+1/d$. To control the cusp note that the analytic square root
$$
                u_r(\zeta)=(1-4\Psi(r/\zeta^2))^{-1/2}
$$
has a simple zero at $\zeta=0$ for $r\ge1$ and is analytic on the disk after choosing its initial sign. This follows by removing the double zero of the radicand's reciprocal, which has no other zero or pole in the disk. Its real part has modulus at most $1/2$, since $\Re u>1/2$ or $\Re(-u)>1/2$ would give a point in the main cardioid $U$. Apply the harmonic gradient bound for a bounded real part, $|u_1'(\zeta)|\le C/(1-|\zeta|)$, and integrate along a radius to $|\zeta|=(1+1/d)^{-1/2}$. This gives $|u|=O(\log d)$ throughout the contour exterior. In particular (5) uses one well-defined branch there, with all powers of $u$ even.

All fixed angular moments of $|u|$ are bounded independently of the radius. Indeed on the doubled circle with $r>1$ write $u=u_r(e^{i\theta})$. Each power $u^j$ for $j\ge1$ has only strictly positive frequencies, so with normalized angular mean,
$$
         2\|u^j\|_2^2=\|u^j-(-\bar u)^j\|_2^2
                                      \le j^2\|u^{j-1}\|_2^2          \tag{6}
$$
by factoring the difference and using $|u+\bar u|\le1$. The absolute moments are the same on the original circle. At radius $1+1/d$ the area theorem gives
$$
        \|\Psi'\|_2^2=1+\sum_{m\ge1}m^2 b_m^2(1+1/d)^{-2m-2}=O(d).
$$
Thus a contour coefficient with integrand $w^k\Psi' u^{2j}$ has absolute cost $O_j(\sqrt d)$, including for $j=1,2,3$. In particular $F_k(b),F'_k(b)=O(\sqrt d)$ in the range of (3). Apply (5), using $\nu_\ell+(\alpha-1)\eta_\ell^2/2=(1+9\alpha)/(2\ell^4)+O(N^2/\ell^6)$. The coefficient formula of §1 now proves (3). In particular
$$
           d^3(z_{k,d}-b_k)=\tfrac34 F_k(b)+O(N^2 d^{-3/2}).
$$

At $k=d-1$ one must add $C_\ell/d$ on the right of (3), with
$$
         C_\ell=[u^0]P_n(p(u)) D_\ell(u)
                       =P_n(b)+O(N/\ell^2)\longrightarrow\tfrac12 .
$$
Indeed this is precisely the constant removed by $Q_\ell(b)=0$, with coefficient $-\alpha C_\ell$ in the comparison of fractional powers at degree $-1$. The estimate follows by multiplying the bounds on $B_r$ by the Cauchy bounds on $[u^{2r}]D_\ell$. Thus terminating at $d-2$ avoids a larger endpoint correction.

## 3. What the corrections measure

Write $W=M\setminus\overline U$. Three cusp pairings are
$$
 \boxed{\begin{aligned}
  L&=\sum_{k\ge1}b_k F_k(b)=\tfrac14+\int_W\frac{dm(c)}{c-b},\\
  J&=\sum_{k\ge1}\frac{F_k(b)^2}{k}=4\log2-\int_W\frac{dm(c)}{|c-b|^2},\\
  D&=\sum_{k\ge1}b_k F'_k(b)=-1+\int_W\frac{dm(c)}{(c-b)^2}.
 \end{aligned}}                                                       \tag{7}
$$
The first two series converge absolutely. Section 4 proves ordinary convergence of the third.

The main cardioid $c_1(\lambda)=\lambda/2-\lambda^2/4$ has radial boundary $\rho(\theta)=\sin^2(\theta/2)$ about $b$, since $c_1(e^{i\theta})-b=e^{i\theta}\rho(\theta)$. The angular width of its complement at distance $r$ from $b$ is $O(\sqrt r)$, which proves absolute integrability on $W$ in all three lines.
Polar integration gives
$$
  \int_U\frac{dm}{c-b}=-\tfrac12,\quad
  \operatorname{pv}\int_U\frac{dm}{(c-b)^2}=-1,\quad
  \int_{\{|c-b|<T\}\setminus U}\frac{dm}{|c-b|^2}=2\log T+4\log 2
                  \quad(T>1).
$$
The principal value removes a centered disk and uses the second coefficient of $\log\rho=-2\log 2-2\sum_{k\ge1}\cos(k\theta)/k$ integrated against $d\theta/\pi$. This Fourier identity follows by radial limits of the logarithm in $L^2$.

Let $K_R$ be the region inside $\Psi(|w|=R)$ with $R>1$. The Dirichlet integral of the generating function in §1 at $x=b$ gives
$$
    2\log R+\sum_{k\ge1}(1-R^{-2k}) F_k(b)^2/k
            =\int_{K_R\setminus M} |c-b|^{-2}dm(c).
$$
For large $R$, replacing $K_R$ by the disk of radius $R$ about $b$ costs $O(1/R)$ by $\Psi(w)=w+O(1)$. Subtract $2\log R$ and send $R$ to infinity. This proves the identity for $J$ and by Cauchy–Schwarz the absolute convergence for $L$.

Cauchy–Green on $K_R$ with a small centered disk removed yields
$$
 \begin{aligned}
       -\tfrac12+\sum_{k\ge1} b_k F_k(b)R^{-2k}
        &=\frac1{2\pi i}\oint_{\partial K_R}\frac{\bar c}{c-b}dc
          =b+\int_{K_R}\frac{dm}{c-b},\\
       \sum_{k\ge1} b_k F'_k(b)R^{-2k}
        &=\frac1{2\pi i}\oint_{\partial K_R}\frac{\bar c}{(c-b)^2}dc
          =\operatorname{pv}\int_{K_R}\frac{dm}{(c-b)^2}.
 \end{aligned}
$$
For the series use $\overline{\Psi(w)}=R^2/w-1/2+\sum b_k w^k R^{-2k}$ on $|w|=R$. For the small circle the first integrand gives $b$ after normalization and the second gives zero. As $R\downarrow1$ the part outside $U$ passes to the limit by absolute integrability. This gives (7) for $L$ and the Abel value for $D$.

## 4. Ordinary convergence at the second power

On the doubled circle in (6) let $P_+$ be projection onto the nonnegative frequencies, and write $f_+=P_+f$, $f_-=f-f_+$. The projection is bounded in squared norm with weight $1+16|u|^4$, with a constant independent of the radius. Indeed $u$ is analytic and $\bar u f_-$ has strictly negative frequencies, so
$$
    \|u f_+\|_2\le \|u f\|_2+\|P_+((u+\bar u)f_-)\|_2
                            \le\|u f\|_2+\|f\|_2.
$$
It follows that $\|u f_-\|_2\le2\|u f\|_2+\|f\|_2$. Repeat with $u^2$, using $|u^2-\bar u^2|\le2|u|$, to obtain
$$
          \|u^2 f_+\|_2\le\|u^2 f\|_2+2\|u f_-\|_2.
$$
These estimates prove the weighted bound. Modulation and subtraction give uniform bounds on every consecutive block of Fourier frequencies. Restricting to even modes and undoing the doubling gives weight $\omega=1+|\Psi-b|^{-2}$ on the original circle.

On $|w|>1$ let $f=\Psi'-1$ and $g=\Psi'/(\Psi-b)^2$. Then $f\in L^2(\omega\,dm)$ and $g\in L^2(\omega^{-1}\,dm)$. Indeed both functions are $O(|w|^{-2})$ at infinity. Near the inner circle $\int|\Psi'|^2/|\Psi-b|^2$ is finite by §3, and $\int|\Psi-b|^{-2}$ is finite by (6). Both estimates are over a bounded annulus. Now
$$
                f_m=-\sum_{k=1}^m k b_k w^{-k-1}
$$
converges to $f$ in the first norm by uniform convergence at each fixed radius and the radial majorant from the projection bound. Thus by weighted Cauchy–Schwarz
$$
          \int_{|w|>1}\overline{f_m}g\,dm=-\sum_{k=1}^m b_k F'_k(b)
$$
converges. This proves ordinary convergence, hence equality with the Abel value already computed.

## 5. Three measurements using only the characters

Let $m=d-2$. Finiteness of $J$ implies $\sum_{k\le m} F_k(b)^2=o(d)$ and $\sum_{k\le m} k F_k(b)^2=o(d^2)$ by splitting off a fixed initial segment. From (3), (4) and the uniform derivative bound we obtain
$$
   \sum_{k\le m}(z_{k,\ell}-b_k)^2=o(d^{-5}),\qquad
   \sum_{k\le m} k(z_{k,\ell}-b_k)^2=o(d^{-4}).
$$
The second estimate and $\sum k b_k^2=1-a$ prove (1) by Cauchy–Schwarz.

Write $T_\ell=\sum_{k\le m}z_{k,\ell}^2$ and
$$
  \Delta_1=T_d-T_{2d},\qquad
  \Delta_2=T_{2d}-T_{4d},\qquad
  \sigma_d=\frac{\eta_d-\eta_{2d}}{\eta_{2d}-\eta_{4d}} .
$$
The first rounding step of OrbitCharacter gives $\eta_\ell=-4\delta_1$ directly from the mode. By (4) the denominator is eventually nonzero and $\sigma_d\to4$. Then
$$
 \boxed{\begin{aligned}
       \lim_n d^3\Delta_1 &=\tfrac98 L,\\
       \lim_n d^5(\Delta_1-\sigma_d\Delta_2)&=-\tfrac{45}{1024}D,\\
       \lim_n d^6\sum_{k\le m}\frac{(z_{k,d}-z_{k,2d})^2}{k}
                                                &=\tfrac{81}{256}J .
 \end{aligned}}                                                       \tag{8}
$$
Indeed expanding the squares gives
$$
   T_\ell=\sum_{k\le m}b_k^2+
       \frac{\eta_\ell}{2d}\sum_{k\le m} b_k F_k(b)-
       \frac{1}{16d\ell^4}\sum_{k\le m}(1+9k/d)b_k F_k'(b)
                  +o(d^{-5}).
$$
The uniform remainder in (3) is multiplied by at most $O(\sqrt{\log d})$ when summed against $|b_k|$. The last sum in this expansion tends to $D$ by ordinary convergence and summation by parts. In the second line of (8) the finite sum involving $F_k(b)$ cancels exactly, leaving the coefficient $-(15/16-4\cdot15/256)/16=-45/1024$. Using just the limit $4$ of $\sigma_d$ prematurely need not give this cancellation. The third line follows directly from (3) in squared norm with weight $1/k$, using (7).

These are genuine restrictions on the distribution of area. They do not supply its total from the three numbers by themselves. For example, on any open patch in the upper half of the period-two disk the four functions
$$
            1,\quad\Re z,\quad |z|^2,\quad\Re(z^2),
                        \qquad z=1/(c-b),
$$
are real linearly independent since the change of coordinate is open. Choose four points with invertible evaluation matrix, and remove small disjoint disks and their reflections about the real axis. At zero squared radii the derivative matrix of the four removed integrals is twice that evaluation matrix. It stays invertible at small strictly positive radii by continuity. The inverse function theorem then permits changing the total with the last three integrals held fixed. This tests a deduction using only those three physical moments. The modified subsets do not obey the global quadratic escape characterization, which an evaluation of the genuine limit can still exploit.
