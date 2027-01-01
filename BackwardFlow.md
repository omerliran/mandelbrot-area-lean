# Backward time, the quadratic orbit and exponential growth

Informal argument, 1 January 2027. Use [the time transforms](FlowDeterminant.md#1-a-single-function-of-time-and-frequency)
$$
        \phi_\tau(t)=\sum_{k\ge0}\frac{(-\tau t)^k}{(k+1)!}
                                     \phi^{*(k+1)}(t),\qquad
        \phi(t)=\int e^{-itx}\rho(x)\,dx .
$$
Here $F(z)=\Psi(W(z))=z-\tfrac12-G(z)$, $W+1/W=z$, $|W|>1$, $G$ is the Cauchy transform of $\rho=\Im F(x+i0)/\pi$ supported on $[-2,2]$, and $\Psi$ is the inverse exterior map of $M$. Let $Y=\max_{c\in M}\Im c$. Then for every $0<u\le1$
$$
 \boxed{\displaystyle
      \limsup_{t\to\infty}\frac1t\log|\phi_{-u}(t)|=uY,\qquad
      \limsup_{T\to\infty}\frac1T
        \log\left(1+\int_0^T t|\phi_{-u}(t)|^2\,dt\right)=2uY .}       \tag{1}
$$
At $u=1$ the integral is the extra term in [the resolvent endpoint](FlowDeterminant.md#4-inverting-on-the-finite-interval). Its positive-time counterpart in [the area formula](FlowDeterminant.md#5-a-test-with-two-cutoffs-and-a-coupling) is taken at time **zero**, where the integral converges. In §§1–2 we give the special quadratic equations at $u=1$. Sections 3–4 prove (1).

## 1. The backward germ

Put $J(c)=\Phi(c)+1/\Phi(c)$ with $\Phi=\Psi^{-1}$ on the exterior. Then $J=F^{-1}$. By (2) of FlowDeterminant,
$$
                 G_{-1}(z)=J(z-1/2)-z .
$$
Define $\ell(Q)=[z^{-1}]Q(z)G_{-1}(z)$ for polynomials $Q$. There is a positive **planar** measure $\nu$ with these holomorphic moments. More precisely, writing $F(x+i0)+1/2=h(x)+i v(x)$, set
$$
      \int Q\,d\nu=\frac1{2\pi}\int_{-2}^2\int_{-v(x)}^{v(x)}
                                      Q(h(x)+iy)\,dy\,dx .
$$
For a real polynomial $P$ we get
$$
        \ell(P')=-[z^{-1}]P(V(z))
                  =\int_{-2}^2\frac{\Im P(h(x)+iv(x))}{\pi}\,dx
                  =\int P'\,d\nu,\qquad V=F+1/2 .                      \tag{2}
$$
Indeed the first step is substitution $z=V(w)$ and integration by parts, since $G_{-1}(V(w))=w-V(w)$. The second follows by subtracting the polynomial part and taking the two boundary values along the cut as in [ChordalKernel §1](ChordalKernel.md#1-getting-the-logarithm-including-boundary-landings). Vertical integration gives the last equality. Complex linearity gives the moments for all polynomials. In particular
$$
               \phi_{-1}(t)=\int e^{-itz}\,d\nu(z).
$$
For example compare the transforms in a high half-plane and use Fourier uniqueness. This formula is not a characteristic function of a real probability distribution, since the vertical variable participates in the exponential.

For $P_0(c)=c$, $P_{n+1}=P_n^2+c$ write $p_n(z)=P_n(z-1/2)$. The critical gap gives
$$
 \begin{aligned}
       \ell(p_0')&=m_0,\qquad \ell(p_1')=1/2,\\
       \ell(p_n')&=0\quad(n\ge2),\qquad
       \ell(p_n p_n')=-m_0/2\quad(n\ge1).
 \end{aligned}                                                         \tag{3}
$$
Here $m_0=7/8$. Indeed $P_n(F)=L_d-B_n$, $d=2^n$, with $B_n=\tfrac12 z^{1-d}+O(z^{-d})$ for $n\ge1$ by [the exterior expansion](ChordalHeat.md#4-why-the-quadratic-orbit-occurs-in-the-rescaled-equation). Apply (2) and differentiate the quadratic iteration. More generally, writing $g(v)=G(v+1/v)$ and $p(v)=\Psi(1/v)+1/2$,
$$
            \ell(p_n' Q)=d[v^d]\,g(v)Q(p(v))
                           \qquad(\deg Q\le d-1).                    \tag{4}
$$
In fact for the residue use $z=\Psi(w)+1/2$. The factor $p_n'(z)\,dz$ becomes $(d w^{d-1}+O(w^{-d}))\,dw$. The error cannot contribute since $g(1/w)=O(1/w)$.

## 2. All coefficients from the real polynomials

At infinity take the root of $p_n$ with leading term $z$. For $n\ge1$
$$
 \boxed{\displaystyle
          G_{-1}(z)=p_n(z)^{1/d}+p_n(z)^{-1/d}-z
                             +O(z^{2-2d}).}                          \tag{5}
$$
Indeed $P_n(\Psi(w))=w^d+O(w^{1-d})$ and taking the root gives the stated order. This means that through degree $2d-4$ the moments of $\nu$ can all be obtained from one polynomial, including at $n=1$ where only the constant test is specified. Thus
$$
   S_n(t)=\sum_{j=0}^{2d-4}\frac{(-it)^j}{j!}
                   [z^{-j-1}]\big(p_n(z)^{1/d}+p_n(z)^{-1/d}\big)
$$
is an exact Taylor polynomial of $\phi_{-1}$.

As a consequence (1) at $u=1$ has a purely rational test before taking a logarithm. For an integer $N\ge1$ choose the smallest $n=n(N)$ with $2^n\ge8N$. Then
$$
            Y=\limsup_{N\to\infty}\frac1{2N}
                     \log\left(1+\int_0^N t|S_{n(N)}(t)|^2\,dt\right).
                                                                         \tag{6}
$$
The vertical segments in (2) lie in $|z|\le5/2$ since $|c|\le2$ on $M$. For $0\le t\le d/8$, the error is bounded by
$$
           m_0 e^{5d/16}(5d/16)^{2d-3}/(2d-3)!=O(e^{-d})
$$
by Stirling. Thus the weighted $L^2$ norms differ by $o(1)$ by the triangle inequality, which leaves the logarithmic growth rate unchanged. The real cutoff in (1) can be restricted to the integers by monotonicity of the integral. All coefficients in (6) are rational after expanding the absolute square, and ordinary integration of powers suffices.

## 3. Why an analytic continuation would contradict the orbit

There is no holomorphic extension of $F$ from the upper half-plane through any open subinterval of $(-2,2)$. Here is the dynamical input for this fact. The periodic angles under doubling are dense, and by [Schleicher, Theorem 1.1(1)](https://www.numdam.org/item/AST_2000__261__405_0.pdf#page=4) the parameter ray of each lands at a parabolic parameter. At a parabolic parameter $c_0$ the escape function satisfies
$$
                  G_M(c_0+h)=O_N(|h|^N)\quad\text{for every }N>0 .   \tag{7}
$$

Indeed the critical orbit tends to the parabolic cycle by Fatou's critical point theorem for parabolic basins, since there is only one finite critical point. See also [the characteristic Fatou component in Schleicher §2](https://www.numdam.org/item/AST_2000__261__405_0.pdf#page=8). Take a return iterate of length $p$ with multiplier one. Given $\epsilon>0$, sufficiently late unperturbed returns lie in a disk about one point of the cycle on whose doubled disk the return derivative has modulus at most $1+\epsilon$, uniformly for nearby parameters. The return map varies by $O(|h|)$ there. Starting at the fixed late index, the distance between corresponding returns is bounded by $C_\epsilon |h|(1+\epsilon)^j$ after $j$ further returns while in that neighborhood. Thus the orbit is bounded up to $j=\lfloor\log(1/|h|)/(2\log(1+\epsilon))\rfloor$ returns by induction. The escape rate is then $O(2^{-pj})$ with a constant depending on the starting index. Letting $\epsilon$ be small in terms of $N$ proves (7).

An extension of $F$ through an open subinterval would extend $\Psi$ across an open upper arc by $z=w+1/w$. Take a periodic angle on that arc with landing parameter $c_0$. The point at radius $e^r$ on the same ray is then mapped to $c_0+O(r)$ as $r\downarrow0$. Its escape function equals $r$, contradicting (7). No general extension of the Riemann map to its boundary is needed.

## 4. Proof of the growth law

By [FlowDeterminant (3)](FlowDeterminant.md#1-a-single-function-of-time-and-frequency),
$ut\,\phi_{-u}(t)=H_{-ut}(t)$ at $t>0$. On each line $z=x+iy$, $y>0$, we have $0\le-\Im G\le Y$ by the Poisson representation. Therefore
$$
        |e^{iutG}-1-iutG|\le \tfrac12 u^2t^2 e^{utY}|G|^2 .
$$
The $x$ integral of $|G|^2$ is bounded uniformly in $y$ by Plancherel. Take the Fourier coefficient at $t$ in the displayed remainder, viewing $ut$ as fixed. It equals $2\pi e^{-yt}(H_{-ut}(t)-ut\phi(t))$ with the unnormalized Fourier convention. Fourier inversion here uses the damped simplex expansion, continuous at positive frequencies, and the integrable remainder. Sending $y\downarrow0$ gives $|\phi_{-u}(t)|\le m_0+C ut e^{utY}$ and the upper bounds in (1).

If either upper bound were strict, the integral in [FlowDeterminant (2)](FlowDeterminant.md#1-a-single-function-of-time-and-frequency) would continue $G_{-u}$ to $\Im z>uY-\epsilon$ for some $\epsilon>0$. For the square-integral bound this follows by Cauchy–Schwarz on successive unit intervals. Write $Z(z)=z+uG_{-u}(z)$ there. It is the inverse germ of $w\mapsto w-uG(w)$ at infinity. For every $c$ with $\Im c>Y$ the point
$$
           z(c)=(1-u)J(c)+u(c+1/2)
$$
has height above $uY$, and
$$
                         Z(z(c))=J(c)
$$
by analytic continuation from infinity. This use of $1-u\ge0$ is why the result is stated only through $u=1$.

Take $c_*\in M$ at height $Y$ and let $c=c_*+i\delta$ with $\delta\downarrow0$. Then $|\Phi(c)|\to1$, so along a subsequence $J(c)\to x_*\in[-2,2]$, $z(c)\to z_*$ with $\Im z_*=uY$. Thus $Z(z_*)=x_*$. At points along the approaching path we have as a local holomorphic identity
$$
         F(Z(z))=\frac{z-(1-u)Z(z)}u-\frac12 .
$$
Indeed $z(c)$ is nonconstant and locally open there, and $J(c)\in\mathbb H$.

In a local analytic coordinate $\xi$ near $z_*$ write $Z=x_*+\xi^k$ for some $k\ge1$. One sector with $\Im \xi^k>0$ contains infinitely many of the approaching points, so the identity holds on that entire sufficiently small sector. Inverting at regular points of its bounding rays now extends $F$ through each of the adjacent real intervals at $x_*$. At least one of them meets $(-2,2)$ in an open interval, even for $x_*=\pm2$. This contradicts §3 and proves (1).

[HeightControl](HeightControl.md) shows why knowing the determinant and the full interval of growth rates still leaves the area undetermined under finite blocks of the orbit constraints. [Exact rational checks](check_flow_determinant.py) test the orbit moments, the two time directions and the triangular formulas.
