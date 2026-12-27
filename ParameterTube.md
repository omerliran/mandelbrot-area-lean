# The area near large parameter derivatives

This informal proof bounds the **whole neighborhood** of the parameters at which a bounded critical orbit has a large derivative. The main geometric point is that the escape holes can be chosen at many different distances from each parameter. Counting the holes according to those distances avoids a logarithmic loss.

Write $P_j(c)=f_c^j(c)$ for $f_c(z)=z^2+c$, starting with $P_0(c)=c$. Use primes for parameter derivatives. For $H\ge3$, $n\ge1$, $U\ge0$, put
$$
 \mathcal E_n=\{c:|P_i(c)|\le H\ (0\le i<n)\},\qquad
 V_n(c)=\max_{0\le j\le n}\log^+|P'_j(c)|,\qquad
 X_{n,U}=\mathcal E_n\cap\{V_n\ge U\}.
$$
We obtain, with $|\cdot|$ denoting planar area,
$$
 \boxed{\displaystyle
       |\{y:\operatorname{dist}(y,X_{n,U})<e^{-U}\}|
                         \le C_H\exp(-c_H U^2/n) .}                 \tag{1}
$$
In particular, for some $b_H>0$,
$$
        \sup_{n\ge1}\int_{\mathcal E_n}\exp(b_H V_n^2/n)\,dA<\infty .
$$
This follows by layer cake. The derivative of the final mark is included even though the bound on marks stops one step earlier. No assumptions on the periodic points or recurrence of the orbit enter (1). For related general results on harmonic measure, see [Jones and Makarov](https://annals.math.princeton.edu/1995/142-3/p01). We give the argument for these polynomials directly. See [EscapeClock](EscapeClock.md) for an application.

## 1. The test at a single depth

Set $\mathcal R=H^2+H+10$,
$$
 K_n=\{|P_n|\le\mathcal R\},\qquad g=\log^+(|P_n|/\mathcal R).
$$
In particular $\mathcal E_n\subset K_n$. This sublevel is a full continuum. Each component of the open sublevel contains a zero by properness onto the disk. All zeros belong to the [connected Mandelbrot set](https://github.com/girving/ray), which lies in the open sublevel. Taking the closure gives $K_n$ by openness of the polynomial. The maximum principle excludes bounded complementary components. Consequently, with $\Psi_n$ mapping the exterior disk conformally onto the exterior of $K_n$ and fixing infinity,
$$
                    g(\Psi_n(v))=2^n\log|v|\qquad(|v|>1).
$$
Indeed the two sides are harmonic with identical logarithmic poles at infinity and vanish at the boundary. For the left side this follows by compactness and properness of the exterior map away from the boundary. Also $g\le C_H 2^n$ on $|c|\le H+1$ by the recursion.

Fix $x\in X_{n,U}$. We need consider only $C_H\le U\le C'_H n$ with the lower constant sufficiently large, by the bounded area for smaller $U$ and the recursion $P'_{i+1}=1+2P_iP'_i$ for larger $U$. For the largest integer $K$ with
$$
                 2^{-K}\ge 2 e\mathcal R\,e^{-U}
$$
we have $K\asymp_H U$. Cauchy's estimate at $x$ for a maximizing derivative gives a point in the closed disk of radius $2^{-K}$ with $|P_j|>e\mathcal R$ for some $j\le n$. The same holds for $|P_n|$ there, since this parameter has modulus at most $H+1$. Thus the numbers
$$
                  b_k=\max_{\overline B(x,2^{-k})}g,\qquad 0\le k\le K
$$
are nonincreasing, with $1\le b_K\le b_0\le C_H 2^n$. In particular
$$
               \sum_{k=0}^{K-2}\log_2(b_k/b_{k+2})\le C_H n .
$$
Fix a single integer $h=\lceil C''_H(1+n/U)\rceil$. With the constant sufficiently large, at least $c_H U$ indices $k\le K-2$ have $b_k/b_{k+2}\le2^h$. Call these scales good.

## 2. Round holes at separated distances

Suppose $|w|\le H+1$, $g(w)>0$ and $\sup_{B(w,s)} g\le2g(w)$. Then
$$
                        \operatorname{dist}(w,K_n)\ge c_H s .    \tag{2}
$$
Indeed write $w=\Psi_n(v)$ and $a=|v|$, so $1<a\le e^{C_H}$. The point with coordinate $a^2v$ has three times the height. Along the radial segment from $v$ to $a^2v$, $|\Psi_n'|$ is at most $C_H|\Psi_n'(v)|$ by Koebe distortion. For detail, the segment length is $(a-1)a(a+1)$, and it is covered by a bounded number of steps of length at most $(a-1)/2$ with radius-$(a-1)$ disks in the domain. On the initial disk quarter gives $(a-1)|\Psi_n'(v)|\le4\operatorname{dist}(w,K_n)$. Thus the tripled-height point is within $C_H\operatorname{dist}(w,K_n)$, proving (2).

Take a good scale with $\rho=2^{-k}$. Divide $[\rho/4,\rho/2]$ into $2h$ equal steps. At least $h$ steps have consecutive disk maxima in ratio at most two. For each of these steps choose a maximizer on its smaller **boundary circle**, using subharmonicity. The supremum on the disk of one step radius at this point is at most twice the central value. By (2) this gives $h$ disjoint disks of radius $c_H\rho/h$ missing $K_n$, after decreasing $c_H$. Their center distances from $x$ differ by at least $\rho/(8h)$.

## 3. Counting the holes

Use the nine dyadic grids translated by the vectors with each coordinate in $\{0,16/3,32/3\}$. At any side $16\cdot2^{-k}$ with $k\ge0$, the three grid boundaries in each coordinate are equally spaced modulo this side. Thus we can choose a shift in each coordinate so that the interval of radius $\rho=2^{-k}$ around the given coordinate of $x$ is inside one grid interval.

For each good scale choose a square $Q$ of side $16\rho$ containing $B(x,\rho)$. Call a square live if it meets $\mathcal E_n$, dead otherwise. Mark such a live $Q$ and retain one configuration of holes for it. Each hole contains a dead descendant whose side lies between $c_H\ell(Q)/h$ and $C_H\ell(Q)/h$, chosen at one common depth containing the hole center. Here $\ell(Q)$ is side length. The marked square has at least $c_H h$ distinct such descendants. For every dyadic $R\subset Q$ containing at least one of these descendants, it contains at most
$$
                         C_H h\,\ell(R)/\ell(Q)
$$
of them. Indeed the distances of the corresponding hole centers from $x$ have spread at most $\sqrt2\ell(R)$ within $R$, and adjacent radii are separated by at least $c_H\ell(Q)/h$. The possible additive one is absorbed by the minimum descendant size.

For each grid and each top square $Q_0$ we claim
$$
                  \sum_{\substack{Q\subseteq Q_0\\Q\ {\rm marked}}}
                                  |Q|\le C_H h |Q_0| .             \tag{3}
$$
It suffices to consider live $Q_0$. Each marked $Q$ sends the area of its chosen dead descendants, at least $c_H |Q|/h$ in total, to the maximal dead squares inside $Q_0$ containing them. For a fixed maximal dead $R$ only ancestors $Q$ with $\ell(Q)\le C_H h\,\ell(R)$ can send anything. The preceding count bounds the charge from each such ancestor by
$$
             C_H \frac{h\ell(R)}{\ell(Q)}
                            \left(\frac{\ell(Q)}h\right)^2
                    = C_H \frac{\ell(R)\ell(Q)}h .
$$
Summing over the geometric sides of the ancestors gives $O_H(|R|)$. The maximal dead squares are disjoint. This proves (3), without splitting generations by the hole depth. Use half-open squares or ignore null grid boundaries.

By (3), the area of points in a top square seeing more than $2C_H h$ marks is at most half its area. Stop at the first squares where that many marks have been reached and repeat in their children. This yields the exponential tail $C_H\exp(-c_H l/h)$ for at least $l$ marks. A bounded number of top squares suffice at side 16.

Every point at distance less than $e^{-U}$ from the event sees at least $c_H U$ marks across the nine grids. Indeed for a witnessing $x$ its chosen squares contain the full disks $B(x,\rho)$ with $\rho\ge2^{-K}>e^{-U}$. Some grid therefore supplies at least $c_H U/9$ marks. Since $U/h\gtrsim_H U^2/n$, this proves (1).
