# Integral coefficients at two separated depths force the original exterior

Informal proof, December 27. The [cardioid deformation](CardioidScreen.md) kept dyadic coefficients while changing the squared-root limit. Here is a stronger rigidity statement for integer coefficients. There is **no smallness assumption** on the deformation or its recurrence error. One may even drop any fixed number of low coefficients, and keep only an infinite sequence of pairs of depths.

Let $P_0(z)=z$, $P_{m+1}=P_m^2+z$, $D=2^m$. Write $\Psi$ for the exterior map onto $\mathbb C\setminus M$, normalized with leading coefficient one. Let $g$ be any real-symmetric $C^2$ diffeomorphism of the plane, conformal outside $M$, with
$$
                  g(z)=z+c_0+O(1/z)\quad(z\to\infty).
$$
Set $K=g(M)$, $\Psi_K=g\circ\Psi$ and $\Phi_K=\Psi_K^{-1}$. Write $Q_m$ for the polynomial part of $\Phi_K(y)^D$ at infinity. These are the monic degree-$D$ Faber polynomials used in the shifted root comparison.

**Theorem.** Fix integers $L\ge0$ and $r\ge2$. Suppose that for infinitely many $m$, all coefficients of powers $y^j$ with $j>L$ in **both** $Q_m$ and $Q_{m+r}$ are integers. Then $c_0\in\mathbb Z$ and
$$
             g(z)=z+c_0\quad(z\notin M),\qquad K=M+c_0 .
$$
In particular the comparison using the $Q_m$ cannot change the area. One may fix the main cardioid or any one boundary point to remove even this translation. Equivalently the coefficient hypothesis asks for integer polynomials $U_i$ with $U_i(g(z))-P_i(z)=O_i(|z|^L)$ at infinity at the indicated depths $i$. It holds, for instance, if the requisite integrality occurs on a set of depths of positive upper density, by finding infinitely many triples in intervals of a common bounded length and taking the outer two indices.

The proof uses two features together. The exterior errors form a compact family, and their Laurent coefficients are quantized up to a degree increasing with $m$. A second use of the recurrence gives a **common denominator** for the entire inverse deformation. A weighted valuation argument removes it. This is a uniqueness result. It does not give a numerical expression for the area.

## 1. Compactness in the exterior

Set $X=g^{-1}$ on the exterior of $K$. For $m\ge1$ we have
$$
               P_m(X(y))-Q_m(y)=O(1/y)\quad(y\to\infty)
$$
because $P_m(\Psi(w))=w^D+O(w^{1-D})$. The family of these differences is relatively compact in the uniform norm on the closed exterior, including infinity.

For a direct proof take $y=g(z)$ with $z$ exterior to $M$. As in [CardioidScreen (7)](CardioidScreen.md#5-the-same-targets-with-an-arbitrarily-small-recurrence-error), the negative of the difference is the integral on $M$ against $dm(u)=dA(u)/\pi$ of
$$
        P_m(u)\left(\frac{g_{u\bar u}(u)}{g(u)-y}
                -\frac{g_u(u)g_{\bar u}(u)}{(g(u)-y)^2}\right).
$$
This follows by Cauchy–Green on a large disk after canceling the pole at $u=z$. The fixed diffeomorphism and its inverse are Lipschitz since their derivatives are bounded on compact sets and at infinity. Since $g_{\bar u}(z)=0$, the integrand is bounded by $C_g/|u-z|$ using $|P_m|\le2$ on $M$. Contributions from $|u-z|<\rho$ are uniformly $O_g(\rho)$. Away from that disk the kernel is uniformly continuous in $z$ on compact sets, and at infinity the integral is uniformly $O_g(1/|z|)$. This proves the compactness by Arzelà–Ascoli.

At each of the indicated depths round the coefficients of $Q_m$ of degrees $0$ through $L$ to nearest integers, calling the result $A_m$. We ignore the finitely many depths with $D\le 4L+4$. Then $A_m$ is monic integral and
$$
                         E_m=P_m(X)-A_m=O_m(y^L).
$$
These errors are relatively compact in the uniform norm on every bounded portion of the closed exterior. Indeed the added polynomials have bounded coefficients and fixed maximum degree. We can pass to a subsequence along the given pairs on which $E_m\to E$ locally uniformly up to the boundary, with $E$ holomorphic on the exterior and of growth at most $O(y^L)$ at infinity. The coefficients of every fixed Laurent power converge by integration on one large circle.

## 2. Recovering the inverse change of variable

Write $s=2^r\ge4$. For any $x,u$, the $r$th iterate of $u\mapsto u^2+x$ is a polynomial in $u$ starting with
$$
      u^s+\frac{s}{2}x u^{s-2}
                      +\sum_{j=2}^{s/2} C_j(x)u^{s-2j},\qquad \deg C_j\le j .
$$
This follows by squaring. Substitute $x=X(y)$ and $u=A_m+E_m$. Divide the result by $A_m^{s-2}$ to obtain an identity of Laurent germs at infinity:
$$
 \frac{A_{m+r}}{A_m^{s-2}}-A_m^2
     =s A_m E_m+\binom{s}{2}E_m^2+\frac s2 X
                            + O_m(y^{3L+1-D}).                        \tag{1}
$$
Indeed terms with at least three errors from $u^s$ have order at most $3L-D$. The mixed terms from $xu^{s-2}$ have order at most $1+L-D$ and the terms with $j\ge2$ have order at most $2-2D$. The omitted $E_{m+r}/A_m^{s-2}$ has order at most $L-(s-2)D$. This is where separation by at least two depths is used.

Every Laurent coefficient on the left of (1) is integral since division by a monic integer polynomial at infinity preserves integrality. The same holds after dividing once more by $A_m$. This second division gives
$$
       \frac{A_{m+r}}{A_m^{s-1}}-A_m
                         =s E_m+O_m(y^{2L+1-D}).
$$
Consequently $s E_m$ has integer coefficients at every power $j>2L+1-D$. Taking the subsequential limit, $s E$ has integer coefficients at **all** powers.

In fact $E_m-E=O_m(y^{2L+1-D})$ on this subsequence once $m$ is large. To prove it, suppose the highest differing power is $j>2L+1-D$. Its coefficient has modulus at least $1/s$. Composition with $\Psi_K(w)=w+O(1)$ keeps this leading coefficient. Cauchy's formula on $|w|=t>1$, followed by $t\downarrow1$ for each fixed $m$, bounds the coefficient by the supremum of $|E_m-E|$ on $\partial K$. This supremum tends to zero, proving the assertion.

Now $A_m(E_m-E)=O_m(y^{2L+1})$. On $\partial K$ it tends uniformly to zero because $A_m=P_m(X)-E_m$ is uniformly bounded there. After composition with $\Psi_K$, divide by $w^{2L+1}$ and apply the maximum principle in the exterior disk. The product therefore tends to zero on every fixed exterior compact set, and in every fixed Laurent coefficient.

Subtract $s A_m E$, which has integral Laurent coefficients, from (1). The right side now tends coefficientwise to
$$
                         \binom{s}{2} E^2+\frac s2 X .
$$
All its coefficients are integers. Multiplying by $2s$ and subtracting $(s-1)(s E)^2$ proves
$$
                    \boxed{\quad s^2 X(y)\in\mathbb Z((y^{-1})).\quad}          \tag{2}
$$
The powers in this Laurent ring are bounded above in $y$. The argument does not require any denominator bound on the rounded coefficients before rounding.

## 3. Why no denominator survives

Let $A(t)=tX(1/t)=1+\sum_{j\ge1}a_j t^j$. By (2) the $a_j$ are dyadic with bounded denominators. Suppose some is not integral. With $v=v_2$ and $v(0)=+\infty$, put
$$
      \theta=\max_{j\ge1}(-v(a_j)/j)>0,\qquad
      w(F)=\min_{i\ge0}\big(v([t^i]F)+\theta i\big).
$$
The maximum is attained at only finitely many indices since the denominators are bounded. Take $U$ to be the sum of the terms $a_j t^j$ at these indices, and let $j_0$ be the smallest. Then $w(A-1-U)>0$. The weight of a product is at least the sum of weights, and if $w(F),w(H)\ge0$,
$$
          w(F^2-H^2)\ge w(F-H)+\min(1,w(F-H))
$$
by writing $F+H=2H+(F-H)$.

Set $B_m(t)=t^{2^m}P_m(X(1/t))$. The exact recurrence
$$
              B_0=A,\qquad B_{m+1}=B_m^2+t^{2^{m+1}-1}A
$$
shows inductively $w(B_m)\ge0$ and
$$
                     w(B_m-(1+U)^{2^m})\longrightarrow+\infty.        \tag{3}
$$
Indeed the added term has weight $(2^{m+1}-1)\theta$. The error weight stays at least a fixed positive number by induction, and increases by a fixed positive amount at each squaring until limited by this increasing bound. Equivalently, if its lower limit were finite and positive, taking lower limits in the displayed inequalities would increase it strictly.

Choose an integer $h$ with $2^h>j_0$. Put $k=2^{m-h}$ for large $m$. At degree $j_0 k$ in $(1+U)^D$, the term with exactly $k$ factors from $U$ is
$\binom Dk a_{j_0}^k$ and has weight $h$. Terms with more factors cannot occur. Those with $1\le l<k$ factors have weight at least $h+1$, since
$$
        v\binom{2^m}{l}=m-v(l).
$$
For this identity use $\binom{2^m-1}{l-1}$ odd by reducing $(1+t)^{2^m-1}$ modulo two. By (3) the coefficient in $B_m$ at the same degree has valuation exactly $h-\theta j_0 k$, eventually negative.

But this is the coefficient of $y^{D-j_0 k}$ in $P_m(X)$, and $D-j_0 k\to\infty$. It must be integral for infinitely many $m$ by the hypothesis. This contradiction proves that **all** coefficients of $X$ are integers.

## 4. The first four coefficients decide the remaining cases

The constant coefficient of $X$ is $-c_0$, hence an integer. Translate $K$ by $-c_0$, replacing $X(y)$ by $X(y+c_0)$, which still has integral Laurent coefficients. In this normalization write
$$
     X(y)=y+\sum_{j\ge1}d_j y^{-j},\qquad
     \Psi_K(w)=w-1/2+\sum_{j\ge1}\alpha_j w^{-j}.
$$
We have $X(\Psi_K)=\Psi$, where the coefficients of the original $\Psi$ through $w^{-4}$ are
$$
               b_1=1/8,\quad b_2=-1/4,\quad b_3=15/128,\quad b_4=0.
$$
They follow by substitution in $P_3(\Psi)=w^8+O(w^{-7})$. Also $\sum j|\alpha_j|^2<1$ and $\sum j|b_j|^2<1$ by the area theorem since both sets have nonempty interior.

If $d_j$ is the first nonzero coefficient, $d_j=b_j-\alpha_j$. For $j\ge4$ this is impossible since $|d_j|<2/\sqrt j\le1$. For $j=2,3$ the listed $b_j$ and $|\alpha_j|<1/\sqrt j$ also exclude any nonzero integer. For $j=1$ the only possibility is $d_1=1$ and $\alpha_1=-7/8$. Now
$$
  \alpha_2=-1/4-1/2-d_2,\qquad
                     2|\alpha_2|^2<1-49/64,
$$
forcing $d_2=-1$ and $\alpha_2=1/4$. Next the $w^{-3}$ coefficient of $1/\Psi_K$ is $9/8$, and that of $1/\Psi_K^2$ is one. Thus $\alpha_3=-1/128-d_3$, forcing $d_3=0$. At $w^{-4}$ the two reciprocals have coefficients $3/4$ and $5/2$, respectively, so $\alpha_4=7/4-d_4$. Its modulus is at least $1/4$, impossible since
$$
            49/64+2/16+4/16>1 .
$$
Hence $X(y)=y$ after translation. Analytic continuation gives the theorem.

For the original normalization this also gives $Q_m(y)=P_m(y-c_0)$ for $m\ge1$. Translating a monic polynomial's roots changes their squared-modulus sum by a constant and a first root moment, which cancel in the difference between the two targets. This reduces (2) in [CardioidScreen](CardioidScreen.md) back to the original area.

[Exact checks](check_integral_exterior.py) verify the recurrence division, denominator calculation and exceptional low coefficients. None of these computations assumes an area evaluation.
