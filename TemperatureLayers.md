# One temperature and all late integer times

Informal proof, 1 January 2027. Use the notation of [DepthBlock](DepthBlock.md),
$$
   dm=dA/\pi,\quad a=m(M),\quad P_0=c,\quad P_{r+1}=P_r^2+c,\quad
        h=4^{-m},\quad Q_m=(1-P_m/2)/(c+2).
$$
The apparent pole is removable and $Q_m$ is a polynomial. Write $D=(m+1)^2$. At a single temperature the two formulas are
$$
 \boxed{\begin{aligned}
 a&=\frac{362880}{7168+58097e^{-4}}
        \lim_{m\to\infty}h\int_{\mathbb C}Q_m^5 e^{-|P_{D-1}|^2}dm,\\
 a&=\frac{405}8\lim_{m\to\infty}h\int_{\mathbb C}
       Q_m^5\left(1+\frac{58097}{115530}P_m\right)e^{-|P_{D-1}|^2}dm .
 \end{aligned}}                                                     \tag{1}
$$
The integrands use holomorphic polynomial weights, possibly complex, of degrees $5(2^m-1)$ and $6\cdot2^m-5$ respectively. The second weight handles the unwanted layers before the final time and the same formula works at every fixed positive temperature in place of one. The required coefficients are all rational. We give the full calculation, including what happens if the square time is changed.

## 1. The contribution of a given intermediate mark

Write $T=3\pi^2/8$, $x_{jq}=Tq^2 4^{-j}$, $j$ integral and $q$ positive odd. In the chart of [DepthBlock §3](DepthBlock.md#3-the-surviving-parameters-in-one-chart),
$$
 P_m\longrightarrow 2\cos\theta_{jq},\qquad
 \theta_{jq}=\frac{\pi q}{2^{j+1}},\qquad
 h Q_m\longrightarrow\frac{1-\cos\theta_{jq}}{x_{jq}} .
$$
The chart Jacobian divided by $h^4$ tends to $x_{jq}^2 16^{-j}$. Thus the factor multiplying $dm(w)$ for $h Q_m^5 dm(c)$ is
$$
       C_{jq}=T^{-3}4^j q^{-6}(1-\cos\theta_{jq})^5 .                \tag{2}
$$
These are nonnegative and zero for $j\le-2$. At the square time, $D$ has remainder $j^2$ on division by $m+1+j$ for each fixed $j$ eventually. The squared terminal modulus on the part of the chart that survives tends to zero at $j=0$ and four elsewhere. At fixed temperature $t$ the contribution in the limit is therefore $a C_{jq}$ at $j=0$ and $a C_{jq}e^{-4t}$ otherwise. This uses (10) of DepthBlock and its proof for the actual marks. Summation is justified by the bounds of §6 there. An extra fixed polynomial in $P_m$ is permitted because it is bounded on $|P_{D-1}|\le3$ and costs at most a polynomial in $|P_{D-1}|$ elsewhere. In using the shortened horizon the polynomial times the terminal Gaussian remains bounded.

## 2. Summing the odd squares

For $l=5,6$ set
$$
 U_{l,j}= T^{-3}4^j\sum_{q\ {\rm odd}>0}q^{-6}
               (1-\cos\theta_{jq})^l,\qquad U_l=\sum_{j\ge-1}U_{l,j}.
$$
Use the polynomial
$$
 B_6(x)=x^6-3x^5+\tfrac52x^4-\tfrac12x^2+1/42
$$
and write $\{u\}$ for fractional part. Fourier expansion by six integrations by parts, followed by deletion of the even terms, gives
$$
 C(u)=\pi^{-6}\sum_{q\ {\rm odd}>0}\frac{\cos(2\pi q u)}{q^6}
       =\frac2{45}\big(B_6(\{u\})-2^{-6}B_6(\{2u\})\big).
$$
Expanding the cosine powers gives the finite rule
$$
       U_{l,j}=(8/3)^3 4^j\sum_{k=-l}^{l}
        \frac{(-1)^k}{2^l}\binom{2l}{l+k}\, C(k\,2^{-j-2}).        \tag{3}
$$
For $j\ge2$ all arguments have modulus at most $1/2$. There $C$ is a polynomial of degree two in $u^2$ plus $-|u|^5/15$, since the sextics cancel. The polynomial terms have zero sum because $(1-\cos\theta)^l$ has a zero of order $2l$ at zero. Only the fifth power of the absolute value remains, giving a ratio of $1/8$ as $j$ increases by one. Substitution at the first four indices gives
$$
 \begin{array}{c|rrrr|r}
   &-1&0&1&2& U_l\\ \hline
 l=5&64/405&8/405&47/25920&19/(1296\cdot64)&4351/24192\\
 l=6&(8/405)16&8/405&(8/405)(37/256)&(8/405)(69/4096)&1367/4032 .
 \end{array}
$$
The totals use the geometric tail starting at 2. These values and the coefficients below have [exact rational checks](check_depth_block.py).

Put $W_j=U_{5,j}$, $W=U_5$. The first multiplier of $a$ inside (1) is $W_0+(W-W_0)e^{-4}$. For the second formula an extra factor $P_m$ inserts $2\cos\theta_{jq}$. Its total weight is $2(U_5-U_6)$, entirely off $j=0$. Thus the unique coefficient cancelling that contribution of the other layers at every fixed temperature is
$$
          -\frac{W-W_0}{2(U_5-U_6)}=\frac{58097}{115530}.
$$
An alternative of the original degree is
$$
 h\int_{\mathbb C}\left(Q_m^5-\frac{232388}{64607}Q_{m-1}^5\right)
                  e^{-t|P_{D-1}|^2}dm
          \ \longrightarrow\ \frac{674405}{37213632}a.
$$
Indeed the layer weights for the second polynomial are $W_{j+1}/4$ and its total is $W/4$. The coefficient subtracted is $4(W-W_0)/(W-W_1)$.

## 3. The dependence on the integer time

For $D=K(m+1+b)$ with fixed integer $b$, $K\ge\log_2m-C$, $K=o(m)$, take $t\ge1$, $th^2\to0$ and write $g_t=(4m\log2-\log t)2^{-K}$. With the same integral $L_{m,D}$ as in DepthBlock we have
$$
 \begin{aligned}
   L_{m,D}(t)&= W_b A(g_t)+(W-W_b)e^{-4t} A(g_1)+o(1),\\
   \partial_t^k L_{m,D}(t)&=(-4)^k(W-W_b)e^{-4t}A(g_1)+o(1)
                                                       \quad(k\ge1).
 \end{aligned}                                                       \tag{4}
$$
Here $k$ is fixed. In [DepthBlock §5](DepthBlock.md#5-where-bounded-terminal-values-stop) the displacement from $Kp$ is now $K(b-j)$. Only $j=b$ has displacement zero. On this layer the exponent off $M$ but below the first cutoff is asymptotic to
$$
        (\pi q/2)^2 16^{-b}\exp(2^K(G(w)-g_t)).
$$
Thus the weight still selects $g_t$ there. On the other layers the terminal mark tends to two in the surviving region. The derivatives follow by inserting $(-|P_{D-1}|^2)^k$ in the integrals, with the same tail bounds. The formula for $b=0$ holds also at square time. In particular the second formula in (1) also holds with $D=(m+1)\lceil2\log_2m\rceil$.

For arbitrary integers $D$ such that $D/(m+1)-\log_2m\to+\infty$ there is a more general form. Let $r_{m,j}$ be the signed remainder of $D$ modulo $p=m+j+1$ in $(-p/2,p/2]$ and put
$$
 Y(r,q)=
 \begin{cases}
  0&r=0,\\
  4&r>0,\\
  4\cos^2(\pi q/2^{1+|r|})&r<0 .
 \end{cases}
$$
For fixed $k\ge0$ and $t\ge1,\ th^2\to0$, with $0^0=1$,
$$
 \partial_t^k L_{m,D}(t)
       =a\sum_{j\ge-1,\ q\ {\rm odd}>0} C_{jq}
            (-Y(r_{m,j},q))^k e^{-tY(r_{m,j},q)}+o(1).              \tag{5}
$$
Indeed the upper exclusion above $g=0$ in DepthBlock uses $i=\lfloor\log_2m\rfloor+O(1)$ and still has at least one further block. On almost every $w\in M$ the all-time comparison in §3 there applies. The partial blocks follow their central marks with error $O_w(h)$. At zero remainder the terminal size is $O_w(h)$. At positive signed remainder the central values approach $-2$ or two since $4^{p/2}h=o(1)$. At fixed negative remainder use the cosine limit. When the negative remainder tends to minus infinity the central value approaches two by $4^{p-|r|}h=o(1)$. For fixed odd $q$ the positive values of $Y$ are bounded away from zero. Hence the replacement is valid also when $t$ grows, by passing to bounded or divergent subsequences. The same surviving-region estimate holds at the shortened times. The summation uses §6 there and (3).

One consequence when $t\to\infty$ is
$$
              L_{m,D}(t)= a\sum_{j\ge-1:\,m+1+j\mid D} W_j +o(1).
$$
For example $D=m(m+1)$ retains just $j=-1,0$ among fixed indices, since the remainder is eventually $j(j+1)$. Its multiplier is nine times the one at square time. Every finite nonempty set $S$ of indices can be selected by $D=\prod_{j\in S}(m+1+j)^2$. The remainder at any fixed $l$ is eventually $\prod_{j\in S}(j-l)^2$. In all these tests the changing scalar factors are evaluated. Substituting their values shows that the equations at different late times all retain the same unknown multiplier $a$.
