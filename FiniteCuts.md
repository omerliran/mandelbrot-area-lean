# Resolving the angular problem at finite depth

Informal proof for review, December 28, 2026. The linear condition below is solvable uniquely at a single angle. The construction recovers the exact coefficients in §5 and gives area sums converging to $|M|/\pi$. Evaluating the limit by a finite expression remains open. Write $dm=dA/\pi$ for normalized plane area.

Fix $t$, put $W=e^{2it}$, and let $T_m=2^m$. Record the first $m$ signs in [LinearCuts](LinearCuts.md) and keep the terminal angular variable
$$
   (\sigma_0,\ldots,\sigma_{m-1},v)
      =\big((\operatorname{sgn}\sin(2^j u-t))_{0\le j<m},e^{i T_m u}\big).
$$
The outputs are independent and uniform under uniform $u$, and the map is one-to-one up to null sets by choosing the lifts in reverse order.

Solve at this single fixed angle for $T_m$ bounded holomorphic functions $X_\sigma(v)$ of $v$ in the unit disk. Their boundary values combined according to the displayed rule give $Y(u)$. The entire condition is
$$
                       P_{\ge0}Y=e^{iu}.                             \tag{1}
$$
There is exactly one solution. In particular no time frequency condition is required at finite depth.

## 1. A finite moment identity

If $Y$ solves the homogeneous problem, every power $Y^k$, $k\ge1$, has strictly negative angular frequencies, by boundedness. Conditional expectation onto $v$ retains only multiples of $T_m$. This means that $T_m^{-1}\sum_\sigma X_\sigma(v)^k$ has only strictly negative frequencies in $v$. But it is holomorphic in the disk, hence zero. At each $v$ the first $T_m$ power sums now force all values to vanish by Newton's identities.

For a solution of (1), the same argument gives constant power sums through order $T_m-1$. At order $T_m$ the normalized sum is $v$ plus a constant. Thus the $X_\sigma(v)$ are the roots of $Q_m(z)-v$ for a monic polynomial $Q_m$ independent of $v$.

## 2. Iteration with prescribed critical values

The solution is constructive. Start with $Y_0(z;W)=z$, $Q_0(z;W)=z$ and set
$$
 C_m(W)=Y_m(W;W),\qquad
 Y_{m+1}(z;W)^2=Y_m(z^2;W)-C_m(W),\qquad
 Q_{m+1}(z;W)=Q_m(z^2+C_m(W);W).                                  \tag{2}
$$
Use the square root with leading term $z$. Then
$$
  Q_m(Y_m(z;W);W)=z^{2^m},\quad
  Q_m(C_m(W);W)=W^{2^m},\quad
  Q_{m+1}(0;W)=W^{2^m}.
$$
In particular all critical values of $Q_m$ are among $W,W^2,\ldots,W^{2^{m-1}}$, by the derivative chain rule. The critical point introduced by the factor at level $j$ has value $W^{2^j}$ and contributes $2^{m-1-j}$ occurrences counting multiplicities of the lifted points.

The construction works holomorphically on $|W|>1$, $|z|>\sqrt{|W|}$. Each $Y_m$ is odd and univalent in $z$. Indeed the radicand has no zero there by injectivity of the previous inverse at $z^2,W$ and gives a jointly holomorphic square root by normalization at infinity. After division by $z^2$ there is zero winding on every closed path. Scale $z$ along the path by a large positive factor so that the quotient is uniformly near one. This deformation stays in the domain. Equality of two outputs forces equality of the squared inputs, and the opposite possibility is excluded by oddness and nonvanishing. The functions $C_m$ are holomorphic for $|W|>1$ with leading term $W$. To see the latter uniformly in $m$, use the area theorem for an odd univalent function outside the radius $\sqrt{|W|}$ on the diagonal. It gives $C_m(W)=W+O(1)$ for $|W|\ge2$.

Each $C_m$ has a continuous extension to $|W|=1$ by induction. The cluster set at any boundary point is connected and consists of roots of a fixed polynomial by (2). It is bounded by the monic root bound, hence a singleton. On $|W|=1$ we have $|C_m|\le2$ by induction, since $|z|>2$ would grow strictly under each successive squaring plus a shift of modulus at most two. The maximum principle gives $|C_m(W)|\le2|W|$ for $|W|\ge1$. At $|W|=1$ the $Y_m$ are again odd normalized exterior inverses by continuity on the open exterior. They extend to the circle by the same finite root argument.

Write $W=w^2$, $w=R e^{it}$. For $R>1$ the roots of $Q_m(z;W)=v$, $|v|\le1$, can be labeled by the $m$ initial signs at infinity. In fact the successive positions $z_0,\ldots,z_{m-1}$ before the terminal value $z_m=v$ satisfy
$$
       z_j^2=z_{j+1}-C_{m-1-j}(W),\qquad z_j\sim i\sigma_j w
                       \quad(R\to\infty).
$$
These germs are single valued on $|w|>1$, $|v|\le1$ by simplicity and trivial monodromy at infinity. They extend continuously at $|w|=1$, by the connected cluster argument in the product domain. In particular the limiting functions remain bounded and holomorphic in the open disk in $v$.

For $m\ge1$ fix $u$ with $e^{i2^m u}$ different from each $e^{i2^{j+1}t}$ for $0\le j<m$. Continue $Y_m(\rho e^{iu};W)$ from infinity to $\rho=1$ for $R\ge1$. The critical values exclude collisions all along this path. The result is the branch with terminal value $e^{i2^m u}$ and the signs of the initial coding rule. To verify this, the label is constant in $R>1$ by simplicity. As $R\to\infty$ the next position differs from $\rho^2 e^{2iu}$ by $O(R)$ uniformly in $\rho\ge1$. Above $2R$ in the next input modulus use the exterior area theorem as in LinearCuts §2. Below $2R$, an input of modulus greater than $4R$ remains greater than $4R$ after each squaring plus a shift of modulus at most $2R^2$ and grows at least as fast as repeated squaring divided by two at each step. This is inconsistent with an exterior input of modulus at most $2R$ at the same stage, upon comparing terminal values. Thus comparison with the square root of $\rho^2 e^{2iu}-w^2$ gives the first sign exactly as in LinearCuts, and the later ones by the same argument at each subsequent position. Passing to $R=1$ proves the claim. It follows that (1) holds with $Y(u)=Y_m(e^{iu};W)$.

## 3. Exponential accuracy of the residual and the exterior diagonal

Take the value at terminal zero of every sheet, $B_m(w,\sigma)=X_\sigma(0)$, including the dependence on $W=w^2$. This uses only the first $m$ signs. It is an admissible input for LinearCuts, with a simple pole at most and boundary norm at most two. For every fixed $t$,
$$
   \int |B_m(e^{it},\sigma_t(u))-Y_m(e^{iu};e^{2it})|^2
                                        \frac{du}{2\pi}\le 2^{-m}.  \tag{3}
$$
Indeed for each branch the angular mean square about its constant term is at most $\int_{|v|<1}|X_\sigma'(v)|^2dm(v)$ by power series. The images of these disks are disjoint and cover $|Q_m|<1$ by the critical value computation. The exterior image of $Y_m$ covers $|Q_m|>1$, since all $2^m$ possible exterior lifts give distinct points by univalence. The total normalized area of the disks is therefore at most one by the area theorem. Now average over the $2^m$ branches.

Consequently $\|A B_m-e^{iu}\|_2\le 2^{-m/2}$ in the notation of LinearCuts. Weak compactness and uniqueness prove weak convergence to $X$, and (3) of LinearCuts gives
$$
         \mathbb E|B_m(iR)-X(iR)|^2
                           \le \frac{8R^3}{R-1}\,2^{-m/2},
                  \qquad R>1 .
$$
By averaging the first square equation over the labels, for $m\ge1$,
$$
                      -\mathbb E B_m(w)^2=C_{m-1}(w^2).
$$
Thus $C_m$ tends to $\Psi$ on the negative real exterior radius and hence locally uniformly on $|W|>1$ by normality. This argument also constructs the infinite linear solution from bounded finite problems.

## 4. Strong convergence, including the angular half derivative

Write
$$
   Y_m(e^{iu};e^{2it})=e^{iu}+\sum_{k\ge1} y_{m,k}(t)e^{-iku}
$$
and let $y_k$ be the corresponding coefficients of $\mathcal U X$. The area theorem gives $\sum k\|y_{m,k}\|_2^2\le1$ and, more precisely, the deficit is the mean of $|\{|Q_m|<1\}|/\pi$ in $t$. The limiting coefficients satisfy **equality** by (4) of LinearCuts and [typical nullity](MandelbrotArea/FaberPullInteriorIdentity.lean) for the filled Julia set at a parameter landing. The doubled angle is still uniform.

By §3, the angular series converge weakly in joint $L^2$ to $\mathcal U X$. Thus the vectors $(\sqrt{k}\,y_{m,k})_{k\ge1}$ converge weakly to $(\sqrt{k}\,y_k)_{k\ge1}$, by first testing finite sequences and using the uniform bound. The limit attains the upper norm bound, so
$$
     \sum_{k\ge1} k\|y_{m,k}-y_k\|_2^2\longrightarrow0,\qquad
     \int \frac{|\{|Q_m(\cdot;e^{2it})|<1\}|}{\pi}\,
                              \frac{dt}{2\pi}\longrightarrow0.      \tag{4}
$$
In particular $C_{m-1}(e^{2it})=-2y_{m,1}(t)$ converges to $\Psi(e^{2it})$ in $L^2$. By (3) and the isometry, $B_m\to X$ strongly in the original Hilbert space. This proves convergence with the weight in the angular index $k$. The area weight is in the **time** Fourier index of $y_1$. Exchanging these weights would require a separate argument.

## 5. The exact part of the area at depth $m$

Let $x=W^{-1}$ and $y=W/z^2$. Write $Y_m(z;W)=z H_m(x,y)$ and $A_m(x)=x C_m(1/x)=H_m(x,x)$. The recurrence becomes
$$
     H_0=1,\qquad H_{m+1}(x,y)^2=H_m(x,xy^2)-y H_m(x,x).
$$
Let $H(x,y)$ have the same meaning for $\psi_{\Psi(W)}(z)$, and put $A(x)=x\Psi(1/x)$. These functions are holomorphic for $|x|,|y|<1$. At $x=0$ removability follows from the area theorem in the scaled exterior variable. The critical value has external coordinate $W$, so $H(x,x)=A(x)$ and $H$ satisfies the stationary equation. In particular $H(0,y)=\sqrt{1-y}$.

Set $\delta_m=H_m-H$. Then $\delta_m$ is divisible by $x^m y$ in the bidisk and
$$
 A_m-A=\frac{(-1)^m}{2^{m+1}}x^{m+1}+O(x^{m+2}),\qquad
 [x^m]\delta_m=\frac{(-1)^m}{2^{m+1}}y\sqrt{1-y}\quad(m\ge1).       \tag{5}
$$
Indeed $[y]\delta_0(0,y)=1/2$. If $[x^m y]\delta_m=e_m$, the numerator of
$$
     \delta_{m+1}=\frac{\delta_m(x,xy^2)-y\delta_m(x,x)}{H_{m+1}+H}
$$
has term $e_m x^{m+1}(y^2-y)$ at the first possible degree in $x$, and the denominator there is $2\sqrt{1-y}$. Thus $e_{m+1}=-e_m/2$, as claimed.

There is a direct area consequence at finite depth. The first $m$ positive Taylor degrees of $A$ are exact, so
$$
 a_m^{\rm cut}=1-\sum_{n=2}^m(n-1)|[x^n]A_m|^2
                  \ \downarrow\ a=\frac{|M|}{\pi}.
$$
One can instead use every Taylor degree with a moving radius. Put $r_m=\exp(-1/\sqrt m)$. Then
$$
     \lim_{m\to\infty}\sum_{n\ge0}(1-n)r_m^{2n}|[x^n]A_m|^2=a.
$$
Indeed $|A_m|,|A|\le2$ in the disk. Hence replacing $A_m$ here by $A$ costs at most $8(m+1)e^{-2\sqrt m}$ by Parseval and (5), and the sum for $A$ converges absolutely even at radius one. This controls the replacement alone. It supplies no comparable rate for taking the radius to one and no finite evaluation of the result.
