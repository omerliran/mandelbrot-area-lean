# Zeros and rotating straight lines

Informal argument, 29 December 2026. We use $P,A,B,H_\lambda,Y_\lambda$ from [Straight](Straight.md), with $m=d-1$, $d=2^{n+1}$, no ties. We show that the zeros of $P$ are strictly inside the disk, identify the distribution obtained by varying the directions of the lines, and count the possible tips on either side of every chord. These are finite identities.

## 1. The polynomial has no exterior or boundary zero

For every $\lambda\ne0$, $Y_\lambda$ is univalent on the open exterior. Indeed the image of its boundary consists of finitely many closed paths each lying in a straight line. Their union has empty interior. At a point outside it the winding number of the boundary about that point is zero, by adding the windings on the loops. Uniform continuity up to the circle allows the argument principle on an annulus with inner radius decreasing to one. Its outer boundary winds once, because of the simple pole at infinity. Thus there is exactly one preimage counting multiplicity. Two preimages or a multiple preimage of any other finite point would give the same problem on an open set, by the local mapping theorem.

Consequently $H_\lambda$ has no roots in the exterior. Its reciprocal symmetry and nonzero constant coefficient imply that all its roots lie on the circle. They are simple. In fact, a zero of order $r$ in an open gap gives a leading power $r+1$ for $Y_\lambda-Y_\lambda(z_0)$ at that point. A zero at a branch endpoint gives the power $r+1/2$ instead. Neither power can exceed two. To see this, locally absorb the analytic nonvanishing factor into a conformal change of coordinate. The exterior then contains arbitrarily small circular sectors with opening as near to $\pi$ as desired about the new origin. A power greater than two is noninjective on such sectors.

Put $G=z^2P$ and $\widetilde G=\bar\kappa G^\#$ using degree $m+2$. Thus
$$
           H_\lambda=\lambda G+\bar\lambda\widetilde G .
$$
We have $|G|>|\widetilde G|$ throughout the exterior. It holds near infinity, and equality gives a forbidden zero of some $H_\lambda$. At a boundary zero of $G$ the two terms both vanish, with $|G'|=|\widetilde G'|$ by reciprocity. Choosing the phase of $\lambda$ to cancel those derivatives would give a multiple zero of $H_\lambda$. This proves
$$
             P(u)=0\quad\Longrightarrow\quad |u|<1 .                  \tag{1}
$$

## 2. The averaged distribution of tips

Let $\lambda$ vary uniformly on the unit circle. Except at finitely many phases, none of the $m+2$ zeros of $H_\lambda$ coincides with a chord endpoint. At such a generic phase call the zeros tips, counting all angular positions. Each gives a reversal of direction in the interior of a straight piece.

The rational function $G/\widetilde G$ is a finite Blaschke product times a unimodular constant. Let $\Gamma$ be a continuous lift of its boundary argument to $\mathbb R$. Its derivative is
$$
     \Gamma'(\theta)=2+\sum_{P(u)=0}
                      \frac{1-|u|^2}{|e^{i\theta}-u|^2}>0 .
$$
The tips solve $G/\widetilde G=-\bar\lambda/\lambda$. Thus the expected counting measure of the tips is
$$
                d\nu(\theta)=\Gamma'(\theta)\,\frac{d\theta}{2\pi}.
$$
In particular
$$
        \nu(\mathbb T)=d+1,\qquad
        \int e^{2i\theta}\,d\nu(\theta)=\sum_{P(u)=0} u^2=W-C_n .     \tag{2}
$$
These identities follow by differentiating the factors of the Blaschke product and integrating the Poisson kernels.

In fact (2) for the second power holds **before** averaging. The top coefficient of $H_\lambda$ is $\lambda$. Its next two coefficients are those of $\lambda G$, since $\deg\widetilde G\le m-1$. Newton's identities give
$$
                 \sum_{H_\lambda(v)=0} v^2=\sum_{P(u)=0}u^2 .
$$

## 3. Counting on the two sides of any chord

Fix a nonexceptional phase as in §2. A loop maps along a line and reverses direction exactly twice, including any reversals at jumps. To prove this, use a real coordinate on the line. The function is continuous on the loop, nonconstant, and piecewise strictly monotone with finitely many pieces. A level strictly between its minimum and maximum, avoiding the finitely many critical and junction values, has at least two regular preimages. It has at most two. Indeed, at any such preimage the extension of $Y_\lambda$ is locally conformal and takes the exterior to one of the two sides of the line. Among three preimages two would take the exterior to the same side, violating univalence. A continuous piecewise monotone function with exactly two such preimages at each regular intermediate level has exactly two reversals. Its total variation is twice its range by counting crossings, so each of the two paths from a minimum to a maximum is monotone.

At a chord one of the two loops reverses and the other passes straight through. To check this, consider the rays starting at the common image of the paired endpoints. At each endpoint the ray of the outgoing gap is obtained from the ray of the incoming gap by a positive quarter turn, measuring both rays **from** the common image. This follows from the square-root behavior on the exterior half plane in the log coordinate. If the two incoming rays at the two endpoints are $v$ and $v'$, the two loops use the pairs $(v,iv')$ and $(v',iv)$. Since $v'=\pm i v$, exactly one pair consists of equal rays.

Let $I$ be the open counterclockwise arc from one endpoint to its partner. It comprises $r=d|I|/(2\pi)$ loops, using length in radians. Its side of the tree contains $r-1$ internal chords and one chord to the other side. There are $2r$ reversals. Of them $r-1$ occur at internal chords, and either zero or one occurs at the outgoing chord. Hence
$$
       \#\{\text{tips in }I\}=r+\mathbf1_{\{\text{loop on this side
                             passes at the outgoing chord}\}} .
$$
In particular
$$
       p_I:=\Pr(\text{pass on this side})=\nu(I)-r\in[0,1],
               \qquad p_{I^c}=1-p_I .                               \tag{3}
$$
Since no tip lies at a branch endpoint except at the excluded phases, one can use either open or closed arcs. The derivative of $\Gamma$ is positive, so the floor and ceiling of $\nu(I)$ describe the counts for a generic phase even without the tree argument. The tree determines which two consecutive integers these can be.

## 4. Boundary phase

Let $p(z)=P(z)/z^m$, nonzero on the closed exterior, and choose $\log p$ zero at infinity. For the oriented arc $I$ in (3), of length $\ell$ from $a$ to $b$, we have
$$
        \Gamma(\theta)=(d+1)\theta+2\Im\log p(e^{i\theta})+\text{constant},
        \qquad
        \Im(\log p(b)-\log p(a))=\pi p_I-\ell/2 .                    \tag{4}
$$
Indeed on the circle $\widetilde G=\bar\kappa z^{m+2}\bar G$ and $G=z^{m+2}p$, which gives the first equality. Subtract the two endpoint values and use (3).

It matters that (3) concerns a single side probability. The counts for different arcs are coupled since they use the same phase $\lambda$. Neither (3) nor (4) specifies the individual probabilities as functions of $t$. See [LogJumps](LogJumps.md) for the different jump law of the **limiting** logarithmic derivative.
