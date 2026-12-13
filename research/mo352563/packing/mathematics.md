# Mathematical checks for the MO-352563 solver

[Run the program](README.md) · [Mathematical proof](../proof.md) · [TeX source](../paper/paper.tex) · [Original interval solver](../solver.py) · [Formal verification record](../verification.md)

This note records the independent derivations used to check the implementation of Sections 1 and 2 and the additional bounds used to accelerate elimination. The global infimum, nonattainment and stability arguments are separate research results. A finite numerical sweep cannot prove them.

## From a packing to three inequalities

Use a similarity to send a longest side to $O=(0,0)$ and $B=(1,0)$. Orient it so the third vertex $H=(t,h)$ lies above the line and is closer to $O$ than to $B$, allowing ties. With base vector $u$ and apex displacement $d$ in the original frame,

$$
t=\frac{u\cdot d}{u\cdot u},\qquad
h=\frac{|\det(u,d)|}{u\cdot u}.
$$

This uses only field operations and a sign. The inverse map uses the two basis vectors $u$ and $\operatorname{sgn}(\det(u,d))(-u_y,u_x)$ and the original origin. The domain is $0<t\le 1/2$, $0<h$ and $h^2\le t(2-t)$. For the unit triangle let $A=|T|$ and $C=2A=h$. All matrices below are in this frame.

For fixed motion $Q$ and a separating direction, let $f$ take values $0,1,s$ on the ordered vertices $i,j,k$. Put $z=(1-s)i+sj$, $U=\operatorname{conv}(i,k,z)$, $V=\operatorname{conv}(j,k,z)$ and $R=Q^\mathsf T$. If $a_l$ is the outward edge normal opposite vertex $l$, weighted by edge length, the normals sum to zero. Translation of $P$ adds $a_l\cdot x$ to each support. The three available support differences sum to $2A-2M(P,T)$ by the mixed-area support formula. This must be nonnegative. It also suffices, since two incident side equalities determine a translation and leave that sum as the third slack.

The identity $C\nabla f=-a_j-sa_k$ follows by pairing both sides with $j-i$ and $k-i$. The normals of $U$ are $a_j,sa_k,C\nabla f$. Relative to $i$, the first two supports vanish when anchored and are nonpositive at every other fitting placement. Thus the minimum attainable maximum of $f$ is $2M(P,U)/C$. Applying the same computation at $j$ to $QP$ and $1-f$ gives $2M(P,RV)/C$. Their sum must be at most one. Including the two fit tests gives

$$
M(P,G_l)\le A,\qquad
G_1=T,\quad G_2=RT,\quad G_3=U+RV .
$$

At an endpoint $s=0$ or $1$, the inherited cyclic sequence has a zero-length edge and two opposite normals. Dropping both opposite normals would invalidate the calculation. An interior separator for arbitrary positive-area convex competitors exists by convex separation. Intersecting the triangle, its inverse isometric image and the two corresponding half-planes enlarges a competitor to a feasible polygon, so the polygon computation suffices for the optimum.

For $W=\sum w_l G_l$ with $w\ge0$, $\sum w_l=1$, bilinearity yields $M(P,W)\le A$. The planar mixed-area inequality gives $|P|\le A^2/|W|$. At an area-maximizing $W$, variation towards each generator gives $M(W,G_l)\le |W|$. Consequently $A W/|W|$ is feasible and attains the upper bound. Denote $D_{lm}=2M(G_l,G_m)$ and $v=w^\mathsf TDw=2|W|$. The scale factor is $C/v$ and the two pieces together cover $2C/v$. **The inner problem maximizes $v$ and the outer problem minimizes that maximum.**

The drawing uses the midpoint between $\max_{P_i} f$ and $\min_{(QP)_j} f$ after anchoring. This can differ from the level $s$ through the reference vertex. The solver intersects the actual level with the triangle to recover the line segment.

## Twelve charts and the mixed-area matrix

Swapping the pieces sends $f$ to $1-f$ and $Q$ to its inverse, so three unordered anchor pairs suffice. For $\sigma,\delta=\pm1$ set

$$
R=\frac{\sigma}{1+q^2}
\begin{pmatrix}1-q^2&-2\delta q\\ 2q&\delta(1-q^2)\end{pmatrix},
\quad 0\le s\le1,\quad -1\le q\le1 .
$$

The two column norms are one, their dot product is zero and $\det R=\delta$. The two signs of $\sigma$ cover opposite semicircles. For first column $(x,y)$ choose $\sigma x\ge0$ and $q=y/(\sigma+x)$. The endpoint overlap is deliberate. A seam can contain the only minimizing motion up to chart duplication.

Let $S(X,Y)=\sum_{n\in N(X)}\max_{y\in Y} n\cdot y=2M(X,Y)$. The triangles $U$ and $V$ each touch all three sides of $T$, and $|U|+|V|=A$. Expanding bilinearly gives

$$
D=\begin{pmatrix}
C&S(T,RT)&C+S(T,RV)\\
S(T,RT)&C&C+S(RT,U)\\
C+S(T,RV)&C+S(RT,U)&C+2S(U,RV)
\end{pmatrix}.
$$

The four sums give twelve maxima of three dot products. Reflections rotate the normals as vectors, even though the transformed boundary order reverses. The CAS checks each of the six entries independently from actual Minkowski sums and shoelace via
$2D_{lm}=2|G_l+G_m|-2|G_l|-2|G_m|$.

## Seven stationary systems

On a nonempty support $I$, write $M=(1+q^2)D$ and $B=M_{II}$. Solve the bordered system

$$
\begin{pmatrix}B&-\mathbf1\\ \mathbf1^\mathsf T&0\end{pmatrix}
\begin{pmatrix}w_I\\ c\end{pmatrix}
=\begin{pmatrix}0\\1\end{pmatrix}.
$$

For each $i\in I$ let $u_i$ be the determinant of $B$ with its $i$th row replaced by ones. By symmetry $u=\operatorname{adj}(B)\mathbf1$. Embed it in three coordinates with zeros off $I$. Expansion of the border gives $b=\sum u_i$ as the bordered determinant, and $B u_I=(\det B)\mathbf1$. For $b\ne0$ the weights are $u/b$ and the score in the original matrix is $\det B/((1+q^2)b)$. This argument does not divide by $\det B$.

An interior maximizer on its minimal support is stationary. If the border is singular, take a nonzero homogeneous solution $(d,\gamma)$. Then $\sum d_i=0$ and $Bd=\gamma\mathbf1$. Multiplication by the transpose of a stationary weight gives $\gamma=0$, so the quadratic is constant along $d$ until a proper face is reached. Singleton supports terminate the reduction. Nonsingular solutions with zero weights remain valid, and ties are recorded.

For each face the exact epigraph has two implications with $P=\det B-v(1+q^2)b$,

$$
 (b>0\land u\ge0)\Rightarrow P\le0,\qquad
 (b<0\land u\le0)\Rightarrow P\ge0 .
$$

The inequalities reverse together. A zero border activates neither implication. The code never requires the matrix to be negative definite or the maximizer to be unique.

The optional simplification checks an entire rectangle for a stationary feasible $w$ with $Dw\le(w^\mathsf TDw)\mathbf1$. This suffices for global inner optimality because for every other mixture $X$, $M(W,X)\le|W|$, hence $|X|\le|W|$. All needed signs must be certified by tensor Bernstein coefficients. Otherwise the seven implications are retained. The CLI flag `--all-faces` disables this simplification. Reconstruction always solves all seven systems.

## Rational cover and pruning

Start with $[0,1]\times[-1,0]$ and $[0,1]\times[0,1]$ on each chart. At a rectangle center fix a maximizing weight and a supporting vertex for each maximum. Keeping these vertices elsewhere can only decrease the entries of $D$. With nonnegative weights the resulting quadratic is a lower bound on the maximized score. A second bound uses the fixed weights $(1/2,1/2,0)$.

After multiplication by $1+q^2$, a frozen quadratic is polynomial of degree at most two in each variable. Its numerator and denominator can be expanded in the same nonnegative tensor Bernstein basis. In one dimension the coefficients from three samples at $0,1/2,1$ are $p_0,2p_{1/2}-(p_0+p_1)/2,p_1$. The middle coefficient of $1+q^2$ on $[c,d]$ is $1+cd>0$ on the initial half-intervals and their descendants. Thus the quotient is a convex combination of the coefficient ratios. Their minimum bounds the score from below. A positive lower bound $m$ gives the coverage upper bound $\min(1,2C/m)$. Otherwise the universal area bound one remains valid.

The best evaluated rational witness supplies a lower bound $L$. Initial directions use downward integer-root approximations and a small reflection search. Each candidate is reevaluated exactly. None of these starts is assumed optimal. After each split both closed children replace the parent. The transcript logs the split axis in allocation order and the sequence of parent indices. Replay reconstructs the whole cover from the 24 roots, recomputes the witness and every terminal upper bound, and checks the reported gap or CAD rectangles. Earlier discarded leaves remain safe when $L$ increases.

### An additional rotation bound near zero height

On chart $(0,1,-1,1)$ put $x=(1-q^2)/(1+q^2)$ and $y=2q/(1+q^2)$. Here $R$ is the negative of the rotation with cosine $x$ and sine $y$. Let $\alpha$ be the left endpoint of the $s$ interval. In the cyclic vertex order $V=(z,B,H)$, select $RH$ and $RB$ on the second and third normals of $U$. For the first normal allow the better of $RH,RB$. Direct expansion gives

$$
S(U,RV) \ge hx+(h^2-t(1-t))y+s\max(0,(1-t)y-hx)
\ge hx+(h^2-t(1-t))y+\alpha\max(0,(1-t)y-hx).
$$

On either side of the switch this last function has the form $a\cos\theta+b\sin\theta$ with $a\ge0$ and $\theta=2\arctan q\in[-\pi/2,\pi/2]$. At any interior stationary point the value is $a/\cos\theta\ge0$ and the second derivative is its negative. A zero stationary value makes the branch constant. Hence the minimum is bounded from below by the least of the two endpoint values and the switch value $h\sqrt{(1-t)^2+h^2}$. Including the switch outside the interval is conservative. The square root is rounded down to an exact rational using integer square root. If the resulting lower bound is $m$, the third singleton alone gives $v\ge D_{33}\ge h+2m$. This extra bound avoids many subdivisions at the same contact switch.

### Algebraic inputs

For rational inputs pruning uses the original triangle. For algebraic inputs the kernel first constructs a rational proxy apex $(t',g)$ and an exact $\epsilon$ with $|t-t'|+|h-g|\le\epsilon$. It verifies that inequality again before elimination. If the normalized coordinates are rational, $\epsilon=0$. Otherwise the proxy rounds down on a decimal grid of at least 40 places, refined for small altitudes.

For a fixed direction, vertices of $T,U,V$ move by at most $\epsilon$. True vertex and edge norms are at most one on the normalized domain. Edge normals move by at most $2\epsilon$, hence proxy normal norms are at most two for $\epsilon\le1/4$. Orthogonal maps preserve these bounds. The difference in a support dot product is at most $2\epsilon\cdot1+2\epsilon=4\epsilon$. A maximum has the same error bound. A sum of three has error at most $12\epsilon$. The worst matrix entry is $D_{33}$, whose error is at most $\epsilon+2(12\epsilon)=25\epsilon$. The same bound applies after taking a simplex combination and the maximum over weights.

Let $U_b$ be a proxy coverage upper bound for one rectangle. The true score there is at least $2g/U_b-25\epsilon$, whereas the true score at the proxy witness is at most $2g/L+25\epsilon$. **Only a strict inequality** $2g/U_b>2g/L+50\epsilon$ discards a CAD box. The remaining boxes are enlarged to a bounding rectangle per chart. Early stopping can increase the cost of CAD but cannot remove a possible minimizer. The proxy is never used in place of the original input for the exact projection or geometry.

## Projection, lifting and checks

1. On each surviving rectangle, form the twelve triples of dot products multiplied by $1+q^2$. Eliminate dominated vertices only when coefficient signs establish the comparison over the whole box. Enumerate the remaining weak support comparisons, sharing identical tests. At ties either choice gives the same matrix. Mathematica computes a cylindrical description of each nonempty domain and separately checks that the uncovered part of the rectangle is empty.
2. Intersect each domain with the face inequalities and $2h\le v\le v_{\rm cap}$. The lower endpoint follows from the area bound. The upper cap rounds $2g/L+25\epsilon$ **up** on a rational grid. It need only include one feasible score. Bernstein sign tests also remove face implications that are identically true throughout the allowed range.
3. Project $\exists(s,q)$ onto $v$ using `CylindricalDecomposition`. Take the union of the projected sets. Minimize the coordinate on that one-dimensional set and require exact membership of the endpoint. Substitute it back into a realizing region, decompose in $(s,q)$, obtain an exact instance, and check every constraint at the lift. A single returned Boolean formula can encode several cells. The interface identifies the region and shows the formulas. Its sampled contact map is illustrative and can miss lower-dimensional cells.
4. If $t=1/2$ or $(1-t)^2+h^2=1$, a reflection splits the isosceles triangle into equal halves. Here a singleton equality projection at $v=2h$ and the universal coverage cap suffice. Its seven-face and physical checks are identical to the general case.
5. Convert the directions and vertices to a common algebraic number field. For rational data a linear support equality can express $s$ in $\mathbb Q(q)$. The code uses such an expression only after an exact equality test against the lift. Otherwise it constructs the field directly. Recover the seven scores, verify the maximum against the projected $v$, build the Minkowski sums, anchor the pieces and check orthogonality, congruence, containment, separation and area. Minimal polynomials are stored with coefficients in increasing degree and rational isolating intervals, checked with `CountRoots`. A rational root is given by equal endpoints.

A failed equality, incomplete quantifier elimination or resource limit supplies no exact certificate. In particular there is no test that promotes a narrow rational interval to a CAS result.

## Strategy comparisons and verification cases

Let $a^2=t^2+h^2$, $b^2=(1-t)^2+h^2$. The strategy layers evaluate four explicit feasible constructions numerically. For the perpendicular reflection put $X=1-2t$. Horizontal overlap changes slope at relative height $(1-c)/X$ and ends at $(2-c)/(1+X)$. Setting twice the first height equal to the second gives $c=2/(2+X)$ and the same coverage. Symmetry handles $X=0$. In the glide construction, swapping the unit rays preserves their Gram matrix. Dividing twice the pentagon area $r/(r+3)$ by the triangle area $r/2$ gives $4/(3+r)$, with $r=b/a$ or $1/b$.

For the half-angle motion let $D_0=2\cos\theta$, where $2\theta$ is the interior angle at $B$. The cosine law gives $D_0^2=2+2(1-t)/b$. The two pieces together have area $2 D_0^2 b^2 \sin\theta /((1+b)^2+2D_0 b)$ from the oblique-coordinate integration in Section 2.3. Dividing by $D_0 b\sin\theta/2$ yields $4z/(1+2z)$ with $z^2=2b(1-t+b)/(1+b)^4$. These same directions seed the numerical search. The search also explores the rest of the charts.

### Comparing a certified optimum with the four constructions

Write $f$ for the exact coverage, $p=4-3f$, $r=4-2f$. All the quantities being squared below are nonnegative because $0<f\le1$. The signs of $f$ minus the corresponding construction equal the signs of

$$
 f(3-2t)-2,\qquad f^2 b^2-p^2 a^2,\qquad
 f^2-p^2 b^2,\qquad f^2(1+b)^4-2r^2 b(1-t+b).
$$

The final expression has the form $u+v b$ with $u=f^2(1+6b^2+b^4)-2r^2 b^2$ and $v=4 f^2(1+b^2)-2r^2(1-t)$. For opposite signs of $u,v$ its sign is $\operatorname{sgn}(u)\operatorname{sgn}(u^2-v^2 b^2)$. The other cases use the signs directly. All four tests stay in the working number field. The kernel checks each sign, records ties, and independently requires $128-(18-7f)^2>0$ to check the strict inequality $f>K$. The results are included in replay.

### The limiting abscissa

For Exact CAD the sweep uses $d=(1+2\sqrt2)/7$, $t_0=1-d$ with no decimal substitution. In the seven cases $h=10^{-j}$, $1\le j\le7$, the CAS finds degree-eight coverage values. The sign checks identify the half-angle rotation as attaining each optimum. This is an exact computation for seven individual triangles. It does not establish that the rotation remains optimal on an interval of heights.

There is a useful analytic comparison for the graph. Writing $B=1-t$ and $w=h^2$, at $(B,w)=(d,0)$ Section 4.4 gives $Z=z^2=4d^2/(1+d)^4$ and $\partial_w Z=(3-5d)/(1+d)^5$. Differentiating $H=4\sqrt Z/(1+2\sqrt Z)$ gives

$$
 H(t_0,h)=K+\frac{1696\sqrt2-2395}{98}\,h^2+O(h^4).
$$

This coefficient is approximately $0.0357775692323388$. The symbolic tests check the derivatives and coefficient for $H$. In the table the reported scaled gap is $(F-K)/h^2$ for the selected input. Exact-mode plot values use midpoints of rational isolating intervals of width at most $2^{-128}$, evaluated in 60-digit decimal arithmetic. The graph is a rounded view. The JSON retains the algebraic roots, their isolators and the individual CAD computations.

### Regression cases

| Input | Independent check |
| --- | --- |
| $(0,0),(10,0),(4.2,6.7)$ | The projected optimum has coverage polynomial $6053F^2-18759F+12506$ and the root in $(0,1)$ equals $4/(3+\sqrt{7853/6253})$. All four adjacent support regions reach the minimum. The literal and simplified epigraph paths agree. |
| $(2,5),(2,-3),(-4,5)$ | Coverage $48/49$ lies on the $q=\pm1$ seam. Both signs occur in the projection. |
| $(0,0),(1,0),(227/500,1/25)$ | The degree-five coverage root is isolated above $956025/10^6$. All four formula scores lie strictly below that rational by exact comparisons. A search restricted to the named constructions would miss this optimizer. |
| $t=1/2$, $h=\sqrt3/2$ or $t=1/5$, $h=3/5$ | The area cap is attained, with singular face systems present. No division by a vanishing determinant is needed. |
| $t=0.45308183932$, $h=10^{-6}$ | The exact coverage root interval overlaps a separately computed rational coverage enclosure. |

[Symbolic tests](tests/identities.wls) check the chart and normal identities, determinant formulas on a generic symmetric matrix, both signs in the face tests, the two frozen rotation branches, segment cases and an isolated lift. [Python tests](tests/test_engine.py) compare the closed formulas with independent SymPy bordered solves, check the numerical search against rational direction samples and reject damaged transcripts. [Kernel tests](tests/test_cad.py) use SymPy for independent real-root counts. Shapely checks on rounded polygons and browser tests are numerical and integration checks only.

The certificate is a replayable computation. The formal proof in the [Lean project](../../../VibeMath/Solution.lean) has its own scope. No claim is made that the implementation, these pruning refinements, the CAS, or any exported JSON has been checked by Lean.
