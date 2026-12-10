# Two congruent convex pieces in a triangle

This is a proposed solution to [MathOverflow 352563](https://mathoverflow.net/questions/352563).
The argument below is mathematical. The [verification notes](verification.md) specify which parts
have also been checked in Lean, which use exact computer algebra, and which are experiments.

Write $|C|$ for planar area. Let $F(T)$ be the greatest fraction of a nondegenerate triangle
$T$ covered by two congruent convex subsets with disjoint interiors. Reflections are allowed.
We may take closures, since a bounded convex set with interior has boundary of area zero,
and taking its closure preserves its interior. Lower-dimensional sets cannot be optimal.

**Theorem.** Every triangle has an optimal pair. Section 1 gives a construction from the
three vertices, using a quadratic problem with seven faces and a real algebraic calculation
in two direction parameters. There is **no worst nondegenerate triangle**. More precisely, put

$$
 d=\frac{1}{2\sqrt2-1}=\frac{1+2\sqrt2}{7},\qquad
 K=\frac{2}{1+2d}=\frac{18-8\sqrt2}{7}=0.955184500145\ldots .
$$

Then

$$
 F(T)>K\quad\text{for every }T,\qquad
 \lim_{h\downarrow0}F\bigl(\operatorname{conv}\{(0,0),(1,0),(1-d,h)\}\bigr)=K .
$$

Thus the supremal waste is $(8\sqrt2-11)/7$, about $4.48155\%$.
Section 4.4 characterizes *all* sequences approaching this bound and gives the
order of the coverage gap in terms of the apex coordinates.
In particular the second existential quantifier in the
[LeftToSolve statement](https://github.com/lefttosolve2/open-math-agents/blob/55c791c2ece3f6cb9f68cc196e88a9569b7d6ed6/statements/mo-352563.lean)
would fail. The proof of the sharp constant in Sections 2–4 is independent of the
mixed-area algorithm and the computer certificate in Section 5.

## 1. Constructing the two pieces for a given triangle

### 1.1. The directions and three auxiliary polygons

Let $A=|T|$. Fix the orthogonal linear part $Q$ of the motion carrying the first piece
to the second, and a direction of separation. Translation of either copy is free.
Normalize the affine functional $f$ perpendicular to a separating line to have range
$[0,1]$ on $T$, with the first piece on the low side. Label the vertices $i,j,k$ so that

$$
 f(i)=0,\qquad f(j)=1,\qquad f(k)=s\in[0,1].
$$

Every such choice is available. The line through $k$ is only a reference line.
The actual separation level will be chosen later. Put

$$
 z=(1-s)i+sj,\quad U=\operatorname{conv}\{i,k,z\},\quad
 V=\operatorname{conv}\{j,k,z\},\quad R=Q^{\mathsf T}.
$$

Form three polygons using Minkowski addition, $X+Y=\{x+y:x\in X,y\in Y\}$,

$$
 G_1=T,\qquad G_2=RT,\qquad G_3=U+RV.
$$

Choose weights $w_l\ge0$, $\sum_l w_l=1$, maximizing the area of
$W=\sum_l w_lG_l$. With the two directions fixed, the answer is

$$
 \boxed{\quad P=\frac{A}{|W|}W,\qquad \text{coverage}=\frac{2A}{|W|}.\quad}
$$

Translate $P$ to touch both side lines through $i$, and independently translate $QP$
to touch both side lines through $j$, always touching from inside the corresponding
wedges. These are the requested pieces for these directions. The global choice of
directions is given in Section 1.3.

### 1.2. Why this construction is optimal

Write $M(C,D)$ for mixed area, normalized by $M(C,C)=|C|$. We use the planar identities

$$
 |C+tD|=|C|+2tM(C,D)+t^2|D|,\qquad
 2M(C,D)=\sum_{a\in N(D)} h_C(a),\qquad
 M(C,D)^2\ge |C|\,|D|.
$$

Here $h_C(a)=\max_{x\in C}a\cdot x$, and $N(D)$ is the list of outward normals of
a polygon $D$ weighted by edge length. For a counterclockwise edge $(x,y)$ its weighted
normal is $(y,-x)$. A segment contributes the two opposite normals. Mixed area is
symmetric, bilinear for nonnegative Minkowski combinations, and translation invariant in
each argument. For polygons the edge vectors of a sum are the merged cyclic lists of
edge vectors, giving the quadratic area formula by shoelace. The linear coefficient is
also the first variation from displacing the edges of $D$ by the supports of $C$.
The inequality follows by applying Brunn–Minkowski to $C+tD$ and comparing the linear
terms. Segments follow by continuity. See [Mixed areas in the plane, §19](https://math.ucdavis.edu/~deloera/TEACHING/MATH114/convexitythylarge.pdf#page=82).

It suffices throughout to consider polygons. Indeed, for a pair $C,gC$, separate
the interiors by a line and take opposite closed half-planes $H_-,H_+$. The closures
lie on the designated sides. Enlarge $C$ to

$$
 T\cap g^{-1}T\cap H_-\cap g^{-1}H_+ .
$$

Its image and itself remain feasible. This intersection has at most eight sides.

For the fitting calculation let $a_i,a_j,a_k$ be the weighted normals of $T$
opposite the indicated vertices. They sum to zero. The three supporting inequalities
for a translate $P+v$ are $a_l\cdot v\le h_T(a_l)-h_P(a_l)$. Their right sides sum
to $2A-2M(P,T)$. Therefore a translate fits exactly when $M(P,T)\le A$.
For sufficiency solve the two equalities at the sides through $i$. They have independent
normals and the remaining inequality follows from the sum.

Among fitting translates this placement minimizes $\max_{x\in P+v} f(x)$.
In fact, $2A\nabla f=-a_j-sa_k$, as can be checked against $j-i$ and $k-i$.
For the anchored translate $P_i$ the two incident supports relative to $i$ are zero.
The three weighted normals of $U$ are $a_j,sa_k,2A\nabla f$. It follows that

$$
 \min_{v:P+v\subset T}\max_{x\in P+v} f(x)=\frac{M(P,U)}{A}.
$$

For any other placement, both incident supports relative to $i$ are nonpositive,
which proves the minimum assertion. Apply the same calculation to $QP$, $1-f$ and
$j$. The two copies can be separated precisely when the sum of the two minima is
at most one. Including the two fitting constraints, this gives **three necessary and
sufficient inequalities**

$$
 M(P,G_l)\le A\qquad(l=1,2,3).
$$

This also proves the formulas at $s=0,1$ by allowing a zero edge and a doubled segment.

For every feasible $P$, bilinearity gives $M(P,W)\le A$, whence
$|P|\le A^2/|W|$. Conversely, the right derivative at zero of
$|(1-t)W+tG_l|$ is $2(M(W,G_l)-|W|)$ and is nonpositive by maximality of $W$.
Thus $AW/|W|$ satisfies all three inequalities and attains the bound.
The denominator is positive since $G_1=T$ is an available choice.

### 1.3. Finite selection of the directions

Here are explicit algebraic steps for obtaining an exact optimizer, including tied or
singular cases. For rational or real algebraic vertices they use only exact arithmetic,
sign tests, and real root isolation. For arbitrary real input they have the usual
interpretation over the ordered field generated by the input, with exact sign tests.

1. Enumerate the three unordered pairs $i,j$, fixing one order for each.
   Interchanging the copies replaces $Q$ by its inverse and $f$ by $1-f$.
   For each pair enumerate $\sigma,\delta\in\{-1,1\}$ and use
   $0\le s\le 1$, $-1\le q\le 1$ with
   $$
   R=\frac{\sigma}{1+q^2}
   \begin{pmatrix}1-q^2&-2\delta q\\2q&\delta(1-q^2)\end{pmatrix}.
   $$
   These charts cover the full orthogonal group, including reflections.
2. Compute $D_{lm}=2M(G_l,G_m)$ using support maxima over vertices.
   In particular, with $C=2A$,
   $$
   D_{11}=D_{22}=C,\quad D_{12}=2M(T,RT),\quad
   D_{13}=C+2M(T,RV),\quad D_{23}=C+2M(RT,U),\quad
   D_{33}=C+4M(U,RV).
   $$
   For example $M(T,U)=A$ because $U$ touches every side of $T$.
   Each nonconstant mixed area here uses just three maxima of three dot products.
3. Maximize $w^{\mathsf T}Dw=2|W|$ on the weights simplex. For each of its
   seven nonempty faces, restrict to that support $I$ and solve
   $D_{II}w_I=c\mathbf 1$, $\mathbf 1^{\mathsf T}w_I=1$. Keep nonsingular
   solutions with nonnegative weights, including the one-point faces.
   If the system is singular and there is an interior stationary point, a nonzero
   perturbation $v$ in its kernel satisfies $\mathbf 1^{\mathsf T}v=0$ and
   $D_{II}v=\gamma\mathbf 1$. Multiplication by $w_I^{\mathsf T}$ gives
   $\gamma=0$. The value stays constant until a smaller face is reached.
   The largest retained value $c$ is therefore the exact answer to this inner step.
4. **Minimize** this largest value over the charts. To do so by a finite root
   calculation, partition by the signs of the support comparisons, the linear
   system determinants, and the weight numerators and denominators in step 3.
   Introduce a value variable $v$ and impose $c\le v$ for **every** retained
   candidate, clearing denominators with their known signs. Run a sign-invariant
   cylindrical algebraic decomposition with $v$ as the base coordinate and
   $s,q$ lifted over it. Keep the first feasible point on the $v$ axis across
   the charts, and lift to a sample $(s,q)$ there. Equality cells must be included.
   This minimum exists since the matrix is continuous and the chart and simplex
   are compact. Recover a maximizing weight by step 3 and anchor the two polygons
   as in Section 1.1. The optimal fraction is $2C/v$.

This is a finite construction without a guessed contact pattern or an oracle for the
original packing problem. For background on the elimination step see
[Basu, *Algorithms in Real Algebraic Geometry*, §2](https://arxiv.org/abs/1409.1534).
The accompanying [solver](solver.py) uses the same inner calculation and implements
a faster certified approximation to step 4 by rational subdivision. Section 5 gives
an example where subdivision plus an algebraic local check certifies the exact value.

## 2. Every nondegenerate triangle strictly beats K

Normalize the longest side to $[(0,0),(1,0)]$ and the third vertex to $(t,h)$
with $0<t\le1/2$ and $h>0$, reflecting if necessary. Write

$$
 a^2=t^2+h^2,\qquad b^2=(1-t)^2+h^2,\qquad a\le b\le1.
$$

We use three families of packings. The glide and perpendicular reflection, and a
numerical half-angle rotation, appeared in the [agent notes](https://lefttosolve.com/p/mo-352563/agent.txt)
of @davidNbreslauer and @jdnsjxhbsjdhj. We include the details since a claimed
bound for a restricted family alone does not determine $F(T)$.

### 2.1. Perpendicular reflection

Let $X=1-2t\ge0$. Reflect horizontally by $(x,y)\mapsto(c-x,y)$.
The intersection of the two triangles is symmetric and convex. Its halves
are a feasible pair. At relative height $v=y/h$, the original section has length
$1-v$ and doubled midpoint $1-Xv$. Thus the fraction of overlap is

$$
 J(c)=2\int_0^1(1-v-|1-c-Xv|)_+\,dv, \qquad w_+=\max(w,0).
$$

The maximum is $P=2/(2+X)=2/(3-2t)$ at $c=P$. To see this, moving $c$
into $[1-X,1]$ only decreases the absolute difference. If $X=0$, the answer is
immediate. Otherwise on that interval the absolute difference changes branch at
$v_0=(1-c)/X$, and the overlap ends at $v_1=(2-c)/(1+X)$.
The integrands without the factor two are $c-(1-X)v$ on $[0,v_0]$ and
$2-c-(1+X)v$ on $[v_0,v_1]$. Consequently $J'(c)=2(2v_0-v_1)$,
which changes from positive to negative at $P$. Integration there gives $J(P)=P$.
We will also need this upper bound in the thin limit.

### 2.2. Angle-bisector glide

At any vertex take oblique coordinates $(u,v)$ along the two unit side rays.
Scale the side lengths to $1,r$ with $r\ge1$. The triangle is
$u,v\ge0$, $u+v/r\le1$. Put $k=(r-1)/(r+3)$ and take the convex hull of

$$
 (0,0),\ (1,0),\
 \left(\frac{r+2}{r+3},\frac r{r+3}\right),\
 \left(\frac2{r+3},\frac{r+1}{r+3}\right),\ (0,k).
$$

Its mate is given by $(u,v)\mapsto(v,u+2k)$. Interchanging the unit rays is a
Euclidean reflection. Checking the five vertices puts the first hull in the triangle
with $v-u\le k$ and the image in the triangle with $v-u\ge k$.
The shoelace sum (twice coordinate area) is $2r/(r+3)$. The common Jacobian
cancels, giving coverage $4/(3+r)$. The choices $r=b/a$ and $r=1/b$
give $4a/(3a+b)$ and $4b/(3b+1)$.

### 2.3. Half-angle rotation with explicit pentagons

Use the vertex between lengths $1,b$ as origin. Let $e_0,e_1,e_2$ be unit
vectors along the first ray, its internal bisector, and the second ray. Let $2\theta$
be the angle there. Set

$$
 D=2\cos\theta,\quad e_0+e_2=De_1,\quad
 N=(1+b)^2+2Db,\quad k=\frac{Db(1-b)}N,
$$

$$
 p=\frac{1+b}{Db},\quad m=\frac{D}{1+b},\quad L=\frac1p+(1+m)k .
$$

In coordinates $x e_0+y e_1$ take the polygon

$$
 y\ge0,\qquad \max\{k,(D+1)k-Dy\}\le x\le\min\{1-py,L-my\}.
$$

Use the isometry $x e_0+y e_1\mapsto(x-k)e_1+(y-k)e_2$.
Both bases have the same Gram matrix and orientation. In the $e_0,e_2$ basis the
first point has coordinates $(x+y/D,y/D)$, and the second has coordinates
$((x-k)/D,(x-k)/D+y-k)$. Their nonnegativity and the two inequalities
“first coordinate plus second divided by $b$ is at most one” are exactly ensured by
the displayed constraints. In the $e_1,e_2$ basis the second coordinates are
$-x\le-k$ and $y-k\ge-k$, giving separation.

For clarity, $p-m>0$ since $(1+b)^2-D^2 b=a^2>0$. The left bound switches at
$k$, the right bound at $z_0=(1-L)/(p-m)=Db(1+b)/N$, and the top is
$Y=(1-k)/p=Db(1+b+Db)/N$. They satisfy $0\le k<z_0<Y$.
The width at zero is $L-(D+1)k=Y>0$, and at the top it is zero.
The width is concave, so no interior level has been lost. Integrating, or
subtracting the two corner triangles from the coordinate triangle, gives

$$
 I=\frac{(1-k)^2}{2p}-\frac{Dk^2}{2}
     -\frac{(1-L)^2}{2(p-m)}=\frac{D^2 b^2}{N}.
$$

In this contact pattern the expression for $I$ is a concave quadratic in a variable
offset $k$ with derivative zero at the stated choice. No optimality assumption about
other patterns is needed. The physical area of a piece is $I\sin\theta$,
while $|T|=Db\sin\theta/2$. Thus the coverage is

$$
 H=\frac{4Db}{N}=\frac{4z}{1+2z},\qquad
 z=\frac{Db}{(1+b)^2},\qquad z^2=\frac{b((1+b)^2-a^2)}{(1+b)^4}.
$$

### 2.4. Combining the bounds

Suppose the reflection and both glides give at most $K$. Write $r=4d-1$.
Rearrangement gives

$$
 1-t\ge d,\quad b> d,\quad b^2-a^2\ge 2d-1,
 \qquad b\le1/r,\quad a\le b/r .
$$

The strict inequality uses $h>0$. We have $0.5469<d<0.547$ and
$7d^2-2d-1=0$. In particular $1/r<17/20$ and $1-1/r^2>7/25$.

* For $d<b\le3/5$, we have $z^2\ge 2b(d+b)/(1+b)^4$.
  This lower bound is strictly increasing there. The sign of its derivative is that
  of $d+(2-3d)b-2b^2$, positive on the interval by concavity and the two endpoint
  values. At $b=d$ the lower bound equals $1/(16d^2)$, since $(1+d)^2=8d^2$.
* For $3/5\le b\le17/20$, we have $z^2\ge b(1+2b+7b^2/25)/(1+b)^4$.
  This last expression is greater than $21/100$. Indeed
  $100b(1+2b+7b^2/25)-21(1+b)^4$ has endpoint values
  $264/625$ and $113899/160000$, and exceeds or equals its linear interpolant by
  $$
  (17/20-b)(b-3/5)(8400b^2+34580b+16257)/400.
  $$
  Also $21/100>1/(16d^2)$.

In both cases $z>1/(4d)$, so $H>K$. This proves strictness for every shape.

## 3. What motions survive flattening?

Put $t=1-d$ and $S=\operatorname{conv}\{(0,0),(1,0),(t,1)\}$.
Map $S$ to $T_h$ by $D_h(x,y)=(x,hy)$. We use this affine map to analyze a
limit only. It does not in general preserve Euclidean congruence.

Take a sequence $h\downarrow0$ on which the optimal fractions approach their
limsup, with optimal packings. Pull them back to $S$, writing the pieces as
$C_h$ and $g_h C_h$. The affine map $g_h$ has linear part

$$
 D_h^{-1}Q_hD_h=
 \begin{pmatrix}a_h&h b_h\\c_h/h&e_h\end{pmatrix},
 \qquad Q_h=\begin{pmatrix}a_h&b_h\\c_h&e_h\end{pmatrix}\in O(2).
$$

Each piece has rescaled area $F(T_h)/4>K/4$ and height at most one, hence
horizontal span at least $K/4$. Take two points of $C_h$ realizing that span.
The difference of the second coordinates of their images is at most one in
absolute value, and $|e_h|\le1$. Thus $|c_h/h|\le8/K$.
The translations are bounded too, by evaluating $g_h$ at any point of $C_h$.
After passage to a subsequence, orthogonality gives the limit

$$
 g(x,y)=(\epsilon x+u,\gamma x+\eta y+v),\qquad
 \epsilon,\eta\in\{-1,1\}.
$$

In particular $g$ preserves area and vertical lengths.

Choose unit-normal separators $n_h\cdot X=\beta_h$ in the rescaled plane.
Their offsets are bounded because they cut $S$. Pass to a further subsequence
so that $(n_h,\beta_h)\to(n,\beta)$, with $|n|=1$. Complete $C_h$ to
the polygon

$$
 B_h=\{X\in S:g_hX\in S,\ n_h\cdot X\le\beta_h\le n_h\cdot g_hX\}.
$$

The completed pair is still feasible and thus still optimal. The indicators converge
almost everywhere to that of the corresponding polygon $B$ for $g,n,\beta$.
The only possible exceptions are on the finitely many limiting boundary lines,
since the limiting map is invertible. Dominated convergence gives
$\limsup F(T_h)=4|B|$. The pair $B,gB$ lies in $S$ on opposite sides of the
limiting line.

It remains to bound **all** such limiting pairs, allowing arbitrary shear $\gamma$.

## 4. An upper bound for every limiting pair

### 4.1. Reversal of the horizontal coordinate

Suppose $\epsilon=-1$. Write $l(x)$ for the vertical section length of $B$, taking
it to be zero outside the projection. The length function of the union is almost
everywhere $l(x)+l(u-x)$ by separation and Fubini. This is symmetric about $u/2$.
It is bounded by the tent height of $S$, hence also by its reflection. Its integral
is at most the area of the reflected overlap in Section 2.1. Consequently the
coverage is at most $2/(3-2t)=K$. No assumption that the motion is a pure
reflection has been used.

### 4.2. Preservation of the horizontal direction

Suppose $\epsilon=1$. First take a nonvertical separator. Exchange the copies
if necessary so that the first is above the line. Reflect the whole picture
horizontally if necessary so that the line has nonpositive slope. Write $t'$ for
the resulting apex abscissa, either $1-d$ or $d$. Multiply the vertical coordinate
by $1-t'$. The tent now has height $\min(Ex,1-x)$ on $[0,1]$, where

$$
 E=(1-t')/t',\quad r=1/E\in\{2\sqrt2-2,(1+\sqrt2)/2\}.
$$

The separating line has equation $y=b-px$ with $p\ge0$. The vertical fiber
of the upper piece at $x$ and that of the lower piece at $x-a$ have equal
length $l(x)$, for some signed shift $a$. This holds even if the motion reverses
the fibers. Convexity makes the projection of the upper piece an interval $I$.
Only values on $I$ are used. Its area in the new coordinates is $J=\int_I l(x)dx$,
so the coverage is $4(1+r)J$.

On $I$ each of five affine functions $s_i x+c_i$ bounds $l(x)$ from above.
Use the following weights, with $z$ specified shortly.

| $i$ | $s_i$ | $c_i$ | $w_i$ | Source |
|---|---:|---:|---:|---|
| 1 | $E+p$ | $-b$ | $z$ | upper left roof minus line |
| 2 | $E$ | $-Ea$ | $p/E$ | lower left roof above base |
| 3 | $p-1$ | $1-b$ | $1-z$ | upper right roof minus line |
| 4 | $-p$ | $b+pa$ | $1$ | lower line above base |
| 5 | $-1$ | $1$ | $(E+1)z+p-1$ | upper right roof above base |

The cancellations are $\sum_i w_i s_i=0$ and $\sum_i w_i c_i=Ez+p=:B_0$.
In particular neither $a$ nor $b$ remains. For nonnegative weights choose any
order $\pi$ and subdivide $I$ into consecutive intervals of lengths $Lw_i$ in
that order, where $L=|I|/\sum_i w_i$. Integrate the corresponding affine bound
on each interval. The left endpoint of $I$ drops out by slope cancellation, giving

$$
 J\le L B_0-L^2 W,\qquad
 W=\frac12\sum_{i\text{ before }j}(s_i-s_j)w_iw_j .
$$

Indeed the quadratic coefficient before simplification is
$\sum_i s_i w_i(\sum_{j\text{ before }i}w_j+w_i/2)$.
Subtracting $(\sum_i s_iw_i)(\sum_j w_j)/2=0$ gives $-W$.
Any order is valid, even when it is not the order of the slopes.
For $W>0$, completing the square yields

$$
 4(1+r)J\le (1+r) B_0^2/W.
$$

**Shallow lines.** For $0\le p\le1/4$, take $z=(1-p)/(E+1)$ and order
$1,2,4,3,5$. The last weight vanishes. Substitution gives
$W=(1+r)B_0^2(3-2p)/2$, so the bound is at most $4/5<K$.

**All other slopes.** For $p\ge1/4$, take $z=r/2$. The weights are nonnegative
since $1/2<r<2$ and the last weight is $p+(r-1)/2$. Now $B_0=p+1/2$.
Choose the indicated order and expand the sum for $W$.

$$
\begin{aligned}
 W_0&=\big[4p^2+4p+5+r(4p^2+12p+1)+4r^2p^2\big]/8
     &&(12435,\ 1/4\le p\le1/2),\\
 W_1&=W_0+(2p-1)(1-r/2) &&(12345,\ 1/2\le p\le1),\\
 W_2&=W_1+(p-1)(p-1/2+r/2) &&(12354,\ p\ge1).
\end{aligned}
$$

Set $D_i=W_i-(1+r)(p+1/2)^2/K$ and $u=\sqrt2$. The following entries result
from substitution using only $u^2=2$.

| $r$ | coefficient of $p^2$ in $D_0,D_1$ | $D_0(0)$ | $D_0(1/2)=D_1(1/2)$ | $D_1(1)=D_2(1)$ | $D_2'(1)$ |
|---|---:|---:|---:|---:|---:|
| $2u-2$ | $5-4u$ | $1/4$ | $0$ | $17/4-3u$ | $21/2-7u$ |
| $(1+u)/2$ | $-(1+2u)/8$ | $(3-u)/8$ | $(11-6u)/32$ | $1-5u/8$ | $2-3u/4$ |

Both leading coefficients lie between $-1$ and zero. All other entries are
nonnegative, as follows for example from $1.4142<u<1.4143$.
The first two quadratics are concave, so the listed endpoints suffice
on $[0,1/2]$ and $[1/2,1]$. The third has its leading coefficient increased by one
and a positive derivative at one. Thus $W\ge(1+r)B_0^2/K>0$ throughout.
This proves the asserted upper bound without restricting the shift or shear.

For a vertical separator, keep $g$ fixed, approximate the separator by nonvertical
lines, and use their completed intersections as in Section 3. The bounding argument
applies to each such pair (a zero-area intersection is harmless). The same
almost-everywhere convergence of indicators proves the bound in the limit.

We have proved $\limsup_{h\downarrow0}F(T_h)\le K$. Section 2 gives the reverse
liminf and strict inequality at each positive altitude. This proves the theorem.

### 4.3. A direct finite-altitude estimate

One can avoid subsequence compactness altogether. The bound from Sections 4.1–4.2
for *any* separated pair related by a triangular affine map gives

$$
 K < F(T_h) \le K + 2000\sqrt2\,h^2 .
$$

Here is a quantitative check. For the pulled-back optimal pair in Section 3 we
have $|c_h|\le 8h/K<9h$ and $|b_h|=|c_h|$. Replace the diagonal entries
$a_h,e_h$ by their nearest signs, and $h b_h$ by zero, keeping the other
entry and the translation. Call the resulting map $g_0$. Each diagonal change
is at most $c_h^2$ by $1-|a_h|=c_h^2/(1+|a_h|)$ and orthogonality.
On $S\subset[0,1]^2$ the coordinate changes are therefore bounded by
$90h^2$ and $81h^2$. The Euclidean displacement is at most $\delta=125h^2$.

Trim the **second** piece $g_hC_h$ inward to distance at least $\delta$
from the three side lines of $S$ and from the separator, using the four
closed inward half-planes. Pull this trimmed piece back by $g_h^{-1}$ to $C'$.
Then $C'\subset C_h$, and $g_0C'$ stays on the correct side inside $S$.
The lost area is at most $4\sqrt2\,\delta$: each discarded strip has
width $\delta$ and sections of length at most the diameter of the unit square.
Both maps preserve area. By the triangular-map bound, $4|C'|\le K$,
also valid if the trimming left zero area. Thus
$F(T_h)=4|C_h|\le K+16\sqrt2\,\delta$ as asserted.

### 4.4. Which sequences approach the bound?

Use the longest-side normalization of Section 2 and put $t_0=1-d$.
Write $T(t,h)$ for the normalized triangle. Then

$$
 F(T(t_n,h_n))\longrightarrow K
 \quad\Longleftrightarrow\quad
 (t_n,h_n)\longrightarrow(t_0,0).
$$

In fact there are absolute constants $c,C>0$ such that for every normalized shape

$$
 c\bigl(|t-t_0|+h^2\bigr)
 \le F(T(t,h))-K
 \le C\bigl(|t-t_0|+h^2\bigr).
$$

For the upper bound put $\Delta=t-t_0$ and $\lambda=1+|\Delta|$. We have

$$
 T(t,h)\subseteq (\min(0,\Delta),0)+\lambda T(t_0,h).
$$

Indeed the base is contained, and at height $h$ the larger triangle spans
$[t_0+\min(0,\Delta),t_0+\max(0,\Delta)]$. The maximum **covered area**
is monotone under inclusion. The area ratio of the two triangles is $\lambda^2$,
so Section 4.3 gives $F(T(t,h))\le\lambda^2(K+2000\sqrt2\,h^2)$.
Since $|\Delta|\le 1/2$, this proves the upper estimate.

For the lower bound let $M$ be the maximum of the four scores in Section 2,
namely $P$, the two glides, and $H$. They extend continuously to the compact
closure of normalized shape space since $b\ge 1/2$. If $M\le K$ anywhere
on this closure, the reflection and glides give $b\ge 1-t\ge d$,
$b\le1/(4d-1)$ and $a\le b/(4d-1)$. For $b>d$ the same two comparisons
in Section 2.4 give $H>K$, a contradiction. Hence $b=1-t=d$ and $h=0$.
At this point $P=H=K$ and both glide scores are smaller. Consequently
$(M-K)/(|\Delta|+h^2)$ has a positive minimum outside any small open
neighborhood of $(t_0,0)$.

Locally use $B=1-t$ and $w=h^2$. Then $b=\sqrt{B^2+w}$ and
$Z=z^2=2b(B+b)/(1+b)^4$. At $(B,w)=(d,0)$,

$$
 \partial_B Z=\frac{8d(1-d)}{(1+d)^5}>0,\qquad
 \partial_w Z=\frac{3-5d}{(1+d)^5}>0 .
$$

The score $H=4\sqrt Z/(1+2\sqrt Z)$ has positive derivative in $Z$ there,
and $P$ has positive derivative in $t$. In a sufficiently small rectangle,
bound $\partial_B H,\partial_w H,P'(t)$ between $m>0$ and $L<\infty$.
For $\Delta\le0$ the mean value theorem gives $H-K\ge m(|\Delta|+w)$.
For $\Delta\ge0$ it gives $P-K\ge m\Delta$ and $H-K\ge mw-L\Delta$.
Thus $M-K\ge m\Delta$ and, taking a weighted average of the last two
bounds with weights $L,m$, also $M-K\ge m^2w/(L+m)$.
This proves the local lower bound. Since $F\ge M$, the estimates and the
characterization follow.

## 5. An exact check on the published example

The paper uses vertices $(0,0),(10,0),(4.2,6.7)$. In unit-base coordinates the
shorter sides have ratio $r=\sqrt{7853/6253}$. The glide of Section 2.2 gives the
following value, and [paper_exact.py](paper_exact.py) certifies the matching
upper bound over **all** motions and separators.

$$
 F(T)=\frac{4}{3+\sqrt{7853/6253}}=0.970718457115\ldots .
$$

Here are the certificate details so the computation can be checked independently.

* For each of the twelve charts in Section 1.3 split $q$ at zero. On each rectangle
  find a maximizing weight at its midpoint and freeze one maximizing vertex in
  each support calculation there. With these fixed choices $w^{\mathsf T}Dw$
  is a lower bound on the true simplex maximum everywhere on the rectangle,
  because the weights are nonnegative and a selected vertex never exceeds a
  support maximum. A second valid choice uses weights $(1/2,1/2,0)$.
* Clearing $1+q^2$ gives a polynomial of degree at most two in each of $s,q$.
  Each involved triangle vertex and each weighted normal is affine in $s$
  before the orthogonal map. At a collapsed triangle the limiting edge order
  is used. On each axis convert endpoint, midpoint, endpoint values $(a,b,c)$
  to degree-two Bernstein coefficients $(a,2b-(a+c)/2,c)$. The basis functions
  $(1-x)^2,2x(1-x),x^2$ are nonnegative and sum to one on $[0,1]$.
  The denominator coefficients are positive since the initial $q$ intervals
  do not straddle zero. The minimum coefficient ratio bounds the rational
  function below. Invert as in Section 1.3, capping coverage at one.
* Accept a global box when its upper bound $v$ satisfies $(4/v-3)^2\ge7853/6253$.
  Otherwise bisect both parameters, except for boxes contained in the local
  rectangle $[.46,.48]\times[.07,.09]$ of the chart $(i,j,\sigma,\delta)=(0,1,-1,-1)$
  with vertices in the order above. The finite tree visits 336 boxes and delegates
  two to the local calculation. A depth guard raises an error on any unresolved box.
* Split that rectangle at $s_*=1/(1+r)$, $q_*=(s_*-.42)/.67$.
  Use weights $(w,0,1-w)$ with $w=(r-1)/(2r)$.
  Let $i_s,i_q$ be zero on the low side and one on the high side of each split.
  For the three consecutive CCW edges of $T$ use vertices $(1,2,1+i_q)$
  of $RV$ for $2M(T,RV)$. For the edges of $U$ use $(1,2i_s,1+i_q)$ for
  $2M(U,RV)$. Vertex indices start at zero, with $U=(i,z,k)$ and $V=(z,j,k)$.
  Again these are fixed lower bounds regardless of whether the contacts change.
  Subtract $.67(3+r)/2$ from this lower estimate of $w^{\mathsf T}Dw$ and
  clear $1+q^2$. All 36 Bernstein coefficients are nonnegative, four exactly
  zero. These operations take place in $\mathbb Q(r)$, with signs checked by
  rational comparisons and squaring only after separating signs.

The global subdivision and local check use no numerical acceptance tolerance.
The example certificate is independent of the proof of the sharp universal constant.
