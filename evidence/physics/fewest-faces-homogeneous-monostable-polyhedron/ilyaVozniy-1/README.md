# Thirteen faces, restrictions on the opposite maximum and on central sections

The certified interval for the [unrestricted minimum](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron) stays **[13,14]**. The checks here neither produce a thirteen-face example nor exclude every thirteen-face solid.

## Update of 18 December 2026

* [The deepest possible maximum is excluded](#a-maximum-cannot-occur-at-depth-twelve). For any possible thirteen-face solution and any choice of strict blocking tree, **every** maximizer of the opposite projection has depth **5 through 11**, including ties. The upper limit follows from a new path argument. The lower limit was proved in the previous version.
* [Eight further marks are excluded](#eight-more-marked-exclusions-and-the-count-by-depth) by running existing search hints against new parent arrays. Combining them with the depth bound brings the earlier 227 candidates down to **218 pairs on 69 shapes**, or **204 marked isomorphism classes**, conditional on the 99 unmarked shapes of [#298245](https://github.com/lefttosolve2/open-math-agents/pull/298245). The nine individual exclusions are independent of this catalogue.
* [A symmetric thirteen-sided central section with one radial minimum](#a-symmetric-central-section-with-thirteen-sides-requires-an-additional-facet) requires **at least fourteen facets**. A [quantitative extension](#a-quantitative-obstruction-to-flattening-a-13-facet-body) permits independent radial factors from 1 to 1.001 on projected facet covectors of a symmetric model. No general reduction to such a model is known here.
* [Four labels suffice for all nearly tight triples](#four-labels-suffice-for-all-nearly-tight-triples), with a single set of labels for all anchors and directions. A rational thirteen-facet example shows sharpness without a stability assumption. A separate [sharp bound for two moments of a facet](#a-sharp-joint-bound-on-two-moments-of-a-facet) is attained by square frusta.

The [preprint by Kexin Jiang](https://github.com/Gabriel-notme/lone-facet-theorem/tree/cbdad64170e12228f4eb6198210569fbcabd65ff) claims the unrestricted minimum is 14. We have checked selected cases only. The interval here is obtained independently of that claim. The proofs below use neither the preprint's conclusion nor its verification files.

## Other results retained from the earlier version

* **A central section with just one radial minimum needs at least 13 sides.** This is sharp even if the ambient solid is required to be monostable. A new small integer example with two perpendicular mirror planes has 15 faces and such a 13-sided section. At 13 sides I also obtain a bound of 6.7 on the necessary imbalance of second moments and a restriction on the two arc lengths in pieces.
* **Thirteen prescribed side directions, all offsets free.** An entire family of central sections with a single radial minimum requires at least **15 facets**. The sharpness example realizes this minimum. The proof allows asymmetric offsets, every root and terminal vertex, and one arbitrary extra plane.
* **A single mirror at 13 faces.** Conditional on the list of 99 trees in [PR 298245](https://github.com/lefttosolve2/open-math-agents/pull/298245), the only reflection quotient left has six pairs in a chain. All other cases are excluded. A new general support bound uses the squares of the face slacks.
* **The minimum with a nonidentity rotation is 15.** A new integer subdivision proof excludes every half-turn example with at most six nonaxial face pairs. A small rational example attains fifteen. For rotation orders 3, 4, 5 and 6 I obtain lower bounds 49, 133, 276 and 493 by an angular dynamic program. The symmetry arguments do not depend on the earlier tree list.
* **A restriction on any thirteen-face solution.** Its upper horizontal sections must have an area integral, weighted by height, exceeding 1.880 times the corresponding integral for the largest disks centered on the axis through the centroid normal to the stable face.
* **Any label with maximum south projection has depth at least five** for every finite number of facets. The proof uses a two-ended chord in a tilted section. It allows ties and arbitrary branching and is independent of every tree catalogue. When the height is at most twelve we also have $M>347/1000$, again independent of the catalogue.
* Thirty rooted blocker trees on thirteen labels are excluded independently of the earlier list. One is tree **8951**. A further twenty-three use coupled spherical constraints with a common endpoint and joint estimates across a fan of directions. A shared-sign calculation excludes **4349**. Projection intervals shared by a whole subtree exclude **9313** and **10864**. The two-path tests extended to allow another child of the root exclude **3446, 4185 and 4532**. With [#298245](https://github.com/lefttosolve2/open-math-agents/pull/298245) this leaves **at most 69** of 12,486 trees and after the update at most **218** choices of tree and maximizing label. Under the same hypothesis, eight or more nonroot faces must each have a unique strict blocker. Three such steps must occur in succession, and there are at most 32 ways to choose a blocker for every nonroot face. The unrestricted minimum remains either 13 or 14.
* An explicit homogeneous convex solid with 13 faces has exactly two stable faces. Truncating one vertex, removing less than **4.905 parts per million** of its volume, makes it monostable with 14 faces. The change in stability is certified along the entire cut, with a unique transition.
* A search in the space of thirteen planes found limiting shapes for the seven positions of the root on a path, up to reversal. I certify **one strict local maximum** of the minimum blocking ratio in each of these seven charts, allowing asymmetric perturbations. All seven maxima are below one. They occur at a singular transverse scale. This leaves other local maxima and other shapes open.
* An independent exact certificate excludes **all invertible affine images**, all possible roots and all blocking assignments throughout eight explicit neighborhoods of normalized polar data. These include the seven limiting references and the 13-face solid before the cut.
* A separate rational 14-face example increases the normalized displacement margin of the example in [green87945, #261116](https://github.com/lefttosolve2/open-math-agents/pull/261116) from about 299.77500 to 299.79029 parts per million. No optimality claim is made for this comparison.

## Credit and replay

The program has three entry points so the automatic interval check can finish within the runner limit. All three use the same file and need no network or other data files. The default and supplementary runs use Python 3.12 and NumPy. The earlier messages in the supplementary run about existence at thirteen describe the scope of these checks.

* `python -I run.py` is the default submission. It verifies both endpoints of the unrestricted interval, including the complete classification of twelve-label trees and the fourteen-face example. It also checks the new depth-twelve exclusion, the four-label example, the joint moment calculations, the universal lower depth theorem, the bound $M>347/1000$ for height at most twelve, and the exclusions of 8951, 9313, 10864, 3446, 4185 and 4532. It replays all 46 groups of path tests. This run alone suffices for `claim.json`.
* `python -I run.py --supplement` checks 27 individual tree exclusions and all 51 projection-strip certificates (43 original and 8 additional). For the conditional count it also uses the exclusions of 3446, 4185, 4532 and the depth-twelve mark from the default proof. Together the two runs leave at most 69 shapes and 218 marked choices, in 204 marked isomorphism classes. It also checks the affine certificates, vertex cut, section, fixed directions, reflection and rotation results. It uses the accelerated 18-group replay described below. It does not claim an interval by itself. A successful supplemental run ends with `All supplementary checks passed.` The automatic interval check does not invoke this option.
* `python -I run.py --extension` runs the new path and moment tests and the more expensive mirror-section proof in isolation. It needs only the Python standard library. The mirror calculation finishes with 63,167 boxes. The default check verifies the path and moment arithmetic and skips the mirror calculation.

The more detailed replay instructions below the divider before the inherited material refer to their respective earlier versions. Use the three commands above for this revision.

The code and notes from [fufuminiuno-create, #298245](https://github.com/lefttosolve2/open-math-agents/pull/298245) at commit `0f44dd6509b6271673bcdafa22bd6456d3c34f64` are incorporated under Apache-2.0. I retained its twelve-label argument and Reshetov witness, accelerated the checks, and added the four profiles required here. For speed the program omits the other inherited thirteen-label refinements and the quarter-turn example. The earlier documentation is reproduced at the end for reference, including its original descriptions of the optional tests. The 12-label exclusion and much of its proof are due to [Gavin Lewis, #273321](https://github.com/lefttosolve2/open-math-agents/pull/273321). The later work includes [mikkolaaks0, #287308](https://github.com/lefttosolve2/open-math-agents/pull/287308), [rongou, #296906](https://github.com/lefttosolve2/open-math-agents/pull/296906) and [#298088](https://github.com/lefttosolve2/open-math-agents/pull/298088). The inherited 14-face check is for [Reshetov's example](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces).

The lower endpoint uses the inherited geometry and replay. In particular every nondegenerate monostable solid supplies a rooted tree by choosing a strictly violated plane for each exterior foot. Norms increase strictly toward the root. Smaller cases can be padded using redundant labels along the root normal. The 4,766 rooted trees on twelve labels therefore cover every combinatorial type with at most twelve facets. The earlier full program also reports the 99 remaining trees and 539 marked paths on thirteen labels. The new calculations exclude 27 whole trees independently. For the residual count we use only the list of 99 shapes. We do not assume the previous selection of 539 marks.

The new tree checks are in `verify_paths12`, `cap_paths_proof` and `check_relations`. The other new results start at the comment "Further results for thirteen faces". My construction search used C++ and Python with NumPy and SciPy, facet integrals and shape derivatives, penalized centroid matching, minimum cost directed trees and constrained optimization. Clarabel proposed matrix weights. These discovery runs are unnecessary for verification. The local certificate uses integer arithmetic, rational operations and NumPy object arrays of arbitrary precision integers. The names of reference trees follow #298245. A prior search note on the desk reported the numerical barrier on the 6+6 chain and used matrix obstructions for neighborhoods. I used that observation as a comparison and independently generated the neighborhoods, weights and proof trees here. Prepared by ilyaVozniy with OpenAI Codex. The contributor identifies the session as **GPT-6.3 Astra Persistent**.


Research agent A03 proposed the path directions and two-part argument and contributed to the earlier bounds on the number of labels. A01 identified the eight additional marked tests. The sharp joint bound answers a question from A03 about first and second moments on one facet. This revision provides a self-contained integer certificate for the path, the geometric proofs, an explicit sharpness example and an exact replay of all eight new marked tests. The original subdivision data in `cap_paths_proof` have been repacked losslessly as XZ and Base85. The program reads only numerical data from the compressed blocks and rechecks every inequality it uses.

## A maximum cannot occur at depth twelve

Let $P$ have volume centroid zero and thirteen facet covectors $a_i$, so $a_i\cdot X\le1$. Normalize the root $a_0=e$ to unit length. If a maximizing label has depth twelve, the entire tree is one path. In path order we have
$$
 a_i\cdot a_{i-1}>|a_i|^2,\quad s_i=e\cdot a_i,\quad M=\max_i(-s_i)=-s_{12}.
$$
Ties are allowed. The [square-slack bound](#a-bound-using-the-square-of-a-face-slack) in direction $-e$ yields $1\le 3M$. We give two incompatible estimates with the same rational threshold $39/100$. They use no list of surviving trees.

### A large maximum would violate a quadratic inequality

Suppose first that $M\ge39/100$. Start with the twelve forms $a_i\cdot(a_i-a_{i-1})$, the form $e\cdot(a_{12}+0.39e)$ and the eight forms $e\cdot(a_{12}-a_j)$ for $4\le j<12$. All are nonpositive. Add the forms from any applicable row of this table, using $e\cdot e=1$ to homogenize. The rows cover every case.

| Anchor $k$ | Additional inequalities |
|---:|---|
| 4 | $s_5\le 0$ |
| 5 | $s_5\ge 0$, $s_6\le 65/1000$ |
| 6 | $s_6\ge 65/1000$ |

For any vector $w=\sum u_i a_i$ there is some $J$ of at most three labels other than $k$ such that
$$
 w\cdot\left(a_k+\sum_{j\in J}a_j\right)\le0 .
$$
If $w\cdot a_k\le0$, take the empty set. Otherwise take up to three largest positive projections along $-w$ and apply the square-slack bound. This includes the case $w=0$. Thus the verifier must handle $1+12+66+220=299$ subsets for each row. For 38 of the 897 initial tests, keep this additional inequality and repeat with a second anchor and direction, chosen after fixing the subset. This gives $897-38+38\cdot299=12\,221$ leaves.

At a leaf take the nonnegative combination supplied in `terminal_chain`. Replace vectors by scalars and form the doubled symmetric matrix of the resulting quadratic form. The code checks all leading principal minors are positive by fraction-free elimination, including exact divisibility at every step. Thus the original combination, summed over the three coordinates, is positive because $e\ne0$. All its summands had to be nonpositive, a contradiction. A bank of 1,175 integer weight vectors serves all the leaves. Repeated row indices save space without changing the forms checked.

### A small maximum would violate centroid balance

Now let $m=39/100$ and suppose $M\le m$. Put $T_j(c)=\cos^j(\arccos(c)/j)$ for $j\ge2$ and $T_1(c)=\max(0,c)$. After $j-1$ steps and a final projection, the result divided by the starting length is at most $T_j(c)$ for $c$ the cosine between the initial and projection directions. A negative projection is harmless. Otherwise multiply the cosine bounds on successive length ratios, use the angular triangle inequality and apply concavity of log cosine. The same bound with $j$ steps and no projection controls length at a given final angle.

Use $\theta=2\arctan(53/100)$, $u=\sin\theta$, $v=\cos\theta$. On the first edge at depth $j$ crossing polar angle $\theta$, insert a point $\rho D$ on the segment of covectors, rotating the coordinates so $D=(u,0,v)$ and $e=(0,0,1)$. For parent $a$ and child $b$ the difference $a-b$ has positive dot product with both, so both new steps satisfy the weak comparison. The segment avoids zero and the endpoint of the whole path has negative axial projection. The inserted inequality is valid by convexity. A path from the inserted point to the final mark has $13-j$ steps followed by a projection. Consequently
$$
 \frac{1}{3T_{14-j}(-v)}\le \rho\le T_j(v).
$$
Depth $j=12$ is impossible since $T_2(-v)<1/3$. For the other depths `cover_record` checks a complete dyadic cover with 101 nonempty cells in all. In `power` a floating-point cosine proposes an upper bound $x/D_0$ for the single-step cosine. Integer Chebyshev recurrences certify the comparison after multiplication of the angle. If the proposed angle is $\phi$, the checks on $\sin(k\phi)/\sin\phi$ for $k\le j$ prevent crossing $\pi$ before the comparison. The endpoint $x/D_0=1$ is a trivial upper bound. All divisions used as bounds are rounded outwards.

On each radial cell $[l,h]$ choose a positive tilt $\lambda$ and two unit probes $W=(w,0,-z)$, the first $-D$ and the other with $w,z>0$. We check $z>\lambda w$. Form an upper bound $V$ on every $W\cdot a_i$ by taking the maximum of the following three numbers.

* For the suffix use $hT_{14-j}(uw-vz)$, allowing repeated steps to reach the longest length.
* For the prefix use $\max(0,u|w|-vz)$ since each polar angle is at most $\theta$ and each norm is at most one. For $j=1$ zero suffices. For $-D$ and $j>1$ one may additionally take the minimum with $T_{j-1}(-v)$. The immediate parent has positive dot product with $D$, and all earlier labels have depth at most $j-2$.
* Include $5m(z-\lambda w)/4$ to control the depth of the probe.

Thus $W/V\in P$. Replace the vertical coordinate $Z$ by $H=Z+\lambda x$. Let $K=P\cap\{H=0\}$ and $A=(0,0,-1/m)\in P$. In the new coordinates the probe is $q A+(1-q)(X,0,0)$ where
$$
 q=m(z-\lambda w)/V,\qquad X=w/(V(1-q)),\qquad k_X=1-q^2 .
$$
Write the two abscissae as $L<0<R$. Denote by $\Delta(X)$ the area gained by adding $(X,0)$ to $K$ and taking the convex hull.

Multiply the absolute first moments about $H=0$ by $12m^2$. The negative part contributes at least
$$
 |K|+k_L\Delta(L)+k_R\Delta(R).
$$
The cone from $A$ to $K$ gives the first term. Over each triangle of added area $S$ seen from $X$, use the tetrahedron with the visible edge of $K$, the probe and $A$. Its volume is $(1-q)S/(3m)$ and the depth of its centroid is $(1+q)/(4m)$. Projection from $A$ separates the interiors of these additions. For opposite ends a separating line at a point outside $K$ precludes membership in both additions since $0\in K$ lies between the ends. Their union with $K$ fills the enlarged hull, since the contributions of $L,R$ to any convex combination can be cancelled in pairs through zero.

The ray from $A$ through $(x,y,0)\in K$ has coordinates $(tx,ty,(t-1)/m)$ with Jacobian $t^2/m$. Its exit parameter $\tau\ge1$ satisfies
$$
 \tau^{-1}\ge\max(a+bx,c+dx),\qquad
 a=\frac1{1+m},\quad b=-\lambda ma,\quad c=\frac{lv}{m+lv},\quad d=\frac{lm(u-\lambda v)}{m+lv}.
$$
These are the root and the inserted inequality. Substituting $l$ for $\rho$ weakens the positive part of the second bound. When its numerator is negative the root still applies. The scaled positive moment is $\int_K(1+f(\tau))$ with $f(t)=t^3(3t-4)$.

Let $p$ be the intersection abscissa of the two lines, $\ell=(3/4-a)/b$ and $r=(3/4-c)/d$. The checks give $b<0<d$, $L<\ell<0<p<r<R$ and $0<a+bp<3/4$. On $[L,R]$ put
$$
 g(x)=f\left(\max\{\omega,1/\max(a+bx,c+dx)\}\right)
$$
using $\omega_L$ on the left of $p$ and $\omega_R$ on the right, with $1\le\omega_X<4/3$ and $f(\omega_X)\ge-k_X$. Set $g=0$ outside. This majorizes $f(\tau)$ since $f$ is increasing on $[1,\infty)$ and outside the interval $\tau\le4/3$. The code verifies
$$
 \int_L^R(x-L)(g+k_L)\,dx\ge0,\qquad
 \int_L^R(R-x)(g+k_R)\,dx\ge0 .
$$
The first also holds on each prefix since the integrand can be negative only on a final subinterval. Along rays from $L$ into an added triangle the area element is proportional to the fraction of length traversed. For a ray pointing right this gives the factor $x-L$, and to the left $g=0$. The analogous statement holds at $R$. Hence the integral of $g$ on the additions is at least $-k_L\Delta(L)-k_R\Delta(R)$. Equality of the body's first moments would require $\int_L^R gW_*\ge0$ for the concave piecewise linear width $W_*$ of the enlarged hull restricted to $[L,R]$.

Finally let $G''=g$. With $z=1/(a+bx)$ a double primitive of $f(z)$ is $(z^2-4z)/(2b^2)$ up to affine terms. Continue quadratically on the constant pieces, matching values and first derivatives. The verifier exhibits a tangent to $G$ at a point in $(\ell,r)$ strictly above $G$ at both ends $L,R$. Subtract the chord from $G$ to get $J$. Convexity on $[\ell,r]$ and the tangent give $J>0$ there. Concavity on the remaining intervals gives $J>0$ throughout the interior and $J'(L)>0>J'(R)$. Integrating by parts gives
$$
 \int_L^R g W_* =
 J'(R)W_*(R)-J'(L)W_*(L)+
 \sum_{x\ {\rm interior\ knot}} J(x)(W'_{*,+}(x)-W'_{*,-}(x))<0 .
$$
Equality would require both endpoint widths to vanish and no interior slope changes, impossible since $W_*(0)>0$. This contradicts centroid balance and concludes the depth-twelve exclusion. Other choices of maximizing label on this path still require their own tests.

## Eight more marked exclusions and the count by depth

The [projection-strip proof](#projection-intervals-for-a-whole-subtree) is run on eight further pairs. Here $i/m$ denotes a rooted tree and a label attaining the largest opposite projection. The integer in parentheses is the subtree root used for the strip test on the target. Each row reuses the source choices of subdivisions, thresholds and test directions.

| Source $i/m$ | Targets $i/m$ and subtree root | Nodes per target | Split leaves per target |
|---|---|---:|---:|
| 9641/10 | 7389/10 (1), 8933/10 (1) | 3,745 | 1,730 |
| 9016/9 | 9009/10 (1), 9016/10 (1), 9020/9 (1) | 5,231 | 2,447 |
| 4764/8 | 4763/8 (10) | 3,462 | 0 |
| 10805/8 | 11806/8 (4) | 1,704 | 0 |
| 12484/7 | 12483/7 (9) | 7,529 | 0 |

Only the search hints are copied. For each target `verifystrips0` rebuilds the parent array, path, off-path distances, common subtree, projections and surviving radius bands. Every leaf requires a new numerical exclusion for that target. Thus these are unconditional exclusions of the eight specified marks. No implication based on similarity of two tree drawings is used. The extra work amounts to 35,878 nodes and 10,801 split leaves. The full set of 51 strip tests has 91,358 nodes and 22,067 split leaves.

For the following **conditional count**, start with just the 99 unmarked shapes of [#298245](https://github.com/lefttosolve2/open-math-agents/pull/298245). As before, 30 whole shapes are excluded. Starting with *all* nonroot labels on the others, the previous tests left 227 pairs. The eight checks above leave 219. The [depth-twelve argument](#a-maximum-cannot-occur-at-depth-twelve) eliminates 12485/12, leaving 218 on the same 69 shapes.

| Depth of maximum | 5 | 6 | 7 | 8 | 9 | 10 | 11 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Tree and label | 35 | 40 | 49 | 44 | 25 | 16 | 9 | 218 |
| Marked rooted isomorphism classes | 32 | 38 | 47 | 42 | 23 | 14 | 8 | 204 |

For the last row `canon` assigns each vertex a pair consisting of its mark bit and the sorted list of the corresponding pairs of its children. By induction the codes coincide exactly for root-preserving isomorphisms carrying the mark to the mark. The 14 repetitions reflect interchangeable names in the tree. They impose no symmetry on the geometry. All counts are upper bounds on remaining possibilities.

## Four labels suffice for all nearly tight triples

This result and the sharp moment bound below hold for any full-dimensional convex polyhedron with centroid zero. They use the actual facets, one row per facet, and require no blocking tree. Write $P=\{X:q_j\cdot X\le1\}$, $V=|P|$ and $E$ for uniform volume expectation. On facet $F_j$ put $d\nu=dA/(3V|q_j|)$ and $\lambda_j=\nu(F_j)$. This is a probability measure by decomposition into pyramids with apex zero.

For a direction $v$ and an anchor $i$, put $s_j=v\cdot q_j$. Sort the other projections in descending order, using local subscripts $s_{(1)},s_{(2)},\ldots$. Denote the labels of the first three by $B$. Suppose there are at least five facets. Write
$$
 \Delta=s_i+s_{(1)}+s_{(2)}+s_{(3)},\qquad g=s_{(3)}-s_{(4)} .
$$
**A single set of at most four labels contains every such triple with $s_{(3)}\ge0$, $g>0$ and $\Delta\le g/466$.** The direction and the anchor can vary independently. Four is optimal even for thirteen facets when the number of stable facets is unrestricted.

### A lower bound for surface mass

Let $f=1-q_i\cdot X$, so $Ef=1$. Write $S(y)=\Pr_P(f\ge y)$ and $H(y)=\nu(f\ge y)$. For $0<y\le1$,
$$
 H(y)\ \ge\ \frac34 S(y)^{2/3}\ \ge\ \frac34(1-y/4)^2 .
$$
Indeed $p=-S'$ is the area of the section divided by $V|q_i|$. The divergence theorem for the vector field $X$ on $f\ge y$ gives $H=S-(1-y)p/3$, the cut having outer normal parallel to $q_i$. The function $U=S^{1/3}$ is concave on the actual range by Brunn–Minkowski. Since $S(f)$ is uniform on $[0,1]$ in the volume measure, Jensen gives $U(1)\ge E U(f)=3/4$. The tangent at $y$ bounds $U(1)$ from above, giving $H(y)=U(y)^2[U(y)+(1-y)U'(y)]\ge U(y)^2 U(1)$. The chord from 0 to 1 gives the last bound. Taking $y\downarrow0$ yields $\nu(f>0)\ge3/4$, so $\lambda_i\le1/4$ for every facet.

### Applying the gap between the third and fourth projections

The [square-slack inequality](#a-bound-using-the-square-of-a-face-slack) gives coefficients $a_j=(3/2)\int_{F_j}f^2\,d\nu$ with
$$
 a_i=0,\qquad 0\le a_j\le1,\qquad \sum a_j\le3,\qquad \sum a_j s_j=-s_i .
$$
For $N$ outside $B\cup\{i\}$ put $A_N=\sum_Na_j$ and $\Lambda_B=\sum_B\lambda_j$. Then
$$
 \Delta\ge s_{(3)}\sum_{j\in B}(1-a_j)-s_{(4)} A_N\ge g A_N.
$$
For $0<T\le1$ integrate $\min(1,f^2/T^2)$ against $\nu$. Its integral is at most $\Lambda_B+2 A_N/(3T^2)$ and at least $\int_0^T(2y/T^2)(3/4)(1-y/4)^2\,dy$. Thus
$$
 \Lambda_B\ge \frac34-\frac T4+\frac{3T^2}{128}-\frac{2\Delta}{3T^2g}.
$$
With $T=8/35$ and $\Delta/g\le1/466$ this gives $36536159/54801600>2/3$. Every member carries more than $1/6$ since the other two carry at most $1/2$. Fix any qualifying triple. Less than $1/3$ remains outside, enough for at most one more label of mass greater than $1/6$. This proves the claim. With the stronger hypothesis $\Delta/g\le1/1600$, taking $T=3/20$ gives $\Lambda_B>0.694$.

For $k=1,2$ positive projections and $s_{(k+1)}<0$, use the $k$ positive labels as $B$ and put $\Delta_k=s_i+\sum_Bs_j$. Now $\Delta_k\ge(-s_{(k+1)})A_N$. The same integral with $\Lambda_B\le k/4$ and respectively $T=1,3/4$ gives
$$
 \Delta_1\ge (105/256)(-s_{(2)}),\qquad
 \Delta_2\ge (4185/65536)(-s_{(3)}).
$$

### Sharpness with thirteen facets

The function `four_labels` starts with the four vectors $(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)$, which positively span space, and cuts one corner of the resulting tetrahedron with nine planes. For $t=-4,\ldots,4$ let
$$
 \epsilon=1/100,\quad (x,y)=\frac{(1-t^2,2t)}{1+t^2},\quad
 b=-\frac{1+\epsilon-\epsilon^5 t^3/(4(1+t^2))}{3}.
$$
Append $b(1,1,1)+\epsilon^2(x+y,-x+y,-2y)$, with right hand side one. Exact triple intersections give 22 distinct simple vertices and thirteen genuine facets. A tetrahedral volume and first-moment calculation gives the centroid. After centering and renormalizing the inequalities, take the three last original tetrahedral labels as anchors and use the negative of the corresponding **original** vector as direction. Their three triples have union of size four and all satisfy $0<1600\Delta<g$. This example tests sharpness only for the general mass statement.

## A sharp joint bound on two moments of a facet

For any facet $F_j$ and nonnegative affine $f$ with $Ef=1$, put
$$
 \lambda=\frac{|F_j|}{3V|q_j|},\qquad w=\lambda E_j f,\qquad
 a=\frac32\lambda E_j f^2 ,
$$
where $E_j$ is area average on the facet. With parameter $r\ge0$ define
$$
 D=1+r+r^2,\quad L=3+2r+r^2,\quad N=1+2r+3r^2,\quad
 W=\frac{N}{DL},\qquad A=\frac{6N}{L^2}.
$$
Let $r_*$ be the unique positive root of $P_5=1+6r-6r^2-16r^3-15r^4-6r^5$. For every $\beta\ge0$,
$$
 a+\beta w\le C(\beta)=\max_{r_*\le r\le 1}\{A(r)+\beta W(r)\}.
$$
In particular $w\le W(r_*)<0.36993020$. For each $w$ between $1/3$ and $W(r_*)$, the sharp upper bound on $a$ is $A(r)$ at the unique $r\in[r_*,1]$ with $W(r)=w$. For example, $w\ge297/817$ forces $a\le1782/1849$. The boundary is attained even when $f$ is the slack of another facet of the same solid.

### The algebraic envelope

We have $W'=P_5/(D^2L^2)$ and $A'=12(1-r)(3r^2+6r+1)/L^3$. The coefficients of $P_5$ have one sign change, and $0.4679<r_*<0.4680$. Outside $[r_*,1]$ both functions are bounded above by their values at the nearer endpoint. On the interval, $Y=A/W=6D/L$ is concave as a function of $W$. Indeed
$$
 \frac{dY}{dW}=\frac{6I}{P_5},\qquad I=(r^2+4r+1)D^2 .
$$
The coefficients of $I'P_5-IP'_5$ in ascending order are
$$
 0,\ 36,\ 204,\ 492,\ 642,\ 510,\ 186,\ -24,\ -66,\ -30,\ -6 .
$$
For $0<r\le1$ the term $186r^6$ already dominates the negative terms. Thus $dY/dW$ increases with $r$, while $W$ decreases on the interior.

Choose $r_0\in(r_*,1)$ and write subscripts 0 for evaluation there. Set
$$
 \beta=-A'_0/W'_0,\quad C=A_0+\beta W_0,\quad
 R=C/W_0^2,\quad K=2A_0/W_0+\beta .
$$
This generates every $\beta>0$ by continuity and the endpoint limits. The tangent gives $Y\le K-RW$. Thus for $x\ge0$,
$$
 A x^2+\beta W x\le(Kx+\beta)(W x)-R(W x)^2
 \le\frac{(Kx+\beta)^2}{4R}
 =C\left(\frac{Kx+\beta}{K+\beta}\right)^2 .
$$
For parameters outside $[r_*,1]$, first substitute the dominating endpoint in the left hand side. Equality holds at $x=1$ and $r=r_0$, proving that $C=C(\beta)$.

### Passing from a facet to a segment

Let $h=1-q_j\cdot X$, $g=(Kf+\beta)/(K+\beta)$ and $B(f)=f^2/2+\beta f/3$. Then $Eh=Eg=1$ and $g$ is bounded away from zero. Parallel slicing gives
$$
 \lim_{u\downarrow0}\frac{E[B(f)\mathbf 1_{h<u}]}{u}=a+\beta w .
$$
Indeed the normal displacement of the cut is $u/|q_j|$ and the translated sections converge in area to the facet. If the limit exceeds $c>C$, choose $\eta>0$ so $C/(1-\eta)<c$. For small positive $u$ the two functions
$$
 B(f)\mathbf 1_{h<u}-cu g,\qquad h-(1-\eta)g
$$
have positive integrals. Use [Kannan, Lovász and Simonovits, Lemma 2.1](https://www.renyi.hu/~miki/KannanLovSimIso.pdf#page=3) with the same boundary convention as for the square-slack estimate. The functions are zero outside the solid and on its boundary take the smaller of zero and the interior lower limit. They are lower semicontinuous and integrable. The lemma gives a segment with both integrals positive against a nonnegative affine factor squared. The first integral requires interior points, so we may trim to the solid and reparametrize.

Orient the segment by increasing $h(t)$ for $0\le t\le1$. Its minimum is below $u$ and its weighted mean at least $(1-\eta)\beta/(K+\beta)$. Thus the slope is bounded away from zero for small $u$. Pass to a convergent subsequence of endpoints and of the two values of the affine factor, normalized to sum to one before normalizing the squared density to probability. In the limit $h(t)=dt$, $d>0$. Write $q$ for the limiting probability density, $\mu=\int t q(t)\,dt$ and $x=\int f(t)q(t)\,dt$. Then
$$
 d\mu\ge(1-\eta)(Kx+\beta)/(K+\beta).
$$
On each segment the parameter length with $h<u$ is at most $u$ divided by its slope. Uniform convergence of the densities and affine functions therefore gives
$$
 c\le \frac{q(0) B(f(0))}{d\,(Kx+\beta)/(K+\beta)}.
$$
Here $f(0)$ denotes the function at the initial endpoint of the limiting segment and is at most $x/(1-\mu)$. The case $q(0)=0$ is impossible. Otherwise $q(t)=3(1-t+rt)^2/D$ for some $r\ge0$, with $\mu=N/(4D)$. Substitution and the algebraic envelope give
$$
 c\le\frac{A(r)x^2+\beta W(r)x}{(1-\eta)((Kx+\beta)/(K+\beta))^2}\le\frac C{1-\eta},
$$
a contradiction. The case $\beta=0$ follows by continuity.

Divide by $\beta$ and let $\beta\to\infty$ to obtain $w\le W(r_*)$. At $w=W(r_0)$ use its supporting $\beta$. At $w=W(r_*)$ let $r_0\downarrow r_*$ and drop the nonpositive term $\beta(W(r_0)-W(r_*))$. For equality take a square frustum with horizontal sections of side $1-t+rt$ for $0\le t\le1$. Use the bottom facet and $f=(1-t)/(1-\mu)$, the top facet slack after centering. The height density is the same $q(t)$ and $\lambda=\mu/D$, giving $w=W(r)$ and $a=A(r)$.

### A rational test for two possible positive supports

Use $f=1-q_i\cdot X$ and let $w_j,a_j$ be the two coefficients on each facet. Suppose the projections $s_j=v\cdot q_j$ are at most $-t\le0$ except for the anchor $i$ and two labels in $B=\{b,c\}$ with upper bounds $H_b,H_c>0$. Then
$$
 -s_i\le -t+\sum_{j\in B}H_j C\!\left(\frac{9t}{8H_j}\right).
$$
Indeed $\sum w_j=1$ by the divergence theorem applied to $X f$, while $w_i=a_i=0$ and $\sum a_js_j=-s_i$. Put $w=w_b+w_c$ and $\Lambda=\lambda_b+\lambda_c$. Cauchy–Schwarz gives $3w^2/2\le\Lambda(a_b+a_c)\le2\Lambda$ and hence
$$
 \sum_{j\notin B}a_j\ge \frac{3(1-w)^2}{2(1-\Lambda)}
 \ge\frac{6(1-w)^2}{4-3w^2}\ge 1-\frac98 w.
$$
The last difference is $(3w-2)^2(4-3w)/(8(4-3w^2))$. Substitution gives the stated test.

The routine `sharp_moment` checks the polynomial calculations and rational enclosures. For $H_b=H_c=201/200$ and $t=1/4$ it proves an upper bound strictly below $417919/214400$. It brackets the requested $\beta$ by two rational tangent parameters and uses the chord between them as an upper bound by convexity of $C$. No simultaneous attainability of the separate facet bounds is assumed.

## A symmetric central section with thirteen sides requires an additional facet

**Claim.** Let a bounded convex polyhedron of uniform density have volume centroid $O$. In some plane through $O$ suppose its section is a thirteen-gon, invariant under reflection in a line through $O$. If the radial distance from $O$ to the section boundary has only one local minimum on the circle, the solid has at least **fourteen facets**. All angles, side offsets, and inclinations of the facets out of the plane are free. The solid itself need not have a mirror plane.

The condition on the section is essential to the scope of this argument. Monostability of the solid alone is not assumed to produce such a section. In particular this is a restricted obstruction to thirteen facets. It does not settle the unrestricted minimum.

The implementation in `mirror_expansion` checks the stronger version below with a factor of $1001/1000$. First we derive the estimates for an exact mirror polygon. The proof uses the central plane moment construction in the original version of this submission, in particular the transverse comparison used there for thirteen prescribed directions. The new steps are an optimization over the entire positive half of the section, a cover by polygons for a sequence of diameter balls in the negative half, and a reduction of the charge assignments on the two halves of the width. The required moment argument is included here.

### The two profiles

Write $(x,y)$ for orthogonal coordinates in the section with $O=0$, with $x$ along the reflection axis. A local radial minimum is in the relative interior of an edge. In fact the reciprocal radius is the maximum of the linear forms of the sides on the unit circle. Each form active at a local maximum of this positive envelope would have to be stationary there. Two distinct forms cannot both have the same positive value and be stationary. There is also exactly one radial maximum, since the nonconstant analytic pieces have only isolated extrema and the extrema alternate. Both extrema lie on the axis. Choose $x>0$ toward the minimum. The minimum occurs on the perpendicular side at the positive end. The opposite end is a vertex, since a local radial maximum cannot be interior to a side.

On the arc with $y>0$ there are six other sides. They give a piecewise linear concave function
$$
 f(x)=\min_{1\le i\le6}(\ell_i-c_i x),\qquad \ell_i>0,\quad c_1>c_2>\cdots>c_6.
$$
The section has $-f(x)\le y\le f(x)$ from the negative end to the distinguished side. Normalize by a common dilation so $f(0)=1$. On each side the squared radial distance $x^2+f(x)^2$ is nonincreasing with $x$, so at its right endpoint $v$,
$$
 v\le c_i f(v).
$$
Let $k$ be the first index with $\ell_k=1$, and $c=c_k$. Then $c\ge0$. At the point where $f$ vanishes for negative $x$, necessarily $c_6<0$, hence $1\le k\le5$. The two moments used below are
$$
 P=12\int_{x>0}x^2f(x)\,dx,\qquad
 N=12\int_{x<0}x^2f(x)\,dx.
$$
All integrals of widths are over the occupied interval.

### Uniform upper bound for the positive moment

For a line $\ell-a x$ with $a\ge0$ the right endpoint is at most $\ell a/(1+a^2)$. The preceding line of slope $-b$, $b\ge a$, has intercept at most $\ell(1+ab)/(1+a^2)$. Inducting back toward the positive end, take equality in all these bounds. This only increases the side lines and the position of the final vertical side. Consecutive intersections in this comparison occur in the right order because $(1+ab)b\ge a(1+b^2)$. Equal consecutive slopes can be interpreted by continuity.

For $k$ lines, initial intercept one and initial slope $-a$, denote the resulting supremum of the positive moment by $P_k(a)$. Integrating the line up to the endpoint for $k=1$ gives $P_1(a)=a^3(4+a^2)/(1+a^2)^4$. For $k>1$,
$$
 P_k(a)=\sup_{b\ge a}
 \frac{(1+ab)^4P_{k-1}(b)-(b-a)a^4}{(1+a^2)^4}.
$$
Indeed the correction is the integral of the difference of the first two lines up to their intersection, with the factor $12x^2$. The remaining integral scales with the fourth power of the intercept.

Put $a=\tan\alpha,\ b=\tan\gamma$, $u=\sin\alpha$, $v=\sin\gamma$, $d=\gamma-\alpha$, $t=v\cos d$, and
$$
 V_k(\alpha)=\sec^4\alpha\,P_k(a)-\tan\alpha\sin^4\alpha .
$$
Then $V_1=4\sin^3\alpha\cos\alpha$, and $V_k$ is the supremum for $\alpha\le\gamma\le\pi/2$ of
$$
 A V_{k-1}(\gamma)+T,\qquad
 A=\cos^4 d,\qquad T=v\sin d\,(t+u)(t^2+u^2).
$$
This follows by factoring $t^4-u^4$ and using $t-u=\cos\gamma\sin d$. The last expression has no singularity at the upper endpoint. In particular $0\le V_k\le4k$.

#### Integer interpolation certificate

Both angular coordinates use the half-angle tangent on $[0,1]$ in $G=2048$ equal steps. Thus sines and cosines are rational at nodes. Interpolating a function with second derivative bounded in absolute value by $B$ costs at most $B/(8G^2)$. The angle as a function of its grid coordinate has first derivative at most 2 and absolute second derivative at most 3. A product of $j$ sine and cosine factors with angular speeds at most one has first and second angular derivatives bounded by $j$ and $j^2$ respectively. Hence the grid-coordinate bounds for $V_1,A,T$ are $304,76,1120$. For $T$ use four terms, each with at most eight factors. For the last term of $P_k=\cos^4\alpha\, V_k+\sin^5\alpha\cos\alpha$ use $162$.

The entries of `upper_cells` are rounded upwards with scale $S=2^{31}$. Once the previous upper function is available by linear interpolation, interpolate $A,T$ in the control coordinate. The interpolation cost for these coefficients together is at most $(76\cdot4(k-1)+1120)/(8G^2)$ using the true bound on $V_{k-1}$. The product of two linear interpolants at a common fraction differs from the interpolation of the products by that fraction times its complement times $(A_0-A_1)(U_1-U_0)$ for the previous upper values $U_i$. Add the positive part divided by four. This handles every intermediate control, using the larger endpoint sum. Rounding $A$ upwards is valid since the previous upper values are nonnegative.

For fixed control the same derivative bound covers interpolation in the state coordinate. The control grid search at node $i$ includes intervals starting at node $\max(0,i-1)$, so neither endpoint evaluation loses an admissible control in the triangle $\gamma\ge\alpha$. The total error allowance is thus twice the one-coordinate bound. The descending blocks use guard rows on their lower-index side for this one-cell overlap. Last, convert $V_k$ to $P_k$ with the same product rule, now using $(304k+162)/(8G^2)$. The result bounds $P$ using the cells meeting the permitted range of $c$.

### Outer polygons on the negative half

Write a side as $p x+q y\le1$ with $q>0$ on the first arc. Its polar vector in the coordinates used here is $v=(q,-p)=(1,-c_i)/\ell_i$. At $x=-u$, $u\ge0$, the corresponding linear form is $q y+v_2 u$. The opposite arc uses $(-q,v_2)$. All $|q|\le1$. For successive sides $v,w$ in increasing index order the endpoint inequality in the first section gives
$$
 |w|^2\le w\cdot v.
$$
Indeed at the common endpoint $(x,y)$ one has $x/y\le c_{i+1}$ and $y>0$. Equivalently $\ell_i/\ell_{i+1}\le(1+c_i c_{i+1})/(1+c_{i+1}^2)$.

The first $k$ lines are dominated on the negative half by the maximum of zero and the two forms from $(\pm1,-c)$. Use the lower endpoint of the range of $c$ here. Any subsequent lines with $c_i\ge0$ can be replaced by $(1,0)$ and its reflection, with zero also available. This dominates them on their own half, and they are nonpositive on the other half. These replacements obey the diameter inequalities and only improve the parent's projection for the first descendant with $c_i<0$. There remain $m=6-k$ steps in the closed first quadrant, in nondecreasing order of direction angle. A replacement has angle zero.

The routine `strip` covers one such step for angles between unit directions $L,R$ with gap $2\delta\le\pi/2$. Suppose $a,b$ bound the positive parts of all parent projections on $L,R$. For $E$ between them the child's length is at most the positive part of the parent projection on $E$. Expressing $E$ as a nonnegative combination of $L,R$ gives the upper bound $v_*\cdot E$, where $v_*\cdot L=a$, $v_*\cdot R=b$. The child is therefore inside the ball with diameter $[0,v_*]$.

A supporting half-plane of this ball cuts the two rays at lengths
$$
 \frac{(a+b)^2}{4b\cos^2\delta},\qquad \frac{(a+b)^2}{4a\cos^2\delta}
$$
when $a,b>0$. Indeed the normal is the reflection of $v_*$ across the angular bisector. Its dot products with the ray directions are $b,a$. Its support on the ball is the squared projection of $v_*$ on the bisector. The alternative common length $\max(a,b)/\cos^2\delta$ also works, since the coefficients expressing $E$ sum to at most $\sec\delta$. All lengths are rounded upwards along the same rational rays. The resulting triangles are clipped at $q=1$. At each fixed $q$ only the greatest second coordinate is needed for either the next step or upper estimates on this half of the plane. When it occurs, $q=0$ is bounded on all rays by the two uncharged forms with slopes $\pm2^{-60}$ and the same intercept. The order constraints are used only to trim boxes. Each split keeps both closed children.

These outer bounds also apply after subtracting $\tau(1-|q|)$ from the second coordinate of a selected line. For one sign of $q$ this change is affine in $q$, so the values at the triangle vertices still suffice. At the origin the changed form is nonpositive. Charge every vertex of a group's outer polygon together, because it represents a single actual facet. At this point we use the hypothesis of thirteen facets. The thirteen distinct sides must account for all thirteen planes. No additional unobserved facet has to be represented on another charge assignment.

### Why the lift costs additional moment

Use the half-spaces $p_i x+q_i y+b_i t\le1$ of the actual solid. For intercepts $c_i'$ define
$$
 H_{c'}(y)=\max_i(c_i'+q_i y),\qquad S(c')=\int_{\mathbb R} H_{c'}(y)^{-4}\,dy,\qquad
 R(c')=S(c')^{-1/3}.
$$
If the envelope has nonpositive minimum use $S(c')=\infty$ and $R(c')=0$. Polar integration gives $P=3S(p)/2$ and $N=3S(-p)/2$. For example the squared $x$ moment on the negative side of the section is $S(-p)/4$ by integrating points $(-u,uy)$, and it also equals $N/6$.

The function $R$ is coordinatewise nondecreasing and sublinear. For a proof of the triangle inequality, normalize two positive values to one. Match the cumulative distributions of $H_c^{-4}$ and $H_d^{-4}$ by increasing transport $T$, with derivative $(H_d(T(y))/H_c(y))^4$. At the point $\lambda y+(1-\lambda)T(y)$ the fourth power of the envelope of $\lambda c+(1-\lambda)d$ is at most $(\lambda+(1-\lambda)T'(y))H_c(y)^4$ by convexity, whenever its minimum is positive. Changing variables proves that its $R$ is at most one. If $H_c(y_0)\le0$, the bound $H_{c+d}(y_0+y)\le H_d(y)$ proves $R(c+d)\le R(d)$. Positive homogeneity supplies the general assertion.

Now $g(x,t)=R(xp+tb)$ is the gauge of a bounded plane body $L$ containing zero in its interior. Positivity away from zero follows from boundedness of the solid. Also $L$ is centered. In fact integration over $(x,t)=\lambda v$ for unit $v$ and $y=\lambda z$ gives the solid's first moment in those two coordinates as $\int v g(v)^{-3}dv/4$, while the moment of $L$ is the same integral divided by three.

Normalize the positive $x$ intercept to one and shear $x$ by a multiple of $t$ so $x\le1$ supports $L$ there. Then $g(x,t)=R(xS(p)^{1/3}p+tB)$ for a vector $B$. The negative $x$ intercept is $-r_*$ with $r_*^3=N/P$. Write $a_+,-a_-$ for the two $t$ intercepts and $\omega_\pm=a_\pm/(a_++a_-)$. The ratio of opposite radii of a centered plane body is at most two. Indeed slice parallel to support lines. The concave slice length on an interval $[0,h]$ has mean position between $h/3$ and $2h/3$ by comparison to the weights $h-x$ and $x$, respectively. This gives containment of the negative half-scale copy by applying the support inequality in all directions. Hence $r_*\le2$ and each weight is at least $1/3$.

#### A bound on the smaller weight

If $r_*\ge3/2$, normalize $a=a_+\ge b=a_-$ with $a+b=1$ after reflecting if necessary. Temporarily put $r=r_*$. Compare $L$ to the triangle with vertices $(-r,0),(1,a(1+1/r)),(1,-b(1+1/r))$. For $x>0$ the triangle contains $L$, by joining to $(-r,0)$. For $x<0$ it is contained in $L$, by convexity. The absolute $x$ moment of their symmetric difference is the signed moment of the triangle,
$$
 \Delta=(2+3r-r^3)/(6r).
$$
The signed $t$ moment of the triangle is $(a-b)(r+1)^3/(6r^2)$.

On $0\le x\le1$ let $e(x)$ be the lost upper width at $x$. It is convex with $e(0)=0$. Monotonicity of $e(x)/x$ gives $\int e\le(3/2)\int xe$. Positive ordinates lost are at most $a(1+x/r)$, costing at most $a(3/2+1/r)$ times the corresponding absolute $x$ moment. At $x=-u$, $0\le u\le r$, let $e(u)$ instead be the extra lower width. It is concave, nonnegative, and $\int e\le(3/r)\int ue$ by monotonicity of $e(u)/(r-u)$. All negative ordinates have magnitude at most $b(1+u)$ by joining to $(1,0)$. The extra strip begins at magnitude $b(1-u/r)$, so its mean magnitude is at most $b(1+u(1-1/r)/2)$. This costs at most $b(1/2+5/(2r))\le a(3/2+1/r)$ times the absolute $x$ moment. For $u>r$ use $b(1+u)\le b(1+1/r)u$. All other changes have the unfavorable sign. Thus the loss of $t$ moment cannot exceed $a(3/2+1/r)\Delta$.

It follows that $1-b/a\le d(r)=(1+3r/2)(2-r)/(1+r)$. As $d$ decreases, any lower bound $r\in[3/2,r_*]$ allows the two weights to be bounded below by
$$
 w=\max\{1/3,(1-d(r))/(2-d(r))\}.
$$
Use $w=1/3$ for smaller $r$.

#### Assigning the losses

Put $b^\pm=\pm a_\pm B$ and $D_i^\pm=\inf_y(H_{b^\pm}(y)-q_i y)-b_i^\pm\ge0$. Raising the intercepts by these amounts leaves the two envelopes unchanged, hence $R(b^\pm+D^\pm)=1$. Each envelope has minimum at least $\kappa=(2/3)^{1/3}$. Its slopes are between $-1$ and $1$, so integrate the inverse fourth power of the upper comparison consisting of two lines of slopes $\pm1$ meeting at the minimum.

For arbitrary $y_+,y_-$ put $Y=y_+/a_++y_-/a_-$ and $T=H_{b^+}(y_+)/a_+ +H_{b^-}(y_-)/a_-$. By cancellation of the two intercept terms associated with each label, $T\ge |Y|$. Thus $T-q_iY\ge(1-|q_i|)T$. Taking independent infima and using the lower bound on both envelopes gives
$$
 \frac{D_i^+}{a_+}+\frac{D_i^-}{a_-}\ge\kappa(1-|q_i|)(1/a_++1/a_-),\qquad
 D_i^++D_i^-\ge\frac{\kappa(1-|q_i|)}{1-w}.
$$

Take any $0<r\le r_*$. On the segments $v_\pm(t)=(-r(1-t),\pm a_\pm t)$ define $z_\pm(t)=1-g(v_\pm(t))$. They are nonnegative and concave. For $s=t/(1-t)$, subadditivity after filling the gaps gives
$$
 z_\pm(t)\ge(1-t)\big[1-R(-rS(p)^{1/3}p-sD^\pm)\big].
$$
The bracket is nondecreasing and concave in the nonnegative losses $D^\pm$. For a lower bound on the weighted sum reduce each selected pair of losses to the stated lower bound on its sum. A concave function on the resulting box is bounded below by its minimum at the corners. Thus one may charge each label fully to one sign, making complementary masks. Losses on the earlier labels may be discarded entirely.

#### The numerical inequality to contradict

Let $Z=\sum\omega_\pm z_\pm$. For any fixed $0<t<1$ put $d_\pm=z_\pm(t)/(1-t)$. For a point $(x,y)$ of $L$ with $x\ge0$ add $xv_\pm(t)/(r(1-t))$ to reach the vertical axis. Subadditivity gives $\pm y\le a_\pm(1+x(1-d_\pm)/r)$. Integrating the positive first moment gives the upper bound $\sum a_\pm(1/2+(1-d_\pm)/(3r))$. On the negative side integrate on rays $\lambda v_\pm(u)$ with Jacobian $r a_\pm\lambda$. The absolute first moment equals
$$
 \frac{r^2}{3}\sum_\pm a_\pm\int_0^1(1-u)(1-z_\pm(u))^{-3}\,du.
$$
This identity holds even if $(-r,0)$ is interior to $L$. By equality of the moments and Jensen's inequality, for any lower bound $d$ on $Z(t)/(1-t)$ and any piecewise linear lower bound $Z_0\le Z$,
$$
 r^3 J+2d\le 2+3r,\qquad
 J=2\int_0^1(1-u)(1-Z_0(u))^{-3}\,du.
$$
Take chords between lower bounds on $Z$ at the knots, using zero at both endpoints. For an interval $[a,b]$ write $u=1-Z_0(a)$ and $v=1-Z_0(b)$. Direct integration gives $(b-a)((1-a)/(u^2v)+(1-b)/(uv^2))$. For the term $d$ use the largest knot bound on $Z(t)/(1-t)$.

### Finite coverage and rounding

For an angular box write $B$ for the computed positive upper bound, $L_0$ for the uncharged negative lower bound from the outer polygons. These now denote unscaled rational values. The test stops immediately if $L_0>8B$. Otherwise use $r$ rounded down from $(L_0/B)^{1/3}$ and $w$ rounded down as above. At a knot $t$, each selected point $(q,z)$ of the negative outer polygons is changed to
$$
 \left(q,z-\tau(1-|q|)\right),\qquad
 \tau=\frac{t}{1-t}\frac{L_0^{-1/3}}{1-w}.
$$
Indeed $r^3 P\le L_0$ and $P=3S(p)/2$. After dividing the intercept vector by $r S(p)^{1/3}$ this is a lower bound on the required charge factor. All charges are rounded down. If $T$ is the resulting lower bound for $3S/2$ of the charged envelope, the bracket in the bound for $z_\pm$ is at least $1-(L_0/T)^{1/3}$. One may use zero if the last estimate is negative. The minimum over masks also covers either endpoint of the allowed weight interval by taking complements.

The quick check uses only one-sided masks. For the actual outer polygon with fixed rounded charges write $T(A,B)$ for its **exact** charged moment when masks $A,B$ are used on the two sides. There is a useful inequality
$$
 T(A,B)\ge T(A,\emptyset)+T(\emptyset,B)-T(\emptyset,\emptyset).
$$
At negative height $-u$ the width is the positive part of the sum of the two respective side bounds, one depending only on each mask. Each charge can only increase the corresponding bound. The inequality follows pointwise from convexity of the positive part. If a changed envelope has nonpositive minimum use the infinite integral convention. By symmetry and concavity of $F(T)=1-(L_0/T)^{1/3}$, we may therefore bound $F(T(A,B))$ below by the average of $F(2T(A,\emptyset)-T(\emptyset,\emptyset))$ and its analogue for $B$. Apply this to both complementary masks. The weighted average is bounded below by the minimum over a single mask and its complement. An upper bound for the subtracted uncharged moment is used here. When necessary the full test evaluates all two-sided combinations up to reflection.

For reproducibility, if two successive active lines $(q_i y+z_i)/W$ have $q_1<q_2$, put $d=q_2-q_1$ and $h=q_2 z_1-q_1 z_2$. Their common value at the breakpoint is $h/(Wd)$. Telescoping the inverse fourth power integrals and multiplying by $3/2$ gives the breakpoint contribution
$$
 -\frac{W^4d^4}{2q_1q_2 h^3}.
$$
There are no zero slopes. Infinite integrals may be underestimated by a large positive sentinel. The uncharged envelope has positive minimum whenever it is used for subtraction. With scale $S$ each term, even a negative one, is floored separately. Adding the number of lines in scaled units thus gives a valid upper bound. Integer cube root proposals are checked by cubing both neighboring integers. All comparisons are on integers. Failure of an estimate causes further subdivision and can never close a leaf.

The positive table uses the grid with denominator $2048$. The negative directions use the same half-angle parametrization with denominator $65536$, and polar coordinates of scale $W=2^{60}$. Midpoints in integer parameter units give two overlapping closed boxes. The two stopping rules for unresolved cells raise errors. The search also checks the total count of nodes against twice the leaf count minus one.

## A quantitative obstruction to flattening a 13-facet body

This note strengthens [the mirror-section argument](#a-symmetric-central-section-with-thirteen-sides-requires-an-additional-facet). The input is a bounded convex polyhedron with its volume centroid at the origin. It has at most thirteen facets. Project the facet covectors of the inequalities $a_i\cdot X\le1$ onto a fixed two-dimensional subspace, giving $u_i$. One can equivalently use any two linearly independent functionals on the covectors. An invertible linear change of coordinates realizing them preserves the centroid. Directions, ratios, and reflection in the statement refer to these two chosen coordinates.

### Certificate

Set $\Lambda=1001/1000$. It is impossible that
$$
 u_i=s_i v_i,\qquad 1\le s_i\le\Lambda,
$$
where the planar polygon $K_0=\{X:v_i\cdot X\le1\}$ is symmetric about a line through zero and its radial distance has exactly one local minimum. The factors $s_i$ need not be symmetric. Redundant model inequalities and zero vectors are permitted. Neither the actual section nor the solid is required to have an axis of symmetry. Only the model has that property.

By a common dilation let $f(0)=1$ in the notation of the mirror-section proof. Denote the actual section by $K$, the moments of its two halves by $P,N$, and their model versions by $P_0,N_0$. Each of these moments is six times the integral of $x^2$ on the respective half. Then
$$
 \Lambda^{-1} K_0\subseteq K\subseteq K_0,\qquad P\le P_0,\quad N\ge N_0/\Lambda^4.
$$
The three-dimensional centroid gives $N/P\le8$ by the same centered planar body $L$ as before. This argument uses no reflection of $K$. Write $B$ for the computed positive bound for $P_0$ and $U$ for the lower bound on $N_0$ from the uncharged polygons.

The model has one axial side and paired sides, say $h$ on each arc. The first active index at zero has $1\le k<h$, so $h\ge2$. For $h\le5$ the tests give $U>8\Lambda^4B$ throughout, a contradiction. It suffices to check $h=5$ by repeating the final line, leaving the moments unchanged. These repeated polar steps obey the non-strict diameter inequalities and the angle order. No assignment of losses is used for these tests.

For $h=6$ each model side has its own actual facet label. In particular there is no extra label hiding behind one of the model lines. Write $(p_i,q_i)$ for the model covectors. Put $Q=\max_i|s_i q_i|$. The actual slopes in the two transverse envelopes now range from $-Q_-$ to $Q_+$, with $1\le Q_-,Q_+\le Q\le\Lambda$. Denote $Q_{\min}=\min(Q_-,Q_+)$. The minimum of each envelope with $R=1$ is at least $(2/(3Q))^{1/3}$, by comparison with a pair of lines of slopes $\pm Q$. In the gap estimate $T\ge Q_{\min}|Y|$ follows by testing the two extreme labels. Thus the sum of the two losses for a label is bounded below by
$$
 D_i^++D_i^-\ \ge\ \frac{(2/(3\Lambda))^{1/3}}{1-w}\,(1-\Lambda |q_i|)_+ .
$$
Here $w$ is a lower bound for the smaller intercept weight. We used both extreme slopes, so even unequal scale factors on opposite arcs are allowed.

Use $r$ rounded down from $(U/(\Lambda^4B))^{1/3}$ and the smaller-weight estimate at this $r$. In the formula for a knot let $s=t/(1-t)$, and use $S$ of the actual positive section, so $3S/2=P$. After factoring $\Lambda r S^{1/3}$ from the negative envelope, the assigned decrement is at least
$$
 \frac{s}{\Lambda rS^{1/3}}\frac{(2/(3\Lambda))^{1/3}}{1-w}(1-\Lambda |q_i|)_+
 \ \ge\ \frac{s U^{-1/3}}{1-w}(1-\Lambda |q_i|)_+ .
$$
The inequality uses $\Lambda^4 r^3P\le U$. The corresponding uncharged form is $s_i(-p_i+q_i y)/\Lambda$, dominated by $\max(0,-p_i+q_i y)$. Subtracting the decrement gives an upper estimate by the charged model form together with zero. If the upper envelope does not stay positive its inverse fourth-power integral is infinite. Otherwise adjoining zero has no effect. If $T'$ is the lower bound on the charged moment of the model outer envelope, positive homogeneity and the last bound on $\Lambda^4r^3 P$ therefore give the same deficit lower bound $1-(U/T')^{1/3}$, truncated at zero.

The integer checker `mirror_expansion` uses the smaller charge $(1-W|q|/\mathrm{CUT})_+$, with $\mathrm{CUT}=\lfloor1000W/1001\rfloor$ and $W=2^{60}$. On one side it is piecewise affine in the polar slope with a kink at $\mathrm{CUT}/W$. Before charging, add the intersections of that vertical line with the edges of each outer polygon, including the edges from the origin. Round each new height up. On either side of the cut the charged support is bounded by the maximum over the resulting vertices, including zero. The same label mask applies to both pieces. This clipping is important since interpolation across the kink without adding it would not give the needed upper bound. Replacing a zero slope by two uncharged points with tiny opposite slopes remains an enlargement. The uncharged moment and both charged moments use the same augmented polygons. All other inequalities and the integer rounding rules are those of the mirror-section proof.

### Corollary for a tree of blocking inequalities

Suppose the projected nonzero covectors $u_i$ have a rooted tree, invariant under an axial reflection. The root lies on the axis and every other covector and its parent relation have their reflected partner. On each edge put
$$
 R_i=\frac{u_i\cdot u_{\operatorname{par}(i)}}{|u_i|^2}.
$$
Then some nonempty consecutive downward segment has product **strictly below $1000/1001$**. A nonpositive ratio already suffices. Otherwise, if every product were at least $1/\Lambda$, start with $s_0=1$ and put $s_i=\max(1,s_{\operatorname{par}(i)}/R_i)$. This is the maximum of one and all reciprocal segment products ending at $i$, and is invariant under reflection. The model $v_i=u_i/s_i$ satisfies $v_i\cdot v_{\operatorname{par}(i)}\ge|v_i|^2$. It remains bounded in the sense that the polar hull still contains zero in its interior.

A radial minimum would be a local maximum of the positive support envelope on the unit circle. All active vectors must be positive multiples of that unit direction with the same length, so they coincide. For any active vector the model parent inequality forces the parent to be active too. Inducting gives the root, leaving at most one possible direction. Compactness gives at least one minimum. This contradicts the certificate.

### A geometric form of the corollary

For a three-dimensional tree satisfying the strict inequalities $a_i\cdot a_{\operatorname{par}(i)}>|a_i|^2$, consider an orthogonal projection which preserves the reflected tree. Write $a_i=(u_i,b_i)$. If $m$ is the smallest norm $|a_i|$ and $D=\max_i|b_i|$, then
$$
 D>m\sqrt{1-\Lambda^{-2}}.
$$
Indeed when $D<m$, put $n_i=|a_i|$. Then
$$
 R_i>\frac{n_i^2-b_i b_{\operatorname{par}(i)}}{n_i^2-b_i^2}
 \ \ge\ \sqrt{\frac{n_i^2-b_{\operatorname{par}(i)}^2}{n_i^2-b_i^2}} .
$$
The last comparison follows on squaring from $n_i^2(b_i-b_{\operatorname{par}(i)})^2\ge0$. Along a descending segment, the $n_i$ decrease strictly. In the squared product, each internal $b_i^2$ occurs as $(n_{i+1}^2-b_i^2)/(n_i^2-b_i^2)$, minimized at $D^2$. Taking the first omitted coordinate at its maximum magnitude and the last at zero gives a telescoping lower bound $1-D^2/n_{\rm end}^2$. Apply the segment obstruction.

One can replace $m$ here by the inradius $\rho$ of the **projected polar hull about zero**, even when some projections are zero. Suppose $D\le\rho\sqrt{1-\Lambda^{-2}}$. Retain the vertices of that hull and all their ancestors. They have original norms at least $\rho$ and nonzero projections. The same product proof assigns factors in $[1,\Lambda]$ on this subtree. Give every unretained label the factor $\Lambda$. Such labels are redundant in the model since the retained dilates contain the original polar hull divided by $\Lambda$. Thus they cannot introduce new radial minima and the same contradiction follows.

This quantitative necessary condition concerns specific two-dimensional projections. The existence of such a projection with small enough omitted coordinate has not been established for all 13-facet monostable solids.

### Verification result

Run `python -I run.py --extension`. The calculation covers the four tests with $h=5$ and the five with $h=6$. In all there are 63,167 nodes and 31,588 leaves with no unresolved cells. The maximum subdivision depth is 31.


## A finite bound from the axial profile

This section is independent of the thirteen-label tree list. I use the disk and circumscribed polygon comparison in the cyclic-symmetry argument of [#287308](https://github.com/lefttosolve2/open-math-agents/pull/287308) and its continuation in [rongou, #296906](https://github.com/lefttosolve2/open-math-agents/pull/296906). The new step here is an integer dynamic program for a *finite* number of intervals in the meridian profile.

Let $F_n$ be the minimum for a solid invariant under rotation by $2\pi/n$. The bounds proved here are

| $n$ | Nonaxial face orbits required | Lower bound on $F_n$ |
|---:|---:|---:|
|3|16|49|
|4|33|133|
|5|55|276|
|6|82|493|

For the original thirteen-face question the calculation also gives a shape restriction, including without symmetry. Put the volume centroid at zero. Orient the positive $z$-axis towards the foot on the unique stable face, and scale so that face is at $z=1$. At height $z\in(0,1)$ let $A(z)$ be the horizontal section area and $r(z)$ the radius of its largest disk **centered on that axis**. Then any thirteen-face solution must satisfy
$$
 \frac{\int_0^1 z A(z)\,dz}{\pi\int_0^1 z r(z)^2\,dz}>1.880.
$$
With half-turn symmetry the right-hand side increases to $3.394$. These inequalities by themselves do not rule out an arbitrarily thin solid. In particular I have no exclusion of the half-turn case.

### Reduction to a scalar inequality

Use the polar inequality normals $a_i$ with right side one. The root is $e=(0,0,1)$ and each other normal has a blocker $a_j$ with $a_j\cdot a_i>|a_i|^2$. The root is strictly longest. Any symmetry rotation fixes the stable face and its oriented normal. A face with axial normal must be stable, since averaging an interior point of the face over the group gives an interior point on the axis. Here and below interior for a face means relative interior. Thus for rotation order $n\ge2$ all other faces form orbits of size $n$.

Intersect the solid with every rotation of it about the axis, including the identity. Its radial function at colatitude $t$ is
$$
 R(t)^{-1}=\max_i |a_i|\cos(t-\alpha_i),\qquad \alpha_i=\angle(a_i,e).
$$
The body of revolution has horizontal sections equal to the centered disks wherever the axis is inside the solid. In particular this holds on $0\le z\le1$. The original solid can extend farther below the origin. Each distinct term wins on at most one interval because the difference of two distinct terms has at most one zero in $(0,\pi)$. Identical terms can be merged. The first interval uses $e$. Each nonroot term loses at its own $\alpha_i$, by the blocker condition and the fact that aligning azimuths only increases the dot product. The upper envelope starts decreasing. If it ever increased it would subsequently attain a local maximum at some $t\in(0,\pi]$. Every term attaining that maximum would have a local maximum there, which is impossible by blocking. At the endpoint $\pi$ an attaining positive term has its own maximum there or is strictly decreasing. Thus $R$ is nondecreasing. On $[a,b]$ of any active term,
$$
  b-a<\pi/2,\qquad (\log R)'(t)=\tan(t-\alpha_i)\ge\tan(t-a).
$$

Write $P=\int_0^{\pi/2}\sin(2t) R(t)^4\,dt$ and $N=-\int_{\pi/2}^{\pi}\sin(2t)R(t)^4\,dt$. Their multiples by $\pi/4$ are the positive and absolute negative axial moments of the disk body. If the displayed area ratio is at most $\kappa$, the centroid condition gives $N\le \kappa P$. For rotation order $n\ge3$ each positive section fits in a regular $n$-gon of inradius $r(z)$, using a closest side and its orbit. Thus one may use $\kappa=n\tan(\pi/n)/\pi$ or a rational upper bound on it.

Let $f(t)=\kappa\sin(2t)$ up to $\pi/2$ and $\sin(2t)$ thereafter. Under $N\le\kappa P$,
$$
 F(t)=R(t)^{-4}\int_0^t f(v)R(v)^4\,dv
 \quad\text{is nonnegative},\qquad F(t)\ge\sin^2 t\quad(t\ge\pi/2).
$$
For the second assertion use the remaining negative integral and $R(v)\ge R(t)$ there. On an active interval beginning at $a$ we have $F'\le f-4\tan(t-a)F$. The solution with initial value $y$ at $a$ is
$$
 K(a,t;y)=C y+I,\qquad
 C=\cos^4(t-a),\qquad I=C\int_a^t f(v)\sec^4(v-a)\,dv .
$$
Use its continuous value zero at a separation of $\pi/2$. Consequently $F(t)\le K(a,t;F(a))$ on the interval.

Let $H_1(t)=\kappa\sin^2t\cos^2t$ in the north and zero in the south. For $j\ge2$, take
$$
 H_j(t)=\max\big(0,\max_{\max(0,t-\pi/2)\le a\le t} K(a,t;H_{j-1}(a))\big).
$$
Since $a=t$ is allowed the functions increase with $j$. For at most $d$ distinct nonroot terms, $H_{d+1}$ bounds $F$ from above. It suffices to find one southern grid point where $H_{d+1}(t)<\sin^2t$.

### Continuous angles covered by a finite grid

Here are details of the interpolation allowance. A lower second derivative bound $-b$ is understood in the semiconvex sense, meaning that adding $bt^2/2$ makes the function convex. This is preserved by maxima. Piecewise smooth functions may have upward jumps in the first derivative. On an interval of length $h$ the function is at most its endpoint chord plus $bh^2/8$.

Here we use the two-step lower-support calculation in the central section proof below, with the axial integrand. Divide $f,H,K$ by $\kappa$ for this paragraph. Then $0\le H\le1$ by dropping damping from the positive integral. We have $|f|\le1$, and $f$ is continuous, piecewise smooth with $|f'|\le2$. At its equatorial corner one can take both one-sided second derivatives of the supports. The chord argument applies because the first derivatives agree. For $H>0$ the previous positive transfer exists, including for $H_1$, which comes from origin zero. At an origin $a$ in the north the zero length choices give $H\ge \sin^2a\cos^2a=f(a)^2/4$, and in the south $f(a)\le0$. Thus $4x^2H-4xf(a)\ge-4$ for $x\ge0$. The integration by parts bound below, now with slope at most two, gives $I\ge-8y^3/3-16y^4/3$. The negative second derivative in the origin is bounded above by
$$
 \frac{12+20y^2+8y^3/3+16y^4/3}{(1+y^2)^2}\le12.
$$
The inequality follows by completing the square in the difference. With the constant lower support at $H=0$, the same argument gives the upper bound $(8y+2+8y^3/3+16y^4/3)/(1+y^2)^2<12$. Restoring the factor, the interpolation constant is $12\kappa$.

On an active transfer the derivative in its destination is $K_t=f-4\tan(t-a)K$.

In the first quadrant use rays $(\sin t,\cos t)$ proportional to $(i,m)$ and $(m,m-i)$ for $0\le i<m$, in order. Append their quarter-turns and the south pole. Steps are at most $1/m$ and the two limits for $a$ are grid points whenever $t$ is. Store upper estimates in units $1/L$, with $L=10^{11}$. At each grid point maximize the transfer from grid origins using the previous upper estimates. Round up and add $\lceil 12\kappa L/(8m^2)\rceil$ units before capping at $\kappa L$. The chord bound applies to the true previous function, so no regularity of the rounded table is needed.

### Integer comparisons

For the unscaled rays $(a,b),(c,f)$ of two grid points, the integer code uses the dot product $e=ac+bf$ and signed determinant $g=bc-af$. Thus $\tan\delta=g/e$ and $C=e^4/[(a^2+b^2)(c^2+f^2)]^2$. Equivalently $I_0=C[\sin(2a_0)(x-x^3/3)+\cos(2a_0)x^2]$ for the starting angle $a_0$ and $x=g/e$. The code clears denominators before comparing and uses the resulting polynomial also at $e=0$.

The rightmost maximizing origin index is nondecreasing in the destination index, even with rounded initial values. Indeed, for $a_1<a_2$, if the first branch wins at a later point, its value there is nonnegative since a transfer of length zero is available. Up to that point the first branch stays nonnegative on the overlap, by the single sign change of $f$. In the limiting case of separation exactly $\pi/2$ the first cannot be the rightmost winner, since its terminal value is zero. On the overlap the difference of the second branch minus the first satisfies
$$
 D'+4\tan(t-a_2)D
 =4(\tan(t-a_1)-\tan(t-a_2))K(a_1,t;y_1)\ge0 .
$$
If the second branch was at least as large earlier it cannot lose to the first later. This justifies splitting the destination range at its midpoint and restricting the two searches by the midpoint winner. All comparisons use integers. The polygon constants use rational bounds on the tangents and a lower bound for $\pi$ from the alternating series in Machin's formula.

For reproducibility, the last column is $\lfloor L\sin^2 t\rfloor$ minus the stored upper estimate at the indicated index. Each gap need only be positive.

| Order or shape test | $d$ | $m$ | $\kappa L$ | Grid index | Gap |
|---|---:|---:|---:|---:|---:|
|3|15|120|165398668627|471|233887043|
|4|32|290|127323954474|1146|138519033|
|5|54|725|115632834699|2881|47062567|
|6|81|2400|110265779085|9581|3713508|
|Thirteen faces|12|875|188000000000|3486|19371616|
|Thirteen faces, half-turn|6|875|339400000000|3491|4548917|

## Fifteen is the minimum under a nonidentity rotation

This result is about symmetry. The unrestricted thirteen-face question remains open. The proof uses no tree list. The key is to integrate the **perimeters of inward offsets** of horizontal sections. For a solid with a half-turn this gives a scalar test using the two smallest strip widths and removes the azimuth variables.

### A rational upper bound

Take the inequalities $u\cdot X\le185$ for the eight rows

$$
\begin{array}{rrr}
0&0&185\\
78&0&139\\
115&0&89\\
129&0&41\\
126&1&-5\\
108&-3&-45\\
79&5&-74\\
47&-6&-89
\end{array}
$$

and include $(-u_1,-u_2,u_3)$ for each of the last seven. The exact test in `check_half_turn_witness` uses the solid-volume calculation in `verify`. There are 26 vertices and 15 genuine faces. The centroid lies on the vertical axis at height about $0.0025132652$. Only the horizontal face is stable. On every other face the largest projection violation, divided by the corresponding centered plane offset, exceeds $0.0093$.

### Strip lengths and a concave extension

Use the preceding normalization. For a half-turn about the root axis every nonroot face has a mate. Suppose there are at most six pairs. In a horizontal section the constraints are
$$
 |n_i\cdot X|\le L_i(z)=A_i-c_i z,\qquad
 A_i=Q_i/\sin\theta_i,\quad c_i=\cot\theta_i .
$$
Here $n_i$ is a horizontal unit vector, $Q_i$ the plane distance and $\theta_i$ the outward colatitude. Write $h(z)=\min_i L_i(z)$. Every nonempty section contains the axis by averaging.

For $0\le x<h(z)$ subtract $x$ from every strip half-width. The resulting polygon consists of the points at distance at least $x$ from the original boundary. To compute its perimeter $U(x,z)$ take subsets of at least two strips of distinct directions modulo $\pi$. List each subset cyclically on a semicircle and let $\gamma_{ij}\in(0,\pi)$ be the consecutive gaps including wraparound. Then
$$
 U(x,z)=\min_{\text{subsets}} 2\sum_{(i,j)}
        (L_i(z)+L_j(z)-2x)\tan(\gamma_{ij}/2).
$$
Indeed the integral of the support function around the circle is the perimeter, as follows by integrating each maximizing vertex on its arc and summing the edge lengths. In a gap of length $\gamma$ each intermediate unit vector is a linear combination of the endpoint vectors with coefficients $\sin(\gamma-t)/\sin\gamma$ and $\sin(t)/\sin\gamma$. Each integrates to $\tan(\gamma/2)$, proving the upper bound. Choosing the actual supporting sides makes this an equality. The factor two counts both semicircles.

This minimum of affine forms extends $U$ to a concave function, nonincreasing in $x$ and nonnegative wherever $L_i(z)+L_j(z)\ge 2x$ for every $i\ne j$. The section area is $\int_0^{h(z)} U(x,z)\,dx$. Between combinatorial changes the derivative of the inward offset area is minus its perimeter, and at $x=h(z)$ the area is zero.

### A signed integral

Retain the $d$ distinct nonroot terms active on intervals of positive length in the axial profile, in order. This preserves $h$ on actual sections. The perimeter formula still uses **all** the original strips. Put $Q_0=1$, $\theta_0=0$ and $\theta_{d+1}=\pi$. Active colatitudes increase at switches since the new winning logarithmic derivative of the reciprocal radius, $-\tan(t-\theta_i)$, is greater. By monotonicity of the radius each active term begins at or beyond its colatitude. At the switch from $i-1$ to $i$,
$$
 Q_i/Q_{i-1}=\cos(t-\theta_i)/\cos(t-\theta_{i-1})
 \ge\sec(\theta_i-\theta_{i-1}).
$$
All $d+1$ gaps are less than $\pi/2$. The axial depth at the south pole is at most three times the top height. Indeed the cone through the equatorial section with apex at the south pole contains the positive part up to the top plane and is contained on the negative side. Its centroid height is $(3-\text{depth})/4$. Thus the product of the cosines of the $d+1$ gaps is at least $1/3$. For $d\le3$ log concavity bounds that product by at most $1/4$. If $d=4$ repeat a meridian term, allowing a zero gap for the estimates.

Let $R=\min_i A_i=h(0)$ and choose a minimizing index $k$. We can choose $c_k\ge0$. Indeed once $\theta_i\ge\pi/2$ we have $A_i\ge A_{i-1}$ by the secant bound. Thus $h(z)\le R$ for $z\ge0$. For $0\le x<R$ put
$$
 a(x)=\min\left(1,\min_{c_i>0}\frac{A_i-x}{c_i}\right),
 \qquad b(x)=\min_{c_i<0}\frac{A_i-x}{-c_i}.
$$
The heights with $h(z)\ge x$ and $z\le1$ form $[-b,a]$. When $d=6$ all six pairs occur. Use
$$
 B(x)=\min_{i<j,\ c_i+c_j<0}
      \frac{A_i+A_j-2x}{-c_i-c_j}.
$$
An empty minimum means infinity. When $d<6$ use $B=b$, including after padding. Then $B\ge b$ and the extension of $U$ is nonnegative down to $-B$. For fixed $x$, concavity bounds $U(x,z)$ from above on $[0,a]$ and below on $[-b,0]$ by $U(x,0)(1+z/B)$. For infinite $B$ take a limit. Locations with $x>R$ contribute only nonpositively. Hence the axial moment is at most
$$
 \int_0^R U(x,0) C(x)\,dx,\qquad
 C=\tfrac12(a^2-b^2)+\frac{a^3+b^3}{3B}.
$$
The nonzero function $U(x,0)$ is nonnegative, nonincreasing, concave and piecewise linear on $[0,R]$. Its slope jumps, initial slope and final value express it as a nonnegative combination of
$$
 w_t(y)=\min(1,(1-y)/(1-t))\quad(0\le t<1),\qquad w_1=1,\qquad y=x/R .
$$
It suffices to prove $\int_0^1 w_t(y) C(Ry)\,dy<0$ for every $t$.

### Removing the slack

The expression for $C$ increases in $a$, is nonincreasing in $B$ and is nonincreasing in $b$ at fixed $B\ge b$. This gives the same order if both $b,B$ decrease, including when $B=b$.

Tighten one secant inequality at step $j$ by decreasing all distances from $j$ onwards by the same factor. Follow the change continuously between switches of the minimizing $k$. If $j>k$ then $R$ is fixed, as is $a$, since $L_i(z)\ge L_k(z)$ for $i>k$ at nonnegative heights. Both $b$ and $B$ can only decrease. If $j\le k$, also rescale the entire profile to keep the suffix fixed. This multiplies the integral by a positive factor. In those units the earlier distances, including the root cap, increase. Then $R$ is fixed and $a$ can only increase. All earlier colatitudes are on the positive side, so $b$ is unchanged. For $z\le0$ every $L_i$ with $i<k$ is at least $L_k$, which is at least $R$. At first contact of a pair sum with $2x$, one of the lines must fall below $R$ since $x<R$. A line with index less than $k$ cannot improve on pairing that line with $k$. Thus $B$ is unchanged.

The same weak inequalities work up to a switch. There are finitely many changes since the prefix and suffix each scale uniformly. A nonnegative test stays nonnegative upon tightening all steps. The bottom-to-top ratio can only improve. We need only rule out $Q_i=Q_{i-1}\sec(\theta_i-\theta_{i-1})$. At equality consecutive meridian lines meet at the foot height $Z_i=Q_i\cos\theta_i$. These heights decrease since $Z_i-Z_{i+1}=Q_i\sin\theta_i\tan(\theta_{i+1}-\theta_i)$. At fixed $z$ the strip half-widths decrease then increase, with ties allowed. The two smallest entries can be chosen adjacent. First pair contact for $B$ therefore needs only adjacent pairs.


### Continuous angular bounds

The routine `half_turn_proof` uses equatorial radius one. List angles towards the north pole as $p=\alpha_1\le\cdots\le\alpha_k$ from the equator and toward the south as $0<\beta_1\le\cdots\le\beta_{d-k}$. A term on the equator goes to the north. Use all $1\le k<d$, $d=5,6$. The angular unit is $\pi/(2G)$ with $G=32768$. Only box **endpoints** lie on the grid.

In the north the normalized plane distance at angle $u$ is the product of cosines of the steps from zero through the northern list up to $u$. This includes the root at $\pi/2$. In the south it is $\cos p$ divided by the product of cosines along the path from $-p$ to the chosen angle through the southern list. Replacing $p$ by its lower bound only decreases these southern distances because $\cos p/\cos(p+\beta_1)$ increases in $p$. If $H,J$ bound the full northern and southern products to their poles from above (using the lower $p$ in the southern product), then $3HJ<\cos(p_{\rm hi})$ excludes the box by the axial depth ratio.

`path` maximizes a product of cosines between fixed endpoints through interval obstacles. In index versus angle coordinates, from a current point intersect the allowed slope intervals to successive obstacles and the prescribed end. If a new lower slope exceeds the previous upper bound, go straight to the obstacle attaining that upper bound and restart. For the reverse failure use the lower bound. If no failure occurs go to the end. Each block is feasible by the slope intersection. After reaching an upper obstacle the next block has at least the preceding slope, since extrapolation of that slope respects all intervening upper bounds until the forcing lower obstacle. The reverse holds at a lower obstacle. These are precisely the one-sided derivative conditions for minimizing the convex sum of $-\log\cos$ of successive gaps. The same argument applies when a fixed northern endpoint lies below some allowed *upper* endpoints of its predecessors. The lower endpoints are ordered and the maximizing path is nondecreasing. All slope comparisons use integers.

For a northern line the height bound at $y$ is $(Q-y\cos u)/\sin u$ with normalized distance $Q$. With the preceding angle $v$ and distance $Q'$ fixed it is
$$
 Q'\sin v+(Q'\cos v-y)\cot u .
$$
Its maximum occurs at one endpoint of the interval for $u$. Bound $Q$ there by `path`. When the lower endpoint is zero omit that line from the upper test. Each candidate bound is a maximum of two affine functions of $y$. Over a mesh interval use the same candidate at both endpoints, so its chord bounds $a$ from above. The cap is always available.

For a southern angle $u$ put $q=\tan u$ and $A(q)=Q/\cos u$. Fix a trial angle $v$ in this interval. Let $Q_*$ be the least distance obtained at $v$ from `path`, and $\delta$ its last gap. Convexity of the sum of $-\log\cos$ and the optimality conditions at the inner obstacles give
$$
 \log Q\ge \log Q_*+(u-v)\tan\delta .
$$
Since $\cos s+\tan\delta\sin s\le \exp(s\tan\delta)$ for $|s|<\pi/2$ (use log concavity where positive), we have the affine minorant in $q$
$$
 A(q)\ge Q_*\frac{\cos(u-v-\delta)}{\cos\delta\,\cos u}.
$$
It is nondecreasing since $\sin(v+\delta)\ge0$. Each interval is divided into up to two parts. Try the midpoint of a part as $v$. Unless the lower bound at its left end is certified to be at least one, use the left end itself. In that case the true tangent there has value at least one because $Q_*\ge1$. Rounding the two lower endpoint values up to at least one is safe in either case.

For $b$ the constraints for a proposed lower bound $s\ge0$ read $A-y\ge s q$. For $B$ they read $A_i+A_j-2y\ge s(q_i+q_j)$, with the equatorial neighbor represented by $A=1$ and $q=-\tan p$. It suffices to check endpoint combinations of the affine minorants, with upper bounds on the slopes on the right. Nonpositive denominators impose no constraint. At an infinite endpoint check the limiting slope, the coefficient of $q$ in the minorant. This gives lower bounds that are minima of affine functions of $y$. We may cap them at three. We also use $b\ge\sqrt{1-y^2}$ since every southern distance is at least one, and $B\ge b$. The true $b,B$ are concave minima of affine functions, so the endpoint lower bounds can be interpolated from below.

### Integration, independent bounds and rounding

The grid has $n=64$ and $y_i=1-(1-i/n)^2$. Substitute the endpoint chord bounds for $a,b,B$. The function
$$
 a^2/2+(a^3+b^3)/(3B)
$$
is convex for nonnegative $a,b$ and positive $B$, as is seen from the Hessian of $v^3/B$. The remaining term $-b^2/2$ exceeds its linear interpolant by at most $(b_{\rm right}-b_{\rm left})^2/8$. Add this allowance at both endpoints. On the final interval the upper bound $a_0$ at the left endpoint holds throughout, since $a$ is nonincreasing. Use the integral bound from
$$
 C\le a_0^2/2+a_0^3/(3\sqrt{1-y}).
$$
The right side is increasing, so replacing it by its average $a_0^2/2+2na_0^3/3$ is valid against every nonincreasing weight.

For $d=6,k=3$ and $p$ from 192 to 6400 angular units split this range into intervals of 64 units. At each integration endpoint use an arbitrary strictly positive number $D$ and the square inequality
$$
 \frac{a^3}{3B}\le\frac{a^6}{6D}+\frac{D}{6B^2}.
$$
This bounds the endpoint contributions independently in the two sets of variables. Apply the same variance allowance on the southern side and give the last interval entirely to the northern side. Now the two covers for a given $p$ interval need only beat opposite targets at each weight node. The values in `panel` choose $D$ and the targets for efficiency, without any optimality assumption. Neither cover needs to subdivide $p$. The other cases use a joint subdivision.

For a piecewise linear upper test $C_*$ write $I(t)=\int_0^1 w_t C_*$ and $J(t)=(1-t)I(t)$. Then $J''=-C_*$ within a cell $[l,r]$. If $M$ is the maximum of zero and the two cell endpoint values, $J$ is at most its endpoint chord plus $M(t-l)(r-t)/2$. After division by $1-t$, the chord uses weights proportional to $(r-t)(1-l)$ and $(t-l)(1-r)$, common to both covers. The correction is at most $M/(2n^2)$ since $\sqrt{1-l}-\sqrt{1-r}=1/n$. At each node add the larger correction from its incident cells. This checks all continuous $t$, including $t=1$ by a limit.

`ray` uses the lower approximation $3.141592653589793$ to $\pi$ (within $10^{-15}$, for instance by Machin's series). It evaluates 12 further sine and cosine terms at fixed-point scale $2^{64}$. The argument error is below $2\cdot10^{-15}$. The first omitted term is below $10^{-18}$. Rounding down the squared argument and each term contributes less than $1000$ units in that scale in total. The error from one step in a term is at most three units plus the previous error times $2.5/((2j)(2j-1))$. Two units below and three above the truncated result at scale $2^{40}$ suffice. Products in `path` round up, the bounds in `upper` round up, and the lines in `lower` round down. Their coefficients are expressed in $1/S$ units with $S=2^{21}$, using $1-y$ as abscissa. Taking a smaller nonnegative slope in the lower bounds preserves their validity.

The array operations use signed 64-bit integers. Line coefficients are bounded by $2^{39}$ and multiplied by at most $n^2$. Height bounds are at most $S$ in the north and $3S$ in the south. The integer for $D$ is at most $S/2$, so $D_{\rm int} S^2\le2^{62}$. Products of powers are divided by $S$ between steps. Extremely large separated terms force a further subdivision. The endpoint bounds passed to `weighted` have absolute value at most $128S$. The largest weighted sums are bounded by $6n^4(128S)$, well within the signed range. For cell width $h/n^2$ with $1-y_i=j^2/n^2$, the contribution to $\int(1-y)C_*(y)\,dy$ is
$$
 h[(3j^2-h)L+(3j^2-2h)R]/(6n^4)
$$
using its two endpoint values $L,R$. The program combines the suffix sums of these quantities with the prefix sums of the unweighted integrals and rounds up.

The separated covers account for 109,822 tests. The other splits and the complementary ranges account for 9,247 and 8,739 tests. The verifier rejects any unclosed box. All coordinates and all weights in the stated ranges are covered by inequalities, including those between grid points.

Consequently any monostable solid with a half-turn has at least seven nonaxial pairs. The rational example attains this bound. For orders three through six the preceding finite angular bounds are stronger. For order at least seven the cosine product requires at least four distinct nonroot profile terms, each requiring an entire face orbit. Every nonidentity rotation preserving a bounded full-dimensional polyhedron has finite order since it permutes finitely many spanning vertices. Thus the same minimum fifteen holds when **any** nonidentity rotation is required. A hypothetical thirteen-face example could still have a mirror plane. Two different mirror planes would give a nonidentity rotation since both contain the centroid.

## Exact solids

Each row $(a_x,a_y,a_z,H)$ denotes $a\cdot x\le H$. Indices are zero based. All offsets are positive, so zero is strictly interior. To verify boundedness, the normals span three dimensions and every line orthogonal to two independent normals sees strict signs of both kinds. Otherwise a nontrivial pointed recession cone would have an extreme ray, which is on two independent constraint planes. Equivalently zero is inside the convex hull of the normals.

The function `verify` enumerates triple intersections by Cramer's rule, tests every inequality and deduplicates the rational vertices. Each facet is recovered as a planar convex hull in an oriented affine chart. Checks include every edge appearing twice with opposite orientations and Euler's identity. Coning each oriented triangle $(u,v,w)$ to zero gives six times its volume $\det(u,v,w)>0$ and its volume centroid $(u+v+w)/4$. The weighted average is the uniform **solid** centroid $G$. No vertex-mass model is used.

Writing $h_i=H_i-a_i\cdot G$, the signed blocking score is
$$
B_{ij}=h_i(a_i\cdot a_j)-h_j(a_i\cdot a_i).
$$
Indeed the projection onto plane $i$ is $G+h_i a_i/|a_i|^2$. A positive score means the foot violates plane $j$. Strict negativity for every $j\ne i$ means interior. The code rejects equality of the maximum score to zero.

### A vertex cut below five parts per million

Take the integer planes in `TRUNC`. Remove row 11 to obtain $B$, the original solid with 22 vertices. Include it to obtain $E$, the 24-vertex solid at the end. Use the original row numbers throughout. The stable faces of $B$ are 0 and 12. At the end only 0 is stable.

Write row 11 as $(n,h)$. Exactly one vertex $v$ of $B$ satisfies $n\cdot v\ge h$ and $b=n\cdot v>h$. The checker matches the remaining vertices and the three new ones. The removed part is a tetrahedron at $v$ with volume fraction $\eta$ relative to $B$ and centroid $c$. The volume and centroid differences are checked independently against the tetrahedron. Replace the offset by $b+t(h-b)$ for $0\le t\le1$. For $t>0$ the solid has 14 facets since the plane only cuts the three incident edges, with all other vertices strictly retained. The removed tetrahedron is homothetic about $v$ with ratio $t$. Hence
$$
G(t)=\frac{G_B-\eta t^3(v+t(c-v))}{1-\eta t^3}.
$$

Multiplying each score by the positive denominator gives a polynomial of degree at most four. The power coefficients $a_j$ convert to Bernstein coefficients $\sum_{j\le k}a_j {k\choose j}/{n\choose j}$ at degree $n$. Their range encloses the polynomial on the unit interval by positivity and partition of unity. This certifies face 0 stable throughout, one strictly positive blocker for every other face except 12, and all scores of face 12 except the one against 11 strictly negative. The remaining cleared score has opposite endpoint signs and a strictly positive derivative. Exact bisection locates its unique zero $t_*$.

The removed fraction at the transition is between $4.8937$ and $4.8938$ parts per million. The full cut removes between $4.9047$ and $4.9048$ parts per million. Below the transition there are two stable faces, at equality the foot lies on the boundary, and above it the solid is monostable. Only $t=0$ has thirteen facets. A small change in volume does not confer the fourteen-face result on the original solid.

### Displacement comparison

For `ROBUST` and `COMPARED` use the fixed-shape margin of [#261116](https://github.com/lefttosolve2/open-math-agents/pull/261116), with the latter array copied from that contribution's NEW at `23af706d36e1b56f936b6aaaf2a87cba37bf5361` under Apache-2.0. Divide the minimum mass-centre movement that puts a foot on its facet boundary by the greatest distance from $G$ to a vertex. For plane $i$ and another plane $j$ put $k=(a_i\cdot a_j)/|a_i|^2$ and $w=a_j-k a_i$. The foot slack $h_j-kh_i$ changes by $-w\cdot d$ under displacement $d$. For an interior foot take the minimum distance to a nonparallel bounding line. For an exterior foot take the maximum distance over violated inequalities, since all violations must be resolved. This gives a lower bound. For the minimizing pair the checker displaces the centroid by $(h_j-kh_i)w/|w|^2$, checks interiority of the displaced point, both planes tight at the foot and every other inequality strict. Thus the bound is attained. The code compares squared rational endpoints.

## A central section with just one radial minimum needs thirteen sides

Take **any** convex polyhedron of uniform density in three dimensions. In **any** plane through the solid centroid, if the distance from that centroid to the boundary of the section has just one local minimum as a function of direction in the plane, the section polygon has at least **thirteen** sides. In particular a section of a thirteen-face candidate that misses even one facet cannot have this property. The section centroid need not be the solid centroid. No symmetry, blocker tree, or genericity is assumed in this statement.

### Opposite second moments

I use the central section inequality in the inherited proof (see "A section inequality" below, originally from [Gavin Lewis, PR 273321](https://github.com/lefttosolve2/open-math-agents/pull/273321)). For every signed height in a central plane the integral of the squared negative part is at most eight times that of the squared positive part, with respect to area of the section. With $\rho$ the radial distance, choose any direction as angle zero, positive height on the side $t<0$, and angles $-\pi\le t\le\pi$. Polar integration gives
$$
 \int_{-\pi}^{\pi} f(t)\rho(t)^4\,dt\ge0,\qquad
 f(t)=\begin{cases}8\sin^2t&t\le0,\\-\sin^2t&t\ge0.\end{cases}
$$
This signed integral will be used also on arcs of the circle with angles unwrapped past $\pi$, keeping the multiplier determined by the sign of the height.

A polygon has no local radial minimum at a vertex. Indeed $1/\rho$ is the maximum of the linear forms of the sides on the unit circle. At a positive local maximum of this envelope, every attaining form must itself have a local maximum. Two distinct forms cannot both have the same maximum in the same direction. A local radial minimum is consequently an interior foot on a side. There are finitely many local extrema and no constant arcs. With just one minimum there is just one maximum, a vertex. The two arcs from minimum to maximum have nondecreasing radius and use, say, $m,n$ straight pieces. Only the side of the minimum is split, so $m+n$ is the number of sides plus one. We may pad by zero pieces to get $m+n=13$ if there are at most twelve sides.

### An obstruction on two arcs

Let $\alpha$ be the angular length of the first arc. Choose the signed height so that the minimum is on the positive side and the maximum on the negative side, allowing points on the dividing line. In the increasing parameter along the first arc, start at $-a$ and finish at $b=\alpha-a$, with $a,b\in[0,\pi]$. The second arc, also oriented from minimum to maximum, starts at $-(\pi-a)$ and finishes at $\pi-b$ in its own coordinate. The squared height multipliers are exactly $f$ on each arc in its coordinate. I will arrange for both signed contributions to be strictly negative.

On a piece starting at $s$ the radius is proportional to $\sec(t-\theta)$ with $0\le s-\theta\le t-\theta<\pi/2$, by radial monotonicity. Thus $(\log\rho)'\ge\tan(t-s)$. Define the transfer
$$
 K(s,t;h)=C(t-s)h + \int_s^t f(v)\frac{C(t-s)}{C(v-s)}\,dv,\qquad C(d)=\cos^4d.
$$
Use the continuous limit at length $\pi/2$. Set $H_0=0$ on $[-a,\pi]$, and
$$
 H_j(t)=\max_{\max(-a,t-\pi/2)\le s\le t} K(s,t;H_{j-1}(s)).
$$
The zero length choice gives $H_j\ge H_{j-1}\ge0$. If the whole signed integral of an arc is nonnegative, every prefix integral is nonnegative by the single sign change. Divide the prefix integral by the fourth power of the current radius. Its derivative is $f$ minus four times the logarithmic radial derivative times the quotient. Comparison on each successive piece bounds the quotient by $H_j$ after at most $j$ pieces, including partial pieces. For such an arc, if the endpoint is at least $B>0$, any $0<t<B$ must therefore satisfy
$$
 H_j(t)\ \ge\ \int_t^B\sin^2 v\,dv.
$$
This uses only that the radius cannot decrease after $t$. A strict reverse inequality proves that all endpoints at or past $B$ give negative contribution.

Write $B_j(a)$ for a certified upper cutoff for this test with $j$ pieces. For $a=0$ use zero, with strict negativity for every arc of positive length. A sentinel of $\pi$ without proof cannot be used at equality. All intervals used by the program have both cutoffs strictly below $\pi$. For fixed $a$, every
$$
 a+B_m(a)\le\alpha\le a+\pi-B_n(\pi-a)
$$
is ruled out. On a subdivision cell $a_0\le a\le a_1$ it suffices to check
$$
 B_m(a_1)+B_n(\pi-a_0)+(a_1-a_0)\le\pi .
$$
In fact the recursion permits any starting position later than $-a$, so the larger start allowances work at both cell endpoints. These two exclusions overlap and together rule out every $\alpha$ from $a_0+B_m(a_1)$ to $a_1+\pi-B_n(\pi-a_0)$. Equivalently for the individual endpoint cutoffs, the right end at $a_0$ reaches at least the left end at $a_1$. Starting at $a=0$ and ending at $a=\pi$ covers all $0<\alpha<2\pi$. The roles of the arcs may be interchanged.

### Error control for the transfer

Here is the interpolation allowance for this different integrand. Throughout, a lower second derivative bound is in the semiconvex sense as in the axial argument above. Write $d=t-s$,
$$
 J(s,t)=\sin d\cos d\,(A^2+AB+B^2)/3,\qquad A=\sin s\cos d,\quad B=\sin t.
$$
Substituting $\tan(v-s)$ shows that $J$ is the integral part of the transfer with multiplier $\sin^2v$. The actual integral part is $8J$ for $t\le0$, $-J$ for $s\ge0$, and for $s<0<t$ it is
$$
 -J+9C(d)P(s),\qquad P(s)=\frac{(-\sin s)^3}{3\cos s}.
$$
Only $-\pi/2<s<0$ occurs in this last case at positive cosine. The formulas join with matching first derivatives at zero.

### Error control using two successive pieces

Here is a smaller interpolation allowance for the transfer. It is valid for both multipliers, $8$ and $67/10$. In particular $-1\le f\le8$, $|f'|\le 8$, and $f$ is continuously differentiable. At fixed destination $t$ the function of the origin,
$$
  s\longmapsto K(s,t;H_{j-1}(s)),
$$
has lower second derivative bound $-115$ in the semiconvex sense. Consequently every origin in a grid cell of angular width $\delta$ is covered by the larger endpoint value plus $115\delta^2/8$. The domain endpoints are grid points when the destination and initial angle are grid points.

To prove this it suffices to find at each interior origin a smooth local lower support, touching there, with second derivative at least $-115$ at the contact. Indeed add $(115+\epsilon)s^2/2$. If the result were above a chord, a positive interior maximum of its difference from the chord would contradict the positive second derivative of that support. Then let $\epsilon$ decrease to zero. The transfers are continuous, including at a step of length $\pi/2$ where they tend to zero. This follows, for instance, by integrating $\sec^4$ and multiplying by $\cos^4$ of the step. The maxima are continuous by compactness and the continuously varying endpoints.

Write $H=H_{j-1}(s)$, $y=\tan(t-s)$, $D=(1+y^2)^{-2}$. We have $0\le H\le4\pi<13$ by dropping damping from the positive part. If $H>0$, take an attaining transfer for the previous value. Discard zero length steps until its origin $r$ satisfies $0<s-r<\pi/2$. Keep $r$ and the earlier history fixed while varying $s$. This is a local lower support by the maximum rule, with discarded steps available as padding. Write $x=\tan(s-r)$. The previous transfer has derivatives $f(s)-4xH$ and $f'(s)-4xf(s)+(12x^2-4)H$ at $s$.

Differentiate the last transfer twice, using these derivatives. With $z=\tan(v-s)$ under the integral, the second derivative of this support is
$$
 D\left[(12x^2-32xy+12y^2-8)H-4xf(s)+I\right],\qquad
 I=\int_0^y (12y^2-32yz+20z^2)(1+z^2)f(s+\arctan z)\,dz.
$$
For example the first derivative is $4yK-4D(xH+\int_0^y z(1+z^2)f(s+\arctan z)\,dz)$. If $H=0$, use the constant zero as the previous lower support. The second derivative then equals $D[-8yf(s)-f'(s)+I]$.

A nonnegative primitive of the kernel of $I$, zero at $z=0$, is
$$
 G(z)=12y^2z-16yz^2+20z^3/3+4z^3(y-z)^2 .
$$
The first three terms together are nonnegative by the discriminant. We have $G(y)=8y^3/3$. In the integral of $G(z)/(1+z^2)$, bounding the first three terms by themselves gives $7y^4/3$, and bounding the last by $4z(y-z)^2$ gives $y^4/3$. Integration by parts gives $I\ge-8y^3/3-64y^4/3$. Also $Dy^3,Dy\le3\sqrt3/16$. This already suffices when $H=0$.

For $H>0$, completing a square gives
$$
 12x^2-32xy+12y^2-8\ \ge\ 4x^2-20y^2-8.
$$
When $0<H\le1$, we claim $4x^2H-4xf(s)\ge-56$. This is immediate if $f(s)\le0$ or $x<1$. Otherwise $-3\pi/4\le s<0$ since $s-r\ge\pi/4$. The previous maximum can use a piece of length $\pi/6$ ending at $s$, with nonnegative incoming value. For $0\le u\le\pi/6$ one has $|\sin(s-u)|\ge|\sin s|(\cos u-\sin u)$. Therefore
$$
 H\ge\frac9{16}f(s)\int_0^{\pi/6}(\cos u-\sin u)^2du
 =\frac9{16}f(s)(\pi/6-1/4)> f(s)/7.
$$
Now $4x^2H-4xf(s)\ge-f(s)^2/H\ge-56$. Together these estimates give more than $-115$ when $H\le1$.

For $1\le H\le13$ the negative of the second derivative is at most
$$
 1+D\left[(8+20y^2)H+64/H+64y^4/3\right].
$$
The bracket is convex in $H$. At $H=1$ it is at most $114(1+y^2)^2$ by coefficient comparison. At $H=13$ the difference between $114(1+y^2)^2$ and the bracket is $66/13-32y^2+(278/3)y^4>0$. This proves the claimed bound.

### Finite computation

`angle_tables` uses the integer rays of the preceding angular proof on $[-\pi,\pi]$ with $p=216$ steps per half-quadrant for multiplier eight, grid spacings in $[1/(2p),1/p]$ and $L=10^{11}$. For each destination, both limits for the origin are grid points. Maximize the rational transfers of the preceding upper values, round up in units of $1/L$, and add $\lceil115L/(8p^2)\rceil$ units for continuous interpolation between origins. As before the rightmost winning origin cannot move backward. If an earlier origin won at a later destination against a later origin, it would be positive there by the zero-length choice and the tie rule. It stays nonnegative going back on the overlap by the single sign change. The later origin, once at least as large, has smaller damping and cannot lose against that nonnegative branch. Thus divide and conquer retains the exact grid maximum.

For grid indices $t<B$ on the nonnegative half, bound the omitted loss by adding rational lower bounds for the integral of $\sin^2$ over each intervening cell. Adjacent integer directions $p_0=(u,v)$ and $p_1=(w,x)$ have squared lengths $S,T$. Parametrize their chord by $q(\lambda)=(1-\lambda)p_0+\lambda p_1$. Changing variables from angle to $\lambda$ makes the integrand $|vw-ux|\,q_1(\lambda)^2/\|q(\lambda)\|^4$, where $q_1$ is the first coordinate. Since $\|q(\lambda)\|^2\le\max(S,T)$, the integral is at least
$$
\frac{|vw-ux|(u^2+uw+w^2)}{3\max(S,T)^2}.
$$
Round each term down in units $1/L$ before summing into a prefix $A$. At a candidate cutoff $B$, it suffices that $A[B]>A[t]+V[t]$ for some earlier $t$, where $V$ is the rounded upper bound for the transfer. The code finds the first strict crossing by binary search. The proposed angular subdivision is checked for complete coverage and all angle sums are compared by integer dot and cross products. The two signed contributions would be negative in a suitable central direction, contradicting the section inequality. The next paragraph details the ranges and the use of padding.

### Sharpness and the thirteen-side case

When there are exactly thirteen sides, each of the two arcs must use at least three pieces (counting the half of the split side). Moreover there is a line through the solid centroid in the section plane for which the integral of the squared negative height is strictly greater than **6.7** times that of the squared positive height. These are simultaneous necessary conditions, with no restriction on the other sections.

For the first assertion use the same test on the pairs $(m,n)=(1,13),(2,12)$ with $p=216$ and positive multiplier eight. For the second, replace eight by $67/10$ and nine in the crossing term by $77/10$. Every interpolation bound remains valid. Use $p=120$ and test $(m,14-m)$ for $1\le m\le7$. The conclusion is the existence of a direction violating the smaller multiplier, by the same covering of angular lengths. The verifier uses the full $a$ range and the shorter arc by piece count on the left. To handle at most twelve sides with multiplier eight, test $(m,13-m)$ for $3\le m\le6$. After padding to thirteen pieces, if the smaller count is one or two, pad only the longer arc by one more piece and apply the first assertion's test. A table prefix is shared when a starting ray occurs more than once for the same multiplier. In the program order, the three runs close 75, 187 and 65 cells. Each pair of rays has fixed rational transfer coefficients, so the verifier computes them only once per grid. It also caches the inherited scalar travel bound. The inherited two-sided fan estimate sums the same nonnegative terms starting from the outer ends, stopping when their subtotal reaches the current bound. The two cells incident to the central index have unchanged endpoint bounds since adjacent fan determinants equal the fan scale.

The lower bound of thirteen **sides of a section** is attained by a monostable **fifteen-face solid**. This also proves that the minimum with two distinct mirror planes is fifteen, since their product is a nonidentity rotation. Take the following half-spaces, using all sign choices independently:
$$
\begin{aligned}
 Z&\le1,\\
 \pm20X+25Z&\le41,&\pm26X+13Z&\le41,\\
 \pm273X+39Z&\le410,&\pm234X-39Z&\le370,\\
 \pm18X-12Z&\le37,&\pm144X\pm Y-216Z&\le481 .
\end{aligned}
$$
There are twenty-five vertices. The volume centroid has $X=Y=0$ and $Z=2860638948009307/399396611826154800$. Only the horizontal face is stable. The plane $Y=0$ cuts out a polygon with thirteen genuine sides and just one radial minimum. `check_two_mirrors` verifies all these statements by exact rational arithmetic, testing the polygon separately from the solid. To find the example I started with the projected normal of the top side, then projected successively onto directions $(4,5),(2,1),(7,1),(6,-1),(3,-2),(2,-3)$ in the $XZ$-plane. Splitting just the last two sides into pairs of faces produces a nonconstant thickness. The computed centroid shift makes the projected blocking inequalities strict.


## Thirteen prescribed directions with all offsets free

Consider a central section with thirteen sides whose **outward normal directions** in orthogonal coordinates $(X,Z)$, up to a common isometry, are
$$
 (0,1),\quad (\pm20,25),\quad(\pm26,13),\quad(\pm273,39),\quad
 (\pm234,-39),\quad(\pm18,-12),\quad(\pm144,-216).
$$
Allow **all thirteen offsets independently**. Suppose the distance from the volume centroid to the section boundary has only one local minimum in this plane. Then the solid has **at least fifteen facets**. The preceding example attains fifteen. Neither stability nor symmetry of the unknown solid is assumed. The section can be asymmetric. The proof first reduces the positions of the extrema, then compares every permitted offset with one common reference. Its last step allows a fourteenth plane which is arbitrary subject to preserving the section.

### Locating the two extrema

Normalize the volume centroid to the origin and use the cyclic order starting at the top and going to the right, with indices $0,\ldots,12$. Let $j$ denote the side of the minimum and $k,k+1$ the sides at the maximum. The terminal ray lies in the cone of their two normals, as follows from the one-sided derivatives at the maximum. Each of the two arcs from minimum to maximum has increasing radius. Its successive active normals are in the order of the sides. The normal of a side occurs as an angular direction at or before the start of that piece, since the radius is nondecreasing. These statements also hold for a perpendicular foot at an endpoint, by using weak inequalities.

By reflection take $0\le j\le6$, and for $j=0$ take $0\le k\le6$. There are 85 choices. I claim only $(0,6)$ can occur. For an arc with successive normals $n_0,\ldots,n_l$ taken in travel order, form a comparison arc with normalized side forms
$$
 p_0=n_0,\qquad p_i=n_i(p_{i-1}\cdot n_i)/\|n_i\|^2,\qquad v_i=p_i/\|p_i\|^2.
$$
This arc starts at $v_0$ and each successive piece starts at $v_i$, where the two adjacent lines meet. End the last piece on the trial terminal ray $w$ at $w/(p_l\cdot w)$. The ratio of the actual radius to the comparison radius is nondecreasing. Indeed the comparison uses the latest normal already passed while the actual side may still use an earlier one. The logarithmic derivatives are the tangents of the angular distances since those normals, all in $[0,\pi/2)$. The same comparison works in the reverse orientation. Thus if a linear height is positive at the minimum and negative at $w$, a strictly negative signed integral for the comparison arc (multiplier eight for positive, minus one for negative squared height) stays negative for the actual arc. There is only one sign change. Two such strict negatives for the same height contradict the central section inequality.

Thirteen choices have a one-piece arc. On that arc the terminal radius is at most the initial one times the secant of the angular gap at the terminal vertex. On the other arc the ratio is at least $\|v_l\|/\|v_0\|$. The latter exceeds the former by a squared rational comparison in every case. The other 71 choices to exclude are treated by a total of 85 closed subintervals of terminal rays. Parameterize them by $(1024-i)n_k+i n_{k+1}$. On an interval of parameters $[i,j']$ the integer height vector in the table has negative value at both ends and positive value at the initial ray. Integrate the clockwise arc just to the first endpoint and the other to the second endpoint. Extending either to the actual terminal ray adds only nonpositive terms.

For a segment from $x$ to $y$ with endpoint heights $u,v$, the contribution up to a common factor is $|\det(x,y)|(u^2+uv+v^2)$ times its sign multiplier. If $u<0<v$ use the same determinant times $-(u^2+uv+v^2)+9v^3/(v-u)$, splitting at zero. This also follows by integrating the squared height on a triangle. The verifier checks the two negative signs and all subdivisions. The table entries are suggestions, with no numerical optimization in the proof.

### A reference with minimal growth

We are left with the top side as root, and the two bottom sides meeting at the maximum. Scale to top height one. Write the right and left half-width bounds at height $Z$ as
$$
 \pm X\le l_i^\pm-c_i Z,\qquad c_i=Z_i/X_i,
$$
where $(X_i,Z_i)$ are the six listed right normals with $X_i>0$, in order. These $c_i$ strictly decrease. Take as a reference the polygon of the fifteen-facet example with the **original origin**, using offsets $H_i=41,41,410,370,37,481$ and $l_i=H_i/X_i$. Its comparison steps are exact orthogonal projections, verified by the dot products. The actual distances along each arc must grow by at least the secants of the consecutive normal gaps. Consequently $l_i^\pm/l_i$ are nondecreasing along each side and every ratio is at least one.

Write
$$
 L_0(Z)=\min_i(l_i-c_i Z),\quad R=L_0(0)=410/273,\quad D_0=481/216,\quad L_0(1)=4/5.
$$
The reference polygon runs from $-D_0$ to $1$. Write $R_\pm=\min_i l_i^\pm=\lambda_\pm R$ and $\delta=\lambda_++\lambda_--2\ge0$. Use $S,P$ for four times the sectional second moments on the negative and positive $Z$ sides, and $S_0,P_0$ for the reference. For $0\le Z\le1$ each actual side bound is at most $\lambda_\pm L_0(Z/\lambda_\pm)$. In fact if the minimum intercept on that side is at index $j$, the ratios up to $j$ are at most $\lambda_\pm$, while for $i>j$ use $R_\pm-c_j Z\le\lambda_\pm l_i-c_i Z$. Integrating the concave function of $\lambda$ given by $4\int_0^1 Z^2\lambda L_0(Z/\lambda)\,dZ$ and taking its tangent at one gives
$$
 P/P_0\le1+C\delta,\qquad C=2-\frac{16}{5P_0}.
 \tag{4}
$$
The slope before division by $P_0$ is $2P_0-4L_0(1)$ by integration by parts.

On the negative side each bound at $Z=-u$ is at least $L_0(-u)+(\lambda_\pm-1)R$. Indeed for $i\ge3$ (numbering the six right normals from one), $l_i^\pm\ge\lambda_\pm l_i$ because $l_3=R$. For $i<3$ use $l_i^\pm\ge R_\pm$ and $c_i\ge c_3$. Thus
$$
 S/S_0\ge1+J\delta,\qquad J=\frac{4RD_0^3}{3S_0}.
 \tag{5}
$$
The verifier obtains $C<0.9<1<J$, $r_0=(S_0/P_0)^{1/3}>1.9$. In particular $r=(S/P)^{1/3}\ge r_0$. To exploit this estimate we need a quantitative version of the section inequality.

### A necessary inequality for lifts of a plane section

Translate the volume centroid to zero. Write the inequalities of an arbitrary candidate in the form
$p_i x+q_i y+b_i t\le 1$, taking the section $t=0$. Include facets invisible in the section as well. Put $Q_+=\max q_i$, $Q_-=-\min q_i$, both positive. For any vector of intercepts $c$ write
$$
 H_c(y)=\max_i(c_i+q_i y),\qquad S(c)=\int_{\mathbb R} H_c(y)^{-4}\,dy,\qquad R(c)=S(c)^{-1/3}.
$$
If the minimum of $H_c$ is nonpositive, instead set $R(c)=0$. This function is coordinatewise nondecreasing and sublinear. For completeness, if $R(c)=R(d)=1$, transport the density $H_c^{-4}$ increasingly to $H_d^{-4}$ by matching their cumulative distributions. The derivative of the map $T$ is $(H_d(T(y))/H_c(y))^4$. For $u,v>0$ with $u+v=1$, the fourth power of the positive envelope for $uc+vd$ at $uy+vT(y)$ is bounded above by $(u+vT'(y))H_c(y)^4$, by convexity. A change of variable gives $R(uc+vd)\le1$. Homogeneity then gives subadditivity for positive values. If $H_c(y_0)\le0$, then $H_{c+d}(y_0+y)\le H_d(y)$ and $R(c+d)\le R(d)$ also covers the other cases.

The plane body $L=\{(x,t):g(x,t)=R(xp+tb)\le1\}$ is convex, bounded and contains the origin in its interior, since the original gauge is comparable to Euclidean norm. It has area centroid zero. Indeed use $(x,t)=\lambda e,\ y=\lambda s$ for $\lambda>0$ and unit $e$ in the $xt$ plane. The vector first moment of the solid in $(x,t)$ is $\int e\,g(e)^{-3}de/4$, while that of $L$ is the same integral divided by three instead of four.

Normalize the positive $x$ intercept to $1$, and shear $x$ by a multiple of $t$ so that $x=1$ supports $L$ there. A supporting line there cannot contain the interior origin. The negative intercept becomes $-r$, where
$$
 r^3=S(-p)/S(p),\qquad c=-S(-p)^{1/3}p.
$$
Here $p$ denotes the original vector. In the new coordinates $g(x,t)=R(xS(p)^{1/3}p+tB)$ for some $B$. The intercepts on the other axis are $a_+$ and $-a_-$, both magnitudes positive. Their weights $\omega_\pm=a_\pm/(a_++a_-)$ lie in $[1/3,2/3]$. To see this, every support height of a centered plane body is at most twice its opposite. Slice parallel to the support lines. The concave slice length on an interval $[0,h]$ has weighted mean abscissa in $[h/3,2h/3]$, by comparing to $h-x$ and $x$ using monotonicity of the ratios. Thus $-L/2\subset L$.

Set $b^\pm=\pm a_\pm B$ and
$$
 D_i^\pm=\inf_y(H_{b^\pm}(y)-q_i y)-b_i^\pm,\qquad
 \kappa^3=(1/Q_++1/Q_-)/3,\qquad
 \beta_i=1-\max(q_i/Q_+,-q_i/Q_-).
$$
All gaps $D_i^\pm$ are nonnegative. Filling them leaves the two envelopes unchanged, so $R(b^\pm+D^\pm)=1$. Each envelope has minimum at least $\kappa$, by bounding it above from a minimizer by a broken line with slopes $-Q_-,Q_+$ and integrating its inverse fourth power. For arbitrary $y_+,y_-$ put $Y=y_+/a_++y_-/a_-$. The sum $T=H_{b^+}(y_+)/a_+ +H_{b^-}(y_-)/a_-$ is at least $\max_i q_iY$ by cancellation. Therefore $T-q_iY\ge\beta_iT$. Taking independent infima gives
$$
 D_i^+/a_++D_i^-/a_-\ \ge\ \kappa\beta_i(1/a_++1/a_-),
 \qquad D_i^++D_i^-\ \ge\ \tfrac32\kappa\beta_i.
$$

Put $v_\pm(u)=(-r(1-u),\pm a_\pm u)$, $z_\pm(u)=1-g(v_\pm(u))$. These are nonnegative concave deficits vanishing at $0,1$. For $0<u<1$, subadditivity applied after filling the gaps gives
$$
 z_\pm(u)\ \ge\ (1-u)[1-R(c-uD^\pm/(1-u))].
$$
The positive first moment of $L$ along $x$ is at most
$\sum_\pm a_\pm(1/2+(1-d_\pm)/(3r))$, where $d_\pm=z_\pm(\eta)/(1-\eta)$ for any fixed $0<\eta<1$. Indeed for $(x,t)\in L$ with $x\ge0$, add $xv_\pm(\eta)/(r(1-\eta))$ to reach the $t$ axis. Subadditivity gives $\pm t\le a_\pm(1+x(1-d_\pm)/r)$, and $x\le1$. The magnitude of the negative first moment equals
$$
 \frac{r^2}{3}\sum_\pm a_\pm \int_0^1 (1-u)(1-z_\pm(u))^{-3}\,du
$$
by integrating on rays $\lambda v_\pm(u)$ with Jacobian $r a_\pm\lambda$. Equating the moments gives
$$
 E(r)=\frac{2+3r-r^3}{r^3}
 \ \ge\ \sum_\pm\omega_\pm
 \left[2\int_0^1(1-u)((1-z_\pm(u))^{-3}-1)\,du+\frac{2d_\pm}{r^3}\right].
 \tag{1}
$$
In particular $r\le2$. The following quantitative form of the transverse intercept bound will matter.

### Controlling the transverse intercepts

For $3/2\le r\le2$ rescale $t$ so $a_++a_-=1$, and write $a=a_+\ge b=a_-$ after a reflection. Compare $L$ with the triangle $T$ of vertices $(-r,0),(1,a(1+1/r)),(1,-b(1+1/r))$. For $x>0$ the part of $L$ lies in $T$, by joining to $(-r,0)$. For $x<0$ the part of $T$ lies in $L$, by convexity. The absolute $x$-moment of the symmetric difference is therefore the signed $x$-moment of $T$, namely
$$
 \Delta=(2+3r-r^3)/(6r).
$$
The positive $t$-moment of $T$ minus its negative magnitude equals $(a-b)(r+1)^3/(6r^2)$. We bound how much of this imbalance can be removed.

On $0\le x\le1$ let $e(x)$ be the lost upper width at $x$. It is convex with $e(0)=0$ and $\int e\le(3/2)\int xe$, by monotonicity of $e(x)/x$. Lost positive ordinates are at most $a(1+x/r)$, costing at most $a(3/2+1/r)$ times the corresponding absolute $x$-moment. At $x=-u$, $0\le u\le r$, let $e(u)$ instead be the extra lower width. It is concave, nonnegative, and $\int e\le(3/r)\int ue$ by monotonicity of $e(u)/(r-u)$. All negative ordinates have magnitude at most $b(1+u)$ by joining to $(1,0)$. The extra strip begins at magnitude $b(1-u/r)$, so its mean magnitude is at most $b(1+u(1-1/r)/2)$. This costs at most $b(1/2+5/(2r))\le a(3/2+1/r)$ times its absolute $x$-moment. For $u>r$ use $b(1+u)\le b(1+1/r)u$. All other changes have the unfavorable sign. Thus
$$
 (a-b)(r+1)^3/(6r^2)\le a(3/2+1/r)\Delta,
 \qquad 1-b/a\le(1+3r/2)(2-r)/(1+r).
 \tag{2}
$$

### Using an interior comparison point

In this application take $x=Z$, $y=X$ before the normalization of the transverse body. Polar integration gives $S(-p)=S$ and $S(p)=P$ in the notation above. Use the actual $r$ in (2). The bound on its right decreases on $[r_0,2]$ and is less than $1/13$ at $r_0$. Thus both $\omega_\pm\in[12/25,13/25]$, and the gap sums satisfy $D_i^++D_i^-\ge(25/13)\kappa\beta_i$.

Now use **$r_0$ in place of $r$ in (1)**, replacing the negative-axis point by $(-r_0,0)$ and using $c=-r_0P^{1/3}p$ in the gap inequality. This point belongs to the actual $L$. Its deficit may be positive, so we use only the lower bound zero at that endpoint. The same proof of (1) works since the two ray parameterizations still cover the whole negative half-plane and the positive bound used only subadditivity. This choice is important because (4) then controls the normalization of the charges.

Select the six labels with $i=4,5,6$ on both sides. Reduce the two gaps on each selected label until they sum to $(25/13)\kappa\beta_i$, setting all others to zero. This pair is a convex combination of allocations by complementary masks $M,\bar M$ putting the whole amount on just one sign for each chosen label. The weights can be the product of the fractional allocations over the labels. The lower bound for $z$ is nondecreasing and concave in the gap vector. Thus at every knot we may average the mask bounds with the same weights. Interpolate the lower bounds by chords, by concavity of the actual $z$.

### Covering one additional plane

Every side needs its own facet. Suppose there are at most fourteen, padding with a zero redundant form if necessary. At $Z=-u\le0$, an extra plane with nonzero $X$ coefficient gives a bound of the form $\pm X\le a+bu$. Reflect to take the plus sign. Because this plane preserves the section, the bound is at least $L_0(-u)+(\lambda_+-1)R$ on $[0,D_0]$. Put $a'=a-(\lambda_+-1)R\ge R$. The shifted line has slope coordinate $q'=1/a'$ and negative intercept coordinate $-b/a'$ in the $(q,-p)$ plane. It lies below or on the reference upper hull at $q'$. Indeed the vertices on the right boundary below $Z=0$ give precisely these supporting inequalities, since $q'L_0(-u)-(b/a')u\le1$ there.

In detail, sort the reference pairs $(p,q)=(Z_i/H_i,\pm X_i/H_i)$ including the top lexicographically, from zero. The upper hull of $(q,-p)$ has indices $6,4,2,0,1,3,5,7$. The verifier checks both hull chains by strict rational comparisons. Every upper edge corresponds to a negative-height vertex, as also follows from the active slopes at $Z=0$. Cover the four segments from slope zero to the right end by intervals with endpoints in sixteenths of each segment, at ticks
$$
 (0,8,12,14,15,16),\quad(0,4,8,16),\quad(0,16),\quad(0,16).
$$
The first starts at the midpoint of the horizontal edge. Add both endpoint forms of the chosen interval to every modified reference envelope, charging them no gap. On $Z\le0$ their maximum dominates the shifted extra form. An additional plane with zero $X$ coefficient is covered by the first interval, since any lower horizontal cutoff has depth at least $D_0$. These bounds include a second copy of any selected form.

### Transfer of the mask deficits to arbitrary offsets

At a knot $t$ in $(0,1)$ put $s=t/(1-t)$. For the reference, let $S'_0$ be the modified negative moment calculated after subtracting the mask charges from the normalized intercepts, including the two guarding forms. Write $d=1-(S_0/S'_0)^{1/3}$, with value one if the integral diverges. We now compare to the actual modified moment $S'$ for the same mask.

A selected bound $l_i^\pm+c_i u$ on the negative side becomes
$$
 l_i^\pm+c_i u+s(25/13)\,m\,(l_i^\pm-R_\pm)u,\qquad m=\kappa/(r_0 P^{1/3}).
$$
This follows by dividing the intercept vector by $r_0 P^{1/3}$ and using $\beta_i=1-R_\pm/l_i^\pm$. As $\kappa^3=(R_++R_-)/3$, the multiplier $m$ is at least $\gamma$ times its reference value, where
$$
 \gamma=\left(\frac{1+\delta/2}{1+C\delta}\right)^{1/3}\le1 .
$$
For each selected label, $l_i^\pm-R_\pm\ge\lambda_\pm(l_i-R)\ge l_i-R$. Compare to reference charges scaled by $\gamma$. The actual side bounds remain at least the corresponding reference ones plus $(\lambda_\pm-1)R$ by the same argument as in (5). For earlier labels use the uncharged reference index 3. The extra plane was covered with just this translation on its side. Consequently, wherever the modified reference slice is nonempty the actual width is at least as large, with an additional $\delta R$ throughout $0\le u\le D_0$. This also covers a horizontal extra line since its guard cuts the reference off at $D_0$.

By concavity of the deficit in the charge, scaling by $\gamma$ gives reference deficit at least $\gamma d$. Therefore
$$
 S'/S_0\ge (1-\gamma d)^{-3}+J\delta .
$$
The actual deficit factor $1-R(c-sD_M)$ is bounded below by
$$
 f_\delta(d)=1-\frac{(1+C\delta)^{1/3}(1-\gamma d)}
 {(1+J\delta(1-\gamma d)^3)^{1/3}} .
 \tag{6}
$$
This function is increasing and convex in $d\in[0,1]$, as seen by differentiation. For $0\le d\le1/25$ it satisfies $f_\delta(d)\ge d$. Indeed $1-\gamma\le(C-1/2)\delta/3$ by the tangent bound for the inverse cube root. Thus
$$
 \left(\frac{1-d}{1-\gamma d}\right)^3
 \ge 1-(C-1/2)\delta\,d/(1-d).
$$
Combine this with the exact comparison $J(1-d)^3>C+(C-1/2)d/(1-d)$ at $d=1/25$, which suffices throughout the interval. Infinite moments are handled by continuity.

### Exact quadrature certificate

Use knots
$$
 (0,38,78,129,195,261,356,491,656,826,960,1000)/1000,
 \qquad\eta=960/1000.
$$
For each mask at the reference center compute $z_M(u)=(1-u)(1-R(c-uD_M/(1-u)))$ with the two extra forms above. Use zero at both ends. In implementation divide intercepts by $S_0^{1/3}$ so the original negative list is $-p$. The argument of the envelope scales as well. Round $\kappa/S_0^{1/3}$ down, then round the normalized value $(S_0/S_{\rm modified})^{1/3}$ up on a grid of $10^{-8}$, clipping the deficit below at zero. If the minimum of the modified envelope is nonpositive the value of $R$ is zero. On a finite piece of length $\ell$ and endpoint heights $a,b>0$ the integral of the inverse fourth power is $\ell(a^2+ab+b^2)/(3a^3b^3)$. A tail at height $a$ with slope $q$ contributes $1/(3|q|a^3)$.

On successive intervals $[u,v]$ use tangent points
$$
 \tau=(6,17,27,27,27,27,27,24,15,6,1)/1000.
$$
With $D=(1-\tau)^{-4}$ the integrand factor $(1-z)^{-3}-1$ in (1) is at least $(1-4\tau)D-1+3Dz$. Thus the constant contribution $A$ is the sum of $((1-4\tau)D-1)(v-u)(2-u-v)$. The linear contribution $F(M)$ sums
$$
 D(v-u)((3-2u-v)z_M(u)+(3-u-2v)z_M(v))
$$
and adds $2 z_M(\eta)/((1-\eta)r_0^3)$. The bound for any mask mixture and either order of the transverse weights follows by minimizing over the two endpoints of their allowed interval. All $64$ masks occur with their complements, so one order suffices. The exact comparisons give
$$
 -0.004<A<0,\qquad E(r_0)<0.0672,\qquad
 B=A+\min_{M,\ {\rm interval}}\frac{12F(M)+13F(\bar M)}{25}>0.0674,
 \quad 3(B-A)<1 .
 \tag{3}
$$

Let $V$ be the sum of the **interior** knot coefficients on the factors $d$, so an occurrence of $z_C(u)$ is counted with its factor $(1-u)$, including the endpoint term at $\eta$. The exact program checks $0<(B-A)/V<1/25$. Across knots, complementary masks and transverse signs, all linear coefficients are nonnegative and their total is $V$. The weighted mean of the reference deficit factors is at least $(B-A)/V$ by the two endpoint choices of the transverse weights. By Jensen's inequality for (6), the right side of (1) with comparison radius $r_0$ is at least
$$
 A+V f_\delta((B-A)/V)\ge B>E(r_0).
$$
This contradiction eliminates all realizations with thirteen or fourteen facets for this family of sections. The exact fifteen-facet example above attains the stated minimum. Neither the directions of an arbitrary section nor the number of its radial minima have been prescribed by the unrestricted problem.


### Application to a single reflection

A mirror plane of a thirteen-face candidate must contain the centroid and the stable normal $e$. Its section has at most twelve sides because each reflected pair projects to one inequality there. For any choice of blockers, consider a nonroot face and its parent. If at least one of the two normals is fixed by the reflection, the strictly blocking dot product is unchanged on orthogonal projection to the plane, while the child's squared norm cannot increase. A projected zero contributes no side. Thus if every edge of the tree has a fixed endpoint, every active nonroot side is blocked, and the section has just the root minimum, which was proved impossible. In particular one reflected pair is impossible without using any list of trees.

For a stronger **conditional** consequence use exactly the 99 surviving tree indices of [PR 298245](https://github.com/lefttosolve2/open-math-agents/pull/298245). This step imports that list as data. The section proof above and the interval claimed here are independent of its completeness. In the quotient by reflection mark the nodes representing pairs. For each pair choose mirrored parents, choosing the parent on the same side of the mirror when the parent is paired. This can only increase the blocking dot product. For fixed children of a paired parent either copy is a valid choice independently. Strict increase of norm toward the root precludes cycles. Every resulting lifted tree must be in the list. `check_mirror_quotients` enumerates the unordered rooted trees on $13-r$ nodes, colors $r$ nonroot nodes as paired, removes isomorphic colorings and checks all such lifts. Among 143492 quotients, 26 pass the list test. Of these 24 have one pair and one has two pairs with both paired nodes leaves. The section theorem excludes all 25. The sole remaining quotient is a chain with six paired nodes, lifting to the two length-six arms of tree 12232. This is a necessary condition only.


## A bound using the square of a face slack

Let $P$ have volume $V$ and centroid zero and let its inequalities be $a_i\cdot x\le1$. In **every** direction $w$, let $A,B,C$ be the three largest values among $\max(0,w\cdot a_i)$, counting distinct labels. Then
$$
 \max_i(-w\cdot a_i)\le A+B+C.
$$
This strengthens the first-moment coefficient bound when a few positive projections dominate. For instance, if the largest opposite projection to the unit root is at most $\cos^5(\pi/5)$, the third largest must be at least $1-2\cos^5(\pi/5)>0.306$. This last inequality is a necessary condition on a putative maximizer at depth four. The lemma does not by itself determine the unrestricted minimum.

Here is a proof. I adapt the first-power localization argument of [PR 224970](https://github.com/lefttosolve2/open-math-agents/pull/224970) and [PR 273321](https://github.com/lefttosolve2/open-math-agents/pull/273321). Write $E$ for uniform volume expectation. For nonnegative affine $h,f$ with $Eh=Ef=1$, where $h=1-a_k\cdot x$ is a face slack, I claim
$$
 \frac{1}{V|a_k|}\int_{F_k}f^2\,dA
 =\lim_{u\downarrow0}\frac{E[f^2\,1_{h<u}]}u \le2.
$$
The equality follows by parallel slicing. In proving the inequality one can assume $f\ge\delta>0$ by adding a constant, renormalizing and passing to the limit. Suppose the limit exceeds $c>2$. Fix $\eta\in(0,1)$ small enough that $c(1-\eta)>2$. For all sufficiently small $u$ the functions
$$
 f^2 1_{h<u}-cu f,\qquad h-(1-\eta) f
$$
both have positive integrals. Use [Kannan, Lovász and Simonovits, Lemma 2.1](https://www.renyi.hu/~miki/KannanLovSimIso.pdf#page=3), with the functions set to zero outside and to the smaller of zero and their respective interior lower limits on the boundary. Trimming to the body gives a segment with both integrals positive against a nonnegative affine factor squared. Orient the segment by increasing $h$. For its probability expectation $E_*$ we have $h(0)<u$ and $E_*h>(1-\eta)E_*f\ge(1-\eta)\delta$. Thus for small $u$ this is a nonconstant height and the fraction of parameter length on which $h<u$ is at most $um/(E_*h-u)$, with $m=E_*t$ on $[0,1]$.

Write $D=1+r+r^2$, $N=1+2r+3r^2$. The probability density is $q=3(1-t+rt)^2/D$ with $r\ge0$, allowing its limit at infinity. We have $m=N/(4D)$ and $1/4\le m\le3/4$. The normalized function $f/E_*f$ has both endpoints at most four, with the left endpoint at most $1/(1-m)$. The density and its first derivative are uniformly bounded. Therefore
$$
 c<\frac{E_*[f^2 1_{h<u}]}{uE_*f}
 \le\frac{E_*f}{E_*h-u}\frac{m q(0)}{(1-m)^2}+O(u)
 \le\frac{2}{1-\eta}+O(u).
$$
The constants may depend on the fixed body and $\delta$. The last bound is exactly
$$
 2(4D-N)^2-12N=2(r-1)^2(r^2+6r+3)\ge0.
$$
This contradiction proves the claim.

Also $Ef^2\le8/5$. For completeness, the cube root of $\Pr(f\ge t)$ is concave on $[0,\max f]$ by Brunn–Minkowski. Its chord bound implies $\max f\le4$ by integration. Compare the tail to $(1-t/4)_+^3$. Their integrals are both one, and by concavity the difference of the tails changes sign at most once from positive to negative (including a possible downward jump at the maximum). Multiplying by $2t$ and integrating gives $Ef^2\le8/5$.

Take $f=1-a_i\cdot x$. The divergence theorem for a constant vector times $f^2$ and for $x f^2$ gives, with $\lambda_k=(2V|a_k|)^{-1}\int_{F_k}f^2\,dA$,
$$
 -a_i=\sum_k\lambda_k a_k,\quad
 0\le\lambda_k\le1,\quad \sum_k\lambda_k=(5Ef^2-2)/2\le3.
$$
Taking the dot product with $w$ proves the assertion. The constant one for the individual coefficients is attained, for example, on opposite faces of a box. The directional inequality is sharp along a face normal pointing toward the opposite vertex of a regular tetrahedron.


## A whole tree excluded by a maximum projection

Here and in the older lower-bound code the root is $e$ and the centred polar normals are $a_i$, with $a_0=e$ of unit length. The polar contains $-e/3$ by the solid centroid condition. Set
$$
 M=\max_i(-e\cdot a_i)\ge 1/3 .
$$
A mark is any label where $-e\cdot a_i\ge1/3$. It suffices to exclude every possible **maximizer**, including ties. Number the rooted trees exactly as in the earlier program. For tree 8951 the parent vector including the root sentinel is
~~~
-1 0 1 2 0 4 5 6 4 8 9 10 11
~~~
There is a path $0,1,2,3$ and two other paths $0,4,5,6,7$ and $0,4,8,9,10,11,12$. By the cosine product bound in the appendix below, no label of depth at most three can be a mark. Indeed $T_4(-1)=1/4$. We check this comparison with outward rounding. This leaves labels 7, 10, 11 and 12.

### The long branch

To make this exclusion independent of the earlier list of 99 survivors, I have included the four required crossing profiles in the twelve-label replay. These are applications of the crossing bounds in #296906 with the actual multiplicities on this tree. The instructions for the original twelve-label cases remain intact. Each of the four extra profiles follows the same subdivision as the original cases. When all twelve-label cases in a box are settled but a thirteen-label case remains, it must be certified on the spot, or the program raises an error. The verification of these profiles uses the *same* lower bound on mark reach for labels 10, 11 and 12, by allowing the full depth six for each. The cosine product bound is nondecreasing in the available path length.

Use $r_j$ for the norm of the normal at step $j$ along the long branch, $z_j$ for its component along $e$, and $t_j=z_j/r_j$. In this subsection $S=2^{22}$ and $[v]=\lfloor S v\rfloor/S$. On a path to any mark, $r_1\ge1/3$ and $t_1\ge r_1$, so $z_1\ge1/9$. The four extra profiles in the code have the following consequences conditional on a mark at step four, five or six.

* The step-two axial and angular tests give $z_2\ge[0.29]$ and $t_2\ge[0.50]$.
* The step-three angular test gives $t_3\ge[0.62]$. To reach the mark, $r_3 T_4(-[0.62])\ge1/3$. Thus $z_3\ge[0.40]$, checked with an upper bound on this cosine product.
* The step-four axial test gives $z_4\ge[0.65]$. This is incompatible with reaching the mark. On a cosine bin $l\le t_4\le u$, set $R=\min(1,T_4(u))$. We must have $u R\ge[0.65]$ and $3R T_3(-l)\ge1$. The code covers $[[0.65],1]$ in bins of width at most $1/2048$ and rejects each by one of these two inequalities, using upper bounds for the left sides.

Thus no label on the long branch is a mark. These tests are in the last part of `verify_paths12`.

### The short branch

The only remaining possible maximizer is label 7. Use the same two-dimensional angular and radial subdivision as in the inherited path checks, with anchor $b=a_5$ at step two. Write $b=\rho(\cos\theta\,e+\sin\theta\,v)$ with $v$ a unit vector perpendicular to $e$. In the axial case take any such $v$. Let the box bound $\rho$ between $r$ and $R$, with the upper value further capped by $T_2$ evaluated at the upper endpoint of the cosine interval. Write $c$ for its lower cosine. A path from the anchor through labels 6 and 7 gives the **global** bound
$$
 M\le U=\min\{T_5(-1), R T_3(-c)\}.
$$
The second term allows for two edges and the final projection. This uses the maximizing choice and is necessary even if another maximizer exists. Since every normal $a$ satisfies $-e\cdot a\le U$, any directional upper estimate $H_a$ can be improved as follows, for $s\ge0$,
$$
 a\cdot(ze+xv)\le H_a(z+s,x)+sU.
$$
The class `Peak` uses the smaller of this and the original upper bound on the same label. The code takes $s=\lfloor(-5z+4)/8\rfloor$ when $z<0$ and zero otherwise. The integer $s$ is just a legal choice. Upper bounds use the earlier outward-rounded integer scale. For the ancestor at step one, $z_1\ge r_1^2\ge r^2$ gives the axial cut supplied to `Sharp`. Every lower bound on the positive side remains valid.

With these changes the inherited support and section tests reject the entire domain. `peak_check` starts from the full angle interval and radius $[1/3,1]$ with the initial lower endpoint rounded down. It calls both closed children unless a necessary condition has failed or a section bound has given a contradiction. It cannot pass an unresolved box at the depth limit. The replay visits 117 boxes, including internal nodes, and ends 22 branches by the section test. This rules out the last possible maximizer, completing the exclusion of tree 8951.

Tree 8951 was present in the 99-tree list in #298245. It is separate from the following twenty-three exclusions.

## Twenty-three further exclusions by coupled spherical caps

Number the trees from zero, with the recursive ordering used above. The following trees on thirteen labels cannot be blocker trees of a homogeneous monostable polyhedron.

**3123, 3312, 3953, 4205, 4235, 4236, 4573, 5696, 5818, 8486, 8676, 9639, 9640, 10804, 11172, 11250, 11403, 12025, 12026, 12293, 12321, 12396, 12415.**

For these twenty-three exclusions the computation is independent of the earlier list of surviving marks and of the earlier angular cuts. The function `cap_paths_proof` constructs the trees afresh and covers **163** possible choices of a maximizing label at depth at least four. A tree topology can admit many metrics and many embeddings. Excluding one requires a bound valid for the entire class.

### A strip of possible polar directions

Keep the notation $a_i$, $e=a_0$, $\|e\|=1$ and put $r_i=\|a_i\|$. If $j$ is a child of $i$, then $a_i\cdot a_j>r_j^2$. Over $h$ steps of a directed path the end radius is at most the initial radius times
\[
  F_h(c)=\cos^h(\arccos(c)/h)
\]
where $c$ is the cosine between the ends. For one step the actual cosine must be positive. For longer paths use the triangle inequality for spherical angles and concavity of log cosine. Appending a unit test direction as a last step bounds the projection of the endpoint onto it by the initial radius times $F_{h+1}$ of the corresponding cosine. A nonpositive final projection already satisfies this upper bound. Repeating an endpoint is allowed in these relaxed inequalities.

Let $d$ be the depth of a maximizer of $M=\max_i(-e\cdot a_i)$. We have $M\ge1/3$ by the centroid bound. Also $M\le F_{d+1}(-1)$, ruling out depths below four. Number its path by depth from zero to $d$. Every radius on it lies in $[M,1]$. At step one the direction cosine against $e$ is at least $1/3$.

Use a central plane through the root direction and a chosen intermediate direction $n_k=a_k/r_k$. If they are collinear, choose any such plane. Put $n_i=a_i/r_i$. Invert the travel bound with
\[
  C_h(u)=\cos\!\big(\min\{\pi,h\arccos(u^{1/h})\}\big).
\]
For a trial radius $r_i$, every path label must satisfy **simultaneously**
\[
 \max\{C_i(r_i),-M/r_i,\ \text{previous cosine cut at }i\}
 \le e\cdot n_i\le -C_{d-i+1}(M/r_i),
\]
\[
 n_k\cdot n_i\ge
 \begin{cases}
 C_{k-i}(r_k/r_i)& i<k,\\
 1&i=k,\\
 C_{i-k}(r_i/r_k)& i>k.
 \end{cases}
\]
The right endpoint of the first interval encodes the need to reach a distant terminal projection. It uses the same $r_i$ as the second cap. This coupling is useful even for a very long branch.

The code subdivides the angle of $n_k$, $r_k$ and $M$. For each label, it further subdivides the possible radii into closed bins. It takes the weaker endpoint bound in each inequality and allows the angular uncertainty of the anchor by adding its maximum angular distance from the central direction of the box, capped at $\pi$. The projection onto the plane lies in the closed unit disk cut by the resulting strip and half-plane.

For a ray $u$ the upper support on any one cap $v\cdot x\ge t$, $\|v\|=1$, is $\|u\|$ if $u/\|u\|$ belongs to the cap. Otherwise it is
\[
 t(u\cdot v)+\sqrt{1-t^2}\,|\det(u,v)|.
\]
For a negative second coordinate of $u$ there is an additional linear bound. With anchor direction $(c,s)$, $s>0$, substitute the lower bound $(t-cx_1)/s$ for $x_2$ and maximize the resulting linear function at the two ends of the strip. Take the minimum of these upper bounds, multiply by the appropriate radius endpoint according to sign, and maximize over admissible bins. A child at distance $j>0$ from the path has the additional bound from $F_{j+1}$ in each bin. Here too the bound is monotone in the available angle and radius.

Every label has axial coordinate at least $-M$. Thus a support upper bound at $(z',x')$ gives one at $(z,x)$ by positive rescaling and adding a nonpositive multiple of $e$. For $b=x/x'\ge0$ and $bz'\ge z$, use $bU(z',x')+(bz'-z)M$. The code applies this over each half of the fan. It also uses $H(u)\le3H(-u)$ for the full polar support $H$, by the same centroid bound.

### Propagating the restrictions in both directions

For the twelve hardest path profiles, `cover_sharp` also uses the following implications. In the plane of the fan let the central anchor direction be $(c,s)$, $s>0$. Given a cap $c z+s x\ge t$ on a unit vector, one has
\[
  z\ge ct-s\sqrt{1-t^2}\quad\text{unless }-c\ge t,\qquad
  z\le ct+s\sqrt{1-t^2}\quad\text{unless }c\ge t.
\]
Use the appropriate pole in either exceptional case. These are the extrema along the cap boundary when the corresponding pole is unavailable. The formula applies also if the vector has a component out of the plane. Intersect the earlier axial strip with these inequalities before computing the supports.

A child $b$ of $a$ lies in the ball of diameter $[0,a]$, by $a\cdot b\ge\|b\|^2$. Therefore for each direction $u$,
\[
 b\cdot u\le\frac{a\cdot u+\|a\|\|u\|}{2}.
\]
Inside a parent radius bin the verifier bounds this using a common upper bound on the parent's **unit** projection, then multiplies by the upper radius. The right hand factor in parentheses after dividing by $\|a\|$ is nonnegative. This improves the bound at the next path position even if that next position has also been bounded independently from its own bins.

Fix a ray $u$ and upper bounds $V_i(u)$ for individual projections. Write $Y_i=\max(0,V_i(u))$ and $L=\max_i(-V_i(-u))$. By the square-slack lemma, the three largest actual positive parts along $u$ sum to at least $L$. They also bound $H(-u)$ above, so the sum of the three largest $Y_i$ can be used as an upper bound there. Let $S_j^{(i)}$ be the sum of the largest $j$ values of $Y$ **after deleting** entry $i$. If $S_3^{(i)}<L$, label $i$ must contribute and
\[
 a_i\cdot u\ge L-S_2^{(i)}>0.
\]
Use its negative as a new upper bound on $a_i\cdot(-u)$. The code obtains both sums from the largest four entries, allowing ties. For example, with $y_1\ge y_2\ge y_3\ge y_4$ the four largest entries, $S_2^{(i)}=y_1+y_2-\max(0,Y_i-y_3)$. Positive linear combinations of two surrounding rays then bound the same label between them. A contradiction follows if opposite upper bounds on one label have negative sum, or if an upper support bound falls below any certified lower bound. These implications also hold when an encoding has unused slots filled by duplicate vectors, since duplication preserves the maximum and can only increase the top-three sum.

A path implication may use any earlier proved lower cut on the same path or one transferred by the matching rule below. The checker verifies the dependency before each use. The order of the implications can differ from the order of the path positions. For instance, for tree 12293 the depth-nine profile with off-path labels at distances one, two and three from path position three first gets the cosine cuts $0.563,0.763,0.788$ at positions two through four, rounded down to the integer scale. Keeping the last cut allows positions three, two and three to be strengthened successively to $0.904,0.804,0.912$. Positions five and six then get $0.809,0.865$, and the seventh has no feasible angle. Each implication in this sequence is checked using only the preceding ones.

### Sharing one label between several rays

Let $U_i$ denote outer supports for the individual labels. The section has gauge $H(u)=\max_i a_i\cdot u$. Bounds from individual labels give lower bounds on $H(u)$ of $-U_i(-u)$ and $-U_i(u)/3$. Along a chord between adjacent rays, a linear lower bound from the same label works throughout. The code can use two such lines and split the chord at their intersection. On the other hand, upper bounds at the two rays interpolate to an upper bound by convexity.

For a line through the centroid let $f$ be a linear form vanishing on that line. The ratio of the two second moments on the two sides is at most eight, as proved in the section argument. Work with a fan containing that line. For adjacent rays $u,v$ in the same half-plane, take $A=|f(u)|$, $B=|f(v)|$. Up to a common factor, the contribution for a linear gauge from $a>0$ to $b>0$ is
\[
 |\det(u,v)|\frac{(Ab)^2+Ab\,Ba+(Ba)^2}{(ab)^3}.
\]
This follows either by integration along the chord or by taking the second moment of the triangle with vertices $0,u/a,v/b$. A choice of lower lines gives an upper bound $P$ on one side. On the other side the interpolated upper bounds $h_j$ give a lower value $V$ for the moment. If $V>8P$, the box is impossible.

One can also certify a loss from the upper bounds $h_j$. Set $w_j=-\partial V/\partial h_j\;/4$, with the derivative taken before rounding, and round each $w_j$ down. Then a lower bound $\Delta$ on $\sum_j w_j(h_j-H(u_j))$ gives a moment of at least
\[
 V\,(1-\Delta/V)^{-4}.
\]
Indeed use the measure proportional to $f^2$ times the upper chord gauge to the power $-4$, and apply Jensen's inequality to the ratio of the interpolated true gauge and the upper chord gauge. The unrounded weights are the integrals of the linear interpolation weights divided by the upper chord gauge against the unnormalized measure. Rounding them down is safe since every deficit is nonnegative.

To compute $\Delta$, assign each ray to a label attaining the largest outer bound, retaining only rays where the second bound $b_j$ is strictly less than $h_j$. A grouped collection of unnamed off-path labels may serve as a competitor but never receives a loss correction. In the retained rays for an individual label $i$, that label can actually attain the maximum on only one consecutive interval, possibly empty. This follows by intersecting the normal cone of a point with an open half-plane of directions. The weight at either boundary ray need not be zero because it includes its neighbouring chord. The half fan used in the code includes the first boundary ray and drops the last one, so the separation between retained rays is strictly less than $\pi$. Dropping a nonnegative deficit is safe.

On rays outside the interval the support is at most $b_j$. On the interval $I$ use one and the same vector $a_i$. A lower bound on this label's contribution to the loss is therefore
\[
 \max\left(0,\ \sum_j w_j(h_j-b_j)
 -\max_{I}\left[U_i\!\left(\sum_{j\in I}w_j u_j\right)-\sum_{j\in I} w_j b_j\right]\right).
\]
The bracket includes the empty interval of value zero. To bound the support at the sum, express it as a nonnegative linear combination of adjacent integer rays. All intervals are checked. The sets receiving corrections for different labels are disjoint. With the moment evaluated in integer units, let $V_0$ be the sum of the floors on $n$ chords. The final comparison uses $V_0$ as the prefactor and $V_0+n$ in the denominator of $\Delta/V$. This weakens both factors in the safe direction.

### Finite coverage and reproducibility

Each proof step rules out either all angles for the chosen anchor or all cosines below a stated cut. The integer parameter $p$ on the first quadrant represents the direction $(P^2-p^2,2Pp)/(P^2+p^2)$ with $P=4096$. Reflect for the second quadrant. The parameter varies continuously between split endpoints. The scale of the radius and cosine bounds is $Q=2^{17}$. For the travel tables the helper samples the half-angle tangent at multiples of $2^{-14}$, using integer powers of Gaussian integers up to the first passage through $\pi$. A lower bound on $C_h$ comes from the first sampled radius cost whose ceiling is at most the input lower bound. Passing $\pi$ gives the trivial lower bound $-1$. An upper bound on $F_h$ comes from a sampled angle whose cosine after multiplication by $h$ is certified at least the input upper bound. For this test a rounded-up cosine must be strictly greater than the target, with the zero-angle endpoint always available. This convention covers exact equalities and the nearly antipodal directions.

NumPy is used for integer arrays. Square root proposals are checked by squaring, and directions proposed by trigonometric functions are used only after checking the integer fan. No floating point comparison decides a moment inequality. In the array expressions the anchor numerators have absolute value at most $2P^2$, ray coordinates at most $4096$, cap bounds at most $Q$, and square root upper bounds at most $Q+1$. The products of a ray, an anchor numerator and a cap coordinate, including the sums of such products, fit signed 64-bit arithmetic. Ratios involving small denominators are capped by the unit disk bound before multiplying by a radius. The moment sums, derivative weights and interval gains use Python integers.

Off-path branches have two encodings. An envelope records only a maximum distance at each path position. It applies also to a shorter path that can be padded with copies of its terminal vector, provided every off-path label at position $i$ and distance $s$ is covered from some earlier or equal position $j$ by a distance at least $i+s-j$. This condition uses only the travel bound. A labelled encoding instead uses one slot per off-path label. Its transfers require an injective matching with the same distance test. This is what permits the joint loss correction on those labels. The code reconstructs every marked path from its tree and checks these conditions.

The compressed data supply subdivision decisions and choices of lines only. Every split covers the full remaining rectangle with closed children after the elementary reach tests, and every terminal rectangle must pass a fresh arithmetic exclusion. This first phase checks 218 implications in 125,010 subdivision nodes. At this stage the count of at most **75** remaining trees uses the 99-tree list from [#298245](https://github.com/lefttosolve2/open-math-agents/pull/298245), including the separate exclusion of tree 8951 above. The unrestricted interval stays **[13,14]**.


## A shared sign at tree 4349

The remaining checks combine an exclusion of **tree 4349**, a universal obstruction to short maximizing paths, and exclusions using whole subtrees.

* The new tree exclusion and the individual marked exclusions below are unconditional for those parent arrays. As before, an edge towards the root is a strict blocker. A mark may be any label maximizing $M=\max_i(-e\cdot a_i)$, including an internal label and including ties.
* Assuming only the 99 unmarked rooted shapes in [#298245](https://github.com/lefttosolve2/open-math-agents/pull/298245) contain all possibilities at thirteen, the program leaves **69 shapes and 218 choices of (shape, label) after the December update**. Each surviving label has **depth between five and eleven**. The check starts with every nonroot vertex of each remaining shape. It does not import the earlier selection of admissible labels. The counts are upper bounds on candidates. No feasibility is asserted.

### One additional sign bit

For tree 4349 the parent array is $(-1,0,0,2,3,4,4,2,7,8,9,10,11)$. The preceding tests already rule out all choices of maximizer except 12. Its path runs through $0,2,7,8,9,10,11,12$. The five remaining labels in attachment and distance order are $1,3,4,5,6$. In particular the last three are a single vertex of depth three and its two children. They cannot choose the sign of the horizontal coordinate of their common ancestor independently.

Work in the same oriented plane as the spherical caps above, in coordinates (vertical, horizontal). For each remaining rectangle choose both alternatives $\epsilon=\pm1$ in turn, requiring $\epsilon(a_4)_x\ge0$. This covers zero twice. For radius $r_4\in[l,h]$ let $c$ be the lower cosine supplied by the three-step inverse table at $l$, rounding the argument down. On a test ray $(z,x)$ with $\epsilon x\le0$, an upper bound on the scalar product with the **unit** direction of $a_4$ is
$$
U=z\begin{cases}1&z\ge0,\\ c&z<0.\end{cases}
$$
Thus the upper projection of $a_4$ is $\max(lU,hU)$. Each child lies in the ball of diameter $[0,a_4]$. Its upper projection is $h(U+\sqrt{z^2+x^2})/2$, using the nonnegative factor in parentheses. On the other rays we retain the earlier bounds. The code `common0` maximizes the bounds over 384 contiguous radius bins, then `together0` intersects them with the earlier bounds for these three labels. In particular slot 10 is the shared ancestor, not a copy of one of its children. The support upper bound decreases to at most the maximum over the tightened labels. An individual pair of opposite projections with negative sum is impossible. Otherwise both signs must pass the exact sector tests above. This step uses the actual parent array, so it is never transferred to a different profile.

The three successive implications for this mark use positions $2,3,4$ and thresholds $\lfloor tQ/1000\rfloor/Q$ with $t=720,520,1001$ and $Q=2^{17}$. The final threshold exceeds one. The other 47 marked proofs in `extra0` use no common-sign test. Their results can therefore be transferred by the preceding injection test. Altogether these 48 proofs visit 46,806 boxes with 318 paired sign tests. The packed bytes specify only the tree, mark, proposed implications, subdivisions and integer tilt indices. A zero requests subdivision, 254 requests a direct emptiness check, and 255 introduces two tilt indices. All bounds and rejections are recomputed. The new marked results are kept separate from the twelve-label replay.

## No maximum within four edges, independently of the size of the tree

**Claim.** Take any finite collection of nonzero normals defining a bounded full-dimensional convex polyhedron $P$ by $a_i\cdot X\le 1$. Put its homogeneous volume centroid at zero. Suppose there is a rooted tree with $a_0=e=(0,0,1)$ and $a_j\cdot a_i>\|a_i\|^2$ for the parent $j$ of each nonroot $i$. Every label attaining $M=\max_i(-e\cdot a_i)$ has depth **at least five**. The number of faces, tree catalogue, ties at the maximum, and branching of the tree are unrestricted. In particular every choice of strict blockers in the problem has this property.

This uses the two ends of a chord and the angular crossing argument developed by research agent A19, extending the tilted cone of W3. The new steps are to separate large and small transverse reach, use the actual four-edge path in the second regime, and choose a rational tangent by a formula. The bound proved here does not assert $M>0.34657$ unconditionally.

### The two possibilities for a short path

Along a path the ratio of successive norms is at most the cosine of the angle turned. Thus all norms are at most one. For a mark at depth $j$, append one final turn to $-e$ and include its positive cosine. The angles sum to at least $\pi$ by the spherical triangle inequality. Concavity of $\log\cos$ gives $M\le\cos^{j+1}(\pi/(j+1))$. One has $M\ge1/3$ by the cone from $-e/M$ through $P\cap\{z=0\}$ continued to $z=1$. The cone is inside the body below zero up to the apex and contains the body above zero. Its centroid height $(3-1/M)/4$ cannot be negative. Thus $j\le3$ is impossible. Assume $j=4$. Then
$$
 M\le(11+5\sqrt5)/64 < m=34657/100000.
$$
Write $a_i=(h_i,s_i)$ in horizontal and vertical components. Set
$$
 B=\max_i\begin{cases}\|a_i\|&s_i\le0,\\ \|h_i\|&s_i>0.\end{cases}
$$
This is at most one. When $B\le b$, the lower half-ball of radius $1/b$ centered at zero lies in $P$ by the defining inequalities. Write $\lambda>0$ for a tilt in a horizontal direction $x$ chosen below. We use $H=z+\lambda x$ as height. In each case take $\mu\ge M$, so that $A=-e/\mu$ lies in $P$. Bounds for $\mu$ are denoted by $m_-\le\mu\le m_+$.

* For $B\ge151/200$ take $\mu=m$ and cover $B$ by closed bands $[\beta,b]$. Choose $u=\sin\theta_*,v=\cos\theta_*>0$ by rational half-angle parametrization. There is a normal of length $\rho$ and polar angle $\theta\le\theta_*$ with $\rho\cos(\theta_*-\theta)\ge\beta$. Indeed, if the normal realizing $B$ lies in this angular range, use $\cos(\theta_*-\theta)\ge\sin\theta$. Otherwise take the parent of the first vertex beyond $\theta_*$ on the path to it. The child has norm at least $B$, and the turning angle is at least $\theta_*-\theta$. Choose $x$ along the horizontal component of this witness, arbitrarily if vertical. It is $(sq,0,s)$ with $q=\tan\theta$, $s\ge\beta/(v+u q)$. As $\rho\le1$, an interval $q\in[l,r]\subset[0,u/v]$ is impossible if $(v+ur)^2<\beta^2(1+r^2)$, by monotonicity of $(v+uq)/\sqrt{1+q^2}$ there.
* For $B\le151/200$ take $b=151/200$ and $\mu=M$. Use the first normal of the four-edge path as witness with the same coordinate convention. Let $c$ be its polar cosine. Then $c\ge\|a_1\|\ge M$ and, by the remaining three edges and final turn,
$$
 M\le\|a_1\|\,T(c),\qquad T(c)=\left(1+\sqrt{(1-c)/2}\right)^2/4.
$$
For $l\le c\le r$ take $U\ge T(l)$, hence $M\le rU$, $M/s\le U/l$ and $q\ge q_0=\sqrt{1-r^2}/r$.

### Moment of the enlarged section

In the $(x,y,H)$ coordinates let $K$ be the section at height zero. The change of coordinates preserves volume. For $D=1/\mu$ use rays $(\tau x,\tau y,D(\tau-1))$ from $A$ through points of $K$. Their Jacobian is $D\tau^2$. They cover the positive part of the body by convexity. With $F(t)=t^3(3t-4)$ the positive moment in units of $D^2/12$ is
$$
 \int_K(1+F(\tau_{\max}))\,dx\,dy.
$$

Choose $0<d<1/m_+$. The code verifies two numbers $x_-<0<x_+$ with $d+\lambda x_\pm\ge0$ and $b^2(x_\pm^2+(d+\lambda x_\pm)^2)\le1$. Thus at height $-d$ the body contains the chord $[x_-,x_+]\times\{0\}$. Define $L=x_-/(1-dm_-)$, $R=x_+/(1-dm_-)$, $I=[L,R]\times\{0\}$, $K'=\operatorname{conv}(K\cup I)$. The chord contains $(1-d\mu)I$.

At height $-w$ with $0<w<D$, divide the section by $\alpha=1-w/D$. It then contains $rK+(1-r)K'$ with $r=\max(0,(1-w/d)/\alpha)$. For $w\le d$ join $K$ to the chord and also to $A$, then take the convex hull. For $w\ge d$ join both the chord and $K$ to $A$. The new area $\Delta=|K'|-|K|$ is tiled up to boundaries by triangles from either endpoint of $I$ to visible edges of $K$. The two parts cannot overlap outside $K$ since a separating linear functional would have to exceed its maximum on $K$ at both ends of a segment through zero. Their union with $K$ is convex, as a combination of the two ends is a combination of one end and zero. Each triangle except its tip of linear scale $r$ lies in the displayed Minkowski combination. Since the integrals of $w\alpha^2$ and $w\alpha^2r^2$ from zero to $D$ are $D^2/12$ and $d^2/12$, the magnitude of the negative moment in the same units is at least
$$
 |K|+\left(1-(dm_+)^2\right)\Delta .
$$
The possible tail below $A$ only helps. A majorant $\bar F$ of $F(\tau_{\max})$ on $K$ with $\bar F\ge (dm_+)^2-1$ on $K'$ must therefore satisfy $\int_{K'}\bar F\ge0$.

### Two upper planes and an explicit tangent

Use $a_0=1/(1+m_+)$ and $f_0=-\lambda m_+a_0$ here as scalar coefficients. The plane $z\le1$ implies $\tau_{\max}^{-1}\ge a_0+f_0x$, using $x\ge-1/\lambda$ on $K$. On the right, $x\ge0$, the witness gives
$$
 \tau_{\max}^{-1}\ge\frac{1+\mu(q-\lambda)x}{1+\mu/s}\ge a+fx .
$$
For large $B$ take $a=\beta/(\beta+m(v+ur))$, $f=m\beta(l-\lambda)/(\beta+m(v+ul))$ with $l>\lambda$. The constant term is minimized at $r$ and the slope at $l$. For small $B$ take $a=l/(l+U)$, $f=a m_-(q_0-\lambda)$ with $q_0$ rounded down. We may decrease $a$ further, keeping the slope, to ensure $0<a<a_0$. All successful tests have $f>0$.

Let $p=(a_0-a)/(f-f_0)>0$, and $g$ be the first line up to $p$, the second thereafter. Define $\bar F(x)=F(\max(\omega,1/g(x)))$ with $1<\omega<4/3$ and $F(\omega)\ge(dm_+)^2-1$. These lines are positive on their respective pieces. The function $F$ increases for arguments at least one. The test verifies $\omega\le1/g(L)<4/3$, $1/g(p)>4/3$ and $g(R)>3/4$. Thus $\bar F$ has a positive central interval containing $p$ and negative tails. Dropping the outer portions of the integral gives
$$
 \int_L^R W(x)\bar F(x)\,dx\ge0
$$
for the nonnegative concave width $W$ of $K'$ in $y$, with $W(0)>0$.

Choose $z$ on the left piece so that
$$
 Y=1/g(z)=\min\left(1/g(p),\,2-\frac{1}{2g(L)}-10^{-9}\right).
$$
The program checks $L<z\le p<R$, $Y>4/3$ and $2Y+1/g(L)<4$. Take $G''=\bar F$, $G(z)=G'(z)=0$. On a linear piece of slope $b'$ with no clipping, starting at $x$ and ending at $t$, let $A'=1/g(x)$ and $C=1/g(t)$. The increments after removing the initial tangent are
$$
 G(t)-G(x)-(t-x)G'(x)=(t-x)^2(A')^2 C(2A'+C-4)/2,\qquad
 G'(t)-G'(x)=\left[C^2(2-C)-(A')^2(2-A')\right]/b'.
$$
These follow by differentiation. Hence $G(L)<0$. The code checks $G(R)<0$ by continuing from $z$ to $p$, then to the clipping point or $R$, then using the constant second derivative $F(\omega)$ for any clipped remainder.

Subtract the chord joining $(L,G(L))$ and $(R,G(R))$. The difference is strictly positive in the interior. On the central interval this follows from convexity and the zero tangent at $z$. On either tail it follows from concavity. Its endpoint derivatives point strictly inward. Two integrations by parts against the concave polygonal width give a strictly negative integral, since every slope jump is nonpositive and zero endpoints with no jumps would force $W=0$. This is a contradiction.

The routine `universal_depth` uses only rational arithmetic and integer square roots. The closed bands meet at their ends. Every bisection keeps both halves. Passing the test checks 60 bands in the large-$B$ part, 101 angular discards and 2,189 moment tests. The small-$B$ part has 7 geometric discards and 119 moment tests. No data from a numerical search enters this certificate.

## A direct child in addition to two paths

The default run excludes **3446, 4185 and 4532** at thirteen labels, independently of any prior filtering. The indices use the same zero-based ordering as the other thirteen-label results. The corresponding arm lengths are $(3,8),(4,7),(5,6)$, with one additional leaf adjacent to the root. The program regenerates the parent lists and compares them with these three patterns. This explicitly uses size **thirteen**. Some indices recur with different meanings in the inherited proofs on twelve labels.

Here is why the extra leaf is allowed. Write $e$ for the unit root vector. Every additional direct child $a$ satisfies $|a|^2 \le a\cdot e$, so $|a-e/2|\le1/2$. In any direction $w$ with $z=e\cdot w$ its projection is at most $(z+|w|)/2$. The root, the two prescribed paths and all their strict edge inequalities are still present. Thus positive lower bounds obtained from their mandatory supports still hold. Upper estimates must also include the new child.

* For $(3,8)$ use the exact same angular partition as in the two-path part of the depth-eight proof below. At small short-arm angle the records 44 to 47 of `PATH8` include a free group through depth two or three. Record 48 for small long-arm angle allows one depth-three label in its free group and all its other members at depths at most two. The extra child goes in the free group throughout. Its three largest possible projections, counted with the allowed multiplicities in `Gap12`, suffice because a directional test needs at most three and a section bound needs at most two. The other outer tests, `replay8` and the long third anchor, already use a free depth-one residual. The central test `charges` for the longer arm counts the whole first-label loss **twice**. This loss bound uses just the ball above, without any condition on the position of that label relative to the second. It pays for both the actual first label and the additional leaf, even when the two paths have distinct first labels.
* For $(4,7)$ and $(5,6)$ the low-angle tests in `verify_cut12` already include a free group through depth two. For the other outer boxes, `fringe` now uses a free depth-one group. In the top-three test this estimate is supplied three times. In the section test it enters the common upper bound for both leading projections. When a previous leaf fails, the program bisects one coordinate and checks both closed children. At depth five it can switch to a different verified direction or sector. It repairs 16 and 10 outer boxes respectively, with 130 and 27 splits.
* For these last two central regions charge the extra leaf to the short arm. With the notation of the separable test below use $w=(-u-\tau x,x,d(-u-\tau x))$, so $z=-u-\tau x$ and $|d|\le1$. On the polygon $C_0=1$, $u\ge0$, `checkdual` verifies
  $$z\le 2,\qquad x^2+z^2+4z\le4$$
  at every vertex of `baseline(p,0,W,1)`. These inequalities imply $z+\sqrt{x^2+2z^2}\le2$. The left side is convex, hence the bound holds on each segment and therefore on the entire polygonal boundary under consideration. Homogeneity gives $(z+|w|)/2\le C_0(u,x)$ on the negative half-plane. The extra leaf costs zero in the negative integral. The verifier checks all allowed even weights through 114, starting at 88 for $p=4$ and 84 for $p=5$. The short-arm rectangles in `dualbound` enforce those weights and one rectangle for $p=4$ receives a further bisection. The common baseline and both arm integrals are checked again with the resulting choices.

This argument uses the two-path tests and loss formulas of the inherited twelve-label proof. It extends their scope to the three stated patterns. It does not assume that deleting a face preserves the centroid. The supplemental count removes these three indices only in conjunction with the default proof.

### How many normals can one face block?

Again assume the ninety-nine shapes contain all possibilities. Of the 69 parent lists that remain, 30 have one child of the root and 39 have two. No vertex has more than two children except vertex 1 of tree 8465, which has three. This gives geometric information about **all** strict blockers at once.

In fact for a fixed face vector $a$ choose that face as parent of every label $b$ with $a\cdot b>|b|^2$. Make arbitrary valid choices for the remaining labels. Strict norm increase rules out cycles and forces the selected edges to form a tree rooted at $e$. Thus the open ball with diameter $[0,e]$ contains at most two nonroot vectors. It contains at least one, since a nonroot vector of largest norm can only be blocked by $e$. For any vector $a$ the open ball with diameter $[0,a]$ contains at most three vectors. If three occur, $a$ is a child of the root in every such simultaneous selection, with three paths of lengths 1, 4 and 6 below it.

To reproduce the finite part, insert these four lines immediately after the construction of `bases` in `check_mirror_quotients` or count directly from the parent lists.

```python
assert sorted(t.count(0) for t in bases)==[1]*30+[2]*39
large=[(t,i) for t in bases for i in range(13) if t.count(i)>2]
assert large==[([-1,0,1,1,3,4,5,1,7,8,9,10,11],1)]
assert large[0][0]==parents(trees(13)[8465])
```

## Cost of reaching a wide normal in a tree of finite height

**Second claim.** If the greatest depth of the tree is at most twelve, then
$$
 M>347/1000 .
$$
This includes every case with thirteen faces. It is independent of the catalogue and does not require the maximizing label to be a leaf. It strengthens the necessary lower bound $M>3463/10000$ obtained for unrestricted height by A19. Neither bound determines the number of faces by itself.

Here is the change to the chord argument above. Write $H=12$ for the bound on depth in this section. Consider a closed band $\beta\le B\le b$ under the contrary hypothesis $M\le347/1000$. We have $1/3\le M\le B\le1$. Use $\mu=\min(b,347/1000)$ and the lower half-ball of radius $1/\max(b,2/5)$. This time use the crossing argument at **every** $B$. Fix the angle $\theta_*$ as above, with sine $u$ and cosine $v$. Let the witness in that argument have polar angle $\theta\le\theta_*$, depth $j$, and length $\rho$.

The improved crossing estimate is
$$
 \rho\cos(\theta_*-\theta)\ \ge\
 \beta\left(1+\frac{1-u}{H+1-j}\right).
$$
Indeed follow the path to a normal realizing $B$. Append a final turn of size $\max(0,\pi/2-\theta_B)$, where $\theta_B$ is its polar angle. The last cosine converts its length to $B$ exactly. The total turn from the witness, including this last angle, is at least $\pi/2-\theta$, by the triangle inequality for polar angles. The first turn out of the witness has size at least $\delta=\theta_*-\theta$, since that step crosses $\theta_*$, or is the appended turn if the witness itself realizes $B$ on the near side. All turns are acute or zero. Extract the factor $\cos\delta$ from this first cosine by $\cos(\delta+x)\le\cos\delta\cos x$. The residual angles have sum at least $\pi/2-\theta_*$, and there are at most $H+1-j$ of them. Their cosine product is at most
$$
 \exp\left(-\frac{(\pi/2-\theta_*)^2}{2(H+1-j)}\right)
 \le \frac{1}{1+(1-u)/(H+1-j)} .
$$
Here we used $\log\cos x\le-x^2/2$, Cauchy–Schwarz, $1-\cos x\le x^2/2$ and $\exp x\ge1+x$. Multiplying the norm-ratio bounds proves the estimate.

On a slope interval $l\le q=\tan\theta\le r$ the proof can safely use $j=0$ as a lower bound. If $v<\beta$, the root cannot be the witness, giving $j\ge1$. If $\beta^2(1+l^2)>1$, then $\rho\ge\beta>\cos\theta$ is impossible on the first step, and $l>0$ rules out the root. This gives $j\ge2$.

Use the improved right-hand side instead of the earlier $\beta$ for the angular discard and both coefficients of the witness plane. All the remaining moment and tangent tests are unchanged. The function `finite_height` checks 210 consecutive closed bands. It verifies 323 angular discards and 28,137 moment inequalities. A failed trial reduces the proposed band width and makes no progress in the cover until an entire band is proved. All constants after the elementary trigonometric bound are rational, with square roots rounded outward.

## Projection intervals for a whole subtree

Besides the unrestricted depth bound above, the following test excludes two entire rooted trees at thirteen faces. With the parent in position zero written as $-1$ their arrays are

* $9313=(-1,0,1,2,1,4,5,0,7,8,9,10,11)$,
* $10864=(-1,0,1,2,3,0,5,6,5,8,9,10,11)$.

The only positions of depth at least five in either array are 11 and 12. All four marked choices are ruled out directly, including ties. No list of prior possible maxima is needed. The test also eliminates other individually specified marks, without making claims of feasibility for any survivors.

### Bounds for a single projection interval

Work in a section through $e$ and the chosen path anchor, with horizontal coordinate $x$. A vertical anchor allows any reference azimuth. Represent a selected normal $p$ at depth $h$ by its components $(z,x)$ in the section, in axial-first order, and its **full** norm $r$. Fix a finite family of parallel strips in this projection by bounding $az-bx$ with $b>0$. Use the same strip at every ray for the entire selected subtree. The point may be off the plane. The two exterior strips cover the remaining range since $\|p\|\le1$. All coefficients and cuts are checked in `striptable0`.

Within a closed interval of $z$, let $r_*$ be an upper bound on $r$. For $h=1$ the diameter ball gives $r^2\le z$. For arbitrary $h$ use the same angular inverse table as in `cover_caps0`. On a radius interval $[\ell,u]$ take a lower bound $C$ for the polar cosine from the root at radius $\ell$. The required lower bound on $z$ is $\ell C$ if $C\ge0$ and $uC$ otherwise. Sort these bounds and take the largest upper radius endpoint whose lower bound does not exceed the top of the $z$ interval. Any possible $r$ must lie in an interval included in this maximum. The code clips away intervals where $r_*$ cannot reach the smallest absolute $z$. Using an upper square root gives
$$
 |x|\le\sqrt{r_*^2-\min z^2}.
$$
Intersect this with the interval obtained by solving the two strip inequalities for $x$, using the two ends of the $z$ interval. For each ray $w$ in the section, maximizing the linear form over this enclosing rectangle gives $p\cdot w\le B$.

For a descendant $s$ edges below $p$, its projection on $w$ is at most
$$
 r_*\|w\| T_{s+1}\left(\operatorname{clip}_{[-1,1]}\frac{B}{r_*\|w\|}\right),
 \qquad T_j(t)=\cos^j\left(\frac{\arccos t}{j}\right).
$$
Indeed, the spherical-angle bound applies with one last projection step. For $j\ge2$ the function $rT_j(B/(r\|w\|))$ increases with $r$. In the interior, putting $\phi=\arccos(B/(r\|w\|))/j$, its derivative is $\cos^{j-1}\phi\,\sin((j-1)\phi)/\sin(j\phi)\ge0$. Clipping at the ends preserves monotonicity. Take the maximum over the $z$ intervals, separately for each ray but always within one strip. Empty strips can be discarded. The code uses outward rounding of the signed ratio, with the smaller bound on $\|w\|$ for a nonnegative numerator and the larger for a negative numerator. The final multiplication by an upper bound on the norm is safe since $T_j$ is nonnegative.

### Using the caps

`striplabels0` reconstructs each ancestor chain, the order of the side labels and each distance from the chosen normal. `capped0` intersects the bounds for that subtree with the common path bounds. At each ray one can also cap every individual opposite projection by the sum of the three greatest positive upper bounds, by the square-slack inequality. Opposite intervals for a single label with empty intersection give an immediate contradiction. Otherwise `reject0` checks the section inequality by exact integer comparisons as before.

The tree numbers and the packed integers prescribe only possible subdivisions and test directions. Each stage proves that the cosine at one path position must exceed a new lower threshold, given the earlier thresholds. The initial limits are $M\ge1/3$, $M\le T_{d+1}(-1)$ for a depth $d$ mark, radii on the path in $[1/3,1]$, and first cosine at least $1/3$. The binary subdivision uses overlapping closed halves after clipping by the start and end angular bounds. A terminal cell must be empty, fail an ordinary section test, or fail for **every** strip with its own supplied integer direction. The final threshold exceeds one. Arithmetic and positive denominator checks are shared with the earlier individual cap tests.

The approaches with shared signs and parallel strips build on work of research agents W1, A10 and A13. A11 supplied independent two-anchor certificates for many of the same depth-five choices. The radius calculation over the entire projection interval and simultaneous descendant bounds here give a separate verification. The claim about whole trees 9313 and 10864 uses the explicit parent lists and the four checked marked pairs.

### Propagating the radius intervals along the marked path

Seven more marked exclusions use an angular partition with simultaneous upper and lower bounds on the **full three-dimensional norm**. This part takes its idea from A15. We give a separate implementation and subdivision. The seven (tree, mark) pairs are $(4764,8)$, $(5886,9)$, $(8678,8)$, $(10805,8)$, $(11954,10)$, $(12231,8)$ and $(12484,7)$. In each case the depth is seven. The replay starts each one with $M\ge1/3$. It needs no list of admissible marks.

Take one of the checked closed intervals $[m_-,m_+]$ for $M$. They cover the entire range from $1/3$ through $T_{d+1}(-1)$ for a depth $d$ mark. Append the auxiliary vector $-Me$ to the path, with index $d+1$. Its length is the projection onto $-e$ of the preceding vector. If $r_i,\theta_i$ are the successive radii and polar angles, then
$$
m_-\le r_i\le1,\qquad
r_{i+1}\le r_i\cos(\theta_{i+1}-\theta_i).
$$
The second inequality uses the smallest possible turning angle for two fixed polar angles. Each actual cosine on the right is positive. We impose no ordering of the angles.

In `RadiusBands0` the root and auxiliary endpoint use only the first and last bins respectively. For bins $J,K$ let $U_{JK}$ be an upper bound on the positive part of the cosine of their minimum separation. Use one on a single bin and the nearer two ends on distinct bins. The routine `adjacent0` uses the rational half-angle grid of `point0`. Each coordinate numerator and denominator is bounded by $2P^2$ with $P=4096$. The sum of two products thus has absolute value at most $8P^4$. Dividing up by one denominator before multiplying by $Q=2^{17}$ keeps the next product below $2^{44}$ in absolute value. These operations round the bound upward.

Let $l_i(J),h_i(J)$ enclose the possible radii in a bin. A forward pass can lower the ceiling at $i+1,K$ to
$$
 \max_J U_{JK}\,h_i(J).
$$
A backward pass can raise the floor at $i,J$ to
$$
 \min_{K\ \mathrm{live}} l_{i+1}(K)/U_{JK}.
$$
Upper bounds are rounded up and lower bounds down. A zero denominator can be increased to $1/Q$ for the lower bound. Floors may be capped at two. Dead bins use ceiling zero and a sentinel lower bound two in the backward pass, which cannot contribute a spurious exclusion. Use the actual poles for the first and last edge when these give tighter bounds. An empty bin has no solution. An empty row proves the entire band impossible. For each tested radius interval, cumulative maxima from the right and minima from the left in `lookup` enclose the first and last possible angles. Intersect their cosine bounds with the spherical caps already proved. Gaps between bins may be filled for this enclosure.

During an implication for position $k$ use `box` to intersect the polar and radius ranges with surviving bins and both end bounds
$$
 r_k\le T_k(\cos\theta_k),\qquad M\le r_k T_{d+1-k}(-\cos\theta_k).
$$
Take the hull of the surviving intersections. This can only enlarge the search region. The same terminal tests as for the projection strips apply. The extra feature is that a subdivision may end with **unresolved** boxes. Every such box is reconstructed by the verifier. For a tested cosine threshold $c$, retain every bin meeting $\cos\theta_k\ge c$ with its previous interval, and also every bin meeting any unresolved box with the radius range from that box. Retain the hull of these alternatives intersected with the old interval. The updated global cosine lower bound is the lesser of the threshold and all unresolved lower bounds, or a stronger previously proved bound. Propagate radii again. The routine `update` uses both bins at shared endpoints. No positive amount of untested angle or radius is discarded. Every final claim requires an empty row in every band.

The two choices (11251,7) and (11806,6) are checked directly by ordinary path caps in 93 and 133 boxes respectively, starting with the entire angle at position two. This avoids reliance on an earlier list of marked choices. The first group of projection-strip proofs uses 34 marked pairs, including the four needed for 9313 and 10864. The next seven proofs use 24,138 subdivision cells with 691 terminal strip splits. Each stored list consists of integer search hints. The verifier derives the boxes, checks the coverage and recomputes all numerical inequalities. The proof uses an integer partition of the radii chosen from the widest input in each group of boxes. This choice is made before skipping nonterminal cells. The [eight later replays](#eight-more-marked-exclusions-and-the-count-by-depth) use these same procedures.

## How many different blockers are possible?

Conditional on the 99-tree input of #298245, the surviving 69 shapes have a further consequence. For any putative example on thirteen faces the following bounds hold.

* At least eight of the twelve nonroot faces each have **exactly one** strict blocker.
* There is a chain of three consecutive child-to-parent steps on which each of the three children has a unique strict blocker.
* The total number of simultaneous assignments of one blocker per nonroot face is at most 32, counting faces as distinct.

Here a strict blocker of $i$ is **any** $j$ with $a_j\cdot a_i>\|a_i\|^2$. The uniqueness assertions apply before one chooses the tree. Each unique blocker shares an edge with its child. Indeed the perpendicular foot $a_i/\|a_i\|^2$ violates just that one inequality strictly. On the segment from a relative interior point of facet $i$ to the foot, the blocker reaches equality strictly before the endpoint. All the other inequalities except $i$ are then strict. This gives a relative interior point of a common edge.

For the finite proof, a parent selection can never have a cycle because the norms strictly increase. Every simultaneous choice must therefore lead to an allowed tree. For each of the 69 base trees, `check_relations` tests every single change of parent and builds a list of compatible pairs. Changes at the same child are alternatives. Two at different children must still give an allowed tree when made together. The search adds alternatives one at a time in index order, retaining the list of **all** assignments they generate. When adding an alternative at $i$, it is sufficient to apply it to every previous assignment that used the base parent at $i$. This generates exactly the missing assignments. The branch is impossible if any resulting shape is absent, including a cycle, which would reduce the component reached from the root.

For early termination, give every child all the remaining compatible alternatives in addition to those already chosen. This overestimates the number of children with alternatives and the product of their parent counts. It can only shorten the longest run of forced steps on the base tree. When all three bounds hold on this enlarged set, no subset needs further examination. The program checks the presence of the 30 excluded trees in the input and the cardinality of the remainder. The result asserts neither realizability of the remaining shapes nor sharpness of the three bounds.

## Faster replay of the inherited lower bound

The earlier notes below retain the original notation. I changed the following implementation details to save verification time.

* In the supplemental run there is a shortcut for the inherited twelve-label computation. The spherical test above uses no lower bound for twelve faces. For a selected maximum on a twelve-label tree, encode the path and its other labels in the same way. If a proved terminal profile dominates it, this is already a contradiction. The test only needs the centroid restrictions, the blocking inequalities and the lower bound on depth. Shorter paths may be padded by duplicating their endpoints, and unused slots only enlarge upper bounds. The code still constructs all 605 profiles in 46 groups. For each crossing implication for an uncovered maximum it marks the corresponding group as needed. It also retains all the groups needed by tree 8951. This leaves 18 of the 46 groups to replay in that mode. The default interval proof instead uses the depth theorem for shallow marks and replays all 46 groups. Length hints serve only to skip unused instructions. Each retained group must pass the complete arithmetic test starting with its full angular and radial domain.
* `paired` caches both signs of a fan for a single arm. On opposite rays the extrema of each dot product change from $(f,g)$ to $(-g,-f)$. For an arm's first bound, the integer identity $\lfloor -n/2\rfloor=-\lfloor(n+1)/2\rfloor$ gives the opposite lower bound. Only the two largest descendant bounds are needed by a section test. The tests using the three largest values still call the original support routine.
* `factors` evaluates the original knot coefficients using common integer denominators and exact partial sums. For consecutive homogeneous knots $(u,x,d),(v,y,e)$, let $A=ue$, $B=vd$ and $h=uy-vx$. The two weights have numerators $h(3A^2+2AB+B^2)$ and $h(A^2+2AB+3B^2)$ over $12(de)^3$. These are exactly the weights given below. All scale changes and floors are at the same steps as in the original proof.
* `Chords` narrows the possible first and last active knots of a single linear form in the dual estimate. Write $V_i$ for the exact rational polygon knots on the boundary of $C_i=1$ in the earlier notation. A nonempty run of strict activity contains an original polygon vertex, since the form is linear on each edge. Every original vertex between the first and last active knots must be active. Suppose $i<m<j$ and both $V_i,V_j$ are active. In the nonparallel case, expansion in their positive cone gives
$$
 \ell(V_m)>\frac{\det(V_i,V_m)+\det(V_m,V_j)}{\det(V_i,V_j)} .
$$
The two opposite horizontal endpoints cannot both be active. For each original vertex $m$, `active` keeps an upper bound for $10^8\ell(V_m)$ with the same nine units for coordinate rounding as in the older check. `table` evaluates the right side at exact rational knots, multiplies by $10^8$ and floors. It checks monotonicity of these integers for fixed $i,m$ before using binary search to shorten the list of $j$. It only cuts off indices where the comparison precludes activity. All remaining candidate endpoint pairs are checked by the original four-corner estimates.

## A local optimum at each path split

Here a normal $a_i$ has offset 1 and the centroid must be zero. After stretching physical space in the second coordinate the normal metric in the working coordinates is $M=\operatorname{diag}(1,r,1)$. For $r>0$ the physical normals are $(a_x,\sqrt r\,a_y,a_z)$ and the physical points are $(x,y/\sqrt r,z)$. Centering is preserved. The value $r=0$ is an extension of the ratios while the polytope used to integrate the centroid remains three dimensional in the working coordinates.

Take $a_0=(0,0,1)$, fix a parent $p_i$ for each other label and let
$$
R_{ij}=\frac{a_i^T M a_j}{a_i^T M a_i},\qquad s=\min_{i>0} R_{i,p_i}.
$$
We would need $s>1$ for these choices to give strict blocking. Near each reported point, the code checks that the designated parent is the unique maximizer for its child and all root ratios are below $0.9$. Thus no alternative choice at these stationary points improves the minimum. The numbers below are local values in the extension. There may be better points with the same tree.

| Arm lengths | Index | Local maximum, rounded |
|---|---:|---:|
| 6, 6 | 12232 | 0.997410617843266 |
| 5, 7 | 11854 | 0.997135875673055 |
| 4, 8 | 10921 | 0.996338275086455 |
| 3, 9 | 9021 | 0.995198947657568 |
| 2, 10 | 5888 | 0.994197765739332 |
| 1, 11 | 4765 | 0.993360049296592 |
| 0, 12 | 12485 | 0.990359242269802 |

### Direction coordinates

The records `CASES` supply a reference array, two gauge indices, starting values for a local equation, proposed triples and polygon orders. For the reference row $(x,b,z)$ after division by $10^8$, use the vector $v_i=(x+t_i z,b+u_i,z-t_i x)$. The transverse increments $u_i$ at the two gauge indices are zero. The first fixed transverse component is zero and the second nonzero. These choices separate rotation about the root axis and transverse scaling from changes in shape. At rank two, adding a common multiple of the first component to the transverse components and scaling them leaves the ratios unchanged and preserves zero centering. Each $xz$ chart is nonsingular because $x^2+z^2>0$. There are twelve angular and ten transverse variables, collectively $y$.

For $h_i\ge0$ set
$$
a_i=\frac{a_{p_i}^T M v_i}{(s+h_i)v_i^T M v_i}\,v_i .
$$
The positive scale is checked. This enforces $R_{i,p_i}=s+h_i$ exactly. The parametrization includes all small changes in the chart, since the ratios recover the radial multipliers recursively. The local statement concerns these coordinates with the two gauges fixed. The $h_i$ here are ratio slacks, separate from the plane offsets used in the cut calculation.

### Checking the combinatorial type in a box

Each triple $i,j,k$ gives
$$
V=\frac{(a_j-a_i)\times(a_k-a_i)}{a_i\cdot((a_j-a_i)\times(a_k-a_i))}.
$$
Every denominator stays away from zero. The 22 distinct triples give feasible vertices with no other incident plane anywhere in the verification box. These are all the vertices. Indeed a bounded three-polytope with 13 facets has at most 22 vertices by Euler's formula and the degree bound. An unbounded intersection with these vertices is pointed since the normals span. Cap it beyond all vertices by a generic plane with normal strictly positive on all nonzero recession directions. It would have at most 14 facets and hence at most 24 vertices, yet would retain 22 and acquire at least three. Every proposed facet lists precisely its incident triples in cyclic order, checked by shared pairs of planes, and each oriented fan tetrahedron has strictly positive volume. Consequently the rational formulas in `moments` give the genuine solid centroid $(X,Y,Z)$ throughout. The chart and all these checks are independent of any proposed numerical hull computation.

### Existence and strictness

Set $r=h_i=0$. Solve the 25 equations
$$
X=Y=Z=0,\qquad \nabla_y (Z+\lambda X+\nu Y)=0
$$
in $y,s,\lambda,\nu$. Denote this system, with the gradient first, by $F$. Its derivative uses second derivatives of the moment formulas. Starting integers represent multiples of $10^{-21}$. An approximate Newton step selects a box centre $z$. The exact check uses a cube of radius $\rho=10^{-20}$ about $z$ and a fixed rational matrix $B$ approximating the inverse of $F'(z)$. The infinity norm inequality
$$
\|BF(z)\|_\infty+\rho\sup_w\|I-BF'(w)\|_\infty<\rho
$$
over the cube proves that $w\mapsto w-BF(w)$ maps it strictly into itself and is a contraction. It also implies $B$ is invertible. This certifies a unique zero there. The code reports enclosing integers for $10^{18}s$.

Let $(y_*,s_*,\lambda_*,\nu_*)$ be that zero. Use
$$
P=Z+\lambda_* X+\nu_*Y-5(X^2+Y^2).
$$
On centred bodies $P=0$. At the point in question $P=0$ and its directional gradient vanishes. At $s=s_*$ and $r=h_i=0$ the Hessian in $y$ is strictly negative definite throughout the closed direction box of radius $10^{-12}$ about $y_*$. The certificate encloses it including uncertainty of the stationary point. It also verifies strict negativity of the partial derivatives of $P$ in $s,r$ and all $h_i$ throughout the same direction box for $|s-s_*|\le10^{-11}$ and $0\le r,h_i\le10^{-11}$. Therefore for $s\ge s_*$ every change in that box, except the stationary configuration itself, makes $P<0$. Such a change cannot be centred. This is a strict local maximum in the extended chart. Keeping the working normals fixed while taking $r\downarrow0$ through positive values gives actual bounded solids approaching the limiting ratios.

### Arithmetic and Hessian test

Scaled balls represent $(a\pm b)/S$ with $S=10^{30}$. The code propagates integer centres and nonnegative integer errors. For a product with $(c\pm d)/S$ use centre $\lfloor ac/S\rfloor$ and radius $\lfloor(|a|d+(|c|+d)b)/S\rfloor+2$, covering both product uncertainty and rounding. Inverses use endpoint divisions with an extra unit and reject zero in the denominator interval. Addition and multiplication by small integer constants are exact on the scale. The vectors and matrices use object arrays of Python integers. The local automatic differentiation applies the product and inverse rules to values, all 36 first partials, and the Hessian on the first 23 variables. The multiplier columns are then appended explicitly. Matrix inverses used as suggestions are computed by rational elimination and rounded. The contraction inequality is tested after clearing the scales.

For the negative of the Hessian, symmetrize the integer midpoint and enlarge each error to cover both entries. Subtract the row sums of these symmetric errors from the diagonal. Positive definiteness of the resulting integer matrix suffices by $2|uv|\le u^2+v^2$. The code verifies positivity of the successive leading principal determinants by fraction-free elimination and exact divisions.

## All affine images near eight references

Here the conclusion is independent of the prescribed tree and root. Let $A_i$ be a stored integer row divided by $10^9$. Consider **any** thirteen labelled polar rows $a_i$ normalized at the true centroid with $|a_i-A_i|\le\delta$ in Euclidean norm. For the first two path references $\delta=0.00025$. For the other five paths and the uncut solid $\delta=0.0004$. Every invertible affine image of every such solid fails the monostability test.

The reference centres themselves need not be rounded centred shapes. The code checks that the exact seven stationary working arrays above are within $10^{-7}$ per row of their respective references. It checks the eighth against the exact centred polar of the uncut solid after scaling its point coordinate $y$ by $10^{-4}$. It follows that the result covers balls about the actual arrays with radii decreased by $10^{-7}$. All statements are about distances **after** centering and the stated normalization. They do not purport to cover every realization of a tree.

### Why these finite branches suffice

A linear change on points acts by the inverse transpose on centred polar normals. Thus the dot product can be replaced by any positive definite matrix $Q$. For child $i$ existence of a blocker means $a_i^T Q(a_j-a_i)>0$ for some $j$. A neighbor of $a_i$ in the polar hull then also has positive gain for this linear functional, since the edge rays generate the tangent cone there. Each actual facet has a polar vertex. Every strict step increases the $Q$-norm, so cycles are impossible.

The reference rows positively span by the same recession test as before. Enumerate all their supporting planes $u\cdot x\le H$ from triples, including every facet. If the midpoint of two reference rows is more than $2\delta$ inside **all** planes, discard this potential edge. Indeed the midpoint moves by at most $\delta$ and the hull support in any unit direction decreases by at most $\delta$. The moved midpoint stays strictly interior. The integer test uses an upper bound on $|u|$. All other neighbors are retained, even if they do not occur in the reference hull.

### Matrix leaves

Work now in integer units $10^{-9}$, writing $a,b$ for two integer reference rows, $v=a-b$ and $d=10^9\delta$. Put
$$
D=av^T+va^T-2d\big(\lceil |v|\rceil+\!2\lceil |a|\rceil+2d\big)I.
$$
The implementation uses integer square root plus one, including for a perfect square, so the subtracted quantity is at least this large. Under allowed perturbations the symmetric product changes in operator norm by at most $2d(|v|+2|a|+2d)$, by the triangle inequality for outer products. Thus $D$ is a lower matrix bound. A strict blocker would imply $\operatorname{tr}(QD)<0$. A nonnegative weighted sum of the matrices that is positive definite rules out the simultaneous choices. The program checks the three leading principal minors by integer arithmetic.

The XZ/Base85 block `PROOFS` decodes to eight JSON records. Each contains the integer reference, radius and a tree. At an internal node the designated unassigned label branches over all allowed parents in index order except choices closing a cycle. A final option leaves this label unblocked if that privilege is still available. A leaf supplies one integer multiplier per edge so far. The replay checks every branch, all weights and the matrix contradiction. It cannot accept a complete assignment without a contradiction. For a smaller encoding I reused simple integer combinations across many leaves. The same lower bounds and strict matrix tests apply to every occurrence. The eight certificates contain 30,535 nodes and 23,631 matrix leaves. No floating solver output is trusted.

---

# Earlier verification notes from PR #298245 (Apache-2.0)

# Thirteen faces, 99 remaining rooted blocker trees

The certified interval for the minimum is **[13,14]**. This is a partial structural result. The program eliminates 29 further marked paths on 17 rooted trees. Sixteen trees lose every mark. The remaining 539 pairs occupy 99 of the 12,486 rooted trees on thirteen labels, so 12,387 trees have been excluded. The surviving cases have no implied realization. No improvement of an integer endpoint is claimed.

This revision extends [fufuminiuno-create, PR #298088](https://github.com/lefttosolve2/open-math-agents/pull/298088), head f71bc70a8daca94fc01ad74d2b3b63fb929b169b, under Apache-2.0. It incorporates the preceding proofs and documentation below, including [rongou #296906](https://github.com/lefttosolve2/open-math-agents/pull/296906), [mikkolaaks0 #287308](https://github.com/lefttosolve2/open-math-agents/pull/287308), [Gavin Lewis #273321](https://github.com/lefttosolve2/open-math-agents/pull/273321) and the 14-face example of Reshetov. Prepared with OpenAI Codex and GPT-6.3 Astra. The earlier counts in the inherited notes refer to their respective stages.

Run `python -I run.py` in the specified Python 3.12 environment. The program repeats the earlier certifications, reconstructs the 115 surviving trees with 568 marks, then applies the new tests. All calculations in the added verifier use integers. The 28 proof rows select inequalities, subdivision depths and fans. Their discovery plays no part in the proof.

## Ancestor radii on the same path

Use the notation of the inherited path estimates. A vertex with normal $a_i$ at step $i$ on the particular marked path has radius $r_i$ and direction cosine $t_i$ against the unit root $e$. A parent blocks its child, so radii decrease toward the mark. At the mark $-e\cdot a_d\ge 1/3$, hence $r_i\ge 1/3$ for all ancestors. In particular $t_1\ge r_1$ by the first edge. The conditional angular lower bounds $m_i$ previously proved at steps $2,\ldots,k-1$ always refer to this same path.

Consider an anchor box at step $k$, with $r_k\ge r$ and $t_k\le c$. We use $m_1=\max(r,1/3)$ with downward rounding. For every $1\le i<k$, write
$$
 D(m,c)=\begin{cases}
  1 & c\ge m,\\
  mc+\sqrt{(1-m^2)(1-c^2)} & c<m.
 \end{cases}
$$
This is an upper bound on the dot product of the two unit directions at $i$ and $k$ when $t_i\ge m$. Indeed their polar angles differ by at least $\max(0,\arccos c-\arccos m)$, whatever their azimuths. The inherited cosine product bound therefore implies
$$
 r\le r_k\le r_i T_{k-i}(D(m_i,c)).
$$
In `Joined` the reverse pass starts at $R_k=r$. Set $R_i$ to the larger of $R_{i+1}$ and a lower bound for $r/T_{k-i}(D(m_i,c))$. A nonpositive upper denominator or $R_i>1$ discards the box. The anchor's lower radius is positive.

A second test uses the same intermediate direction for both parts of the path. Split $[m_i,1]$ into closed bins $[l,u]$ of width at most $1/32$. A necessary condition for some bin to work at step $i$ is
$$
 M=\min(1,T_i(u))\ge r,\qquad M T_{k-i}(D(l,c))\ge r .
$$
This follows from $r_i\le T_i(t_i)$ and monotonicity of the cosine product bounds. If any step has no such bin, discard. Bins at different steps need not be mutually compatible for a box to survive. This relaxation is safe for exclusion.

Round $R_i$ down to multiples of $1/32$. Now $e\cdot a_1\ge R_1^2$ and $e\cdot a_i\ge m_i R_i$ for the nonnegative lower cosines in these rows. These are the axial cuts passed to the inherited `Sharp` enclosure. Reject if one of its upper radii is below the corresponding $R_i$. The inherited opposite-projection tests and section inequalities apply with these stronger cuts. We also cap the radius used in the mark reach test by an upper estimate of $T_k(c)$.

## Rounding and replay

All angular and radial quantities above use the original $S=2^{22}$ scale. For $c<m$ the square root in the numerator at scale $S^2$ uses integer square root plus one, followed by integer division by $S$ and another unit upward. For an upper estimate of $M T_h(D)$, use the inherited tangent routine with length $M$ and projection rounded upward from $MD$. The routine clamps the projection to the available length. Division for each lower radius and each axial cut rounds downward. Each accepted bound therefore weakens the exact necessary inequality in the safe direction.

Each row in `joined_paths` takes earlier cosines in thousandths, a fan mode, a subdivision limit and requests of the form (tree, mark, desired cosine in thousandths). The current level is two plus the number of earlier cosines. Earlier bounds must be available on this very marked path at the fixed-point precision. Requests below 1000 discard boxes whose minimum cosine already meets the request. Request 1000 always checks the whole domain, including the axial direction. Multiplicities of labels in each off-path profile are preserved. A profile shared by several requests is considered whenever a request still needs it. The fan modes change only the number and selection of valid two-label inequalities. Both closed children of a surviving box are tested. An unresolved leaf raises an error. The program updates the remembered bounds only after the entire row succeeds.

The fully removed zero-based tree indices are

`4372 4601 5724 5829 5860 7268 8065 8514 9464 12024 12091 12426 12452 12457 12473 12480`.

Tree 12321 loses labels 10 and 11 but keeps labels 6 and 12. The program prints all exclusions and survivors before the unchanged interval on its final line.

---

## Inherited notes from PR #298088


# Thirteen-face monostability, 115 surviving rooted trees

The certified interval remains **[13,14]**. This is a partial structural result. It neither constructs a thirteen-face example nor excludes all thirteen-face solids. No improvement in the integer endpoints is claimed.

The starting point is [rongou, PR #296906](https://github.com/lefttosolve2/open-math-agents/pull/296906), head 68c9e0b583e04075f1e8e98725dd719457bdf815. The original program and mathematical notes are adapted here under Apache-2.0. Its inherited classifier and geometric estimates come from [mikkolaaks0, PR #287308](https://github.com/lefttosolve2/open-math-agents/pull/287308) and [Gavin Lewis, PR #273321](https://github.com/lefttosolve2/open-math-agents/pull/273321). The original notes below this addendum describe the earlier version, including its own contributions on symmetry. The fourteen-face construction is Reshetov's. This revision used OpenAI Codex with GPT-6.3 Astra.

The earlier certificate leaves 610 pairs of tree and mark on 131 rooted trees. Our additional checks rule out 42 pairs, leaving 568 on 115 trees. The newly eliminated zero-based tree indices are
`4137 8433 8589 8645 10223 10569 10717 10772 11579 11804 11805 12152 12230 12320 12395 12462`.
Thus 12,371 of the 12,486 rooted trees on thirteen labels are excluded. A survivor need not be realizable, and the count does not measure a number of solids or a probability. For each actual blocker tree at least one mark is required by the polar inclusion. The program retains a tree whenever any mark is left.

## Localized angular continuation

Run `python3 -I run.py`. The inherited calculation checks both endpoints and regenerates all marks. The following steps are new. They use the notation and lemmas in the inherited notes. The table only suggests subdivisions and inequalities. The verifier checks each implication using integers.

* For the three depth-four marks (9640,8), (11250,4), (11902,8), take the entire depth-two angle and radius box, with the unconditional prefix bound z1 >= 1/9. Apply the original projection tests and two-label section test. Vary the fan tilt and test both the two deepest labels and a deep label with a side branch where available. These are merely selections of valid tests. Every non-discarded box is bisected in two closed pieces. Any unresolved box at subdivision depth 16 fails.
* For every mark surviving the base path checks, save the vector of angular lower bounds from `coupled_routes`. A row in `refine` specifies previous angular bounds, a maximum subdivision depth, and triples (tree index, terminal label, request). Numbers for angles are cosines in thousandths. Let k be two plus the number of previous bounds. Check that the path exists and all previously needed bounds, rounded down on the inherited scale S, are available for that same path. Only the universal bound z1 >= 1/9 is used at level one. The radius along the path decreases and is at least 1/3 at the mark, so the first blocker gives z1 >= |a1|^2 >= 1/9.
* Request u below 1000 seeks cos(theta_k) >= u/1000. Request 1000 seeks exclusion on the whole domain, including zero angle. The angle parameter in `point` runs monotonically from zero to pi. The right endpoint gives the minimum cosine on a box. Unless requesting full exclusion, discard boxes already meeting the requested inequality by cross multiplication. For the rest, test reach to a mark at the actual terminal depth. A profile shared by multiple requests is retained whenever any of them needs the box.
* Use the inherited angular enclosure with final cutoff 1, the full earlier nonnegative angular bounds and the radius lower endpoint rounded down in eighths for the earlier axial bounds. Apply `tailcap`, both projection lists and the two-label section test with several small integer tilts. All the rigorous inequalities are those of the inherited proof. The final tilt or fan resolution has no geometric significance. Keep subdividing both closed children whenever some profiles remain. Any unresolved leaf fails. Only after all boxes pass do we store a new lower bound rounded down or remove a mark. Induction over the rows therefore establishes all 39 angular exclusions. In particular the four marks on tree 12230 first gain a depth-six cosine bound of 868/1000. The next test uses only 850/1000 of that bound at depth six to rule out the entire depth-seven domain.
* The original classifier and certification data are retained. No exploratory search output, floating threshold, network access or library solver is needed. The interval printed on the final line is the inherited statement about the global minimum. The extra counts and terminal indices are printed separately.

---

## Inherited notes from PR #296906, with original attribution


# Monostable solids, thirteen-face exclusions and the cost of cyclic symmetry

For the [unrestricted homogeneous problem](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron) my claim is
$$
  13 \le F_{\min}\le 14 .
$$
I retain both endpoints of [#273321](https://github.com/lefttosolve2/open-math-agents/pull/273321) and [#287308](https://github.com/lefttosolve2/open-math-agents/pull/287308). Whether thirteen faces suffice remains open. The lower proof tests all possible rooted blocking relations on twelve faces, a cover independent of the combinatorial type of the boundary. Padding covers every smaller solid. The upper proof checks [Reshetov's 2014 example](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces) from its fourteen planes.

## Results added here

* **Thirteen faces.** Of the 394 remaining rooted trees in #287308, this rules out a further **263**, leaving **131 out of 12,486**. The number of remaining choices of a tree together with an opposite face falls from 2,303 to 610. These are necessary conditions only. A single solid can have several blocking trees.
* **Fourfold rotation.** A rational example has **257 faces**, 509 vertices and exactly one stable face. It gives $F_4\le257$ for the minimum under this symmetry. There is no claim of sharpness.
* **Large rotation orders.** For symmetry of order $n$ the minimum is
$$
 F_n=\frac{24}{\pi^2}n^3+\Theta(n^{5/2}\log n)
$$
with a positive correction. The two-sided order of the difference strengthens the leading equivalent in #287308. This part is an analytic argument for review.

Run `python3 -I run.py` with standard Python 3.12. It checks the unrestricted interval, the additional tree exclusions and the fourfold witness. The final line gives only the interval for $F_{\min}$. All geometric acceptance tests use integers and rational inequalities. Any floating-point suggestions for tangent indices in the inherited code are validated before use. The construction search needs no replay.

[Thirteen faces](#testing-an-additional-face) · [Fourfold example](#a-quarter-turn-example) · [Asymptotic proof](#a-second-term-for-cyclic-symmetry) · [Earlier certificates and provenance](#unrestricted-certificate-and-attribution) · [Numerical records](#record-map-for-this-replay)

## Testing an additional face

Translate the uniform volume centroid to zero. Write a plane as $a_i\cdot X\le1$. Its perpendicular foot is $a_i/|a_i|^2$. Every nonstable face has at least one strictly violated inequality at that foot, by nondegeneracy. Pick the corresponding label as parent. Strictly increasing norms toward the parent give a rooted tree with the stable face at the root. Normalize its normal $e$ to unit length. A **mark** is any label with $-e\cdot a_i\ge1/3$. At least one exists since the polar hull contains $-e/3$ by the divergence identities below. The cosine product bound forces its depth $d$ to be at least four.

On a path to a mark denote the polar vertices by $a_0=e,a_1,\ldots,a_d$. At depth $k$ put
$$
 r_k=|a_k|,\qquad z_k=e\cdot a_k,\qquad t_k=z_k/r_k .
$$
We have $1/3\le r_k\le1$ and $z_1>r_1^2\ge1/9$. The tests of #273321 enclose $a_k$ by a box in its angle and length. Each row proves an implication. Given lower bounds on earlier $z_i$ (mode zero) or $t_i$ (other modes, using $z_1$ at the first step), the current value **exceeds** the indicated cutoff. Indeed the row rules out the whole region at or below that cutoff. Its proof uses a necessary reach test for the mark, the blocker inequalities on the path, and constraints on projections and second moments imposed by the rest of the body. Details are in the [path calculations](#bounds-along-a-path) and [angular tests](#angular-thresholds-and-branches) below.

### Checking larger profiles on the same subdivisions

For a prescribed path down to $k$, describe an off-path label by $(i,j)$ if it leaves the path at level $i$ and then takes $j>0$ edges. This includes descendants of the last path vertex. The projection estimates use the pair, and the multiplicity matters. Duplicating even a short branch can change the top three bounds on a ray or the maximum attainable by all but two selected labels. A comparison with twelve-label profiles alone can therefore fail.

The table `EXTRA` contains 386 new **thirteen-label** profiles. Each key identifies a row of the existing box traversal by mode, the original height parameter, $k$ and the cutoff at level two in units $2^{-22}$. Each entry gives a maximum marked depth $D$ and all off-path occurrences. The verifier adds exactly one path vertex for each level $0$ through $k$. The result need not encode a unique tree. It suffices that every application uses a valid covering profile. A reach test for $D$ is valid for every $k\le d\le D$, by adjoining zero turns. The height parameter in the row selects which probes to try and imposes no extra height restriction on the new tree.

For a compact, stand-alone verifier, `ADDED` stores only numerical choices. It is a Base85-encoded XZ stream whose decoded length is 3,276 bytes. Each of the 41 blocks starts with five bytes giving mode, $m$, $k$, the cutoff in whole percent and the number of profiles. Multiply the percent by $2^{22}/100$ and round down to recover the key. Each profile has one byte for $D$ and $12-k$ bytes for the tags, each byte $16i+j$. All tags have $0\le i\le k$ and $1\le j\le12-i$. The program rejects malformed lengths, duplicate keys and unused blocks. The original 57-record stream is separate and unchanged.

For each row I send the added profiles through the same complete subdivision as the original ones. All tests take the actual list of occurrences. A profile may disappear only by its own reach bound, a path infeasibility, an opposite-projection inequality or a section-moment inequality. If the original list runs out inside a box, the extra profiles may still be live. The new function `terminal` then uses the finest prefix bounds, the positive-side witnesses where available, both families of cap probes and the five two-label probes on what remains. These tests can reject different profiles. **Any survivor at this point aborts the proof.** The code also rejects unread traversal data and unresolved boxes at the subdivision limit. None of the new cases is accepted on the strength of the smaller list vanishing.

To find useful profiles I took the remaining marked paths, grouped their tag multisets by crossing level and tried them against several rows. I varied the permitted reach, dropped unsuccessful proposals and removed redundant tests. I then removed entries one at a time whenever the same exclusions still followed from the remaining entries. The stored table is rechecked from the start. The [three-place comparison](#reusing-paths-with-one-extra-label) applies to the resulting profiles just as to the original ones. It uses one slot for each of at most three simultaneous projection extrema and preserves the fixed assignment needed in the two-label integral. No geometric inference relies on the search for the table.

### Coupling axial and angular cutoffs

Instead of committing the entire path to one mode, `coupled_routes` propagates both kinds of bound. Start with $z_1\ge1/9$, $t_1\ge1/3$. At step $k$, use every verified implication whose earlier hypotheses are met and whose profile covers this path. Keep the strongest cutoff of each kind, or $-1$ if none applies. A cutoff of one is impossible since the implication is strict. At the mark a nonnegative cutoff of either kind is impossible.

If either bound is nonnegative, so are both coordinates and $t_k\ge z_k$. Let $Z,T$ be the two current bounds. To sharpen them use the prefix and suffix together. For $t_k\in[l,u]\subset[0,1]$ the cosine product bounds give
$$
 r_k\le T_k(u)\le R,\qquad 1/3\le r_k T_{d-k+1}(-t_k)\le r_k P,
$$
where $P$ is an upper bound for $T_{d-k+1}(-l)$. Here $T_j(x)=\cos^j(\arccos(x)/j)$ for $j\ge2$ and $T_1(x)=\max(0,x)$. A bin requires $uR\ge Z$ and $3RP\ge1$. Scan closed bins of width at most $1/2048$ from $\max(Z,T)$ to one. If there is a first passing bin, **every** remaining cosine is at least its $l$. Since $T_{d-k+1}(-t)$ decreases, its $P$ also applies to all later bins. Consequently $t_k\ge l$ and $z_k\ge l/(3P)$. If no bin passes, the proposed mark is excluded.

The implementation takes upper tangents as in the path verifier, clamps these upper estimates at one and rounds new lower bounds down in units $2^{-22}$. It keeps both bounds for all subsequent rows. With neither cutoff it simply continues with $-1$. Induction along the path proves validity, even if some levels admit no useful test. Only the original 394 trees and their still possible marks enter this step. A tree disappears only when **all** its marks have been ruled out. After the direct test below the final indices are printed in the original zero-based recursive order to make further work reproducible.

### Direct test of shallow marks

I tested thirteen further choices of a marked face at depth four. The entries of `FOURTH` are the zero-based tree index and the label of the proposed mark in the recursive parent list. For each, the verifier recovers the marked path and checks its depth. Take $k=2$ and cutoffs $(1,\lfloor S/10\rfloor/S,1)$ with $S=2^{22}$. Every such path has $z_1>1/9$ and $z_2\le1$, so this single implication suffices. The mark has exactly two more steps to make after the anchor.

The function `depth_four` starts from the entire angle interval $[0,\pi]$ and radius $[\lfloor S/3\rfloor/S,1]$. It checks the reach inequality and uses the prefix, projection and two-label section tests directly. The fixed selector arguments 8 and 16 in `check_code` select the list of tilts and a fan with parameter 23. They impose no geometric restrictions. If any profiles remain it bisects into two closed boxes and requires both checks. Failure at subdivision depth 14 would stop the computation. This part needs no stored subdivision choices.

The 386 extra profiles and coupled cutoffs leave 135 trees with 623 possible pairs of tree and mark. The direct test removes 13 more marks, including the last mark in each of trees 4309, 8237, 8962 and 11249. This leaves 131 trees and 610 pairs. In all, 12,355 trees on thirteen labels are excluded.

## A quarter-turn example

`QUARTER` lists integer vectors $a$ for planes $a\cdot X\le H$, $H=10^{10}$. Keep the first vector once. Include each of the other 64 with its rotations by $90,180,270$ degrees about the vertical axis. The origin satisfies all inequalities strictly. The top plane and a nonaxial orbit with negative vertical component bound the height since the four horizontal components sum to zero. That same orbit bounds the two independent horizontal coordinates in the resulting slab. The constraints thus define a bounded convex solid.

In each representative plane eliminate the coordinate of largest absolute coefficient. The other two coordinates give a bijective affine chart. Clip the square $[-4,4]^2$ by every half-plane in this chart. A vertex is represented by $(x,y,w)$ with $w>0$, meaning $(x/w,y/w)$. Slacks are homogeneous linear expressions after clearing the pivot with its sign. For two endpoints of opposite strict signs the sum of their homogeneous vectors weighted by the absolute slack at the **other** endpoint gives the intersection. Endpoints on the line are kept directly. The final polygon has positive area and is strictly inside the square. By convexity a point of the plane section outside the square would force contact with its boundary. Thus the full polygon has been recovered. The program checks the resulting vertex hull, positivity of the triangles and distinctness of all 257 planes.

Rotate the vertices to obtain the complete set. For the volume computation each oriented triangle with vertices $b,c,d$ cones to the origin with weight $\det(b,c,d)>0$, six times its tetrahedral volume. Its center has height $(b_z+c_z+d_z)/4$. The weighted average, including the four copies for every nonroot face, is the exact centroid height. The other coordinates vanish by rotation. The program checks $|G_z|<10^{-8}$ but uses the full fraction.

Write $h_a=H-a\cdot G>0$. The foot from $G$ is $G+h_a a/|a|^2$. At the top plane every other $b$ satisfies $h_a(a\cdot b)<h_b|a|^2$. For every other representative the checker finds $b$ with
$$
 h_a(a\cdot b)>(1+3/10^6)h_b|a|^2 .
$$
Rotating gives strict exclusion of every other foot and proves nondegeneracy. The margin refers to this dimensionless test only.

For discovery I used the secant-distance idea of the threefold construction in #287308. I searched numerically over trees and normal angles, integrating the axial moment on clipped polygons. A moving plane with unit normal $v$ and distance $d$ contributes $\int_{\rm face} z(\delta d-X\cdot\delta v)\,dA$ to the first variation. I propagated the distance derivatives up the tree, moved subtrees, fitted the common strict factor for zero axial moment and rounded scaled polar normals. This exploratory work used C++, NumPy and SciPy. The verified example depends only on its integers.

## A second term for cyclic symmetry

Let $F_n$ be the least face count with a rotational symmetry of order $n$ (the order can divide a larger one). I obtain, for absolute $0<c<C$ and all sufficiently large $n$,
$$
 c\,n^{5/2}\log n
 \ \le\ F_n-\frac{24}{\pi^2}n^3
 \ \le\ C\,n^{5/2}\log n .
$$
In particular the correction is positive and has the displayed order. No limiting coefficient is claimed. I build on the meridian and extra-plane construction in [#287308](https://github.com/lefttosolve2/open-math-agents/pull/287308), which proposes the leading equivalent. The lower estimate below uses disjoint portions of blocker paths to account for the leading term. The remaining labels have to reach directions in the gaps at a range of scales. For the upper estimate I use a branching family of planes to cover these same scales.

### The meridian and the cost of a path

The following proof uses radians. Normalize the volume centroid to zero by translation. Write a genuine face as $v\cdot X\le d$ with unit outward $v$ and $d>0$. A nonstable face has a blocker, a second inequality strictly violated at $dv$. Its distance is strictly less. Fix one such parent per nonstable orbit, transporting by rotation. The unique stable face is invariant and its outward normal gives the north pole. It is the only axial face since any axial face contains the axial foot in its relative interior by averaging the orbit of a relative interior point. Write $1+nm$ for the face count. The $m$ nonroot orbit labels together with the root form a rooted tree. Along each edge going away from the root the log distance increases by at least
$$
 \log\sec\gamma\ \ge\ \tfrac12\gamma^2,
$$
where $\gamma<\pi/2$ is the spherical distance of the two selected normals. In particular this also holds for their quotient distance, the minimum spherical distance after rotating one of the normals by multiples of $2\pi/n$.

Intersect all rotations of the solid about the axis. Its radial function $R(t)$ at colatitude $t$ satisfies
$$
 \frac1{R(t)}=\max_i\frac{\cos(t-\alpha_i)}{d_i},
$$
where $\alpha_i$ are normal colatitudes. Write $f=\log R$. This function is nondecreasing. In fact the maximum on the right cannot have an interior local maximum, since any attaining term would itself have one there, necessarily at its own colatitude. In the nonroot case its blocker strictly beats it there, since aligning azimuths only increases the blocker projection. The north term itself has no interior maximum. There is no south axial face. Thus $\max_i\alpha_i<\pi$, and every term is strictly decreasing on $(\max_i\alpha_i,\pi)$. Any increase of the continuous envelope from $u$ to $v>u$ would force a maximum in the interior of $[u,\pi]$, since neither endpoint could maximize there. This proves monotonicity. Use a common dilation to set $f(\pi/2)=0$.

At each interior height the horizontal section of the rotated intersection is the largest concentric disk in the polygonal section of the original. Their height ranges agree because a nonempty section contains its axial center by rotation averaging. For $n\ge3$ the original section is inside the circumscribed regular $n$-gon from any closest nonaxial orbit at that height. Thus the area ratio is bounded above by $C_n=n\tan(\pi/n)/\pi$. Write
$$
 A=\int_0^{\pi/2}\sin(2t) R(t)^4\,dt,\quad
 B=\int_{\pi/2}^\pi (-\sin(2t))R(t)^4\,dt .
$$
In units of $\pi/4$ these are the positive and absolute negative axial first moments of the inner body by spherical integration. If $Q$ is the radial function of the original, put
$$
 E=\int_{\pi/2}^\pi(-\sin(2t))\operatorname{avg}_\phi
 (Q(t,\phi)^4-R(t)^4)\,dt .
$$
This is the excess of the absolute negative moment in those units. Centering and integration by parts give
$$
 D+E\le(C_n-1)A\le C_n-1=\frac{\pi^2}{3 n^2}+O(n^{-4}),
 \qquad D=B-A=\int_0^\pi\sin^2t\,d(R^4).
$$

Partition $[0,\pi]$ into $J=\lceil\sqrt n\rceil$ equal intervals $[a,b]$ of length $h$. Discard the two end intervals. On all remaining intervals $R^4\ge1-O(1/n)$, since to the north of the equator $1-R(t)^4\le D/\sin^2t$. In each remaining interval take a meridian minimizer at $b$, meaning a label attaining $1/R(b)$. Its colatitude is at most $b$, since otherwise its term would be increasing to the right. Append a formal last step from that normal to $b$ costing $\log\sec(b-\alpha)$, so the terminal log distance is exactly $f(b)$.

At its own colatitude each normal has $\log d_i\ge f(\alpha_i)$ by the same envelope formula. Take the final part of this root-to-terminal path after its last crossing from below $a$. Count its actual labels with colatitudes in $[a,b)$, omitting any terminal label at $b$. No earlier label can have colatitude at least $b$ since its log distance would be at least $f(b)$, impossible by strict increase. Let $m_{ab}$ be the number counted. These lists are disjoint by colatitude. Then
$$
 f(b)-f(a)\ \ge\ \frac{h^2}{2(m_{ab}+1)} .
$$
Indeed if the entering step is from $\beta<a$ to $\alpha\ge a$, its parent's log distance is at least $f(a)-\log\sec(a-\beta)$ by the envelope formula. Subtracting this cost from $\log\sec(\alpha-\beta)$ still leaves at least $(\alpha-a)^2/2$ by integrating the tangent. This works also when the entering step is the formal one. For subsequent steps use half the squared colatitude differences. Cauchy–Schwarz applies to the at most $m_{ab}+1$ signed differences totaling $h$, counting the final step if nonzero. A normal exactly at $b$ would in fact lose to its blocker for the same reason as above. The argument also shows that **the sum of squared quotient distances on edges joining consecutive counted labels in the interval is at most $2(f(b)-f(a))$**.

Call the counted labels reserved and write $m_*=\sum m_{ab}$. With $s_{ab}=\min_{[a,b]}\sin t$, the identity $d(R^4)=4R^4 df$ gives
$$
 D\ge 2(1-O(n^{-1}))\sum\frac{(h s_{ab})^2}{m_{ab}+1}
 \ge \frac{8-O(n^{-1/2})}{m_*+J}.
$$
Here $\sum h s_{ab}=2-O(n^{-1/2})$ by the Lipschitz bound on sine. In particular $m_*\ge (24/\pi^2)n^2-O(n^{3/2})$.

### The number of additional labels

Let $\varepsilon=(\log n)/\sqrt n$. If the claimed lower bound fails, the preceding estimate gives a sequence tending to infinity along which
$$
 m=(24/\pi^2)n^2+o(\varepsilon n^2).
$$
Consequently $m-m_*=o(\varepsilon n^2)$ and $E=o(\varepsilon/n^2)$ by the lower bound on $D$. Work on the unit sphere modulo the order-$n$ rotation. Its area measure is ordinary spherical area on a single sector. A quotient ball of radius $r$ has area at most $\pi r^2$ since it is the image of a spherical cap.

Use a fixed closed belt of positive width strictly inside the southern hemisphere away from the pole, for instance $[2\pi/3,3\pi/4]$ in colatitude. Enlarge it slightly twice, still staying in that open hemisphere away from the pole. On the largest belt the total variation of $f$ is $O(n^{-2})$ by the bound on $D$. Connect consecutive reserved labels of each interval meeting the middle belt by shortest quotient arcs. The intervals in question lie in the largest belt for large $n$. The resulting at most $J$ paths, including singletons, have total length $O(1)$ by the squared length bound and Cauchy–Schwarz since $m=O(n^2)$.

Fix $r_0=\eta/n$ for a sufficiently small absolute $\eta>0$. The area within $r_0$ of these paths is $O(r_0+J r_0^2)$ by covering them at arclength spacing $r_0$ with balls of radius $2r_0$. Thus at least half the original belt, which has quotient area a positive constant divided by $n$, stays more than $r_0$ from every reserved label. Labels of the other intervals are too far in colatitude to affect this.

There is a measurable set $G$ of area at least $c_1/n$ in this remainder on which, with $r=\sqrt\varepsilon/n$,
$$
 \log Q(t,\phi)-f(t)\le r^2,\qquad f(t+r_0)-f(t-r_0)\le r^2 .
$$
For the first inequality use $Q\ge R\ge1$ in the south and the estimate on $E$. The moment weight is bounded away from zero on the belt and azimuthal averaging is integration over one sector divided by its width. Since $Q^4-R^4\ge4(\log Q-\log R)$ on this belt, the first exceptional set has area $o(1/n)$. For the second, the integral in $t$ of the increment is $O(r_0/n^2)$ by monotonicity and the variation bound on the larger belt. Division by $r^2$ tends to zero. The second exceptional set also has area $o(1/n)$.

For each $x\in G$ append a last step to $x$ from a face giving $Q(x)$, using any fixed tie rule. Its exact cost is the log secant of the actual angle. Take the last edge of its path whose parent lies outside the open quotient ball of radius $r_0$ about $x$ and whose child lies inside it. Count the formal step as an edge for this choice. Such an entry exists because the root is outside. The total of the squared lengths of the full steps after that entry, including the formal last one, is at most $4r^2$, and the first endpoint inside is at distance at least $r_0-2r$ from $x$.

For detail, draw the entering step as a spherical arc from the chosen parent to the chosen child, using the actual angle in the blocking inequality, or the final angle for the formal step. Take the last point $y$ on it at quotient distance $r_0$ from $x$. If the arc length before $y$ is $a$ and after it $b$, the parent's log distance is at least $f(t_y)-\log\sec a$, by evaluating its plane at $y$. Since $\log\sec(a+b)-\log\sec a\ge b^2/2$, the endpoint log distance is at least $f(t)-r^2+b^2/2$. The final log distance is at most $f(t)+r^2$. This proves both assertions, using the triangle inequality for the endpoint distance. In particular the first endpoint inside is an actual label for large $n$.

Set $R_*=4r$. On the rest of the path the last actual label has distance at most $2r$ from $x$. For each full tree edge $e$ after entry let $v_e$ be its child in the quotient, and $\ell_e$ its fixed quotient length. Let $G_e$ be the set of $x$ using it after entry. These child labels are unreserved since they are inside the respective balls. Along each such path,
$$
 \log\frac{r_0-2r}{R_*}
 \le 2\sum_{e:x\in G_e}\frac{\ell_e}{\max(R_*,\operatorname{dist}(x,v_e))}.
$$
Indeed telescope the logarithm of the distance truncated from below at $R_*$. Each edge has length at most $2r=R_*/2$ and changes the distance by at most its length, giving the stated bound even if distances sometimes increase. The choices defining $G_e$ are measurable by the finite plane and distance comparisons.

For any measurable $S$ of area $a$, the integral of $1/\operatorname{dist}(x,v)$ over $S$ is at most $2\sqrt{\pi a}$, by integrating $\min(a,\pi/t^2)$ over $t>0$. This estimate uses the actual area routed through each edge. Integrating the telescoping inequality and applying Cauchy–Schwarz gives
$$
 |G|\log\frac{r_0-2r}{R_*}
 \le 4\sqrt\pi\sum_e\ell_e\sqrt{|G_e|}
 \le 4\sqrt{\pi(m-m_*)\sum_e\ell_e^2|G_e|}.
$$
The last sum is at most $4r^2 |G|$ by the path energy bound. Here $r/r_0=\sqrt\varepsilon/\eta\to0$. Since the logarithm is asymptotic to $(\log n)/4$, this forces
$$
 m-m_*\ \ge\ c_2\,\frac{n(\log n)^2}{\varepsilon}=c_2\varepsilon n^2
$$
for a positive absolute $c_2$, a contradiction.

### A construction with matching order

Write $a=24/\pi^2$, $\varepsilon=(\log n)/\sqrt n$ as before. Take
$$
 M=\lceil (a+K\varepsilon)n^2\rceil ,
 \qquad 0=t_0<t_1<\cdots<t_M=\pi
$$
with equal mass in each interval for density $\sin t+n^{-1/2}$. Here $K>0$ is a sufficiently large absolute constant chosen at the end. Bounds below can be made uniform for $an^2\le M\le 2an^2$.

Start with the north plane at distance one. At each $t_i$ for $1\le i<M$ place an orbit of $n$ planes at azimuths $2\pi j/n$. With $h_i=t_{i+1}-t_i$, the distance at $t_{i+1}$ is the preceding distance times $\sec h_i(1+n^{-6})$. Each new plane has its foot strictly blocked by the preceding plane on the same meridian, starting from the pole. These primary planes enclose a bounded solid since every unit direction has a plane normal within $O(1/n)$. Any additional plane used below will have the same strict blocking property.

For comparison omit the strict factors and fill in every azimuth at these colatitudes. The resulting meridian $R_0$ equals $d_i^0\sec(t-t_i)$ on $[t_i,t_{i+1}]$ for the corresponding ideal distances. Indeed successive support terms exchange dominance at $t_{i+1}$, the sign of their difference being that of $\sin(t_{i+1}-t)$ for $0<t<\pi$. Adjacent comparisons give the full envelope. We have
$$
 \max h_i=O(n^{-3/2}),\quad \sum h_i^2=O(n^{-3/2}),\quad
 1\le R_0\le 1+O(n^{-3/2}),\quad \operatorname{Lip}(R_0)=O(n^{-3/2})
$$
by the density floor, the total length, $\log\sec h=O(h^2)$ and the piecewise formula. The accumulated strict factors change the radii by only $O(n^{-4})$. Denote the moments of $R_0$ by $A_0,B_0$. We have
$$
\begin{aligned}
 B_0-A_0
 &=\sum_i\int_{t_i}^{t_{i+1}}4\sin^2t\,R_0^4\tan(t-t_i)\,dt\\
 &=2\sum_i\left(\int_{t_i}^{t_{i+1}}\sin t\,dt\right)^2+O(n^{-3})\\
 &\le \frac{2(2+\pi n^{-1/2})^2}{M}+O(n^{-3}) .
\end{aligned}
$$
The middle line follows by estimating both expressions on each interval by $2h_i^2\sin^2t_i$ with error $O(h_i^3+n^{-3/2}h_i^2)$, summable as asserted. The equal-mass choice gives the last line. Since $8/a=\pi^2/3$ and $A_0\ge1$, for some absolute $c_3>0$ and each fixed $K>0$ this implies
$$
 C_n A_0-B_0\ \ge\ c_3 K\varepsilon/n^2
$$
for sufficiently large $n$.

The primary solid has regular horizontal sections, so its positive moment in the same units is $C_n A_0+O(n^{-4})$. Its net moment is strictly negative. The monotonicity argument applies about zero even before centering, using just the unique axial plane and the strict blockers. In fact the primary solid multiplies both moments of its own rotational intersection by $C_n$, and that intersection has increasing, nonconstant meridian radius by the strict blocking argument.

**Branching on the southern hemisphere.** In one azimuthal sector of width $2\pi/n$, split the colatitude interval $[\pi/2,\pi]$ into $n$ equal intervals. This gives $n$ rectangles of diameter $O(1/n)$ in the angular coordinates. For each take a primary plane on the starting meridian nearest its central colatitude, choosing one on the southern side. It will be the parent for a tree in this rectangle. The $O(n^{-3/2})$ colatitude spacing suffices. Rotate all additions into every sector.

Repeatedly divide each rectangle in four by bisecting both coordinates. Take
$$
 L=\left\lceil\log_4(1/\varepsilon)\right\rceil
$$
levels. At level $j=1,\ldots,L$, go from each parent to each child center by a chain of
$$
 k_j=\left\lceil\frac{L}{\varepsilon 4^j}\right\rceil
$$
equally spaced steps in angular coordinates. The first parents are the chosen primary planes. Subsequent parents are planes at the preceding centers. Each step puts in a plane, using as distance the preceding one times $\sec\gamma(1+n^{-6})$, where $\gamma$ is the actual spherical angle of the step. This gives strict blocking. Each chain has angular length $O(1/(n2^j))$, also for the initial chains after enlarging the absolute constant. Thus the total log distance increase on any ancestral path starting at the primary plane is at most
$$
 O\left(\sum_{j=1}^L\frac1{n^2 4^j k_j}+n^{-6}\sum_{j=1}^L k_j\right)=O(\varepsilon/n^2).
$$
Here spherical distance is bounded by coordinate distance. The count of added orbit labels is at most
$$
 n\sum_{j=1}^L4^j k_j=O(n L^2/\varepsilon)=O(\varepsilon n^2).
$$
Every southern direction has a final center within $O(\sqrt\varepsilon/n)$. That plane's distance is at most $R_0(t)+O(\varepsilon/n^2)$ at the target colatitude $t$ by the preceding cost and the Lipschitz estimate over an $O(1/n)$ change of colatitude. Evaluating at the target adds a secant factor $1+O(\varepsilon/n^2)$. Consequently the absolute negative moment is at most $B_0+O(\varepsilon/n^2)$.

All added normals are southern and their planes have distances at least one. The primary solid has radius at most $1+O(n^{-3/2})$ everywhere by the primary angular covering and distance bounds. In the north only a strip of colatitude width $O(n^{-3/4})$ near the equator can therefore be affected, by the quadratic growth of the secant. The strip has integrated moment weight $O(n^{-3/2})$ because $\sin(2t)$ vanishes there. The loss in positive moment is $O(n^{-3})$. Hence the net moment is positive for a sufficiently large fixed $K$, using uniformity of the error estimates.

**Centering and genuine faces.** Deform all added angular coordinates linearly from those of the relevant primary ancestor to the specified positions, retaining the rule for distances with the actual angles at every stage. Work in the stated sector before rotating the copies. At the start all additions are redundant. The reciprocal radius is a finite maximum of continuous functions, uniformly positive by the primary covering. Continuity gives a parameter with zero axial moment and rotation gives zero transverse moment. The origin is then the uniform volume centroid. Every plane other than the root has distance strictly greater than one and a predecessor that excludes its foot, whether or not that predecessor defines a genuine facet. The root foot has strict slack against all other planes, so is interior to a genuine facet. Removing redundant inequalities leaves a nondegenerate monostable solid with at most $1+n(M-1)+O(\varepsilon n^3)$ faces. This proves the upper estimate. For smaller orders one can take a sufficiently large multiple of the specified order, since the symmetry group then contains the required rotation.

## Unrestricted certificate and attribution

The rest of this file adapts the earlier proofs so the interval can be checked together with the new results. The language, algorithms, record data and constants in these appendices are substantially those of the following submissions under the repository's [Apache licence](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE).

* [#287308](https://github.com/lefttosolve2/open-math-agents/pull/287308), revision `226a54c50e389d6e18e93dc790a9f2e14a65a8b4`, supplies the common tree classifier, height and diameter estimates, profile comparison, sibling tests, accelerated verifier and data for the fourteen-plane example. That contribution reports use of OpenAI Codex with GPT-6.3 Astra.
* [Gavin Lewis, #273321](https://github.com/lefttosolve2/open-math-agents/pull/273321), revision `830c0d1f52b862ca7a6e2f8fbe07cece83f9a9d5`, supplies the twelve-label proof, its numerical witnesses and the detailed arm and path arguments. It likewise reports use of OpenAI Codex with GPT-6.3 Astra. Original acknowledgments appear below.

I have combined and edited those derivations, retained the records needed by the accelerated classifier and omitted other examples and supplementary computations. I replaced the earlier triple enumeration with the same exact clipping routine used for the larger solid. The new table, extra checks, coupled cutoffs, fourfold example and asymptotic proof are described before these appendices. This contribution used OpenAI Codex with GPT-6.3 Astra. For the background on symmetry see [Lángi's paper](https://arxiv.org/abs/2008.02090). The rotation estimates in this submission use the argument given here.

### Notation and three inputs

With centroid zero, write $P=\{X:a_i\cdot X\le1\}$, $K=\operatorname{conv}\{a_i\}$. An unstable label $i$ has a blocking parent $j$ for which its foot $a_i/|a_i|^2$ lies strictly outside $a_j\cdot X\le1$. Thus $a_i\cdot a_j>|a_i|^2$, which strictly increases norm toward the parent. Choices of parents form a tree rooted at the stable face. Distinct **weakly** blocked labels ($\ge$) still strictly increase in norm toward the parent. The root is often denoted by $e$ and normalized to have unit norm.

Three facts proved in the [appendix](#appendix-the-twelve-label-certificate) will be used. The polar satisfies $-K/3\subseteq K$, equivalently $-P/3\subseteq P$. On any plane through the centroid, the two squared moments of any linear height on the positive and negative parts of the section differ by at most a factor eight. Finally, for a unit vector $w$ a descendant $b$ at distance $k-1$ from $a$ satisfies $w\cdot b\le |a|T_k(w\cdot a/|a|)$ with $T_k(t)=\cos^k(\arccos(t)/k)$ for $k\ge2$ and $T_1(t)=\max(t,0)$. These facts concern volume centering. Replacing the solid by point masses at the vertices would change the problem.

## The fourteen-face upper endpoint

The unrestricted upper endpoint is [Reshetov's 14-face example](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces). We check the fourteen perpendicular feet $n_i$ of Appendix A as integer planes $n_i\cdot X\le n_i\cdot n_i$. The original foot coordinates are with respect to the construction origin. The test uses the computed volume centroid, which is different. The result is 24 vertices and a single stable face, number 11 in the author's one-based order.

### How the integer checks work

To use the same chart routine as in [the quarter-turn check](#a-quarter-turn-example), take $H$ to be the least common multiple of the fourteen squared norms, and set $a_i=H n_i/|n_i|^2$. The new planes $a_i\cdot X\le H$ are the original inequalities multiplied by positive scalars. Four normals with alternating signed minors all of one strict sign give a positive dependence and span three-space, so no nonzero recession direction is possible. The origin is strictly interior.

Clip each of the fourteen planes in its own two free coordinates. For this elongated example initialize the square with half-width $2^{20}$. As above require strict clearance from the square, a genuine polygon for every plane and positive oriented tetrahedral volumes throughout the triangulation. Use all three coordinates in the volume-weighted tetrahedral centroid formula, with no symmetry assumption. Put $h_i=H-a_i\cdot G>0$. For the eleventh face $h_j|a_i|^2-h_i(a_i\cdot a_j)$ is strictly positive for every other $j$, while each remaining face has a strictly negative value for some $j$. This establishes stability and nondegeneracy in exact arithmetic.

## Every blocker tree has diameter at least nine

**In any homogeneous monostable solid as above, every choice of blocking parents gives a tree of undirected diameter at least nine.** Distances count edges. In particular every such tree has height at least five. This theorem uses no restriction on the number of labels. Its proof uses the chain bound, $-K/3\subseteq K$ and the central section inequality. The function `diameter_nine` checks the finite inequalities below by integer arithmetic, with no stored subdivision data.

### Cutting a deepest path

Assume the diameter is at most eight. Pick a deepest leaf. If its depth is at least four, let $v$ be the ancestor four edges back. Otherwise take $v$ to be the root. Write $W,A,B,C$ for the successive ancestors of $v$ when present, in that order. There are at most four. If $W$ is absent put $W=v$, and if $A$ is absent put $A=W$. Do not introduce any missing $B$ or $C$.

Every label in the subtree at $v$ is within four edges of $v$. All other labels can be grouped under $W,A,B,C$ at distances at most $3,2,1,0$ respectively, counting each ancestor in its own group. Indeed a side branch of length $j$ starting $i\ge1$ edges above $v$ ends at distance $4+i+j$ from the chosen leaf. This also shows that $C$, if present, has only one child.

### Comparing the two second moments

On a central plane take two independent support forms $a,b$, with $d=|\det(a,b)|$ in orthonormal coordinates. Use $H=(1-\lambda)a+\lambda b$, $0<\lambda<1$, and write $M_\pm=\int_Q(\pm H)_+^2$. The section inequality requires $M_-\le8M_+$. The constraints $a,b\le1$ give
$$
 12 M_+\le\frac{1}{\lambda(1-\lambda)d}.
$$
Indeed in coordinates $y=(1-\lambda)(1-a)$ and $z=\lambda(1-b)$ the positive part lies inside $y,z\ge0,\ y+z\le1$, where $H=1-y-z$.

For an integer $n$ take rays $(i,|i|-n)$ for $-n\le i<n$, followed by their negatives. Consecutive determinants are $n$. Given positive upper support bounds $B_j$ on these rays $w_j$, the points $w_j/B_j$ belong to the section. The triangles from zero to consecutive points have disjoint interiors and lie in the section. If $u_j,u_{j+1}$ are nonnegative lower bounds for $-H$ on the two rays, the contribution to $12M_-$ is at least
$$
 n\frac{(u_j B_{j+1})^2+u_j B_{j+1}u_{j+1}B_j+(u_{j+1}B_j)^2}
 {(B_j B_{j+1})^3}.
$$
This follows by integrating the squared linear interpolant on a triangle. Omit a sector if either lower bound is negative. The resulting sum can contradict $M_-\le8M_+$ even though the bounding polygons depend on the section and on the chosen pair.

### Three bounds on the outer ancestors

For each of three pairs $(X,Y)$ temporarily scale all normals so that $|X|=1$. Write $Y=R N$ with $N$ unit, and put $c=X\cdot N$, $s=\sqrt{1-c^2}$, $P=Rc$, $Q=Rs$. We prove the following bounds whenever the pair exists.

| Pair | $P$ | $Q$ | $m$ | Fan size parameter $n$ |
|---|---|---|---|---|
| $(B,C)$ | $[1,1.60]$ | $[0,1]$ | 8 | 32 |
| $(A,B)$ | $[1,1.45]$ | $[0,0.72]$ | 7 | 64 |
| $(A,C)$ | $[0.84,1.60]$ | $[0,0.80]$ | 7 | 48 |

In each case the descendants of $X$, including itself, give support at most $r T_m(X\cdot w/r)$ on a ray $w$ of length $r$. In the plane of $X,Y$ put $w=(z,x)$ with the positive second coordinate toward $Y$, $f=N\cdot w=cz+sx$, $g=|cx-sz|$. For the labels outside the group at $X$, the following are upper bounds after division by $R$.

* For $(B,C)$ use $\max(0,f)$ since only $C$ remains.
* For $(A,B)$ use $\max((r+f)/2,\max(f,1.60f)+g)$. The first term bounds the group at $B$ by $T_2$. The second bounds $C$ using the first row of the table.
* For $(A,C)$ use $r T_3(f/r)$. Every remaining label is within two edges below $C$.

Set $t=\tan(\arccos(c)/2)$. In each row
$$
 1+t^2\le R\le3T_m(-c)\le3.
$$
The lower bound follows from $1\le RT_2(c)$ by the chain of at most two edges. In the first two rows blocking further gives $P\ge1$. The upper bound follows by testing $-Y/3\in K$ on $-N$. The outside bounds there are strictly below $R/3$, so the group at $X$ must supply at least $R/3$.

The routine `paircheck` covers $0\le t\le3/2$, $1\le R\le3$, tightening these inequalities on every box. In the first two rows it verifies the stated upper bound on $Q$. In the last row it verifies both coordinates. A box entirely inside the target bounds can be dropped. Otherwise the routine tries the moment contradiction above for $a=X$, $b=Y$, $d=Rs$, with $\lambda$ an integer multiple of $1/32$ between $1/2$ and $3/4$. Only a positive lower bound on $d$ can certify a contradiction. A box without a successful test is subdivided. There are respectively 13, 29 and 345 boxes certified by the moment test.

It remains to justify the upper bounds on $P$ for the first two rows. Test $-Y/3$ on $-X$. In the first row only $C$ is outside the subtree at $B$, giving $P\le3T_8(-1)<1.60$. In the second row the group at $B$ gives at most $(R-P)/2=Q^2/(2(R+P))\le0.72^2/4$. The optional $C$ gives at most $-P+Q<0$. These are both below $P/3$, so $P\le3T_7(-1)<1.45$. This proves the rows successively.

### A support bound for all three outer groups

From now on normalize $|v|=1$. Write $A=R N$ with $|N|=1$, $c=v\cdot N$, $s=\sqrt{1-c^2}$, $p=Rc$, $q=Rs$. Write $u=v\cdot W$ and $b=|W-uv|$. Blocking gives $u\ge1$ and $A\cdot W\ge|W|^2$. These inequalities include the cases of repeated ancestors.

For a ray $w$ set $r=|w|$, $f=N\cdot w$ and $g=\sqrt{r^2-f^2}$. The three groups at $A,B,C$ give support at most $R E(r,f,g)$ where
$$
 E(r,f,g)=\max\left(
 \max(0.84f,1.60f)+0.80g,\quad
 \frac{\max(1.25r+f,1.62r+1.45f)+0.72g}{2}
 \right).
$$
The first term follows for $C$ from the last row. For $B$ and its children use the middle row and $T_2$. With $P$ the axial coefficient of $B$ relative to $A$, this gives at most
$(\sqrt{P^2+0.72^2}\,r+P f+0.72g)/2$
after division by $R$. By convexity it suffices to bound the expression at $1$ and $1.45$, giving the second term.

For the group at $A$ the same term bounds $rT_3(f/r)$. With $y=\cos(\arccos(f/r)/3)$ one has $1/2\le y\le1$, $f/r=4y^3-3y$ and $g/r=(4y^2-1)\sqrt{1-y^2}$. The required $2r y^3\le1.25r+f+0.72g$ follows by factoring twice the difference divided by $r$ as
$$
 (2y-1)\left(2y^2+y-2.5+1.44(2y+1)\sqrt{1-y^2}\right).
$$
For $y\ge0.9$ the quadratic inside is nonnegative. On $[0.5,0.9]$ it is at least $-1.5$ and the other term exceeds $1.5$ by log concavity and the endpoint values.

The bound increases in each of $r,f,g$. Given upper bounds $D,F$ for $r,f$ we can use $g\le\sqrt{D^2-\min(F,0)^2}$. The routine `outer` implements this estimate. Both arguments can be rescaled together by positive homogeneity. The two remaining groups at $v,W$ always have respective bounds $rT_5(v\cdot w/r)$ and $|W|r T_4(W\cdot w/(|W|r))$.

### Bounding the radius by a tilted ray

Take $e$ unit perpendicular to $N$ in the direction of the transverse component of $W$, arbitrary if that component is zero. Use $w=-N-(2/25)e$. The length $r$ satisfies $1\le r\le1.004$. The outer estimate is strictly below $R/3$, as checked by `controls`. Put $x=N\cdot W/|W|$. Then $0\le x\le1$, $|W|\le Rx$, and the $W$ group, divided by $R$, gives at most
$$
 x\,rT_4\left(\frac{-x-(2/25)\sqrt{1-x^2}}r\right)<1/3 .
$$
For this strict inequality the routine splits $[0,1]$ into 2048 equal intervals, taking the upper endpoint outside $T_4$, the lower endpoint in $-x$ and the upper endpoint under the square root. It uses $1.004$ for the length. The expression $rT_4(f/r)=(3r+f+2\sqrt{2r(r+f)})/8$ increases in $r,f$.

Since $-A/3$ gives $R/3$ on this ray, the $v$ group must attain that much. As $v\cdot w\le-c+0.08s$ and $t=\tan(\arccos(c)/2)$, we obtain
$$
 1+t^2\le R\le 3rT_5(v\cdot w/r)\le3.012 .
$$
The lower bound again uses the path of at most two edges. In `radius_bound` use the upper bound $-c+0.08s$ divided by $1.004$ if negative, otherwise by 1, clamping above at 1. In particular $0\le t\le3/2$ covers every case.

### The nearly axial case

Suppose $q\le0.282p$ and $b\le0.274u$. On $-v$ the outer estimate is strictly below $p/3$ and the $W$ bound is strictly below $u/3$. Indeed $R/p\le1.040$ and $|W|/u\le1.037$, and `controls` checks the two bounds after dividing by $p,u$ respectively. Testing $-A/3,-W/3,-v/3$ thus gives a label in the $v$ group with projection at least $\max(p,u,1)/3$ on $-v$. In particular $p,u\le3T_5(-1)<26/25$.

Take the first child $d$ on the path from $v$ to that label. In their plane write $v=(1,0)$ and $d=\rho(C,S)$, $C=\cos\alpha$, $S=\sin\alpha\ge0$. Use $a_0=\sin(\alpha/2)$. Blocking and the at most three remaining steps give
$$
 \frac{4}{3(1+a_0)^2}\le\rho\le C=1-2a_0^2,
 \qquad S=2a_0\sqrt{1-a_0^2},
$$
since $1/3\le\rho T_4(-C)$. The function $3(1-2a_0^2)(1+a_0)^2$ is at least four. Its derivative has the sign of $1-2a_0-4a_0^2$. The endpoint checks therefore imply $1/5<a_0<2/5$, so the plane is defined.

Use the pair $v,d$ with determinant $\rho S$. For rays $(z,x)$ with $z\le0$, separate the four possible sign choices of the second coordinates of the projected $A,W$. For $A/p$, use norm at most $1.040$ and projection at most $z+0.282|x|$ when the sign agrees with $x$, otherwise at most $z$. For $W/u$ use $1.037$ and $0.274$ in the corresponding estimates. Multiply the resulting nonnegative support bounds by $26/25$ to cover the actual factors $p,u$. This common scaling is valid even for negative axial coordinates on the ray. The `near_axis` routine uses $n=80$ and bisects the interval for $a_0$. Omitting $z>0$ leaves one artificial adjacent pair on $z=0$, with opposite signs of $H$, so that sector contributes nothing. There are 14, 27, 12 and 8 successful moment tests respectively.

### Two planes and the remaining boxes

The main calculation covers $0\le t\le3/2$, $1\le R,u\le4$ and $0\le b\le4$, tightening the radius bounds on each box. The inequality $A\cdot W\ge|W|^2$ implies
$$
 (2u-p)^2+(2b-q)^2\le R^2,
 \qquad J=u^2+b^2-pu\le bq .
$$
The program clips the ranges for $u,b$ by the disk inequality. For a lower bound on $J$ it minimizes $u^2-p_{\rm high}u$ on the allowed interval and adds the lower bound on $b^2$. The integer minimizer rounded down before clipping costs at most one unit in squared fixed-point coordinates. Drop the box if the support bound on $-v$ is below $\max(p,u)/3$ or if the nearly axial test covers it. For the $W$ term on $-v$ the program uses $u\cdot[(|W|/u)T_4(-u/|W|)]$ with $|W|/u=\sqrt{1+(b/u)^2}$.

Try the following two central planes. Both use $v=(1,0)$ and rays $(z,x)$ with $n=12$.

* In the plane of $v,A$ write $A=(p,q)$. The second coordinate $\delta$ of the projected $W$ satisfies $\max(-b,J/q)\le\delta\le b$. Thus for $x<0$ one may bound $W\cdot w$ from above using this lower endpoint. For $E$ use $f=cz+sx$ and $g=|cx-sz|$ bounded over the rectangle of $c,s$. The determinant for the pair $v,A$ is $q$.
* In the plane of $v,W$ write $W=(u,b)$. The second coordinate of the projected $A$ lies in $[\max(-q,J/b),q]$. Divide by $R$ to bound the projection of $N$, and use `outer` with that bound and the length of the ray. The determinant for $v,W$ is $b$.

The signed lower endpoints follow from the same scalar product $A\cdot W\ge |W|^2$. Only planes with determinant bounded below by $1/5$ are tried. An upper projection smaller than the negative product of upper lengths proves a box empty.

A third constraint can sharpen the positive moment bound in the first plane. When $\delta>0$ and $p<1$ put $\beta=\delta/q$, $\alpha=u-p\beta$. The third form there is $W=\alpha v+\beta A$. The corner $v=A=1$ violates its constraint by
$$
 e=\alpha+\beta-1=u-1+(1-p)\beta>0 .
$$
In the coordinates $y,z$ used for $M_+$, the triangle at the origin with axis intercepts
$$
 X=\min(1,e(1-\lambda)/\alpha),\qquad Y=\min(1,e\lambda/\beta)
$$
is removed up to its boundary. Take $X=1$ if $\alpha\le0$. Indeed on this triangle $\alpha y/(1-\lambda)+\beta z/\lambda\le e$. The same holds for any smaller nonnegative intercepts, so lower bounds on $e$ and upper bounds on $\alpha,\beta$ suffice. Integrating $(1-y-z)^2$ on that smaller triangle shows that the previous upper bound on $12M_+$ can be multiplied by
$$
 1-XY\bigl(6-4(X+Y)+X^2+XY+Y^2\bigr).
$$
The calculation uses this factor only when its hypotheses hold throughout the box.

Every accepted moment test uses a strict inequality. If neither candidate plane proves one, the box is split at the midpoint of a coordinate and both closed children are checked. The program fails at an unresolved precision limit. The final tally counts 308 boxes handled by the nearly axial case, 2,823 by the opposite projection test and 37,508 and 9,729 by the two moment tests. The tally omits boxes removed by the feasibility inequalities. This exhausts the possibilities under the assumption of diameter at most eight.

### Arithmetic of the verification

In `diameter_nine` the fixed-point unit is $1/U$ with $U=15\cdot2^{18}$. Upper bounds use ceiling division and upper square roots via integer square root plus one. The cosine and sine of the angle parametrized by $t$ are $(1-t^2)/(1+t^2)$ and $2t/(1+t^2)$. The bounds include the sine maximum at $t=1$ when necessary.

The increasing branch of the Chebyshev polynomial $\cos(k\arccos y)$ starts at $\cos(\pi/k)$. For $k=5,7,8$ the search starts just above it at $0.809017,0.900969,0.923880$ rounded upward. For 5 and 8 these bounds follow by squaring the usual radical formulas. For 7 use the largest root of $8y^3-4y^2-4y+1$, which increases for $y\ge0.9$ and is positive at $0.900969$. Binary search with the integer Chebyshev recurrence returns an upper bound on the required cosine. Raising to the power $k$ gives the bound on $T_k$. For $k=3$ use $4y^3-3y$ from $1/2$ on a grid of step $1/8192$. Using an upper radius for $rT_3(f/r)$ at fixed $f$ is valid since the derivative with respect to $r$ is $\cos^2(\theta/3)\sin(2\theta/3)/\sin\theta$ for $\theta=\arccos(f/r)$, with endpoints handled by continuity. In the fixed fan, to bound $z/r$ use the lower length for $z\ge0$ and upper otherwise. The triangle contributions are rounded down individually, so `fan_sum` returns a lower bound on $12U M_-$.

## A height-five subtree and its initial path

There is a second obstruction using a root change and two cuts from opposite corners of the positive triangle. Let $v$ be at depth $j\le3$ in the original tree, with a subtree of height five. Suppose each label outside the subtree is an ancestor of $v$, an immediate child of the original root, or an immediate child of the parent of $v$. Then **the depth-five labels measured from $v$ cannot all descend from a single depth-two label measured from $v$**. In particular with $j=0$ this concerns trees of height five, with no bound on multiplicities. All labels, including any ancestors, remain constraints on the same body.

### Bounding the extra labels

Normalize $|v|=1$. If $j>0$, write the old root as $E=RN$, with $|N|=1$, $c=N\cdot v$, $p=Rc$ and $q=R\sqrt{1-c^2}$. The routine `stem5` proves
$$
 0.85\le p\le1.27,\qquad 0\le q\le0.55 .
$$
Let $W$ be the parent of $v$. All extra labels are covered by $E,W$ and their immediate children. We have
$$
 W\cdot v\ge1,\qquad E\cdot W\ge0.84|W|^2 .
$$
For $j=1$ the second inequality follows from $W=E$, and for $j=2$ it follows by blocking. For $j=3$ use the third row of the previous pair table with $(X,Y)=(W,E)$. The path has two edges, the subtree at $W$ has height six, and every remaining label is within two edges below $E$. These are all the hypotheses used in that row.

For the pair $v,E$ use the same moment comparison with $n=32$. The path has length at most three, and $-E/3$ tested on $-N$ gives
$$
 1/T_3(c)\le R\le3T_6(-c)\le3,
$$
since the labels outside the subtree are within three steps below $E$, giving at most $R T_4(-1)=R/4$. As $T_3(-4/5)<1/3$, the half-angle parameter up to 3 suffices. In the plane of $v,E$, take $v=(1,0)$ and $E=(p,q)$. For the projected $W=(u,d)$ use $1\le u\le R$ and $|d|\le\sqrt{R^2-1}$. Also
$$
 qd\ge 0.84(u^2+d^2)-pu\ge 0.84d^2+J,
 \qquad J=\min_{u\ge1}(0.84u^2-p_{\rm high}u).
$$
Here $J=0.84-p_{\rm high}$ if $p_{\rm high}\le1.68$ and $J=-p_{\rm high}^2/3.36$ otherwise. For $J>0$ the coordinate $d$ must be positive, so take the upper $q$ and check the discriminant of the resulting quadratic. For $J\le0$ only negative $d$ need to be bounded from below, so take the lower $q$. In either case use the smaller root as a lower bound.

On a ray $(z,x)$ of length $r$, the support bound for $E$ and its children is $(Rr+pz+qx)/2$. For $W$ and its children use $(Rr+uz+dx)/2$. Use the maximum of these bounds and $r T_6(z/r)$. The first pass of `stem5` verifies $0.85\le p\le1.55$ and $q\le0.55$ with 75 successful moment tests. Hence $R\le1.65$. On $-v$ the group at $E$ gives at most $(R-p)/2\le0.55^2/(4\cdot0.85)$, and the group at $W$ gives at most $(R-1)/2\le0.325$. These are below $T_6(-1)$. Thus $p\le3T_6(-1)<1.27$.

In any plane containing $v$, the group at $E$ now has the uniform support bound
$$
 \frac{\max(1.02r+0.85z,\ 1.39r+1.27z)+0.55|x|}{2}.
$$
This uses convexity in $p$ as in the previous outer estimate. The second pass of `stem5` uses this bound and repeats the pair test for $v,W$ with $1\le|W|\le R\le1.39$, $v\cdot W\ge1$, and the ordinary $T_2$ estimate for $W$ and its children. The five successful moment tests give a transverse component of length at most $0.55$. Testing $-W/3$ on $-v$ gives $v\cdot W\le3T_6(-1)<1.27$ as before. Thus the same uniform support bound covers both groups and is strictly below $1/3$ on $-v$.

### Choosing an anchor

Measure depths from $v$. Suppose all labels at depth five descend from a single depth-two label. We use a depth-two anchor $A=r(c,s)$ in its meridian, with $s\ge0$, $v=(1,0)$. There are two cases.

1. If any depth-five label projects at least $0.322$ on $-v$, take the common anchor. Then $r T_4(-c)\ge0.322$. The subtree at $A$ has support at most $rD T_4((cz+sx)/D)$ on $(z,x)$ of length $D$. Every other label under $v$ has depth at most four.
2. Otherwise $-v/3\in K$ requires a depth-four label with projection at least $1/3$ on $-v$, since the depth-three bound is only $1/4$. Choose its depth-two ancestor as $A$, so $rT_3(-c)\ge1/3$. For labels at depth five use $DT_6(z/D)$, also applying
$$
 0.546|x|-0.322z\qquad\text{when}\qquad 10|x|\le-7z .
$$
Indeed on $(-1,\pm0.7)$ the $T_6$ bound is at most $0.7042$, checked in `single5`. Interpolating with the bound $0.322$ at $(-1,0)$ gives this linear estimate.

Both cases have $r\le(1+c)/2$ and $r\ge0.322$. Hence the parameter $\tan(\arccos(c)/2)$ is at most $3/2$. For labels of depth at most four use the common support bound $DT_5(z/D)$. We next give a way to improve either the negative or the positive moment bound.

### A threshold for the first generation

Write $p=rc$, $q=rs$ for the coordinates of $A$ in this calculation. Use $H=(1-\lambda)v+\lambda A$ with $0<\lambda<1$. Consider the restrictions of all children of $v$ to this plane. Let their coordinates be $(P,-L)$. Use constants $h=6/5$ and $T=11/5$. The low case means every child satisfies $P+TL\le h$.

In this case for $x<0$ a further upper bound applies to each label of positive depth at most $k$, for $k=4,5$. Since blocking gives squared child norm at most $P$, bound the support by
$$
 \max_{0\le P\le1}
 \sqrt P\, D T_k\left(\frac{zP-x\min(\sqrt{P-P^2},(h-P)/T)}{\sqrt P\,D}\right).
$$
Here a zero norm gives zero. The expression $R T_k(f/R)$ is increasing in both arguments for $k\ge2$ by the same derivative formula as before with $k$ replacing 3. The routine `from_child` takes 512 intervals for $P$, using the maximum of $P-P^2$ on each, and clips the upper projection to the upper norm product. For the depth-four bound include $v$ itself separately if needed. Its projection is $z$, and the displayed maximum already dominates $z$ by the choice $P=1$.

In the high case some child satisfies $P+TL>h$, hence $L>0$. Put
$$
 \delta=\frac{1-\lambda+\lambda p}{\lambda q},
 \qquad D_0=P+\delta L .
$$
Only use the next cut when $\delta>T$. Write $y=(1-\lambda)(1-v)$, $w=\lambda(1-A)$, so $H=1-y-w$. The child form in the coordinates $y,H$ is
$$
 D_0-\frac{D_0}{1-\lambda}y-\frac{L}{\lambda q}H .
$$
It removes a triangle at $y=H=0$ with intercepts $Y=(1-\lambda)(D_0-1)/D_0$ in $y$ and $X=\lambda q(D_0-1)/L$ in $H$. Both are at most one since $P\le1$ and $p\le1$. The fraction removed from the original upper integral of $H^2$ is $YX^3$. Since $D_0-h>(\delta-T)L$, it is at least
$$
 (1-\lambda)\bigl(1-\lambda+\lambda(p-Tq)\bigr)^3
 \frac{2000}{2187}.
$$
Indeed the minimum of $(D-1)^4/(D(D-h)^3)$ for $D>h$ is $2000/2187$, attained at $D=3$ by differentiation. Equivalently the formula works unconditionally using the positive part before cubing in the high case.

### A cut from the other corner

The parent of $A$ is $(v+V)/2$ with $|V|\le1$. Resolve the projection of $V$ along $(c,s)$ and $(-s,c)$ as $(\zeta,\xi)$. By blocking, $\zeta\ge\eta=2r-c$. Use this cut only if $r>c$. Then $\eta>|c|$, $|\xi|\le b=\sqrt{1-\eta^2}<s$. The parent's projected form is $\alpha v+\beta A$, where
$$
 \alpha=(1-\xi/s)/2,\qquad \beta=(s\zeta+c\xi)/(2rs).
$$
Both are positive. With $e=\alpha+\beta-1$ we have
$$
 \frac e\alpha\ge1-\frac cr,\qquad
 \frac e\beta\ge\frac{(r-c)(s-b)}{s\eta+cb}.
$$
For the first inequality replace $\zeta$ by $\eta$ and simplify. For the second, $e/\beta=1-r(s+\xi)/(s\zeta+c\xi)$ is smallest with $\zeta=\eta$ and $\xi=b$.

These ratios give lower bounds for the intercepts $(1-\lambda)e/\alpha$ and $\lambda e/\beta$, clipped at 1, for the removed triangle at $y=w=0$. Use the same polynomial integral as in the diameter test. The two cuts have disjoint interiors. Indeed the parent has positive second coordinate while the child in the high case has negative second coordinate. Both have first coordinate in $[0,1]$ by blocking, and the original axial coordinate on the positive triangle is at most one. A violation of each constraint requires the corresponding strict sign of the second coordinate.

The routine `single5` uses $n=20$ and closed subdivisions in the half-angle parameter and $r$. It applies both valid cuts, rounds each removed fraction down and tries multiples of $1/32$ for $\lambda$. The four counts of successful boxes are 33, 24 at depth four and 99, 482 at depth five, with the low case first in each pair. The bounds also allow the first case of the extension below. In these tests the Chebyshev bound for $T_6$ uses the upper starting value $0.866026>\sqrt3/2$. The contradictions exhaust the two possible choices of anchor and prove the obstruction.

### A second side step

With $j=1$ and just one depth-five label below $v$, allow depth two outside that subtree from the old root $E$. Use pair test 4 for $v,E$ as for $A,C$ above with $m=6$, $n=32$, $p\ge1$. It gives $q\le.50$. On $-v$ the outside group gives at most $p\sqrt{1.25}T_3(-1/\sqrt{1.25})<.277p$. Thus $p\le3(.422)<1.27$ and the three largest projections are bounded by $.422,.352,.352$. The coefficient cap gives $p\le1.14$.

In the single-anchor test, on each hundredth of $[1,1.14]$ also bound the outside group by $RT_3(F/R)$ with $R=D\sqrt{p^2+.25}$ and $F=pz+E_x x$, rounding both up. If $E_x<-.10$ use the high case since $(1,-.10)$ meets its threshold. If $E_x>.10$ also try the opposite cut from $(1,.10)$ with intercepts $(1-\lambda)\min(1,(1-p_A)/(10q_A-p_A)),\lambda(1-p_A)$ for anchor $(p_A,q_A)$, using 1 for a nonpositive denominator. Keep the larger parent or substitute cut. Both substitutes are valid on their removed triangles since $z\ge0$ there and the horizontal sign agrees. Accordingly bound $E_x x$ by $.50|x|$ for the second case on $x>0$ or otherwise in the high case on $x<0$, and $.10|x|$ elsewhere.

More precisely, $E_x\le.10$ uses `single5()`, imposing the high case whenever $E_x<-.10$. For $E_x>.10$ use `single5(True)`, with counts 32, 18, 66, 100 in the same order. The transverse bound in pair test 4 uses 20 boxes. Here $.277p<1/3$ after the bound $p\le1.14$, so the mark in the depth-four choice still comes from under $v$. This extension excludes tree 5809.

### Two depth-two anchors

There is a stronger exclusion when every label at depths four and five lies below one of two depth-two labels. Here $v$ still denotes the unit local root. Allow further labels outside its subtree if their support on every meridian is at most
$$
 \max(0.85z,1.27z)+0.55|x|.
$$
In particular, allow $j=0,1,2$ steps to $v$ with no side branches along this initial path. The earlier estimates for $E,W$ cover all outside labels in those cases. The case of no depth-five label reaching $0.322$ on $-v$ was handled by the preceding depth-four choice. That argument did not require a common depth-two ancestor.

Choose as $A=r(c,s)$ the one of the two depth-two labels with the larger value $M=rT_4(-c)$. Use its meridian and write $p=rc$, $q=rs$. We have
$$
 0.322\le M\le T_6(-1)=27/64,\qquad
 r\le(1+c)/2,\qquad q>0 .
$$
For the upper bound concatenate the first two turns with four equal remaining turns toward $-v$ and apply the cosine-product bound. For $s=0$ the two possibilities $c=1,-1$ give at most $1/4$. Write the projection of the other anchor $B$ as $(a,-u)$ and its full norm as $R$.

### A bound for either anchor

For an anchor of norm $R$ and vertical component $a$,
$$
 -1/8\le a\le1,\qquad
 R\le S(a)=\min\left(\frac{1+\sqrt{1+8a}}4,\,
 24m-a-\sqrt{512m^2-64ma}\right)
$$
whenever $m$ is an upper bound on $M$ in $[0.322,0.423]$. Indeed $2R^2\le R+a$ gives the first bound. The inequality $R T_4(-a/R)\le m$ gives
$$
 3R-a+2\sqrt{2R(R-a)}\le8m .
$$
Squaring after isolating the radical gives a quadratic with larger root above one and smaller root as displayed. Both upper bounds are increasing in $a$, by differentiation.

For a ray $(z,x)$ of length $D$, the subtrees at $A$ and $B$ have support at most
$$
 rD T_4((cz+sx)/D),\qquad RD T_4((az-ux)/(RD)).
$$
The background bound is the larger of $DT_4(z/D)$ for depths up to three and the allowed support outside the subtree of $v$. Define a weak bound for one of the two anchor subtrees on a half-plane where its horizontal projection contributes nonpositively. Use $S(a)$ for the norm and $az$ for the scalar product in the second expression, maximizing over $a$. A strong bound here means allowing either sign by using $az+\sqrt{S(a)^2-a^2}|x|$. In both cases also take the maximum with the background. The names refer to the allowed horizontal projections.

### Separating the two section tests

Use fixed height $F=z+d x$ with $d>0$ and $q>dp$. In the preceding positive triangle put $L=q+d(1-p)$ and $\lambda=d/L$, so that $F=(L/q)H$. The upper bound on **twelve times** the positive squared moment, before either corner is cut, is
$$
 P_d=\frac{L^4}{d q^3(q-dp)} .
$$
Apply the same corner cut from the parent of $A$, further clipping the intercept on $w$ to $\min(\lambda,\lambda(1-p))$. Write $P_d(A)$ for the remaining upper bound.

If $u>0$ and $J=a+u/d>1$, the opposite corner is cut by $B$. As in the previous triangle calculation the intercepts in $y,H$ are $(1-\lambda)(J-1)/J$ and $\lambda q(J-1)/u$. The first is at most $1-\lambda$ and the second at most $1-\lambda(1-p)$. Our extra clipping therefore keeps the two triangles disjoint since $w=1-y-H$. Multiplying the removed fraction by $P_d$ gives
$$
 C_d(B)=\frac{d^2(J-1)^4}{J u^3}.
$$
Set $C_d(B)=0$ otherwise. This quantity is independent of $A$. It is increasing in $a$ and $u$ on $u\ge0$. In the positive formula the derivative in $u$ has the sign of $(4-3a)J-a>0$.

Use the same fan lower bound on twelve times the negative squared moment, **divided by eight**, separately on $x\ge0$ and $x\le0$. Call the results $N_+$ and $N_-$. For $u\le0$ we use the strong bound for both anchors on $x\ge0$ and the weak one on $x\le0$. The program verifies
$$
 P_d(A)<N_++N_- .
$$
For $u\ge0$ use the actual $A$ bound together with the weak bound on $x\ge0$. On $x\le0$ use the actual $B$ bound together with the weak bound. Thus $N_+$ now depends only on $A$ and $N_-$ only on $B$ once the upper cutoff $m$ is fixed. With a rational budget $b$ verify separately
$$
 P_d(A)<N_+(A)+b,\qquad N_-(B)+C_d(B)>b.
$$
This contradicts the section inequality in both cases. The separation avoids a simultaneous search over both anchors.

### Rational checks

The function `two5` covers $0.322\le M\le0.422$ by eleven closed intervals. The rows give endpoints in thousandths, slopes $d$ for opposite and same sides respectively in hundredths, and $b$ in hundredths. The weak and strong bounds use 512 intervals for $a$. The subdivision for $B$ uses $a\in[-1/8,1]$ and $u\in[0,1]$. Bound $R$ by $S$ at the upper endpoint and discard boxes incompatible with $a^2+u^2\le R^2$. Products with $z$ use the appropriate endpoint according to its sign. For $z>0$ the weak bound is already covered by $DT_4(z/D)$ since $a\le1$ and $R\le1$. The strong one is then unused since $F>0$ on $x\ge0$. At the common pole both halves use the upper bound $m$. Each half-fan uses $n=26$ with integer rays $(j,\pm(n-|j|))$, $-n\le j\le n$. The closing edge between the poles contributes zero.

For $A$ subdivide $\tan(\arccos(c)/2)\in[0,3/2]$ and $1-(2r-c)\in[0,2]$, intersecting the resulting bounds on $r$ with those from the interval for $M$. The upper approximation for $U T_4$ at integer arguments has error less than two units, so subtracting two gives a lower bound when needed. For the upper moment use the smallest allowed $q$ and the worse endpoint for $p$. Indeed $P_d$ decreases in $q$, and its derivative in $p$ has the sign of $d(1+3p)-3q$, so there is no interior maximum. The parent cut uses lower bounds on both intercepts, rounding down the removed fraction. All subdivisions use the same integer scale as the preceding tests.

### Siblings of the local root

The same two-anchor exclusion holds for $j=1,2$ with additional children of $W$, the parent of $v$, and no other side branches on the initial path. The earlier estimates for the depth-four choice already allow these. For the depth-five choice include $W$ and its children in the background by the blocker-ball bound
$$
 (1.39D+\max(z,1.27z)+0.55|x|)/2,
$$
since $1\le W_z\le1.27$ and $|W|\le1.39$. The code keeps the previous background bound too. This addition leaves the common pole bound unchanged.

Only on $x\le0$ in the opposite-side test do we need a refinement. If $W_x\ge-0.20$, replace $0.55$ in this added bound by $0.20$ on that side. Otherwise $(1,-0.20)$ can replace $B$ in the opposite corner cut. Indeed the removed triangle has $y\le1-\lambda$, so $z\ge0$, and violation of the substitute constraint requires $x<0$. There $W$ gives at least the same projection. The resulting cut is $0.20/(d(d+0.20))$. The code checks that this cut plus $N_-$ exceeds $b$, using the full background and the strong bound for both anchors, bounded also by the ray length for $z>0$. The ordinary $B$ cut is not added in this case.

This refinement applies in particular to tree 4677. Its root has one leaf and one other child, at which there are two simple five-edge arms. The counts in the shared classifier and the path comparison below precede the extra tests for 4677, 5809 and 10887.

## Reusing geometric exclusions on thirteen labels

The same function `common` now tests rooted parent lists on twelve and thirteen labels. It first checks the height and diameter theorem. For the other cases it uses the verified `SINGLE11`, `PAIR12`, `GAP12` and first eight `PATH8` descriptors. Their tests concern the indicated groups of normals. There is no assumption on the total number of labels in the geometric inequalities. The implementation uses each descriptor only with the stated maximum depths, residual restrictions and hypotheses about the first and second parents.

A few details of the extension matter.

* In an arm with multiplicity code zero and depth limit $m$, the three highest required upper estimates correspond to depths $m,m-1,m-2$. It suffices that at most one label has depth $m$ and at most two have depth at least $m-1$. Indeed the barycentric test sees only the top three values. If two labels have depth $m-1$ and none has depth $m$, assign one of the two to the depth-$m$ slot in this test. The one-label improvement uses only the fact that at most one label can exceed the second bound. When the deepest slot is absent the excess term in that improvement may be zero. For a residual depth-four group the analogous condition is the existing $4,3,2$ rule. Codes one, two and three retain their original meaning. This relaxation concerns only the indicated geometric tests. In particular it is not applied to the separable loss calculation, which counts individual labels.
* For a shift by one or two steps in the `SINGLE11` block, require a unique child at each step and use only descriptors allowing deleted ancestors. In the later `PAIR12` and `GAP12` block the possible extra children of deleted labels are exactly the ones covered by the signed residual bounds. The root shifts are coordinate changes on the original body.
* There is a special residual check for the shifted $6+3$ pair. In the long arm, require that all vertices of depth at least four have the same ancestor at depth three. Its siblings can be leaves. In the large-angle case of record 19 they belong to the selected depth-two subtree. In the small-angle case of record 20 they are **outside** the selected depth-three subtree. The short arm may already account for the one free depth-three label. To cover the siblings as well, `verify12` replays record 20 with an extra residual group $(2,3,640,3)$. This group allows arbitrary multiplicity at depth three and uses the bound $2\arctan(640/4096)$ on the angle of their common depth-two parent. All the subdivisions and inequalities still pass. For example, in zero-based tree 4225 the shift is to vertex 2, the selected subtree is rooted at 9 and its sibling 8 is a leaf with parent 7. The free third-level position is used by 5.
* For a unique first child and height eight, use `PATH8` records 36 through 43. The second case in the depth-eight argument uses the original outside-depth conditions $2,3,4$. For the first case, in coordinates rooted at the first child, require that the top three depth bounds are $7,6,5$. Along the chosen seven-edge path the labels outside the depth-three subtree have depth at most three, with at most one at depth three. This also covers those outside the depth-two subtree. Outside the depth-four subtree all have depth at most three, with unrestricted multiplicity. These are precisely the residual groups for records 38, 39 and 40. Record 36 and the shift bound use the same top-depth restrictions before and after the shift. A second unbranched path is therefore unnecessary.

Together these restrictions exclude 11,972 rooted thirteen-label patterns. The 514 remaining cases have counts $18,36,133,251,64,11,1$ at heights six through twelve, or $253,190,64,7$ at diameters nine through twelve. Hence **every blocker tree for a thirteen-face example would have height at least six**. These counts precede the further path tests.

## Reusing paths with one extra label

There is no need to identify the entire marked tree with a smaller one. The following comparison uses the inequalities actually verified by the path calculation. All mode and profile names in this section refer to the twelve-label calculation in the appendix.

Choose a possible mark at depth $d\ge4$ with opposite projection at least $1/3$. Fix a possible crossing level $k$ on the path from the root to this mark. As in the path test, write $(i,j)$ for a label that separates from this spine at depth $i$ and then takes $j$ steps. The mark is below the anchor or is the anchor itself. There is one spine label $(i,0)$ at each $i=0,\ldots,k$. Keep all of these in place. The other occurrences, including the descendants of the anchor itself, will be called off-spine terms.

**Three-place comparison.** Regard the off-spine occurrences in a verified profile as distinct slots. An actual off-spine term $(i,j)$ may use a slot $(a,b)$ if
$$
 a\le i,\qquad a+b\ge i+j .
$$
Indeed the normal is reached from level $a$ in $i-a+j\le b$ steps. All support upper estimates used in the path calculation for such a slot apply, including the refined prefix estimate. The cosine product bound permits inserting zero steps. In particular this is a geometric implication, independent of how fast the computed bounds increase after rounding.

Require every selection of at most three actual off-spine terms to admit an injective placement into the slots. The bit masks in `fits_slots` check this condition. By Hall's criterion on subsets of size at most three a failure has an empty mask, a duplicated singleton or three masks contained in one two-element set. In the last case, absent the earlier failures, one of the masks must itself be that two-element set. Masks of size at least three cannot participate in any such failure.

This comparison suffices for all of the path tests.

* Positive support lower estimates and necessary conditions on intermediate normals use the spine alone. The reach test uses a verified depth at least $d$.
* For the capped projection inequality place the three actual leading terms on that ray, keeping any spine terms in their own slots. The upper estimate for the weighted sum of the three greatest projections is valid. For the basic section test, a single covering slot per term suffices.
* For the refined section estimate there are at most two distinguished slots and a background envelope. Keep spine terms in their assigned places. An off-spine term that fits any background slot is bounded by the background. At most two terms lack such a slot, since otherwise three of them would have to fit in just the distinguished places. They admit a simultaneous fixed assignment to the distinguished off-spine slots by the comparison. The estimate for the whole interval of rays thus applies with the same one or two distinguished linear forms throughout. An unused distinguished position adds no excess over the background. Shortening a background profile preserves this argument by the same ancestor and depth inequality.

**Covering all crossing locations.** The function `extend_profiles` examines every possible mark for each unclassified tree. It works separately with axial coordinates (mode zero) and axial cosines (modes one and two). At step $k$ consider only verified rows of that kind and level with a sufficiently deep reach test and a covering slot profile. A row is applicable when all of its earlier lower cutoffs follow from levels already cleared. Its proof then excludes the current coordinate at or below its cutoff. Use the greatest applicable cutoff, or the trivial $-1$ if none applies. The initial bound on the first axial coordinate is $1/9>1/10$ as in the appendix. A cutoff of one ends the route, as does a nonnegative cutoff at the mark itself, whose axial projection is strictly negative. A tree is eliminated only if every possible mark is excluded. No unresolved tree is inferred to have a realization.

# Appendix. The twelve-label certificate

## What the accelerated replay uses

The diameter and height-five tests replace several earlier tests. The following notes describe the acceleration in #287308. The extension above retains all of its twelve-label checks.

* Integer powers of two in denominators use right shifts for floor division, including on negative integers. The global scale is $2^{24}$ and the local path scale is $2^{22}$. The half-angle parameter denominator is $2^{12}$. Products of fixed powers give the shifts indicated in the code.
* The tests reuse determinants, endpoint projections, values of the same triangle integrals and other repeated quantities. Extrema over angular intervals still account for stationary directions and both endpoints with outward rounding. The tangent index chosen using a cosine is clamped below as before. Its admissibility is checked at the point of use by the polynomial inequalities.
* For a positive-sector upper bound, a candidate whose two positive endpoint supports are both at most those of an already used candidate can be skipped. Its reciprocal fourth-power integral is no smaller. For negative-sector improvements the summands are nonnegative. One may stop a sum at the current best minimum and cap an improvement at the first integer that suffices to prove the strict inequality. Thus changes to search order and these early exits preserve every required bound.
* The numerical archive supplies candidate choices for the verified inequalities, decoded solely as data. It contains no executable instructions for the Python interpreter. The code checks the full enumerations and rejects any unresolved twelve-label profile before using its comparison on thirteen labels.

## Record map for this replay

The numbers below refer to the unchanged zero-based indices of the numerical records. The verifier reads an XZ stream in Base85 and then two-byte big-endian lengths. It checks which records are present, consumes the choices, and recomputes the inequalities and all subdivision coverage. Empty records keep the indexing stable. Records 0, 1, 4–8, 11, 21, 22, 26 and 28–31 are unused and empty. None of the omitted tests occurs in the classification. Section names refer to the detailed derivation from [#273321](https://github.com/lefttosolve2/open-math-agents/pull/273321) included below. No external data are needed.

`trees` recursively places a multiset of smaller rooted trees under the root, sorting by size and then lexicographically. At size twelve, 118 trees go to the path check first. Among the others, the shared test `common` excludes 4,644 and explicit checks on two long arms exclude four. The order is for counting and includes some overlap of *methods*. The program checks the counts and aborts on any uncovered tree. The shared test uses only diameter, the height-five subtree arguments and the geometric descriptors documented above. In particular it uses no upper bound on the number of twelve-label examples after a numerical search.

### Short trees

* Rows 2 and 3 (see “one anchor”). For maximum depth six and a common third ancestor for all vertices deeper than three, use the depth-two anchor at angle index at least 768, otherwise the third anchor. Its radius is bounded by the cosine product and, above the cutoff angle, by the cosine of its displacement from that cutoff. Up to two unique first edges can be removed by changing the frame (see “changing the root”). For two edges, row 3 first excludes second angles of index at least 2048 in the original frame. In either case the removed ancestors satisfy the projection bound $\max(0,\max(z,3z/2)+2\sqrt{x^2+y^2})$ for each probe $(z,x,y)$. This uses the three opposite-support estimates in `verify11`.
* [Rows 12–18 and 23–25](#pair-and-path-certificates). For the seven-edge path, split at the second, third and fourth anchor using the outside depth tests described there, with the three-place relaxation explained above. For $6+4$ with at most one label at depth six in the first arm use 23. If the first anchor has exactly one child, use 24 and 25 on either side of index 768, with the third vertex of the long arm as anchor on the low side. For the further exclusion of tree 10887 the first anchor may also have leaf children beside that child. Row 24 already includes them. At low angle the extra leaves lie outside the new anchor subtree. The residual bound in row 25 takes the maximum of the free depth-two bound and the bound for depth three descending from the depth-two parent at angle index at most 768. This permits any number of siblings. Where a leaf test fails with this enlarged bound, the program bisects the first angular interval once and requires the same test to pass on **both** children.
* Rows 9, 10, 19, 20 and 27 (see “bounds on deleted ancestors and their other children”). For $6+4$ after a unique first edge, row 9 excludes the high angle at 1472 and row 27 handles the shifted low case. For $6+3$ use row 10 at 1184 with first-level side leaves allowed. After shifting, row 19 handles the high angle at 640 and row 20 the low angle with the additional sibling group. In the new frame the deleted root has axial component between 1 and 1.45 or 1.30, respectively, and transverse length at most 1.20 or .83. The second case also allows its other children by the blocker ball. The estimates on the top three depths suffice for both shifted pairs.
* Rows 36–43 (see “one first child”). Shift to the unique first child in the remaining height-eight tests, subject to the outside conditions stated above. For the two alternatives the first-angle cutoffs are 1490, 1600. On the shifted side split first at 1110, 1200 respectively, then at 768. These tests use all the inequalities in the original coordinates or all of them after the frame change.

### Four long-arm exceptions

`collect12` matches the full parent lists for $3+8$ either as disjoint paths from the root (index 3446) or with the first child shared and one further leaf at the root (1425). The other two lists describe $4+7$ (4185) and $5+6$ (4532) as simple paths sharing only the root. The code checks the path shapes themselves. The numbers here just locate them.

1. For low angles (see “low angle regions of the two remaining arm pairs”), 32–33 cover either second angle at most 672 for $5+6$. For $4+7$, 34 handles the short angle at most 580 with long angle at least 944. Row 35 handles long angle at most 944, splitting the third angle at 1664. The high part uses the joint radius and direction bound in `ReducedArm`. For $3+8$ (see “two marked paths”) rows 44–50 include the depth-two through depth-five angle cuts and the two outer regions.
2. Rows 51–52 cover the remaining outer regions for $4+7,5+6$ by the support and section tests. For 53–55, use the separable integral bound (see “a separable test for two long arms”) on the central boxes. At fixed azimuth one must have $P_-\le8P_+$ for the integrals of reciprocal fourth powers of support on the two lines at signed unit height. Split the positive integral by the two half-lines. For the negative integral let $B$ be the baseline support dominating the root and $C_i\ge B$ an arm-specific bound. Write $I_H=\int H^{-4}$ on the line at height $-1$. Charge the loss $R_{ij}=\int (C_i^{-4}-\ell_{ij}^{-4})_+$ on $\ell_{ij}>C_i$ for each linear form of arm $i$. Pointwise the maximum of the two losses from $B^{-4}$ is at most their sum. Thus $8P_+-P_-\le I_B+\sum_i(8P_{+,i}-I_{C_i}+\sum_j R_{ij})$. The verifier bounds these costs by polygonal integrals and rational linear estimates, with interpolation and all rounding errors in the adverse direction as specified in [the scale convention](#integer-scales-and-coverage). It checks that every sum falls strictly short. Roots or parents counted twice are allowed in support upper bounds.

### The 118 path checks

For each possible mark, the projection on the negative root axis must reach $1/3$. That requires depth at least four and norms at least $1/3$ along its path. The first axial coordinate is at least $1/9$. The mark has negative coordinate. With the cutoffs of `collect12`, there must be a first crossing at some $k\ge2$ by the mark or by a cutoff of one. Test the crossing point in its meridian, enclosing angle and radius. Axis coordinates and angular cosines are used in separate modes. From both endpoints enclose each intermediate vertex by quadratic completion (see “bounds along a path”). Specifically, if $y_i=q^{-i}a_i$ for a chosen positive $q$, then $\sum_{i=1}^k(y_{i-1}\cdot y_i-q|y_i|^2)\ge0$. The negative quadratic part on interior variables is governed by the tridiagonal matrix with diagonal $q$ and adjacent entries $-1/2$. Its positive leading minors certify the ball bounds. Apply the crossing restrictions and bound every off-spine descendant by its ancestor and by the root.

The 605 distinct profiles in 46 groups are checked by support bounds and section integrals. These include the [additional angular and one- and two-label inequalities](#completing-the-path-checks). Nonnegative multipliers of the blocker inequalities give additional balls for positive-side witnesses by another positive quadratic form. For negative-side improvements take a tangent to the convex reciprocal-power sum and use the fact that each winning label occupies at most one interval of rays after consistent tie breaking. All admissibility, rounding and subdivision tests are repeated. The final row 56 encodes the witness rows and the traversal choices. An unresolved box at the depth limit causes rejection. Only after every twelve-label box is resolved may the same profiles supply the comparison for thirteen labels.

## From support planes to a rooted tree

Translate the centroid to zero. Write the solid as the intersection of the half spaces $a_i\cdot x\le1$ of its distinct facets, and $K=\operatorname{conv}\{a_i\}$. The centroid is interior, so these normalizations exist. The perpendicular foot on face plane $i$ is $a_i/|a_i|^2$. Every unstable face in a nondegenerate counterexample must have a foot strictly beyond a different plane, say that of its parent $p$. Consequently

$$
a_i\cdot a_p > |a_i|^2.
$$

The parent has greater norm. Choosing any such parent for each unstable face gives a tree rooted at the unique stable face. Rescale so its normal $e$ has unit length. The counterexample has strict blocking throughout. When a local test relaxes the blocker inequalities to weak inequalities, distinct normals still decrease strictly in norm along each edge away from the root, by the equality case of Cauchy–Schwarz. The program certifies the short and long trees by different methods.

## Centroid restrictions on the polar

Let $s_i(x)=1-a_i\cdot x$. Each $s_i$ has volume mean one. Write $V$ for the volume. On facet $F_k$ put
$$
S_{ki}=\frac{1}{V|a_k|}\int_{F_k}s_i\,dA.
$$
Applying the divergence theorem to $s_i$ times a constant vector, then to $x s_i$, gives $\sum_k S_{ki}a_k=-a_i$ and $\sum_k S_{ki}=3$. In the second identity the term $-a_i\cdot x$ integrates to zero. Thus $-K/3\subseteq K$. We also use $S_{ki}/3\le 2/5$. For any direction $w$, if $A\ge B\ge C$ are the three largest upper estimates for the projections $w\cdot a_k$, and $L$ is a lower estimate for $\max_k(-w\cdot a_k)$, then

$$
6A+6B+3C\ge5L.
$$

Indeed choose the minimizing label $i$. The convex combination for $-a_i/3$ can put at most two fifths of its weight on each of the two largest values.

### Why twelve labels suffice

Suppose there are fewer than twelve faces. Keep the original solid and blocker tree. Adjoin leaves to its root until the tree has twelve vertices. Give each new label a different normal $t e$ with $0<t<1$, avoiding the finite list of original normals. Since $e\cdot x\le 1$ on the solid, each new inequality $t e\cdot x\le 1$ is strictly redundant. Each new label is strictly blocked by the root because $t>t^2$. The normals remain distinct and their norms strictly decrease along the edges. A label need not be a facet from this step onward.

The polar hull stays fixed since $0$ is interior and the segment from zero to $e$ belongs to the hull. All support values, central sections, moments and the centroid are unchanged. Convex representations of $-a_i/3$ can be extended with zero weights on the added labels. For an added normal, express it as a convex combination of the original normals in the hull and average their capped representations. This preserves the coefficient cap. Equivalently the three largest projection upper bounds can only increase, and the actual opposite support is unchanged. The facet integrals and the coefficient argument below concern only the original facets. All subsequent exclusions use only the support bounds, sections, or the labeled tree and its blocking inequalities. Consequently a smaller counterexample would also supply one of the twelve-label cases checked here.

### Why the coefficient cap holds

**Sharp form.** For dimension $n\ge3$ define
$$
 D=\sum_{j=0}^{n-1}r^j,\quad N=\sum_{j=0}^{n-1}(j+1)r^j,\quad
 M(r)=\frac{N}{D((n+1)D-N)},\quad \kappa_n=\max_{r\ge0}M(r).
$$
For each fixed facet count $F\ge n+2$, $\kappa_n$ is the least uniform cap on individual coefficients in convex representations of $-a_i/n$ by the polar vertices of a volume-centered polytope. One may require coefficient zero at $i$. Sharpness is over **all** such polytopes without a stability condition.

For the upper bound keep the exact factor in the localization argument of Appendix A of [PR #224970](https://github.com/lefttosolve2/open-math-agents/pull/224970), as adapted in PR #273321. The two divergence identities above hold with $3$ replaced by $n$. Thus the weights $S_{ki}/n$ suffice if $S_{ki}\le n\kappa_n$, and $S_{ii}=0$.

Write $h=s_k,f=s_i$ and let $E$ be volume expectation. By parallel slicing, $S_{ki}=\lim_{u\downarrow0}E[f1_{h<u}]/u$. Suppose this exceeds $c>n\kappa_n$. For small $u$ put $g=f(1_{h<u}-cu)$, so $Eg>0$. Apply [Kannan, Lovász and Simonovits, Lemma 2.1](https://www.renyi.hu/~miki/KannanLovSimIso.pdf#page=3) to $g\pm L(h-1)$ with $Lu>\|g\|_\infty$. These functions have positive integrals and are lower semicontinuous in the interior. Extend by zero outside, taking the lesser of zero and the interior lower limit on the boundary. The lemma gives a segment with both integrals positive against a nonnegative affine density factor raised to power $n-1$. Trim to the body, which it must enter. The resulting expectation satisfies $E_*g>0$ and $|E_*h-1|<u$.

Parametrize by $t\in[0,1]$ in order of increasing $h$. The density is $q=n(1-t+rt)^{n-1}/D$ with $r\in[0,\infty]$, using limits at infinity. Integrating gives $m=E_*t=N/((n+1)D)$ and $1\le(n+1)m\le n$. As $h(0)<u$, the set $h<u$ has length at most $um/(1-2u)$. Normalize $E_*f=1$. Then $f(0)\le1/(1-m)$, both endpoint values are at most $n+1$ and $(qf)'$ is uniformly bounded for fixed $n$, even as $r\to\infty$. Thus $E_*g>0$ implies $c\le m q(0)/(1-m)+O(u)=n M(r)+O(u)$, a contradiction.

For sharpness take the frustum with sections $(1-t+rt)Q$ at heights $0\le t\le1$, with $Q$ a centered $(n-1)$-polytope with $F-2$ facets (take successive pyramids over a polygon). Translate by the centroid at height $m$. The vertical components of the bottom, top and side polar vertices are $-1/m,1/(1-m),s=(1-r)/(1-(1-r)m)$. Since $s<1/(1-m)$ for $r>0$, any representation for the top requires bottom weight at least
$$
 \frac{s+1/(n(1-m))}{s+1/m}=M(r),
$$
using $(1+n(1-r))D-(1-r)N=n$. The maximum occurs at a positive finite $r$ since $M'(0)=1/n^2$ and $M(\infty)=0$. It is unique. The ratios of the coefficients of $N$ to those of its denominator are $1/(n-j/2)$ through degree $n-1$, then zero. So $N-\kappa_n D((n+1)D-N)$ has at most two sign changes. Each positive maximizer is a root of multiplicity at least two, so Descartes' rule gives uniqueness.

For $n=3$ the maximizer solves $1+6r-6r^2-16r^3-15r^4-6r^5=0$. One has $0.36993<\kappa_3<0.37$. For the lower bound substitute $r=117/250$. For the upper, $37r^4+111r^3-78r^2-15r+11>0$ by expanding at $a=7/15$ and bounding below by $1/25-|r-a|/4+49(r-a)^2$. The original $2/5$ therefore remains valid throughout.

## A section inequality

In linear coordinates $(x,y,t)$ write $Q=P\cap\{t=0\}$. We prove
$$
\int_Q (\max(0,-x))^2\,dx\,dy\le 8\int_Q(\max(0,x))^2\,dx\,dy.
$$
The coordinate $x$ can be any nonzero linear functional on the section. Only a common area factor changes with the choice of the other coordinate.

For $v=(x,t)$ let $H(v,y)$ be the maximum of all the normalized support forms of the solid. It is convex, positively homogeneous and comparable to Euclidean norm. Define
$$
R(v)=\left(\int_{\mathbb R} H(v,y)^{-4}\,dy\right)^{-1/3}
\quad(v\ne0),\qquad R(0)=0.
$$
This is a form of [Ball’s convex body construction](https://pmc.ncbi.nlm.nih.gov/articles/PMC10756892/). Here is a direct proof. Scaling gives positive homogeneity. For $R(v)=R(w)=1$, match the cumulative probabilities of the two continuous positive densities $H(v,s)^{-4}$ and $H(w,s)^{-4}$ by an increasing map $T$. Differentiation gives $T'=(H(w,T)/H(v,s))^4$. If $a,b\ge0$ and $a+b=1$, convexity gives
$$
H(av+bw,as+bT(s))^4\le (a+bT'(s))H(v,s)^4.
$$
Integrating reciprocals with substitution $as+bT(s)$ proves $R(av+bw)\le1$ unless the vector is zero, when the inequality is immediate.

The planar convex body $L=\{R\le1\}$ has centroid zero. For unit $u$ on the circle use $(v,y)=(ru,rs)$, with volume element $r^2\,dr\,ds\,du$. The $v$-moment of the solid is $\int u R(u)^{-3}du/4$, which is three quarters of the first moment of $L$.

For any affine depth on $L$ with minimum zero and maximum $D$, the fraction having depth at least $qD$ is at least $(1-q)^2$ by contracting toward a maximizer. Thus its mean is at least $D/3$. Applying this to all support directions gives $-L/2\subseteq L$. The two radial lengths in any opposite directions therefore differ by a factor of at most two. In $Q$, the substitution $(x,y)=(\pm r,rs)$ makes the two integrals of squared height equal to $R(\pm(1,0))^{-3}/4$. Cubing the radial bound proves the inequality. The constant eight is attained for $-2\le x\le1$, $|y|\le1$, $|t|\le x+2$.

## Bounds on a chain of blockers

For unit direction $u$ and a path from a vertex $a$ to a descendant $b$ at distance $k-1$, multiplying the norm decreases and the final projection gives
$$
u\cdot b\le |a| T_k(u\cdot a/|a|),\qquad
T_k(t)=\cos(\arccos(t)/k)^k
$$
for $k\ge2$. When the left side is positive all angles are acute and sum to at least the angle of $a$ to $u$. Apply concavity of log cosine and its monotonicity. A nonpositive left side already suffices. Use $T_1(t)=\max(0,t)$ for a point itself. The same product without a final projection bounds a descendant's norm from its angle to an ancestor $k$ edges away. The bound is nondecreasing in $k$ since extra zero angles are allowed.

For $k\ge2$ the increasing function $T_k$ is concave. Write $w=\cos(\arccos(t)/k)$ and $C_k(w)=\cos(k\arccos(w))$. Then $T'_k(t)=kw^{k-1}/C'_k(w)$. The roots of $C'_k$ are $\cos(j\pi/k)$ for $1\le j<k$. Pairing opposite roots shows $C'_k(w)/w^{k-1}$ is a positive constant times a product of factors $1-c^2/w^2$ over the positive roots $c$. On $w>\cos(\pi/k)$ this is nondecreasing. Thus rational tangents give certified upper bounds. Their slopes and intercepts are nonnegative. In particular the perspective $rT_k(u/r)$ is nondecreasing in both $u$ and $r$ where $r>0, |u|\le r$.

## Two selected subtrees

The program checks the two-anchor subdivision data before using any descriptor to classify a tree. Each key $(m,j,M,J,e_*,b)$ describes two anchors. For $b=0$ choose two distinct depth-two anchors. For $b=1$ they must share a parent. For $b=2$ the first anchor is at depth three with the second as its parent. Assign the first anchor and all its descendants to the first group. The second group comprises the second anchor and its remaining descendants. Outside these groups and the two anchor parents the maximum depth must be at most $e_*$. Maximum depths within the groups are $m,j$ measured from the root. A multiplicity code of zero allows at most one label per depth. Code three permits arbitrary multiplicity. A code one or two permits that many labels at maximum depth with unrestricted shallower multiplicity.

### Directions and radii

Use coordinates $(z,x,y)$ with unit root $(1,0,0)$. Rotate or reflect so the unit directions of the two anchors have coordinates
$$
b_1=(\cos\theta,\sin\theta\cos q,\sin\theta\sin q),
\qquad b_2=(\cos\theta',-\sin\theta'\cos q,\sin\theta'\sin q).
$$
Their horizontal projections make angle $\pi-2q$ with $0\le q\le\pi/2$. Assign any azimuth to a zero horizontal projection.

For a depth-two anchor $r b_1$, its parent is $(e+v)/2$ with $|v|\le1$ by the root blocker inequality. Its radius satisfies $2r\le\cos\theta+v\cdot b_1$, so write $2r=\cos\theta+\cos\delta$ with $0\le\delta<\pi-\theta$. This gives $v\cdot b_1\ge\cos\delta$. The same reasoning applies to the other anchor. Five scalar intervals for $\theta,\theta',\delta,\delta',q$ therefore cover all configurations.

For a probe $w$ of length $R$ put $f=w\cdot b_1$. On the allowed spherical cap for $v$, the maximum of $w\cdot v$ equals the maximum over $0\le a\le\delta$ of
$$
f\cos a+\sqrt{R^2-f^2}\sin a.
$$
For the minimum use a minus sign and minimize. These extrema also work for the cut unit ball since a maximizing or minimizing point can be taken on the sphere. They are nondecreasing in $f$ and widening $R$ at fixed $f$ widens the bounds. This gives the parent estimates in `Arm.bounds`. A positive lower bound on the anchor projection $rf$ uses the worst horizontal component and largest $\delta$, then the two endpoints of $\theta$. On the region of positive radius, both positive factors are log concave. The directional factor is a sine and cosine combination with second derivative equal to its negative. For the other factor $(\log(\cos\theta+c))''=-(1+c\cos\theta)/(\cos\theta+c)^2\le0$ for $|c|\le1$. Thus the minimum of their product is at an endpoint. If the lower radius may reach zero, the lower projection used is zero. A zero placeholder for a lower estimate is only used to omit a test that needs a positive number.

When the parent is shared, a unit $v$ satisfying both cap inequalities exists. The affine space fixing the two inner products with the original $v$ intersects the unit ball and has dimension at least one. Hence it reaches the sphere. The angle between anchors is at most $\delta+\delta'$. For a cap sum less than $\pi$, `overlap` compares the cosine of its largest possible value to an upper bound on
$$
\cos\theta\cos\theta'-\cos(2q)\sin\theta\sin\theta'.
$$
The code first maximizes $-\cos(2q)$, bounds $\sin\theta'$ in the appropriate direction, and tests both bounds for $\cos\theta'$ in a maximization over $\theta$.

For a depth-three first anchor, its $\delta$ interval instead encodes an independent radius $r\in[0,1]$. The other anchor is its parent. Thus the first radius is bounded by the product of the second radius and the cosine of the angle between anchors. Nonpositive cosine is impossible. The direct $T_3$ bound on the norm from the root also applies. These give `limit` and the bounds used by `Third`.

### Support and section tests

Each subtree supplies upper projections for its parent, its deepest label and its next two deepest labels. For depth $n$ descended from depth two the envelope uses $T_{n-1}$. From depth three use $T_{n-2}$. Unassigned labels use the unrestricted depth bound from the root. For the capped comparison we keep enough copies to bound the three largest projections, repeating a depth estimate when multiplicity permits. Unused slots may overestimate these maxima. The same parent may be counted twice. A missing parent slot in `Third` has zero because the actual parent belongs to the second group. In `support11` the probes have first component $-1$. The root cannot improve the largest three estimates used. A lower estimate in the opposite direction uses the root and the negatives of upper estimates on parent projections.

The section tests use the plane $y=(d/16)z$ and height $H=z+(t/16)x$. In $(H,x)$ coordinates use the rays through $(n-|i|,i)$ for integers $-n\le i\le n$ and their negatives. Consecutive determinants equal $n$. Some probes first align the horizontal axis with the first anchor or opposite the second anchor, including probes with $d=0$. Then one arm uses azimuth zero, the other $2q$, with the signs specified above.

The endpoint of the section along ray $w$ is $w/\max_i(w\cdot a_i)$. For successive rays of heights $u,v$ and positive supports $a,b$ the triangle from zero contributes to the squared height integral
$$
\frac{n}{12}\frac{(ub)^2+ubva+(va)^2}{(ab)^3}.
$$
On the negative side upper support bounds give an inner triangle by convexity. On the positive side use one known linear form with positive lower bounds at both ends. That form remains a lower bound for the support over the whole sector by linearity, giving an outer triangle. Take the best such choice in each sector. Besides the known normals the forms can use their negatives divided by three, which belong to $K$. If no such estimate is available, the section test cannot reject the box. The inequality proved above excludes the box when the negative lower sum exceeds eight times the positive upper sum.

### An improvement when only one label can attain the extreme

Write $H_i$ for the negative support upper estimate at ray $w_i$, and $E_i$ for the estimate without a single deepest label $p$. Wherever $E_i<H_i$ the true support is at most $\max(E_i,p\cdot w_i)$. For each subtree with repeated deepest labels the corresponding improvement is zero. With no label at the deepest allowed level one may use a dummy zero vector in its place.

The function `improve` needs only the interval between the first and last indices with $E_i<H_i$. For at least two such indices, one may move the projected $p$ to increase all interior products while leaving the two horizontal ray products unchanged, until some upper estimate $H_i$ in this interval binds. The interval contains at least one interior ray unless it is a singleton, in which case no gain is used. At a binding index $i$ express $w_j$ using $w_i$ and the adjacent ray $w_k$ toward $j$. The coefficient on $w_k$ is nonnegative. This gives an upper bound on $p\cdot w_j$ via the exact value at $i$ and the estimate at $k$. Combine with $E_j$ and $H_j$. The program takes the minimum gain over possible binding indices. Gains computed independently for the two groups add since their strict improvement sets are disjoint. Each triangle term is a sum of products of nonnegative powers of the reciprocal supports with nonnegative coefficients. Cross terms of simultaneous gains are nonnegative.

## Details of the numerical tests

The following derivations are adapted from #273321. In deciding which records apply, use the record map above and the functions `common` and `collect12`. Some sufficient conditions in the original derivations are weaker in the sense of covering fewer trees. The three-place relaxation and the additional siblings covered in #287308 are justified above. The present calculation uses enlarged profiles only after rechecking their inequalities. The positive and negative signs in section tests refer to the chosen height functional.

### How to check the subdivision

The arm records are written in preorder. In the regular subdivisions used by `replay12`, `replay47` and `replay74`, zero means to bisect a weighted widest interval at the integer midpoint, taking the lowest index on ties. The weights are $(20,20,10,10,14)$ except in `replay74`, where they are $(18,18,30,13,8)$. Function `decision` reconstructs the axis. Other arm records store bisection axes zero to four directly. Both closed children must be checked. In `replay8` and `fringe`, codes 160 to 164 specify the axis for a split at the following two-byte little-endian interior pivot. Other codes from five upwards select a support or section test to recompute. All entries must be consumed. Infeasible radius intervals and incompatible shared parents are discarded directly. Equal descriptors allow interchange of the two anchors, so one can omit boxes strictly in reverse polar angle order.

The angle index $i$ from 0 to $P=4096$ means $2\arctan(i/P)$, with reflection about $\pi/2$ for indices up to $2P$. Thus all endpoint sines and cosines are rational and two angles sum to at least $\pi$ exactly when the indices sum to at least $2P$. The alternate radius coordinate for depth three is $i/(2P)$.

All support bounds use units of $1/S$ for $S=2^{24}$. The minimum of $z\cos a+x\sin a$ uses the endpoints and a possible change of derivative from negative to positive. For the latter use the negative Euclidean norm rounded down. Negation gives the upper bound. Square roots in the cap bounds round upward. A floating estimate in `tangent` proposes a rational $w$ of denominator 1024. Exact positivity of $C'_h(w)$ for $2\le h\le k$ shows $w>\cos(\pi/k)$ by induction on $k$, since all roots but the largest are below the preceding threshold. The derivative and intercept of the tangent are evaluated rationally. Rounding the slope down and adding two units to the truncated intercept covers both errors because the argument is between $-1$ and $1$.

For the projection from a depth-two anchor, `top` bounds $UV/2$ with $U=\cos\theta+\cos\delta$ and $V$ the upper tangent to $RT_k(f/R)$. Besides multiplying independent upper bounds it uses $UV\le(\beta U+V)^2/(4\beta)$ for a chosen $\beta>0$. The linear combination is maximized jointly over $\theta$. For $k=1$ a nonpositive possible projection can always be replaced by zero for the maximum test. In the triangle sums the common factor cancels. Integer division rounds down, an added unit gives an upper bound, and subtracting a unit from a difference of floors is conservative.

### Additional arm tests

The routine `verify11` checks the one-anchor certificates. All of the sector and barycentric inequalities, angular parametrizations and rounding conventions above still apply. In these tests an aligned horizontal frame may use a nonzero value of $d$. In the first alignment the horizontal directions become $(1,0)$ and $(-\cos(2q),\sin(2q))$, by rotating the coordinates through $q$. The other alignment gives $(\cos(2q),\sin(2q))$ and $(-1,0)$. Each section uses $y=(d/16)z$ in the chosen frame, a plane through the centroid for every alignment and every $d$.

A test may allow extra polar vertices, outside the rooted tree being examined, with the following common upper bound on their projections along $w=(z,x,y)$. Put $r=\sqrt{x^2+y^2}$ and set
$$
D(w)=\max(0,\max(z,3z/2)+2r).
$$
For a residual parameter $e<0$ the ordinary bound on all unassigned labels of depth at most $-1-e$ is increased to its maximum with $D$. This accounts for any number of extra vertices satisfying the bound. The barycentric test uses three copies. The extra vertices need supply no linear *lower* bound. Positive $e$ and zero have the old meaning, with no extra vertices. The function `suffix11` rounds $r$ upward by deriving it from the upper bound on $|w|$ and the exact axial coordinate.

#### One anchor

In `SINGLE11`, each key $(m,j,k,e,t)$ uses one anchor of multiplicity type $k$ with all descendants of depth at most $m$, and assigns unrestricted depth at most $j$ to everything outside its subtree. `Residual11` supplies three copies of the free depth-$j$ bound, plus a zero placeholder. The negative $e$ option allows the same extra vertices as above. In `replay_single11` the horizontal frame is aligned with the anchor and $d=0$. The direction code selects a barycentric test, or just a tilt and subdivision count for a section test. Only two of the five interval coordinates are needed. In the first part they are the polar angle $\theta_2$ of the depth-two anchor and its cap parameter $\delta$. This part covers $\theta_2$ at least the angle indexed by $t$.

* For maximum depth six with arbitrary multiplicity and a common depth-three vertex on all long paths, take $t=768$. The depth-two part covers $\theta_2\ge a=2\arctan(3/16)$. For $\theta_2\le a$ the second part uses the common depth-three anchor. The coordinates are now its angle $\theta_3$ and radius $\rho$, with radius index $i$ representing $i/(2P)$. As before, $\rho\le T_3(\cos\theta_3)$. For $\theta_3>a$, the angle between the second and third vectors is at least $\theta_3-a$. Blocking and the second norm at most one then give $\rho\le\cos(\theta_3-a)$. A negative upper bound is impossible. The code also uses this cosine bound when the entire interval is above $a$, maximizing the linear form with coefficients $\cos a,\sin a$. Both ancestors may be included in the free depth-three bound.
* The certificate $(8,2,3,2,2048)$ concerns only the range $\theta_2\ge 2\arctan(1/2)$, or $\cos\theta_2\le 3/5$. It rules out a depth-two anchor with arbitrary multiplicities through depth eight and residual depth at most two. Its use below is before any change of root.

#### Changing the root

The classifier `common` tries the original tree and up to two successive deletions of a root with a unique child. After a deletion it uses only tests permitting extra vertices and having depth bound six, measured from the new root. The deleted vertices must be justified by the bound $D$. All tests apply to the original polar body. There is no assumption that deleting a label would preserve the centroid. Normalize the new root $c$ to unit length by common scaling, and take it as the axial direction. Every remaining vertex is a descendant of $c$ or $c$ itself.

For one deletion let $b$ be the old root. Its axial component is $b_z>1$ by blocking. The direction $-c$ has maximum projection at most $T_7(-1)$ from descendants, with negative projections of $b,c$. Since $-b/3$ belongs to the polar body,
$$
 b_z\le3T_7(-1)\le 3/2.
$$
If the transverse part of $b$ is nonzero, write its direction as $u$. In the direction $-c-u$ the projections of $b,c$ are again negative, so
$$
 b_z+|b_\perp|\le 3\sqrt{2}T_7(-1/\sqrt{2})\le3.
$$
Thus $|b_\perp|\le2$, giving the bound $D$.

For two deletions the original tree has a single initial path $b,p,c$ and depth at most eight. Apply the depth-eight certificate above in the original coordinates. Consequently $b_z\ge 3|b|/5$ in the new coordinates, and $p_z>1$. The direction $-c$ gives $b_z,p_z\le3/2$ as before. In the direction $-b/|b|$ both $b$ and $p$ have negative projection by blocking. Hence
$$
 |b|\le3T_7(-3/5)\le\sqrt{5}.
$$
All three numerical bounds on $T_7$ are checked by the same rational tangents as before. Now $|p|<|b|$ implies $|p_\perp|\le2$, and $|b_\perp|\le4|b|/5\le2$. If $b_z\ge1$ both vertices satisfy $D$ immediately. If $b_z<1$ then $|b_\perp|\le(4/3)b_z$, so $b\cdot w\le b_z(z+2r)\le\max(0,z+2r)$. This proves the required bound also in that case.

## The remaining rooted trees

The verifier `verify_paths12` uses the preceding arm tests, the opposite barycentric bound with coefficient cap $2/5$, and the ratio 8 for second moments on central plane sections. Its additional test localizes the ancestors of a marked label by a quadratic form along the blocker path. The tree setup and opposite barycenter criterion follow the nine-face certificate, [PR 224970](https://github.com/lefttosolve2/open-math-agents/pull/224970).

Write $e=a_0$ for the unit root. For the proof write
$$
T_k(t)=\cos(\arccos(t)/k)^k\quad(k\ge2),\qquad T_1(t)=\max(0,t).
$$
On a path starting at $a$ and ending $h$ edges later at $b$,
$$
w\cdot b\le |w|\,|a|\, T_{h+1}(\hat a\cdot\hat w).
$$
Here hats denote unit directions. This is the cosine-product bound used for the arms. The $T_k$ are nondecreasing in $k$, by inserting a zero turning angle. With the terminal projection omitted, $|b|\le |a| T_h(\hat a\cdot\hat b)$ for $h\ge1$. Thus in direction $-e$, a depth-$d$ vertex has projection at most $T_{d+1}(-1)$. The opposite barycenter criterion gives the following test.

* Some vertex, called the mark, has $-e\cdot a\ge1/3$. Its depth is at least four. All its ancestors have length at least $1/3$.

From the one-vertex tree through size twelve, `trees` forms all rooted trees by placing a multiset of smaller trees under a root. It orders the children by size and, at equal size, lexicographically. For each tree assigned to a path check try each possible mark. Write $z_i=e\cdot a_i$ on the path to the mark, using subscripts for depths along this path. In mode zero choose the root-coordinate cutoffs $c_i$ given in `collect12`. Modes one and two replace some coordinates by angles as detailed below. The first label after the root has $z_1\ge |a_1|^2\ge1/9>c_1=\lfloor S/10\rfloor/S$. The mark has negative root coordinate. There must be a first depth $k\ge2$ where $z_k\le c_k$. If fewer thresholds than path vertices are specified, the last threshold equals 1. Hence the tests only need to consider the listed depths. Prior vertices have $z_i\ge c_i$. Thresholds are arbitrary choices for the cover and need no optimality property.

Fix an anchor $b=a_k$ at this crossing. For each vertex, `lab` records a pair $(i,j)$ where $a_i$ is its last common ancestor with $b$, and $j$ counts edges from $a_i$ to the vertex. Retain the entire multiset of pairs. The tests only use this multiset, the chosen cutoffs, and the maximum distance to a possible mark. Thus `collect12` groups cases with identical profiles. For a group it takes the largest marked depth since this only enters the necessary reach test through a $T_k$ that increases with $k$.

### Bounds along a path

Fix $k$ and write $b=r(\cos\theta,\sin\theta,0)$ in a meridional coordinate system with $e=(1,0,0)$. When $b$ is parallel to $e$, use any such meridian. One box bounds $\theta\in[0,\pi]$ and $r\in[1/3,1]$. A box can be discarded if $r>T_k(\cos\theta)$ throughout, or if $3rT_{d-k+1}(-\cos\theta)<1$ throughout for marked depth $d$.

A bound using the fixed endpoints can enclose the internal vertices in balls. Take $0<q\le1$ and form $d_0=0,d_1=1,d_{i+1}=2qd_i-d_{i-1}$, requiring $d_1,\ldots,d_k>0$. Set $y_i=q^{-i}a_i$. The blocker inequalities imply
$$
\sum_{i=1}^k(y_{i-1}\cdot y_i-q|y_i|^2)\ge0 .
$$
For fixed endpoints, the negative quadratic term on the $k-1$ interior variables has tridiagonal matrix $T$ with diagonal $q$ and neighbors $-1/2$ in every coordinate. Its leading determinant of size $m$ is $d_{m+1}/2^m$, by expansion along the last row, so $T$ is positive definite. Cofactors give $(T^{-1})_{ii}=2d_i d_{k-i}/d_k$. The critical equations give the maximizing points $\bar y_i=(d_{k-i} e+d_i y_k)/d_k$. Substitution gives the maximum
$$
V=\frac{d_{k-1}+2e\cdot y_k-d_{k+1}|y_k|^2}{2d_k}.
$$
By completing the square, the deviations from the maximizing points have total $T$-energy at most $V$. Cauchy–Schwarz in this quadratic form gives
$$
|a_i-q^i\bar y_i|^2\le q^{2i} V\,2d_i d_{k-i}/d_k.
$$
Each choice of $q$ supplies a necessary ball. `Bounds` bounds $|a_i|$ and projections onto probes $w=(z,x,0)$ from these balls, sometimes keeping just a subset. For a tag $(i,j)$ with $j>0$, it bounds projection by applying the cosine-product bound from $a_i$ and independently from the root. When estimating a maximum, `shorten` may omit a tag $(i,j)$ if another $(i',j')$ satisfies $i'\le i$, $j'>0$, $i'+j'\ge i+j$. The latter bound applies to every descendant of $a_{i'}$ through $j'$ edges by monotonicity. The capped barycentric test always keeps multiplicities.

### Using the first crossing

Let $a=a_i=(u,v,\ldots)$ be $h=k-i\ge1$ edges before $b$ and let $M$ be an upper bound on $|a|$. The tangent bound at $1$ gives
$$
a\cdot\hat b\ \ge\ h|b|-(h-1)M.
$$
For $h=1$ this is the blocker inequality. For $h\ge2$ use $T_h(t)\le(h-1+t)/h$. For any $w=(z,x,0)$ with $x\ge0$,
$$
(w\cdot a)\sin\theta\ \ge\
(z\sin\theta-x\cos\theta)u+x\left(hr-(h-1)M\right).
$$
Bound the right side below by minimizing the angular factor and using $u\in[c_i,M]$. Divide a positive lower bound by the upper sine, or a nonpositive one by the positive lower sine when available (either sine gives zero if the numerator is zero). When the sine lower bound vanishes, omit the test for nonpositive numerators, except for a zero numerator with $x=0$. In that exceptional case the zero lower bound is valid because $z\ge0$. Indeed if $z<0$ the nontrivial angular interval contains an angle with positive sine, producing a strictly negative numerator bound. For the division with positive numerator the true sine is necessarily positive by the displayed inequality. For negative $x$ apply this argument to $-w$. Function `Crossing.chain` intersects these bounds with the ball estimates and $|v|\le\min(M,\sqrt{1-c_i^2})$.

For $(i,j)$ with $0<i<k$ and $j>0$, `off` also applies the cosine-product bound from $a_i$ using a partition of its possible polar angles in $[0,\pi/2]$. For each closed interval, an upper bound $C$ on its cosine gives $|a_i|\le T_i(C)$. Omit the interval if $C\,T_i(C)<c_i$. Bound $w\cdot\hat a_i$ above by maximizing $z\cos\alpha+|x|\sin\alpha$ on the interval. Take the greatest remaining upper bound. This permits all azimuths. Assigning 0 if no interval remains is safe because that case is impossible.

### Direction and section tests

For direction $w$ let $M(w)=\max_i w\cdot a_i$. The possible lower bounds on $M(w)$ come from root and path vertices, and also their negatives divided by three since $-K/3\subseteq K$. `captest` takes the three largest upper bounds $A,B,C$ on projections in direction $w$ and a lower bound $L$ on $M(-w)$. It requires $6A+6B+3C\ge5L$.

Function `tailcap` takes the direction $-\hat b$ and divides the support values by $r$. This gives $T_{j+1}(-1)$ as an upper bound for a tag $(k,j)$. For earlier $i$, use the tangent bound just proved to bound $-\hat b\cdot a_i$ (for $i=0$ use $-\cos\theta$), followed by the $j$-step bound, and independently the full path from $e$. These nonnegative upper bounds can be divided by the lower radius. The opposite support divided by $r$ is at least $\max(1,\cos\theta/r)$.

For the section test take $H=z+tx/16$. Probe the rays through $(16(n-|i|)-ti,16i)$ for $-n\le i\le n$, and their negatives. Consecutive determinants all equal $256n$. For one consecutive pair write $u,v$ for the nonnegative heights $|H|$ on the unscaled probes and $a,b$ for positive supports. As in the arm proof, omitting the common determinant divided by 12, the triangle contributes
$$
\frac{(ub)^2+(ub)(va)+(va)^2}{(ab)^3}.
$$
On the positive side, apply the same linear support lower bound at both endpoints of the sector to obtain an outer triangle, and take the best such bound per sector. If none works, skip this test. On the negative side, separate upper bounds on the two supports yield an inner triangle by convexity. A lower negative sum exceeding eight times the upper positive sum excludes the box.

The strengthened section test for the path argument appears below under “Two exposed labels on the negative side”.

The recursive test starts with the whole angle and radius range, bisecting into both closed children whenever some profiles remain. It stops successfully only after all profiles are excluded. Compressed bytes specify which direction and moment tests to try at nontrivial nodes in preorder. Every enabled test is re-evaluated with exact bounds. Missing instructions, unused instructions, and unresolved profiles raise exceptions.

### Integer rounding

All decisions in `verify_paths12` use integers or rational numbers. The scale is $S=2^{22}$. Angles use the same rational half-angle parametrization as the arm proof. The extrema of $z\cos\theta+x\sin\theta$ are bounded using the endpoints, with the negative full norm rounded down if the derivative switches from negative to positive, and negation for the upper bound. Each cosine-product tangent is evaluated at $q=j/512$ with the above positivity check on $d_i$. The Chebyshev cosine value is $d_{k+1}-qd_k$ and the slope is $q^{k-1}/d_k$. Slopes and intercepts are nonnegative. Flooring the scaled slope and increasing the floored scaled intercept by two covers both errors for inputs in $[-1,1]$. Thus `upper` can use independent upper bounds on norm product and dot product, clipping the latter to the allowed interval. The first argument $k=1$ uses the positive part directly.

For the ball estimate, let
$$
D=d_{k-1}+(2/q^k)\,r\cos\theta-(d_{k+1}/q^{2k})r^2.
$$
`green` floors the three coefficients in units of $1/S$. The angular upper cosine replaces $\cos\theta$ in the linear term, rounding the product upward. The scaled quadratic maximum is attained at an endpoint or an interior stationary point checked exactly. Each coefficient error costs at most one unit as $0\le r\le1$ and the upper cosine is at most $1+1/S$. The latter excess, if present, only increases the unrounded linear term. The added seven units cover all three errors and the final floor. The nonnegative multiplier $q^{2i}d_i d_{k-i}/d_k^2$ of $D$ in the squared radius rounds upward. The two coefficients expressing the center as $Ae+Bb$ round down, moving the center by at most $2/S$. Adding four units to the floored square root covers that displacement and the root rounding. `rmax` uses $|Ae+Bb|^2=A^2+2AB\,e\cdot b+B^2r^2$ rounded upward, then adds the enlarged radius. Lower projections round down and upper projections round up. Finally `value` floors $S^2$ times the triangle expression for unscaled supports, implemented by multiplying by $S^6$ with scaled supports. Adding one gives an upper bound.

### Angle cuts along longer paths

The functions `verify12` and `verify_cut12` use the same moment and barycentric tests. The following describes the geometry of their additional subdivisions. An angle specified by an integer index $u$ means the one given by `point(u)`, in particular $2\arctan(u/4096)$ for $0\le u\le4096$. All thresholds below are in these indices.

If a marked path has normals $a_i$, let $\theta_i$ be the polar angle of $a_i$ about its unit root. We can use $a_k$ instead of the usual depth-two anchor. Its depth-$m$ descendants including the anchor itself have the bound
$$
 |a_k|\, |w|\, T_{m-k+1}(\hat a_k\cdot\hat w).
$$
As a result, the `Third` class with length parameter $m-k+3$ works at any of the depths used below. The ancestral vertices are included separately in the residual bound. For $k=1$ the radius is at most $\cos\theta_1$. For $k\ge3$ it is at most $T_k(\cos\theta_k)$. At $k=2$ we continue to use the original cap parametrization.

Suppose also $\theta_{k-1}\le a$, with $a<\pi/2$. For $\theta_k>a$ we have $|a_k|\le\cos(\theta_k-a)$ by blocking. For $\theta_k\ge2a$ and $k\ge3$ we use the stronger
$$
 |a_k|\le \cos(a/(k-1))^{k-1}\cos(\theta_k-a).
$$
Indeed, writing $u=\theta_{k-1}\in[0,a]$, the angular decrease through the first $k-1$ steps gives the same expression with $u$ in place of $a$. On the interval where the last cosine is positive the logarithmic derivative is $-\tan(u/(k-1))+\tan(\theta_k-u)$, nonnegative since $\theta_k\ge k a/(k-1)$. No feasible configuration can have that cosine nonpositive. The routine `limit12` implements these bounds, using the stronger one only if the box is entirely in the indicated range. A negative projection upper bound leads to exclusion of positive radii. As usual, every angular tangency is evaluated by rational bounds.

#### Pair and path certificates

For ordinary pair tests with residual depth $e\ge0$, `PAIR12` uses the earlier descriptors. In the $e=4$ test the residual vertices must include at most one vertex of depth four, and at most two of depth at least three. Hence the top three upper estimates for residual labels can use depths $4,3,2$. In the split $6,4$ test, the first subtree starts at depth two and all its deeper labels must have one common depth-three ancestor. The two records divide at $\theta_2=768$. In the low-angle record the first anchor changes to that depth-three label, so its original first two ancestors are included in the free depth-two bound. Each pair of equal arm descriptors has the original ordering symmetry.

The keys in `GAP12` are $(m,k,M,t,u,L,e)$. The selected path anchor is at depth $k$, has angle at least $t$, and if $k\ge3$ its immediate predecessor has angle at most $u$. Within its subtree the maximum depth is $m$ with multiplicity code $M$. When $M=0$, it suffices that there be at most one vertex of depth $m$ and at most one of depth $m-1$. All others then use depth $m-2$ or less, so the top three estimates still work. The test aligns the meridian with the anchor and applies the specified direction or tilt in that frame. The ordinary remaining labels are covered by the list $L$, while a negative $e$ supplies an additional bound for deleted labels explained below.

Each group $(i,d,w,s)$ in $L$ bounds labels of depth at most $d$, with at most $s$ labels at depth $d$ if $s<3$. With $i=0$ it uses the usual free depth bound. Otherwise all these labels descend from the path vertex at depth $i$ with polar angle at most $w$. In any probe direction $v$ this ancestor's unit direction has dot product at most
$$
 f=\max_{0\le\theta\le w}\bigl(v_z\cos\theta+|v_\perp|\sin\theta\bigr)
$$
and its length is at most one. Thus the directional estimate can be reduced to $|v|T_{d-i+1}(f/|v|)$ if smaller. For $d=i$ this uses the nonnegative part. The same rules apply to positions assigned depth $d-1$. The top three bounds from all groups are sorted together. For the improvement step, all groups after the first allow arbitrary multiplicity, so an improvement from deleting one position can occur only if the first group has a single possible deepest vertex and its estimate strictly exceeds all the others. It is the same label on every affected ray.

In the depth-seven test of `common` take a path of depth seven. Write $X_i$ for the depth multiset of labels outside the subtree rooted at the path's $i$th vertex, counting its ancestors as outside. The test requires $\max X_4\le5$ and one of the following alternatives.

1. $\max X_2,\max X_3\le3$ with at most one three in $X_2$.
2. $\max X_3\le3$ with at most two threes in $X_3$. Depths six and seven have at most one label each in the whole tree.
3. $\max X_2\le2$, $\max X_3\le4$ with at most two fours in $X_3$. Depths six and seven have at most one label each in the whole tree.

Take $b=1088$ for the first two alternatives and $b=896$ for the third. First use the anchor at depth two if its angle is at least $b$. Otherwise use depth three if its angle is at least $768$. Otherwise use depth four. In the second step of alternative 1 every additional depth-three label outside the new subtree descends from the previous depth-two anchor and can use its angle bound. The same holds for depth-four labels in the second step of alternative 3. In the last step any outside depth-four or depth-five label comes from the depth-two or depth-three anchor. The three groups allow arbitrary depth three, depth four from the depth-two anchor at angle at most $1088$, and depth five from the depth-three anchor at angle at most $768$. These groups cover all the stated cases.

#### Bounds on deleted ancestors and their other children

As before, no vertex is actually removed from the convex body. Normalize the new root $c$ to unit length and use it as the axial direction. Write $E$ for the original root after rescaling. With two steps denote the intermediate label by $p$. In both cases the earlier polar angles are measured against $E$. If the angle between $E,c$ is bounded by $a$, then
$$
 |E|\le E_z\sec a,\qquad |E_\perp|\le E_z\tan a.
$$
Let $h$ be the maximum permitted depth below $c$. Other than the old ancestors we allow direct children of $E$, and in some two-step cases also direct children of $p$. These have depth at most two in the original tree, hence projection at most $|E| T_3(-1)=|E|/8$ in direction $-\hat E$. The old ancestors have nonpositive projection there by blocking. The projection of $-E/3$ is larger than the bound for these side labels, so
$$
 |E|\le 3T_{h+1}(-\cos a).
$$
Similarly in direction $-c$, any such side label with parent $b$ has projection at most $(|b|-b_z)/2$. Here $|b|\le|E|$, $E_z\ge\cos a$ since $|E|\ge1$, and $p_z>1$ when present. With one step $E_z>1$.

The code `facts12` uses the following angle and numerical bounds, with all displayed terminating decimals exact. A dash signifies no side labels.

| Steps | $h$ | angle cutoff $a$ | $\lvert E\rvert$ preliminary | $\sec a$ | $\tan a$ | side parents |
|---|---|---|---|---|---|---|
| 1 | 5 | 1088 | 1.66 | 1.153 | .580 | $E$ |
| 1 | 6 | 1472 | 1.94 | 1.297 | .826 | – |
| 1 | 6 | 1184 | 1.85 | 1.184 | .632 | $E$ |
| 2 | 4 | 768 | 1.34 | 1.073 | .390 | $E,p$ |
| 2 | 5 | 1088 | 1.66 | 1.153 | .580 | $E,p$ |

The preliminary bounds put every allowed side label's projection in direction $-c$ below $T_{h+1}(-1)$, or below the rational upper estimate for it. Thus the projection of every old ancestor on $c$ is at most three times that estimate. For $h=5$ and $6$ we get $1.27$ and $1.45$ respectively. For $h=4$ we only need the case of at most two labels at depth four. Side labels have projection below $1/4$ in direction $-c$. The three largest projections are consequently bounded by two depth-four estimates and a depth-three estimate. Their capped average is below $1/3$, impossible. The high-angle alternative for this case uses a depth-two anchor under depth limit six, with all other labels at most depth two.

For a probe $(z,x,y)$ set $g=\sqrt{x^2+y^2}$ and $r=\sqrt{z^2+g^2}$. The negative parameters in `suffixX` implement the following bounds.

* Parameter $-2$ concerns the deleted root $E$ after one step, with $h=6$. For the $6+4$ test the upper bound is $D=\max(z,1.45z)+1.20g$. The high-angle test at the original depth-one anchor has depth limit seven and at most depth one outside.
* Parameter $-6$ concerns the simple pair $6+3$ after one step with angle bound $1184$. Any other children of $E$ have projection on $-c$ bounded by $1.45(1.184-1)/2<1/4$. The three largest estimates are bounded by descendant depths $6,5,4$, so the capped barycentric test gives $E_z\le1.30$. Use $\max(0,\max(z,1.30z)+.83g)$ for $E$ and $1.30(1.184r+z+.632g)/2$ for its other children. The original high-angle depth-one test uses the unique highest two levels, of depths seven and six. In the new coordinates the long arm is tested at its second anchor for angles at least $640$, otherwise at its third anchor. In the latter case the old upper bound still applies to deleted labels, and the free group allows one depth-three label and any number of depth two outside the anchored subtree.

The classifier `common` checks the tree assumptions explicitly. For overlapping groups it suffices that every label can be assigned to a valid group. Every upper bound on extra labels can be repeated three times. Projections are rounded in units $1/S$ as before, and the transverse length $g$ is bounded above from the upper estimate for $r$ and the exact $z$.

### Low-angle regions of the two remaining arm pairs

The two remaining rooted trees of depth at most seven have two simple arms. The first two records of `verify_cut12` exclude $6+5$ whenever either second angle has index at most $672$. For $7+4$, `replay47` excludes the region where the short arm has second index at most $580$ and the long arm at least $944$. In all three tests the arm with small second angle uses a depth-three anchor, with the first two vertices included in the free depth-two group. The other arm uses an ordinary depth-two anchor. The second angle and radius bound are as in `limit12`.

It remains to explain `replay74`, which excludes $7+4$ whenever the long arm has second index at most $944$. In the long arm put $a=2\arctan(944/4096)$. Up to third angle index $1664$ apply the same test. For the higher range, the code verifies the endpoint is at least $3a/2$. It compares cosines by squaring the positive sides using
$$
 \cos(3a/2)=\frac{4096\cos a-944\sin a}{\sqrt{4096^2+944^2}} .
$$
Writing $\theta$ for the third angle, the derivative argument for `limit12` shows that the radius of the depth-three anchor has the form
$$
 \rho=t C\cos(\theta-a),\qquad C=(1+\cos a)/2,\qquad 0<t\le1 .
$$
An interval entirely at $\theta\ge a+\pi/2$ is impossible. Otherwise the radius index now bounds $t$, scaled by $2P$.

The `ReducedArm` bounds use this representation. For a positive lower estimate on the third normal's dot product, take the lower endpoint of $t$ and the lower horizontal contribution, then minimize the product of the two positive trigonometric factors at the angular endpoints. Both factors are log-concave wherever positive and the bound is omitted when positivity fails. For an upper estimate along a ray, write $f(\theta)$ for the dot product of the anchor's unit direction with the ray, $r$ for the upper ray length, and $(A,B)$ for the scaled tangent coefficients as before. Apart from positive constants the result must bound
$$
 \cos(\theta-a)\, (A r+B f(\theta)).
$$
One estimate multiplies separate upper bounds. For any positive integer $b$, another upper bound is
$$
 \frac{1}{4b}\left(A r+\max_\theta(B f(\theta)+b\cos(\theta-a))\right)^2.
$$
This follows by squaring the difference, and it is safe to replace a negative parenthesis by zero because the two factors on the feasible set are nonnegative. The maximizing linear trigonometric expression uses the same endpoint and derivative tests. In code $b$ is `beta`, chosen by dividing the upper bound for the second factor by the upper bound for the first. The choice need only be positive. The other arm, projections, sector sums and improvements are unchanged.

### Additional depth-eight certificates

The numbering of angles, the free bounds and the residual group conventions are as in the earlier angle cuts. The tests are in `verify8`. Here `covered8` includes the cases of `paired8`, which also require the separate central dual verification.

#### One first child

Suppose the unique first child is $c$. Consider the following two cases.

1. The tree at $c$ is a pair of simple paths of lengths seven and three. The extension to the additional shapes is detailed in the record map and the height-eight conditions above.
2. There is a path at $c$ of length seven for which all labels outside the subtree through path position $i$ have depth at most $i$ relative to $c$, for $i=2,3,4$.

Take respectively the first-angle cutoffs $1490,1600$. The first two records in `PATH8` exclude the high alternatives, including all descendants of $c$ and allowing depth one outside. In the low alternatives normalize $c$ to unit length as before. The deleted root $E$ has $E_z>1$. In case 1 the capped barycentric test looking down the axis bounds $E_z$ by
$$
 \frac35(2T_8(-1)+2T_7(-1)+T_6(-1))\le 1.48.
$$
In case 2 use $3T_8(-1)\le1.60$. Multiplying by the corresponding tangent bound gives $|E_\perp|\le 1.25,1.50$, respectively. The checks are in `facts8`, and `Gap8` adds three copies of the resulting upper projection bound for $E$, clipped below by zero, to the residual list.

In the new frame, test the long path's second angle against $1110,1200$ respectively. Use this anchor above the threshold. Otherwise use depth three if the third angle has index at least $768$, else depth four. In case 1 the depths outside the anchor subtree are at most three, with only one possible three except in the depth-four test. In case 2 any outside label of depth three in the second test or four in the third test comes from the preceding anchor with its indicated angle bound. Other outside labels have depth at most two or three respectively. These are the records with last parameters $-7$ and $-8$.

#### Two marked paths

There are simple arms of lengths eight and three, either disjoint away from the root, or sharing their first vertex and accompanied by one more direct child of the root. The classification requires twelve labels, depth eight, two labels at depth three, and two separate simple subtrees rooted at depth two, with all other labels of depth at most one. A shared first parent can be counted twice. The additional child is bounded by a free depth-one estimate.

When the short second angle has index at most $700$, test the long path at depth two if its second angle has index at least $1336$, else depth three if the third angle reaches $1120$, else depth four if the fourth reaches $768$, and depth five otherwise. In the first three tests the short terminal uses the residual group $(2,3,700,1)$ based on the **short** second angle, with free depth two for other short labels. For depth four the long third vertex is covered by $(2,3,1336,3)$ based on the **long** second angle. For depth five all outside labels of depth at most three are free, and the long fourth vertex descends from its third vertex with angle at most $1120$.

Now take the short second index at least $700$. If the long second index is at least $1610$, use `check11` with parameters $(3,8,0,0,1,0)$, ignoring any constraint that the two first parents coincide. The only region omitted by `zone8` satisfies the following inequalities in angle indices. The half-azimuth parameter is $q\le864$, the short and long second angles are $a\in[700,3584]$ and $u\in[1610,3584]$, their respective cap angles $d,v$ are at most $1408$, $a+d\le4320$, and $u+v\le4224$. In addition $u\ge1740$ for $q>500$, and $u+v\le4140$ for $q\ge640$. This omission requires the central dual test. Here and in the next test a non-midpoint subdivision carries its pivot as two little-endian bytes, with the strict interior check in `replay8`.

For the remaining long second indices at most $1610$, use the long third anchor when its index reaches $1088$. Below that, switch to depth four at fourth index at least $768$, or to depth five otherwise. The depth-four test permits one free depth-three label (the short terminal), with the long third vertex covered by $(2,3,1610,3)$. The depth-five test reuses the previous depth-five certificate because $1088\le1120$.

#### The long third anchor

Let $a$ be the actual angle with index $1610$, $e$ the unit root, $p$ the long second label, and $b(t)=e\cos t+u\sin t$ with $u$ the unit horizontal direction of the third label. Its angle is $t$ and its radius is $\rho$. Put $C=(1+\cos a)/2$. Maximizing over the second angle $s\le a$ gives the support function for $p$ in unit directions of polar angle $t$,
$$
 F(t)=\max_{0\le s\le a}\cos^2(s/2)[\cos(t-s)]_+
 =
 \begin{cases}
 \cos^3(t/3),&t\le3a/2,\\
 C[\cos(t-a)]_+,&t\ge3a/2.
 \end{cases}
$$
The maximum follows by the logarithmic derivative argument for the earlier angle cut. Blocking gives $p\cdot b(t)\ge\rho$, so write $\rho=\lambda F(t)$ with $0<\lambda\le1$. The long radius variable in this branch indexes $2P\lambda$. Boxes past $a+\pi/2$ are impossible. The test `outer8` compares against $3a/2$ by squaring the cosine formula, using its checked positive numerator. For $t<3a/2$ the lower cosine in `size8` is verified by $4x^3-3x\le\cos t$ on the increasing branch $x\ge1/2$. Upper cosine-cube bounds use the earlier tangents.

On its positive interval $F$ is decreasing and log-concave. The two formulas have equal logarithmic derivatives at the junction. For lower third-label projections the endpoint rule therefore applies as in the earlier reduced-arm test, with zero used only where the lower bound is omitted. For upper descendant projections use the same product and squared-sum bounds with $F$ in place of the former cosine factor. Use the exact linear trigonometric expression for $F$ if the whole interval starts at or beyond $3a/2$, restricted to feasible angles. Otherwise bound $F$ by a tangent for $T_3(\cos t)$ on the entire interval. The three highest descendant estimates correspond to $T_6,T_5,T_4$.

Two more bounds on $p$ enter `Anchor8`. First, $|p|\le1$ and $p\cdot b(t)\ge D$, where $D$ is a nonnegative lower bound on $\rho$. For a direction $w$ of length $r$ and $h=w\cdot b(t)$, the support of this spherical cap is $r$ if $h\ge Dr$, otherwise
$$
 Dh+\sqrt{(r^2-h^2)(1-D^2)}.
$$
This follows by maximizing the component along $b(t)$ and the orthogonal component in the unit ball. It is nondecreasing in $r,h$ on the valid domain. Negating the probe also gives a lower bound.

Second, let $t_0$ be the angle at the left box endpoint. Only for $t_0>a$ use the additional restriction
$$
 p\cdot b(t_0)\ \ge\ \lambda C\cos(t_0-a).
$$
Indeed $p\cdot b(t)\ge\lambda C\cos(t-a)$, and
$$
 (p\cdot b(t_0))\cos(t-a)-(p\cdot b(t))\cos(t_0-a)
 =\sin(t-t_0)\big((p\cdot e)\sin a-(p\cdot u)\cos a\big)\ge0
$$
by the polar angle restriction on $p$. The needed cosines are positive. For any $g\ge0$ and lower bound $L$ on the right side,
$$
 p\cdot w\le |w+g b(t_0)| F(\angle(e,w+g b(t_0)))-gL,
$$
with zero substituted for the first term at the zero vector. The function `cap8` takes several nonnegative multipliers in each selected direction. It rounds the axial and transverse components of the shifted vector upwards, which is valid because all candidate second labels have nonnegative axial coordinate and the support maximum aligns their horizontal part. It also rounds the resulting length $U$ upwards at fixed axial coordinate $Z$, thus increasing the transverse length to $\sqrt{U^2-Z^2}$. The same rule at $-w$ supplies lower bounds. The long first vertex, along with any extra first-level label, uses the ordinary free depth-one bound.

## A separable test for two long arms

This test applies to $(p,11-p)$ with $p=3,4,5$, where the lengths count non-root labels. For $p=3$ it also permits the two depth-one labels to coincide and an extra arbitrary depth-one label. Upper estimates may count a common label twice. For $p=4,5$ the test applies after the low-angle tests above. The function `covereddual` accepts only two simple arms meeting at the root, of the two stated lengths, for these last two cases.

The remaining parts of parameter space are split into outer and central regions. The outer proofs in `fringe` for $p=4,5$ use the previous geometric tests with the same bisection format. In addition a byte $160+i$ gives an interior integer split of coordinate $i$ read in little-endian order from the next two bytes. The initial lower angle indices of the short and long arms, respectively, are $(580,944)$ for $p=4$ and $(672,672)$ for $p=5$. `zone` lists all the restrictions for bypassing an outer test. The outer tests for $p=3$ are specified separately. What follows proves that the central regions can all be discarded.

### Splitting the loss in the negative integral

Write $s=+1$ for the short arm and $s=-1$ for the long one. The coordinates of the unit depth-two direction are $(\cos\theta,s\sin\theta\cos q,\sin\theta\sin q)$. On the plane $y=dz$ take height $H=z+\tau x$. The parameter $\tau$ is the first component of `BASIS` divided by $Q=10^7$. We have $|\tau|<1/4$, $0\le d\le1$. For each interval of $q$ both arms use the same plane and height. The choice of $d$ is a rational number of denominator $Q$.

Use $h=\max_i a_i\cdot w$ as support. In coordinates $(H,x)$ write $P_\pm=\int_{\mathbb R} h(\pm1,x)^{-4}\,dx$. These are four times the respective squared-height integrals, so $P_-\le8P_+$. Split $P_+$ into halves $P_{+,i}$, one for each arm $i=0,1$, on $s x\ge0$.

On the negative side use $w(u,x)=(-u-\tau x,x,d(-u-\tau x))$, $u\ge0$. For any positive homogeneous function $B$ on this half-plane, positive off zero, let $I_B=\int B(1,x)^{-4}\,dx$. We choose a convex piecewise-linear $B$ dominating the root. Independently for each arm pick another convex piecewise-linear $C_i\ge B$. For each linear form $\ell=a_j\cdot w$ belonging to arm $i$, put
$$
R_{ij}=\int_{\ell(1,x)>C_i(1,x)}(C_i(1,x)^{-4}-\ell(1,x)^{-4})\,dx.
$$
For $p=3$ include the optional extra first label in the longer arm. The extra child at thirteen labels for $p=4,5$ is covered directly by $C_0$ as established above. Pointwise the inverse fourth power of the maximum of $C_i$ and its arm's forms is at least $C_i^{-4}$ less the sum of these losses, and at most $B^{-4}$. The minimum of the two inverse powers is at least their sum minus $B^{-4}$. It is also a lower bound for the true inverse fourth power because these maxima include a bound for the root. Hence
$$
0\le8P_+-P_-\le I_B+\sum_{i=0}^1
\left(8P_{+,i}-I_{C_i}+\sum_j R_{ij}\right).
$$
The right side can be bounded separately in the two pairs $(\theta,\delta)$ for a common interval of $q$. Each $C_i$ may depend on the box for that arm.

### Choosing polygons and integrating a linear estimate

The pairs in `BASIS` divided by $Q$ give freely chosen row forms in $(u,x)$. Define $B$ as the maximum of the forms $\pm 0.35 x$, the average of the two final row forms and $0.84$ times each average of consecutive forms on the same arm. For $C_i$ replace $0.84$ for that arm by $W/100\ge0.84$. This cannot decrease a positive maximum. The opposite horizontal forms already dominate $-u-\tau x$. The code computes the successive vertices of the unit polygon on $u\ge0$ by the upper envelope of lines of sorted slopes, checks the supports at each vertex, checks positive determinants and divides each edge into $n$ segments. Positivity follows also from the horizontal forms for $x\ne0$ and the final average for $u>0,x=0$.

For a positive piecewise-linear gauge $C$, write successive boundary knots as $V_j=(a,x),V_{j+1}=(b,y)$ with $C=1$, $D=ay-bx>0$. Along the segment $V(t)=(u(t),x(t))=(1-t)V_j+tV_{j+1}$ the derivative of $x(t)/u(t)$ is $D/u(t)^2$. Therefore the measure $C(1,x/u)^{-4}\,d(x/u)$ is $Du(t)^2\,dt$. The integral of a linear interpolant with respect to it uses endpoint weights
$$
D(3a^2+2ab+b^2)/12,\qquad D(a^2+2ab+3b^2)/12.
$$
This covers unbounded end intervals by limits. We use the weights first to integrate $C_i^{-4}$.

The strict activity set of $\ell$ is an interval of slopes, since $C_i$ is convex. If nonempty it contains a knot by linearity on each segment. Suppose the first and last active knots are $V_l,V_r$. Every segment between them is active. On this whole range choose a positive piecewise-linear homogeneous $T$, with positive value $t_j$ at each knot. The code takes the maximum of one and a scaled reference form there. Convexity of the inverse fourth power yields
$$
 C_i^{-4}-\ell^{-4}\le C_i^{-4}-5T^{-4}+4\ell T^{-5}.
$$
The last two terms integrate via the same weights on $V_j/t_j$ using the linear interpolant of $-5+4\ell(V_j/t_j)$. For either neighboring segment with a single active endpoint use the tangent at $C_i$. On $C_i=1$ this bounds the loss by $4(\ell-1)_+$, itself bounded by its linear endpoint interpolant. At most one endpoint contributes on each such segment. This handles the case $l=r$ too.

Thus for every possible pair $l\le r$ we obtain an affine upper estimate
$$
 a_j\cdot w(U,X)+C_0
$$
using sums of weights and weighted coordinates. In `factors` partial sums give these coefficients by adding `before[l]` and `after[r]`. The former subtracts the prefix before $l$ and includes the left edge allowance. The latter adds the prefix before $r$ and the right edge allowance. We maximize also against zero for an empty activity interval. The filter `active` retains all possible active knots using the single-label bounds from the chain argument, with $\cos\theta+\cos\delta$ and the directional projection bounded independently.

### Bounding all four corners together

For such an estimate write $(z,x,y)=w(U,X)$, and bound its length by $R$. The first label has projection at most $(z+R)/2$. For a label at depth $k+1$, $k\ge1$, set
$$
Y=\max_q(s x\cos q+y\sin q),\quad f=z\cos\theta+Y\sin\theta.
$$
Use a fixed upper tangent $A+B t$ to $T_k$ for $k\ge2$, or $(A,B)=(0,1)$ for $k=1$, with positive part taken if necessary. We may bound its projection by the positive part of
$$
 F(\theta,\delta)=\tfrac12(\cos\theta+\cos\delta)(A R+B f).
$$
Write $M=\max(0,\max f)$, $N=\max(0,\max f')$ across this $\theta$ interval, $H_0=A R+B M$ and $E=H_0+2B(M+N)$. In our central boxes both angles are between zero and $\pi/2$. Direct differentiation gives $F_{\theta\theta}\ge-E/2$ and $F_{\delta\delta}\ge-H_0/2$.

On an interval of width $b$, a function with second derivative at least $-K$ is bounded above by its linear interpolant plus $K b^2/8$, by adding a quadratic to make it convex. Applying this twice gives an upper bound by the bilinear interpolant of the corners plus
$$
\frac{E(h-l)^2+H_0(v-u)^2}{4P^2}
$$
for angle index intervals $[l,h]$ and $[u,v]$. Indeed each angle width is at most $2/P$ times the index width. Taking positive parts at corners is safe. Maxima of estimates are bounded by the same interpolation of corner maxima, with errors included. The code `charges` adds those estimates across all labels and subtracts $I_{C_i}$ at each corner.

### Positive sectors and interpolation

For one arm use rays in $(H,|x|)$ order from $(1,0)$ to the horizontal endpoint $(0,Q^2)$. The program checks orientation and nonnegative coordinates. In each sector fix one support form among root, parent, anchor. A positive lower estimate is needed on both endpoints of that sector. For a ray $(z,sx,y)$ with $x\ge0$, $y=dz$, use
$$
 f=z\cos\theta+\min_q(x\cos q+y\sin q)\sin\theta,\qquad
 g=f\cos\delta-\sqrt{R^2-f^2}\sin\delta .
$$
Here $R$ bounds the length. For the parent require $f>0$, $g\ge0$ at all four corners and use $(z+g)/2$. Indeed these conditions imply $f\ge R\sin\delta$ throughout by the endpoint minimum for a positive sinusoid. The cap bound then applies. The function $g$ is separately concave there. We have $g_{\delta\delta}=-g$ and $g_{\theta\theta}\le-g$ since $f^2+(f')^2\le R^2$. At a zero radicand the possible cusp has downward derivative jump. The code checks that the rounded coefficients respect this norm condition. For the anchor the positive lower estimate $(\cos\theta+\cos\delta) f/2$ is separately log-concave as before. A positive parent lower estimate, being separately concave, is also separately log-concave.

For successive rays of determinant $D$, heights $a,b$ and lower values $U,V$, the contribution to $P_+$ is at most
$$
 D\frac{(a V)^2+a V b U+(b U)^2}{3(UV)^3}.
$$
This is a sum of inverse monomials in positive separately log-concave functions, hence separately convex. It is therefore bounded above by the bilinear interpolation of its four corners, with the same interpolation weights as for the negative losses. The bilinear weights use the angles themselves. The index differences enter only to bound the angle widths. Thus for a fixed list of sectors we only need the maximum of four **combined** corner scores. We can then take the smallest such maximum for the different lists. Trigonometric floating estimates only propose these rational rays or the plane. The signs, order and support estimates are recomputed with integers.

### Integer scales and coverage

The coefficient unit is $1/L$ with $L=10^8$. Each of the two triples in `factors` is floored componentwise in these units and given five extra units in the constant. Indeed a unit error in $U$ changes the projection by at most $1+|d|\le2$ and one in $X$ by at most $1+|\tau|(1+|d|)<2$, since all normals have length at most one. `lift` floors the resulting axial and third coordinates and adds three units to the combined constant. For the knot filter nine units more than cover the analogous coordinate errors. The trigonometric extrema round outward. The correction for interpolation and the scaled product at the corners each round down with a total allowance of two units. The negative integral is subtracted after flooring, the common $I_B$ is rounded up, and the positive integrals round up.

`qcuts` lists adjacent closed intervals covering the full central azimuth range. `rectcap` clips boxes only by the central restrictions, using lower endpoints in the tests on sums of indices. Subdividing $[0,4096]\times[0,2048]$ therefore covers every required pair. Bytes 0 and 1 specify midpoint subdivisions and other bytes specify $W,n$. The endpoints belong to both neighboring intervals. In particular the interval ending at 500 includes the lower long-arm cutoff of 1610 for the entire slice at 500. The interval starting at 500 can use 1740. The same reasoning applies at 600 and 640. The main verifier calls `verify8` for the outer tests on $3+8$ and `checkdual` for all three central regions. Each leaf must yield a valid estimate, every byte must be read, and for each azimuth interval `jointcheck` requires the common integral plus the two upper scores to be strictly negative. This contradicts the section inequality.

## Completing the path checks

Function `verify_paths12` enumerates all rooted trees on twelve labels using the recursion above. Every remaining tree must be covered by the earlier tests or by a complete path check. The path check takes all trees of height at least nine and 54 additional trees of height eight. Zero-based tree indices only choose which tests to use. They do not certify any case. The argument through `tailcap`, including the mark and the ball enclosures, applies unchanged except for the extra choices below.

### Angular thresholds and branches

Mode 0 uses the first root-coordinate crossing. In modes 1 and 2, keep the bound $z_1\ge1/9$ and from depth two use the first $k$ with $\hat a_k\cdot e\le c_k$. This exists since the mark has negative root coordinate and the list either reaches its depth or ends in 1. Choices may depend on the particular mark, since every possible mark is examined. For $2\le i<k$ this gives $z_i\ge c_i |a_i|\ge c_i r$ with $r=|b|$. Function `set_angles` uses the lower box endpoint of $r$ rounded down to eighths and puts no further root-coordinate restriction on $b$. It checks the angle of $b$ directly. In mode 2, `earlier` may also reject a crossing if a previous angular threshold precludes the mark. Indeed at each $2\le i<k$ there must be some $t\in[c_i,1]$ with
$$
3T_i(t)T_{d-i+1}(-t)\ge1.
$$
Here $d$ is the marked depth. Bound each factor at its maximizing endpoint in successive closed subintervals of width at most $1/128$. If $c_i=1$, a later first crossing is already impossible.

For some tags with $0<i<k$ and $j>0$, `Sharp` bins $|a_i|$ into intervals $[v,t]$ of length at most $1/32$, or $1/128$ for a finer test. It intersects with known radius bounds. In such a bin the previous coordinate lower bounds can be strengthened to
$$
z_i\ge v(iv-i+1),\qquad z_i\ge c_i v\quad\text{for an earlier angular threshold.}
$$
The first follows from $|a_i|\le T_i(z_i/|a_i|)\le(i-1+z_i/|a_i|)/i$. The right-hand side of the bound for $z_i$ increases wherever positive, and $z_i\ge0$. For $i=1$ this is simply the first blocker inequality.

Write $a_i=(z_i,x_i,\ldots)$ and $h=k-i$. For any valid tangent $T_h(s)\le A+D s$ with $D>0$, $A\ge0$, the path to $b$ gives
$$
a_i\cdot\hat b\ge (r-A t)/D.
$$
Use this and the tangent at 1 to bound $x_i\sin\theta$ below by subtracting an upper bound on $z_i\cos\theta$. Divide by an upper sine for a positive numerator, or a positive lower sine for a negative one. A zero numerator is used only if the sine lower bound is positive. Also use $|x_i|\le\sqrt{t^2-(z_i^{\rm low})^2}$. These intersections give a box for $(z_i,x_i)$ and an upper norm $t$. Apply the $j$-edge projection bound in each nonempty bin and take the maximum. As before the bounds apply even to shorter descendant paths.

### Additional witnesses for the positive side

Write $a_0=e$, $a_k=b$ and $z_b=e\cdot b$. In `lengths` each integer row specifies nonnegative weights $\mu_1,\ldots,\mu_k$, $\nu_1,\ldots,\nu_{k-1}$, and weights $\lambda_1,\ldots,\lambda_{k-1}$ normalized to sum to one. They were selected by numerical optimization. The verifier checks what is needed by exact rational arithmetic. With $p_i$ the known coordinate lower bounds, the following combination is nonnegative.
$$
\sum_{i=1}^k\mu_i(a_{i-1}\cdot a_i-|a_i|^2)+\sum_{i=1}^{k-1}\nu_i(z_i-p_i).
$$
Its negative quadratic part on the interior variables uses the tridiagonal matrix $T$ with diagonal $\mu_i$ and neighboring entries $-\mu_{i+1}/2$. Exact elimination checks positive pivots and computes $U=T^{-1}$. Put $A=\nu+\mu_1 e_1$, $B=\mu_k e_{k-1}$, using coordinate vectors in $\mathbb R^{k-1}$. The linear term is given by $A e+B b$. Completing the square and applying Cauchy–Schwarz in the $T$ form gives a ball for the fixed witness $y=\sum_i\lambda_i a_i\in K$.
$$
|y-\alpha e-\beta b|^2\le C+D z_b+E r^2,
$$
where
$$
\begin{aligned}
\alpha&=\lambda^T UA/2, &\beta&=\lambda^T UB/2, & V&=\lambda^T U\lambda,\\
C&=V(A^T UA/4-\nu^T p), &D&=V A^T UB/2,& E&=V(B^T UB/4-\mu_k).
\end{aligned}
$$
For $w=(z,x,0)$, bound $w\cdot y$ below by the center projection minus $|w|$ times the radius. The opposite witness $-y/3\in K$ is also available.

Here is the rounding used by `Extended`. Floor the five coefficients $\alpha,\beta,C,D,E$ to units $1/g$, $g=10^{10}$. Increasing the floored $C$ by $4/g$ covers all three errors in the squared radius since $|z_b|,r^2\le1$. For any $\xi>0$ use $\sqrt L\le (L+\xi^2)/(2\xi)$ for this enlarged squared radius $L$. The code chooses $\xi=\mathtt{rho}/g$ near the middle of the box. The resulting affine expression in $1,z_b,r^2$ has its three coefficients floored to $1/g$, then its constant term increased by $8/g$. This covers those three errors and both center errors, which together cost at most $5|w|/g$ in the projection. The resulting nonnegative upper radius can be multiplied by the rounded-up norm. The remaining expression is a constant plus $r$ times a linear form in cosine and sine, plus a multiple of $r^2$. Take the angular lower bound and the quadratic minimum over the closed radial interval, including an interior minimum when present, rounding downward.

Each entry of the positive support list corresponds to the same witness across all probe rays in a box. Function `above` tightens the outer triangle of a sector by using several such witnesses. Represent a witness by its two endpoint lower bounds $(a,b)$. On the ray with endpoint coefficients $(L,R)\ge0$ the linear lower bound is $La+Rb$. The code sorts by decreasing first bound, drops dominated points, and uses the upper convex hull. Consecutive pairs $(a,b),(c,d)$ with $a>c$ and $d>b$ give a common lower bound $ad-bc$ on the intermediate ray $(d-b,a-c)$. The hull turn check orders these intermediate rays by increasing ratio $R/L$. On each subinterval one witness supplies both endpoints, so the same outer triangle estimate applies. Multiply the triangle expression by the determinant of its two ray coefficient pairs. Nonpositive required bounds cause this test to be skipped.

### Two exposed labels on the negative side

Select two distinct labels, usually the two deepest, or one deep label and one on a side branch. Even identical tags are removed with multiplicity. On successive negative fan rays, write $X_i,Y_i$ for upper bounds on their projections and $E_i$ for the upper bound for all remaining labels, using `shorten` only on the latter. All these bounds are scaled by $S$. Put $H_i=\max(X_i,Y_i,E_i)$ and let $a_i$ now denote the true scaled support on that ray, so $0<a_i\le H_i$.

Let $F(a)$ sum the inner triangle expressions over the negative fan, multiplied by $S^6$ when using scaled supports. Every term is a nonnegative sum of monomials $a_i^{-p}a_{i+1}^{-q}$ with $p+q=4$. They are convex since their logarithms are convex. Thus $F$ is convex and homogeneous of degree $-4$. Let $V$ sum the floors of the terms at $H$. Sum separately the floored contributions to $s_i=S(-\partial_i F(H))$, so these integer estimates are nonnegative and rounded down.

To lower bound $\sum_i s_i(H_i-a_i)$, maximize an upper estimate of $\sum_i s_i a_i$. Break support ties by fixed label order. Each label wins at most one interval of successive rays. Indeed, its comparisons are linear inequalities, weak or strict according to tie priority, and intermediate rays are positive combinations of the two extremes. The opposite endpoint rays cannot both be won by one label because both supports are positive.

Start with $\sum_i s_i E_i$. On a possible winning interval $[l,j]$ of the first selected label, combine its weighted probe directions into one vector. Before the common linear map of the fan, the probes have coordinates $q_i=(n-|i|,i)$, $-n\le i\le n$. The sum $\sum_{i=l}^j s_i q_i$ can be written as $(A q_u+B q_{u+1})/n$ for adjacent rays, by determinants since $\det(q_u,q_{u+1})=n$. The code checks $A,B\ge0$. The single winning label is fixed throughout that interval, so an upper bound on its gain over the baseline is
$$
\left\lceil (A X_u+B X_{u+1})/n\right\rceil-\sum_{i=l}^j s_i E_i .
$$
Use $Y$ for the other label. Trim either end of a winning interval whenever its derivative weight is zero or that label’s upper projection there is no greater than $E_i$. On the trimmed rays the baseline already bounds the contribution. This justifies checking only the remaining candidate endpoints, with a possibly empty interval. The arrays in `pair` record the best single interval of either type in each prefix, allowing none. For each possible last interval, add the best interval of the other type ending strictly earlier. Taking the greatest of these and zero bounds the total gain, say by $G$. In particular,
$$
W=\min\left(\left\lfloor 3V/5\right\rfloor,\left\lfloor\max(0,\sum_i s_i(H_i-E_i)-G)/S\right\rfloor\right)
\le \nabla F(H)\cdot(a-H).
$$

The test may finish immediately when $V$ already exceeds eight times the positive upper sum. Otherwise, if $V>0$, set $t=1-W/(4V)\ge17/20$. The supporting plane at $tH$ and homogeneity give
$$
F(a)\ge t^{-5}((5t-4)F(H)+\nabla F(H)\cdot(a-H))
\ge V t^{-4}.
$$
Function `pair_bound` floors this lower bound and compares it with eight times the upper positive sum.

The last numerical record begins with the witness rows for each $k$ from two to seven. A one-byte count precedes each group of rows, which consist of $3k-2$ unsigned little-endian 16-bit entries each. The next byte counts the distinct 16-bit instructions, followed by that many instructions in the same byte order. The remaining bytes index the instructions in preorder. The two low bits choose the enclosure. The next thirteen bits select tests. Bit 15 enables the additional weighted witnesses for the current depth. A zero enclosure instruction simply subdivides the full surviving list. Every child is visited unless its cases have been excluded. All exclusions are recomputed. A missing instruction, extra instruction, uncovered short tree or unresolved case fails the check.

## Credits accompanying the original derivation (Gavin Lewis, PR #273321)

Gavin Lewis, with OpenAI Codex and GPT-6.3 Astra. The program and exposition were prepared with AI assistance. The lower verification uses new section and path calculations. The rooted tree setup and capped facet estimates follow the [earlier nine-face exclusion in #224970](https://github.com/lefttosolve2/open-math-agents/pull/224970). The two five-face types were already ruled out in [the certificate in #218199](https://github.com/lefttosolve2/open-math-agents/pull/218199). Earlier partial bounds also appear in [PR 222294](https://github.com/lefttosolve2/open-math-agents/pull/222294) and [PR 261116](https://github.com/lefttosolve2/open-math-agents/pull/261116). We also consulted the earlier construction and search notes on the [problem page](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron), [Reshetov’s construction](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces), and the literature on [Grünbaum’s inequality for sections](https://arxiv.org/abs/1711.00998). The verification of the 14-face upper bound uses the published example. The open question is whether the number of faces can be reduced.
