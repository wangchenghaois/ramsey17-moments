# Why three quadratic factors?

See also the [fully formalized direct proof](lean/parity/README.en.md). The argument below uses the separate diagram approach.

**汪成浩 (Wang Chenghao)** · [中文证明](proof.md) · [Prior work and scope](literature.md)

Let $A,B$ be the two explicitly labelled three-colourings of $K_{16}$ below. Add one vertex. Colour its incident edges independently with the same law $p=(r,g,b)$, where $r+g+b=1$. Let $N$ count the new monochromatic triangles and write $\Delta_k=E_B N^k-E_A N^k$. A four-set is special if every vertex sees all three colours inside it. Write $h=H_A-H_B$ for the difference in counts of special sets.

**Claim.** $H_A=20$, $H_B=4$, and

$$
\Delta_1=\cdots=\Delta_5=0,\qquad
\Delta_6=720h(rgb)^2 Q_rQ_gQ_b,\qquad Q_r=(1-2r)^2+2gb,
$$

where the other factors are cyclic. Thus the sixth difference is positive in the open probability simplex and zero on its boundary.

## 1. Construction and local parameters

Use the rows below as groups, with columns indexed by $00,01,10,11$ in that order. The entries refer to the [edge list](experiment/input/edges.csv).

|Group|00|01|10|11|
|---|---|---|---|---|
|0|0|2|5|7|
|1|1|3|4|6|
|2|8|10|13|15|
|3|9|11|12|14|

Within a group, bitwise differences $01,10,11$ have colours $R,B,G$, respectively. For a coordinate $(u,v)$ put $\chi_R=u,\chi_B=v,\chi_G=u+v$ over the binary field. Across groups, use the XOR of the endpoint bits for the missing colour. For $A$ the rule is

|Group pair|Missing|XOR 0|XOR 1|
|---|---|---|---|
|01, 23|B|R|G|
|02, 13|G|R|B|
|03, 12|R|B|G|

For $B$ interchange the two outputs only on 03. A triangle inside one group is rainbow. Three distinct groups have three different missing colours. With two points in one group, their edge has the missing colour or the two cross edges differ. This excludes monochromatic triangles.

Each colour has degree $1+2+2=5$. For colour $i$, any distinct nonadjacent pair in the colour graph has two common neighbours. Within one group, both lie across the pair of groups missing the colour of the pair. Across groups missing $i$, one lies in each remaining group since two different bit conditions are independent. Across groups allowing $i$, the internal $i$-neighbour of each endpoint flips the bit used between the groups, giving the two common neighbours. Each remaining group lacks one required connection.

Thus the adjacency matrices satisfy $M_i^2=3I-2M_i+2J$ with $J$ all ones. On the orthogonal complement of the constant vector, $(I-M_i)/4$ are orthogonal projections summing to $I$. Their ranges are mutually orthogonal by applying the sum to a vector in one range and taking its inner product with that vector. Hence the $M_i$ commute. The union of any two colours has six common neighbours for each distinct pair, by complementing the third colour ($14-4-4$ or $14-5-5+2$). Subtract same-colour paths and divide by two. For endpoints of colour $t$, the count with successive colours $i,j$ is 0 if $i=j=t$, 1 if all three differ, and 2 otherwise. Coincident endpoints give 5 if $i=j$ and zero otherwise.

Each group is special. A pair within a group and a third outside force repeated colours at some vertex, so all remaining special sets use one point per group. Opposite edges must match, and assigning their three colours is a derangement of the missing colours. There are two choices. For either choice the six required XOR values sum to zero modulo two for $A$ and to one for $B$. The latter is impossible since the three bits at each vertex sum to zero. In $A$, choose one endpoint bit on each edge of the group triangle 012. These three free bits fix the other ends, then the remaining bits at 0, 1, 2 and finally those at 3. The last parity equation follows from the global sum. Hence $H_A=4+2\cdot 2^3$ and $H_B=4$.

## 2. Reduction to four vertices

For graphs with edge weights depending only on equality or the three endpoint colours, sum the product of weights over all vertex maps to the base. Evaluate loops at equality and multiply parallel weights pointwise. Remove an isolated vertex with factor 16, and sum a leaf using degrees $1,5,5,5$. At a degree-two vertex replace its incident weights $f,g$ by a weight on its neighbours equal to $\sum_{ij}p^t_{ij} f(i)g(j)$ at relation $t$, using the two-step counts above (an equality step is substitution). The neighbours may have equal images. These rules agree for the two bases. A nonempty simple graph of minimum degree three needs at least six edges, with equality only for $K_4$. Thus all sums with at most five edges agree. Inclusion-exclusion on collisions gives the injective version since identifying vertices never increases the edge count.

Let $L_{v,i}$ indicate label $i$ at vertex $v$. Each old edge of colour $i$ contributes $L_{u,i}L_{v,i}$. Expand the $k$th power with oriented edges, allowing repetitions, and divide by $2^k$. For each list of colours $a$ and partition $\pi$ of the endpoint slots form a graph $F_{\pi,a}$ on the blocks with one edge per position. The moment-cumulant identity gives

$$
E_G N^k=2^{-k}\sum_{a,\pi}\operatorname{hom}(F_{\pi,a},G)
\prod_{J\in\pi}\kappa(L_{a(\ell)}:\ell\in J).
$$

Indeed, expanding the exponential of the log moment generating function gives the partition formula by taking the square-free coefficient in separate slot variables. Independence kills a block spanning different vertices. Distinct blocks can still map to the same vertex. The remaining single-label cumulants are identical at every vertex. Loops and conflicting parallel requirements vanish, and matching repeats merge.

Only $K_4$ can survive subtraction through order six. Fix an actual four-set. Its six edges occur in $6!$ orders, the orientations cancel $2^{-6}$, and the blocks are uniquely determined by their four distinct images. There is no further vertex-order factor. Put $s=r+g+b$ and homogenize the third cumulant to

$$
T(i,j,k)=s^2[ i=j=k ]p_i-s([i=j]p_i p_k+[i=k]p_i p_j+[j=k]p_j p_i)+2p_i p_j p_k.
$$

At $s=1$ this is the expectation of the product of three centred indicators for one label. Let $d(w)$ count ordered injective quadruples in $B$ minus those in $A$ with colour word $w$ on $01,02,03,12,13,23$. Then

$$
D=\frac1{24}\sum_w d(w)\prod_v T_v(w),\qquad \Delta_6=6!D\quad(s=1).
$$

Here $T_v$ uses the incident colours. The factor 24 converts ordered quadruples to sets. $D$ is homogeneous of degree twelve.

## 3. The signed pattern tensor

Each one-edge marginal sum of $d$ is zero by the five-edge injective result. Eliminate blue by replacing it with minus the sum of red and green. In a legal two-colour word every red degree is one or two, so the red graph is a matching, a path or a cycle. Call their differences $m,t,c$. The forbidden words RRG BBB and GGR BBB give $2t+c=2t+m=0$. For the first, edge 12 must become green and 13,23 cannot both become green. The second uses the reversed roles.

Each special four-set realizes six words four times each since the starting vertex and the order of its neighbours determine the word. Eliminating the two blues of RGB BGR gives $m+2t+c=-4h$. Thus $t=2h$ and $m=c=-4h$. Every colour permutation preserves the constraints and the special difference. Uniqueness on two-colour words followed by elimination proves full colour symmetry of $d$, hence symmetry of $D$ in the probabilities.

For edge weights $u_i$ subtract $u_B$ from all three on every edge by the zero marginals. With $a=u_R-u_B$, $b'=u_G-u_B$, the three matchings, twelve paths and three cycles yield

$$
\sum_w d(w)\prod_e u_{w_e}=-12h a^2 b'^2(a-b')^2. \tag{1}
$$

At $r=0$, $T(i,j,k)=gb(b-g)v_i v_j v_k$ with $v=(0,1,-1)$. Every term contributing to the constant or linear coefficient in $r$ uses this specialization at three or more vertices. Their internal edges carry only the non-red indicator $v_i^2$. Fix the other edges. Summing those internal colours by zero marginals gives minus the all-red triangle difference, zero. By symmetry and coprimality $D=(rgb)^2 F$ for a symmetric homogeneous sextic $F$.

## 4. Equal-colour slice

Take $(r,g,b)=(z,y,y)$ and $z+2y=1$. For label $a=0,1,2$ put $Z=\omega^a$ for a primitive cube root of unity, $x=EZ=z-y$ and $U=Z-x$. Then

$$
3(L_i-p_i)=\omega^{-i}U+\omega^i\bar U,\quad
\alpha=EU^3=(1-x)L,\quad \beta=E(U^2\bar U)=-xL,\quad L=(1-x)(1+2x).
$$

These follow by $Z^2=\bar Z$ and $Z^3=1$. In the twelve endpoint choices, opposite choices on an edge cancel its phase, killing that term by the marginal identity. The remaining choices give edge signs and phases

$$
W(\sigma)=\sum_w d(w)\omega^{\sum_e\sigma_e w_e}.
$$

A vertex with three equal signs contributes $\alpha$, otherwise $\beta$. Simultaneous addition of one to every colour forces the number of positive edges to be 0, 3 or 6 for a nonzero contribution. Negating colours gives global sign symmetry. Up to vertex permutations the classes are constant signs $C$, a star or triangle $S$, and a path $P$. Formula (1) at $(1,\omega,\omega^2)$ gives $C=324h$.

Fix the signs on a star and sum over the complementary triangle. Each summed edge gives $3[w_e=0]-1$. Any constant choice vanishes by marginal cancellation, while all three indicators force a forbidden triangle. A positive star therefore gives $C+S=0$. A star with two positive edges needs one positive triangle edge, yielding $S+2P=0$. Class sizes are 2, 8, 12 with respectively 4, 1, 0 uniform vertices. Thus

$$
D=\frac{2C\alpha^4+8S\alpha\beta^3+12P\beta^4}{24\cdot3^{12}}
=\frac{h}{3^9}(\alpha-\beta)^2((\alpha+\beta)^2+2\beta^2).
$$

Use $L=9yz$ and $(1-2x)^2+2x^2=3((1-2z)^2+2y^2)$. This gives $D=h y^4z^4((1-2z)^2+2y^2)$. Scaling back to arbitrary positive $z,y$ with $s=z+2y$ and dividing out $z^2 y^4$ gives

$$
F(z,y,y)=h z^2s^2((s-2z)^2+2y^2).
$$

The equality extends polynomially from this open set.

## 5. Off the slice

Now write $Q_r=(s-2r)^2+2gb$ and cycle. On the slice, $Q_g=Q_b=zs$. Therefore $F-hQ_rQ_gQ_b$ vanishes on all three equality planes. Symmetry makes it even in each pair difference at fixed pair sum, so each squared difference divides it. The linear factors are nonassociate primes. Degree six leaves only a constant multiple of $V=(r-g)^2(g-b)^2(b-r)^2$.

At $s=0$ work only with polynomials. Each tensor becomes $2p_i p_j p_k$. Formula (1) with squared weights gives $D=-8h(rgb)^2V$, since $r^2-g^2=-b(r-g)$ and cyclically. Also $Q_r=2(r-g)(r-b)$ and cyclically, so $Q_rQ_gQ_b=-8V$. Evaluate at $(1,2,-3)$, where $rgb\ne0$ and $V=400$. The possible multiple is zero. Returning to $s=1$ proves the claim.

This argument uses no assignment enumeration. The separate [audit](audit.py) checks the local tensor calculations computationally. The manuscript was developed with AI assistance and has not undergone external peer review.
