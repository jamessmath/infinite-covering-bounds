# Lower bounds for two infinite families

Let $s$ be any positive integer. On $45s$ points, both of the following requirements on indexed blocks of size $25s$ force at least 22 blocks.

1. Every four distinct points lie in a common block.
2. Every two distinct points occur together at least six times.

The first conclusion has a proof by counting after a sharp trace bound. The second uses a determinant after the same trace bound. Equal blocks at different indices are allowed.

## 1. Deriving sixfold coverage

Fix two points. Retain the blocks containing both, and delete both points from those blocks and the universe. We obtain a pair covering on $n=45s-2$ points with block size $k=25s-2$. In particular $5n-9k=8$.

Suppose there are at most five blocks. Each point has a signature, the set of indices of its blocks. Signatures intersect pairwise. Each has size at least two, since a singleton would force one block to contain all points. Call a two-element signature an edge.

There must be an edge, since otherwise $3n\le5k$. Thus $n\le2k$. An edge $ab$ forces $C_a\cup C_b$ to be the whole universe, where $C_i$ denotes block $i$. Hence $|C_a\cap C_b|=2k-n$. If $m$ points have degree two, counting incidences gives
$$m\ge3n-5k>2(2k-n).$$
Choose an edge, then a degree-two point outside its block intersection, then another outside the union of the two block intersections. This gives three distinct pairwise intersecting edges. Two may be named $ab,ac$. The third is either $bc$ or $ad$ with $d$ distinct from $a,b,c$.

* In a triangle every point lies in at least two of the three blocks. Thus $n\le3(2k-n)$, impossible.
* In a star let $L$ consist of **all** partners of $a$. Each point in $C_a$ must occur in a block from $L$. Otherwise it misses $b,c,d$, leaving at most two available coordinates including $a$. Its signature then gives another edge through $a$, a contradiction. Consequently $k\le |L|(2k-n)\le4(2k-n)<k$.

This proves the sixfold claim. The Lean proof extends any set of size at most two to a pair before deriving, so the diagonal case is covered as well.

## 2. Incidences and a rational trace inequality

Write $b$ for the number of blocks, $B_{xi}$ for the binary incidence matrix, $d_x$ for the degree and $M=BB^t-6J$. Under either requirement, $d_x\ge6$ and $M$ is entrywise nonnegative. Its row sums are
$$D_x=25s d_x-270s.$$
Nonnegativity and integrality give $d_x\ge11$, so $D_x\ge5s>0$.

We prove
$$T=\sum_x M_{xx}/D_x\le b.$$
At equality, $M_{xy}>0$ forces identical signatures.

Use the rational inner product $\langle f,g\rangle=\sum_x D_x f_xg_x$. Put $a_i(x)=B_{xi}/D_x$ and $z(x)=1/D_x$. Define
$$E(f)=\sum_i\langle f,a_i\rangle^2-6\langle f,z\rangle^2,\qquad
L=\sum_i\|a_i\|^2-6\|z\|^2.$$
Then $L=T$, and symmetry and the row sums give
$$\|f\|^2-E(f)=\tfrac12\sum_{x,y}M_{xy}(f_x-f_y)^2\ge0.$$

More generally, $E(f)\le\|f\|^2$ for all $f$ implies $L\le b$ for any such list of vectors. Induct on its length. With no positive terms $L\le0$. Choose any column $u=a_i$. If zero, discard it. Otherwise project all remaining columns and $z$ perpendicular to $u$ by $p f=f-\langle f,u\rangle u/\|u\|^2$. The new form satisfies $E'(f)=E(pf)\le\|pf\|^2\le\|f\|^2$. Expanding the projected norms yields
$$L=L'+E(u)/\|u\|^2\le (b-1)+1.$$
At equality no column can be zero and every choice of first column has $E(u)=\|u\|^2$. The sum of squares forces $a_i(x)=a_i(y)$ whenever $M_{xy}>0$. Since $D$ is positive, every binary coordinate agrees. This proves the assertion without a spectral decomposition.

## 3. Equality is forced

For integer $d\ge11$,
$$
\frac{d-6}{s(25d-270)}-\frac{49-4d}{5s}
=\frac{4(d-11)(d-12)}{s(5d-54)}\ge0.
$$
Equality occurs exactly at 11 and 12. Using $\sum_x d_x=25sb$,
$$5sb\ge5sT\ge49\cdot45s-100sb,$$
so $b\ge21$. Under the contrary assumption $b\le21$ all inequalities are equalities. There are $15s$ points of degree 11 and $30s$ of degree 12. Distinct signatures have intersection exactly six.

For a signature of degree $d$ with multiplicity $m$, a row of $M$ has value $d-6$ on that class and zero elsewhere. Hence $m(d-6)=s(25d-270)$. The degree-11 classes have size $s$ and the degree-12 classes size $5s$. There are respectively 15 and six classes. In particular $D^{-1}M$ consists of uniform averaging blocks and is symmetric and idempotent.

## 4. Four-set obstruction

For each block let $h_i$ count its degree-12 classes. Counting class incidences and ordered pairs of classes, including equal pairs, gives
$$\sum_i h_i=72,\qquad \sum_i h_i^2=6(12+5\cdot6)=252.$$
Thus $\sum_i(h_i-3)(h_i-4)=252-7\cdot72+12\cdot21=0$. Each summand is nonnegative by integrality. All $h_i$ are three or four, with exactly nine fours.

Each choice of four of the six classes must be represented together in a block, by selecting one point per class. A block containing four classes accounts for only one choice. There are $\binom64=15>9$ choices. This proves the first result.

## 5. Sixfold pair obstruction

The quotient incidence matrix $H$ has 21 rows and 21 columns. It satisfies $HH^t=\operatorname{diag}(d)+6J$ with fifteen entries $d_i=5$ and six entries $d_i=6$. Set $c_i=30/d_i$.

For completeness, let $M_S$ add six to every entry of rows in $S$ of the diagonal matrix, and write $t_S=5+\sum_{i\in S}c_i$. The weighted sum of its rows with coefficients $c_i$ is $t_S$ times the constant row of sixes. Replacing row $j\notin S$ by that weighted sum multiplies the determinant by $c_j$, by multilinearity. Adding the constant row to row $j$ therefore multiplies it by $(t_S+c_j)/t_S$. Starting with the diagonal determinant gives
$$\det(H)^2=\frac{5+120}{5}5^{15}6^6=5^{17}6^6=35595703125000000.$$
This integer lies strictly between $188668235^2$ and $188668236^2$. The determinant of $H$ is integral, a contradiction. This proves the second result.
