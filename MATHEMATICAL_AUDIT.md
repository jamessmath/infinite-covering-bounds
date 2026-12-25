# Independent mathematical audit

## Verdict

The proposed four-covering argument is valid for every positive integer scale. The stronger sixfold pair bound also holds. Both have separate Lean conclusions. The proof uses no classification theorem for small coverings and no assumption on block intersections or distinctness of blocks.

## Checks on possible failure points

**The derived covering.** Deleting the prescribed pair decreases both parameters by exactly two. The strict margin is $5(45s-2)-9(25s-2)=8$, even though the ratio tends to $9/5$. Strictness is essential to the argument producing three signatures. A pair covering on this universe also covers each point because there are at least two remaining points. In Lean, extending the union to a four-set handles equal auxiliary points without a separate lemma.

**Signatures.** The number of degree-two points may differ from the number of distinct degree-two signatures. Each edge accounts for at most $2k-n$ such points. The inequality $3n-5k>2(2k-n)$ is exactly $5n>9k$. The star proof must allow a fourth leaf and signatures of larger size. Using all active leaves deals with both. If three leaves are missed by a centre point, there is room for only one other coordinate. That coordinate would be active. The triangle proof uses the union of three intersections, so any triple overlap is harmless.

**Minimum degree.** Counting other points gives $d_x(25s-1)\ge6(45s-1)$. A degree of at most ten fails by at least $20s+4$. Including the diagonal gives the simpler sufficient inequality $25sd_x\ge270s$, used in Lean. The minimum possible denominator is $5s$. At $s=1$ a degree-11 class is a singleton, which the argument permits.

**The trace bound.** Entrywise nonnegativity does not imply positive semidefiniteness. Also, factoring the negative rank-one term as an additional positive coordinate would lose the needed unit. The local C66 method gives a $b+1$ bound for its shifted Gram application. The present proof keeps a negative square throughout projection. Zero pivots contribute zero and cannot occur at equality. No full-rank assumption enters the induction.

For a separate real-linear check, write $D$ for the diagonal of row sums. Then $P=D^{-1/2}MD^{-1/2}$ is symmetric and $I-P$ is positive semidefinite by the weighted sum of squared differences in PROOF.md. All eigenvalues are at most one. On the kernel of $B^tD^{-1/2}$ the quadratic form of $P$ is nonpositive. This subspace has codimension at most $b$, so the positive eigenspace has dimension at most $b$. Thus $\operatorname{tr}P\le b$. Equality requires exactly $b$ positive eigenvalues, all one, and all remaining eigenvalues zero. Consequently $P^2=P$. The rational proof replaces this spectral argument and proves the column rigidity needed for the partition directly.

**Integer inequality.** Clearing the denominator gives precisely the stated remainder. The interval $(11,12)$ must be excluded. The Lean proof splits off 11 and 12 and proves strictness from 13 onwards. Summation works for the original $b$, including $b=0$, so no padding step or chosen default block is required.

**Independent check of the proposed stochastic proof.** Since $Q=D^{-1/2}PD^{1/2}$, idempotence transfers. For degree-11 $x$, $Q_{yx}\le5/D_y$. At degree 12 this is at most $1/(6s)$, strictly less than $Q_{xx}=1/s$. At degree 11 equality means all eleven indices agree. The convex average $(Q^2)_{xx}$ has weights $Q_{xy}$ summing to one. A positive weight on any strictly smaller entry is impossible. Symmetry of the support of $M$ then excludes mixed edges in both directions. For degree-12 $x$ the remaining entries in its column are bounded by $6/(30s)=1/(5s)$, with equality only for identical signatures. This verifies the suggested route. Lean proves the same separation via equality in the quadratic form, then proves $Q^2=Q$ and $Q^t=Q$ as consequences. On the positive support the row sums agree, so $P=Q$ at equality.

**Counting the obstruction.** Counting ordered pairs including the diagonal gives 252. Removing 72 diagonal terms and dividing by two gives 90 unordered distinct pairs. At most nine distinct four-sets can be images of blocks with four large classes, even with repetitions. The formula $\binom64=15$ concerns classes, not point multiplicities.

**Determinant check.** The diagonal correction is degree minus six. The determinant multiplier is $1+6(15/5+6/6)=25$. The factor of five has odd valuation 17. Lean independently uses integral row updates and consecutive squares. The quotient uses an equivalence between two finite types of cardinality 21, without choosing an ordering of groups.

## Scope and provenance

Local C66 and C26 materials informed the indexed-family definitions and review checks. The EXACT-002 spectral code and EXACT-003 infinite-family notes were treated as background. No output from those programs is a premise. No priority claim, exact covering number or upper bound is asserted.
