# Recovering a weighted tree from the joint law of its subtree lengths

**Proof.** This paper presents the proof underlying the Lean formalization. See the [README](README.md) for a worked example, a guide to the formal proof and verification instructions. The problem is Evans and Lanoue, [Question 1.1 and §1.2](https://arxiv.org/abs/1506.01091), also Lin, [Question 1.2](https://arxiv.org/abs/2612.02091). The formal target is [`EvansLanoue.Statement`](EvansLanoue/Statement.lean), proved by [`EvansLanoue.proof`](EvansLanoue/Proof.lean). We use Lin's rooted polynomial argument and the contributions of JasonZhu314 to the Left to Solve [discussion](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths), particularly #3233535, #3237101, #3283749 and #3284063–#3284097. We give the details needed from the word identities below.

**Theorem.** Suppose two finite trees with positive real edge lengths, no vertices of degree two and at least two leaves give the same joint law of the successive span lengths of a uniformly random ordering of their leaves. Then there exists an isomorphism between them preserving all edge lengths.

We prove uniqueness by induction on the number of leaves. This number is determined by the record length. The two-leaf case is a single edge of known length. A marked point may lie inside an edge. On passing to the hull of a subset of leaves, suppress all unmarked degree-two vertices, adding lengths. This is unique since it amounts to replacing the maximal unbranched paths by edges.

It suffices to work with integer lengths throughout. For any competing pair take a basis of the finite rational span of their lengths, replace its elements by sufficiently close rational approximations, and multiply by a common positive denominator. The resulting additive transformation preserves all strict comparisons between the original edge lengths and zero and between any two different original edge lengths. Span sums transform additively, so equality of the two laws is preserved. A length-preserving isomorphism after replacement respects every original length. This is the argument of Lin, §2.3 and Theorem 4.2. In the integer proof, all the smaller unrooted trees are obtained by taking hulls and suppressing vertices, so they are again eligible for induction. We consider rooted trees and forests with a common root as auxiliary objects.

## 1. Observations and algebra

Write U for the unrooted law, also for the polynomial summing x to the subset size times y to the span length over all subsets. The empty and singleton spans have length zero. The polynomial is obtained from the marginals by multiplying by binomial coefficients. Write P for the analogue with the root included in the span. The Lean code uses variables X=1+x and Y=1−y, an invertible change that preserves degree in x. A forest at a common root has P equal to the product of the individual polynomials. A branch with stem a and distal polynomial R has P=1+y^a(R−1), taking R=1+x for a single distal leaf. By Lin, Lemma 2.2 (using Burghart's rooted forest polynomial), P determines the whole rooted tree including the lengths. The same conclusion holds for a single sampled root leaf by the special convention just given. If a forest has branch polynomials P_i and distal unrooted polynomials U_i, then
```
P − U = sum_i (P_i − U_i).
```
Indeed any subset meeting two branches spans the root. Thus the difference has degree at most the greatest branch size, and constant zero. Here and below degree means degree in x. If two rooted objects with polynomials P_1 and P_2 are joined at their roots by an edge of length s, their unrooted polynomial is
```
U_1 + U_2 − 1 + y^s(P_1−1)(P_2−1).
```

The word of a rooted ordering lists successive gains in length of the span including the root. Use F for the sum of these words over all leaf orders, with multiplicity. The word for an unrooted order has initial gain zero. It is obtained from the record by adjoining W₁=0 and taking successive differences, an invertible operation. Write σ_a for adding a to the first letter of a nonempty word. Rooted forests combine by the shuffle product, which interleaves two words in every way, preserving the internal orders. Hence the complete word sum of a planted branch of stem a is σ_a F, where F starts at its distal endpoint. From a word sum of fixed size we obtain P linearly by summing the first j gains and dividing multiplicities by j!(n−j)! at size j. The same applies to sums of trees. In particular an unrooted law is equivalent to the unrooted word sum after division by the known factorial.

We use the rational shuffle algebra on the finitely many relevant letters, enlarging the alphabet when necessary. It is a domain. For an elementary proof send a word to the sum over weakly increasing assignments of its positions to N slots, using a variable per slot and letter, and dividing each monomial by the product of the factorials of slot occupancies. This respects shuffle by counting interleavings within each slot. Monomials in distinct slots recover every word through length N, so choosing N large proves cancellation.

A letter test is any function of one gain. Juxtaposition of tests acts position by position. Use [f,g]=fg−gf and call iterated brackets and their linear combinations Lie tests. Deletion of a tested initial or terminal letter is a derivation for shuffle, by looking at its source. Commutators of these derivations are derivations. Hence stripping a block of k initial or terminal letters against a degree-k Lie test is a derivation (reverse the commutator sign as necessary). Applying this to a product of shorter words shows that a Lie test annihilates shuffles of two nonempty words of the corresponding total size. Let p(F) be the vector of evaluations on all Lie tests of the word's size, using a finite basis. We call this its primitive projection. We may use any linear functional λ(p(F)).

Let Q_j be the identity gain test bracketed successively on the right with j−1 copies of the constant-one letter. If F is a planted j-leaf branch of positive stem a ending in at least two children or a single sampled leaf, Q_j(F)=j! a. Indeed the unshifted distal sum is decomposable (or the single zero gain), and shifting the first letter changes only the term with identity first. Also the greatest gain H in such a branch occurs only as the first gain, since all later gains omit the stem. Thus the primitive projection of any positive sum of such branches detects H and reads all words beginning with H. Bracket the indicator of H successively on the right with arbitrary letters. Only the term starting at H can contribute. This argument reads zero on branches whose greatest gain is smaller. Write ∂_H for removal of initial H with zero on other words. It is a derivation.

### Deleting one side

Fix 1≤j<n. Retain the prefix record of n−j leaves. Apply any degree-j Lie test on the final j gains and multiply its expectation by binom(n,j) j!. The result is the sum, over oriented edges with distal side of size j, of the unrooted probability law on the opposite side weighted by the evaluation on the planted distal word sum (including that edge). Indeed once the prefix is chosen, the omitted leaves lie in components hanging off its hull. Two or more components give a shuffle killed by the test. Just one means the omitted leaves form precisely an edge side, since all unselected leaves are outside the hull. This includes a singleton prefix. Using Q_j/j! yields weights equal to stem lengths. A balanced edge contributes in both orientations. The argument permits positive repeated lengths and applies to any mixture of laws by linearity. Suppressed chains with lengths summed give the same linear length weights as counting the constituent edges. A retained prefix law can itself undergo further such tests.

An additional weight from the record can be used if it depends only on the prefix in this extraction or is constant over orderings of the omitted set for a fixed prefix. In particular the total loss is known. We routinely convert probabilities to word counts by the factorials of the known sizes.

## 2. Recovering a marked point on a known tree

In this section S_a and σ_a both denote the shift of the first gain by a. We need the following lemma. Let T be a known reduced unrooted tree with leaf set M of size m≥2. Let o be a point with at least two outgoing branches, subdividing the edge containing o if it is an interior point. In the integer argument such a subdivision comes from undoing suppression, so that the new lengths are integral. Adjoin a stem s>0 at o. The primitive projection of the resulting planted word sum determines o up to isometry. For a single-leaf side this is immediate. This section proves the lemma and a first-step identity used again below.

A leaf centroid is a point all of whose outgoing branches contain at most half the leaves. Such a vertex exists by moving into the unique larger component until none remains. The reverse side is always smaller than half, so there is no backtracking. If an edge has equal sides it is unique in a reduced tree, and its closed interval is the centroid set. Otherwise the centroid is a single vertex. Indeed the number of leaves strictly decreases along successive forward edges in a reduced tree, and the path between any two centroids must consist of balanced edges.

Orient away from o. For each edge with descendant set C of size ≥m/2, put r=m−|C|, W=M minus C and ℓ its length. Here M is the set of all leaves. For r<m/2 these edges are a strictly nested chain because all branch points split into at least two children and o has at least two children. A terminal edge r=m/2 may be added if it exists. There can be two such edges only if o lies strictly inside the unique balanced central edge and then there are no preceding chain edges. If there is one, terminate the chain at the other endpoint of this edge. Use G_r for the full permutation word sum on W with the path from o through this edge already present. Use L_r for the analogous sum rooted only at the parent endpoint of this edge. Their relation for successive p<r is
G_r=G_p shuffle B,  L_r=B shuffle S_{ℓ_p} L_p,
where B is the word sum of all side forests newly encountered at the parent of edge r. For the first edge L_r=G_r. These relations follow by partitioning the hanging forests along the marked path. Put β_r=total of every G_r word. The total of L_r exceeds β_r by the distance from o to the parent endpoint since W contains a leaf in a second root branch. For a first edge the distance is zero.

For each d=1,...,floor(m/2), j=m−d, define F_d as the sum over every unordered J⊂M of j leaves and all d! orderings of the rest of the rooted gains after J has already been spanned to o. U_d uses the same definition with no root and is known from T. Z_{r,e} is defined as F_e within C rooted at the child end of edge r. The zero index sum is the empty word. For d in this range the identities are
1. U_d−F_d=Σ_{r≤d}(S_{ℓ_r}−1)L_r shuffle Z_{r,d−r}.
2. Λ_d−sU_d=Σ_{r≤d}H_r shuffle Z_{r,d−r},
H_r=ℓ_r (G_r+Σ_{∅≠I⊆W} (−1)^|I| rev(S_s R(I)) shuffle E_r(I)) −s(S_{ℓ_r}−1)L_r.
When two edges have the same index r, use a separate summand for each, with its own W, ℓ, G, L and Z. Here R(I) is the permutation word sum on I rooted at o. E_r(I) is the permutation word sum on W minus I with the path to C and the leaves of I already spanned. In particular E_r(empty)=G_r.

For (1), move the root from o towards the hull of J until it is reached. One crosses precisely the edges with J⊆C. Just before crossing one of them the future gains on W begin rooted at the parent and are independent of the future rooted gains inside C because the edge itself is present. Just after crossing, the gain to the first leaf in W increases by its length. Interleaving gives (1). This works even for j=1.

For (2), let Q be the identity gain letter bracketed on the right with j−1 constant-one letters and Λ_d the planted class tested on the iterated right extensions of Q by d arbitrary single-letter tests b_1,...,b_d, divided by j! and viewed as a d-letter tensor. In each expansion choose I the leaves preceding Q, so their tests occur in reverse order and with sign (−1)^|I|. For a fixed J and previously chosen I, the Q evaluation averaged over J orders is the distance between the previous hull (containing o and I, or just the proximal end of the original stem if I empty) and the hull of J. To see this, if the hulls are disjoint first pay their distance, leaving gains rooted at the nearest hull point on J which form a shuffle product for j≥2. If they intersect the gains likewise split into at least two groups, since a hull with at least two leaves and no common sample has a point on the previous hull separating it into two nonempty parts. For j=1 this is the ordinary first gain. Thus the contribution from s is sF_d. Each other edge contributes exactly when J⊆C and I⊆W, giving the indicated alternating sum times ℓ_r. Subtracting sU_d and using (1) proves (2).

If r<d, we already know the path to edge r and all its side forests by induction. The relation
F_e=Σ_{a=0}^{min(e,r)} suffix_a(G_r) shuffle Z_{r,e−a}
holds for 0≤e≤d−r, with suffix_a summing final a letters and dividing by (r−a)!; the prefix meets C since e<|C|. The coefficient of Z_{r,e} is the unit word so this recovers Z_{r,d−r} recursively, including at d=m/2. Subtract all terms with r<d from (2). When there is no edge at this index the residual is zero and (1) still determines F_d. When exactly one edge has r=d, the result H_d has lowest-total portion ℓ_d G_d if it has a predecessor and (ℓ_d+s)G_d otherwise. This is because every nonempty I term has total at least β_d+s; these gains pay for the forest plus possibly parts of the path and the stem. The shifted L term has higher total as well. Thus in the single-edge case we detect existence and read ℓ_d from mass divided by d!, subtracting s in the first step. This does not require separately known edge lengths. Then G_d is obtained verbatim. Cancel G_p by the shuffle domain property (e.g. the weak-slot faithful representation in #3284097), recovering B. By Lin 2.2 the rooted forest B, obtained as its rooted span marginals, recovers the entire new side forest attached at this particular vertex. At the first edge recover the forest from G_d itself. Thus L_d, H_d are known, and (1) gives F_d to continue.

Why this information pins down the root: when there is no balanced central edge, the >m/2 descendant chain ends exactly at the unique leaf-count centroid, or is empty if o is the centroid. Indeed continue into the unique component with >m/2 leaves whenever one exists; the reverse component then has <m/2 leaves. Reversing the reconstructed sequence of lengths and side forests yields the entire planted branch containing o as seen from the centroid, with o marked. Both candidates are branches at the same vertex in the fixed tree. If distinct, exchange them via a marked isometry and its inverse, fixing everything else. If the same branch, use its marked automorphism and fix the others. When a balanced edge exists and a strict chain was detected, the terminal d=m/2 edge is unique, so recover its length and G_d as above. This final step includes all other side forests at the endpoint reached by the strict chain. We obtain the entire marked half of the central edge. If the two roots are on opposite sides, the two whole halves are therefore isometric and can be exchanged by a marked isometry and its inverse, reflecting the central edge. If on the same side, extend the marked automorphism of that half by the identity. This avoids assuming that matching small branches on opposite sides alone suffice.

The only remaining case is a balanced edge XY of length c and no strict chain, so o lies on XY including endpoints. Write a=dist(o,X), b=c−a. Write G_X,G_Y for the full word sums of the respective halves rooted at X,Y. For a first edge with length ℓ and G=L, the alternating sum over nonempty I simplifies to −S_s G. Indeed for each full word of G and a split after k≥1 letters, reverse the first k, shifting the original first letter by s, and shuffle with the remaining suffix. A permutation of labeled positions occurs if positions 1,...,k occur in decreasing order and k+1,...,d occur in increasing order. The descent set of the inverse permutation (the positions of successive labels) must therefore be an initial segment. If it has t>0 descents, the two possible k=t,t+1 cancel; if t=0 only k=1 survives. The shifted label is always the original 1. Consequently H=(ℓ+s)G−ℓS_sG−sS_ℓG, also zero for ℓ=0.

In the final equation the two contributions are H(b,S_a G_X)+H(a,S_b G_Y), since the edge traversed leads to the side opposite the omitted half. The shift a occurs because the path o to X is unpaid when all J are in the Y half. A term with zero first argument vanishes, correctly covering roots at endpoints. Compare two positions a<a′, so b>b′, moving the difference of X terms to the left and that of Y terms to the right. The left side has unique leading part (s+b)S_a G_X since b>0 and the other X term has larger total or vanishes. The right has leading part (s+a′)S_{b′} G_Y since a′>0. Equality of these positive leading parts first gives b=a′ by mass, hence a=b′, and then G_X=G_Y. Lin's lemma gives an isometry between the rooted halves. Exchanging the halves by this isometry and its inverse reflects the central edge and takes one marked point to the other. The same reasoning works for the two-leaf case with both word sums equal to [0].

At the first nonzero edge index the derivation of (1) and (2) works without the restriction d≤m/2. If the largest child size at the root is j and d=m−j, only whole children of size j contribute. For each such child of stem a the contribution to Λ_d−sU_d is
```
(a+s)G − a σ_s G − s σ_a G,
```
where G is the rooted sum on all other branches at the root.

Any proper edge side with its own unrooted law, its stem length, and its planted primitive projection individually known in both candidates can now be identified as a planted tree. Use induction on its smaller number of leaves to recover its unrooted tree, suppressing the distal root if it has degree two, then the lemma to mark the attachment point. A singleton needs only its stem. In particular a unique unbalanced cut of a given smaller size in both candidates settles the theorem, since the two orientations give all these data for both sides.

## 3. A balanced edge

An edge splitting the leaves equally is detected by the terminal length test. Write n=2m, with m≥2, and s for its length (half the total test weight). Call its rooted sides A and B, with roots at its endpoints. Know U_A+U_B and p_A+p_B, where p refers to the planted words with stem s. Also know U_A⊗p_B+U_B⊗p_A. If side totals differ, the prefix total identifies each summand and Section 2 finishes. Otherwise write L for the common side total. Set
```
E = (P_A−1)(P_B−1) = y^(−s)(U−U_A−U_B+1).
```
Thus it suffices to determine S=P_A+P_B, since sum and product determine the pair and Lin's lemma applies. Let k be the greatest child size on either side, the largest smaller cut size strictly below m detected by linear tests.

### 3.1. All children have size at most m/2

Set j=k+1 and d=m−j. Keep an arbitrary functional on the first m gains, and strip the next j gains against Q_j, keeping the final d. If the first m leaves meet both sides, their hull spans the central edge and every remaining hanging component has size ≤k. A degree-j Lie stripping operator is a derivation, so kills this product. If the first m leaves form one side, the remaining word sum is the opposite rooted side with its first gain increased by s. The unshifted part is again killed. Only the term with the identity test first can see the shift, and contributes s times the suffix after j letters. This suffix agrees with the unrooted suffix because j>k leaves on that side span its root.

Consequently if τ_A and τ_B are the probability vectors of the last d gains of the respective sides, we obtain after division by s and the ordering factors
```
U_A ⊗ τ_B + U_B ⊗ τ_A.
```
Projecting the first factor to its suffix gives the symmetric cross product. Together with τ_A+τ_B, obtained from U_A+U_B, this gives the tensor square of their difference and hence the unordered pair. Distinct probability vectors are linearly independent. When distinct the displayed tensor therefore separates U_A,U_B. The original cross tensor with the planted projections then separates p_A,p_B, and Section 2 finishes.

If equal (including d=0), P_A−P_B has degree at most k. At every larger size the root is spanned and the span length is L minus a sum of at most d final gains. Both candidates have this property. By the common E they satisfy
```
(S−S')(S+S'−4) = (P_A−P_B)^2 − (P'_A−P'_B)^2.
```
The right side has degree at most 2k≤m. If S differs, the left side has degree at least m+1 since the sums have the same constant and their leading coefficients add. Thus S is recovered.

### 3.2. A child has more than half its side
Assume the conjecture for fewer than 2m leaves. Use U for unrooted laws or their subset polynomials as appropriate. Both sides of the balanced edge s have total L, each endpoint has at least two outgoing branches, k largest child size. Suppose k>m/2 and d=m−k. There is at most one k-child per side. For each such child let a be its stem, F its rooted subset polynomial including a, X its unrooted distal tree, and G the rooted forest polynomial of remaining branches at the endpoint, of total β. Write W_G for its permutation word sum.
Apply the first-edge identity of Section 2 to the sum of the two sides (U sum and planted primitive sum). At d the residual is the sum over k-children of
  (a+s) W_G − a σ_s W_G − s σ_a W_G.
Total stem sum is known from the last k test. If two β equal, mass at smallest total divided by d! exceeds total stem sum + s. Otherwise the smallest total β term reads the individual a and W_G, allowing subtraction and repetition (one or two k-children). For equal β the shifted terms at β+t for t≠s read each stem t≠s and sum of W_G attached to it via mass and inverse shift. Multiplicity at t=s follows by subtraction. Thus for differing stems both W_G are known. If the two stems and β agree we know W_G1+W_G2.
One k-child globally yields a unique unbalanced split (Section 2). For two, write subscripts 1,2. In the equal-stem case we now recover both G's, including when β agrees. Apply the terminal length test Q_k/k! twice. The first deletes child i at weight a, the second acts on k+2d leaves, retaining 2d. A surviving 2d side is either both forests joined by s, with weight a from deleting the other child, or a distal 2d-subclade within that remaining child, weighted by its own stem. This exhausts the cuts since every edge away from the main path has either ≤d leaves or is in that child, and no proper descendant there has k leaves. At 2d=k the latter contribution is the entire remaining child, so both orientations are counted. When 2d>k there is no latter term. For 2d≤k, the original (2m−2d)-terminal deletion reads exactly the weighted 2d-subclades, counting both children. Subtract a times that law. The result is 2a² times the unrooted law of both forests joined by s. In these deletions work with the unsuppressed tree, so a suppressed chain merely sums weights. Let J be that joined tree. Its balanced cut has length c≥s after suppression. Applying the d-side terminal length test to J gives c times the sum of the two lateral unrooted laws, because the only split into halves is the division between the lateral forests. Its mass determines 2c, including when d=1. Therefore we know their sum. The joining identity gives y^s(G_1−1)(G_2−1) by subtraction. Together with G_1+G_2 this gives G_1 G_2, hence the unordered pair of G's.

It remains to recover S0=G_1 F_1+G_2 F_2, enough by E. Use δ for differences between candidates after matching G's. Put H_i=G_i−1, J_i=y^s G_i H_j for j≠i. The giant 2m−k deletion reads a U_X1+b U_X2 with a,b the two stems. Since
```
U_i = U_Gi + U_Xi − 1 + H_i (F_i−1),
```
we have δU_i=δU_Xi+H_i δF_i+ε_i, where ε_i=δU_Gi has degree at most d. The k-deletion reads b V_1+a V_2 where V_i is side i joined to G_j by s, thus δV_i=δU_i+J_i δF_i+ε_j. We know δU_1+δU_2=0.

* If a=b, the sum ε_1+ε_2 vanishes by the terminal test on J. Therefore Σ H_i δF_i=Σ J_i δF_i=0. Thus δS0=δ(F_1+F_2) and G_1 G_2 δ(F_1+F_2)=δS0. Since G_1 G_2 is nonconstant this gives δS0=0.
* If a≠b and the β values are equal, the giant test distinguishes U_Xi by total L−β−a_i. The system on δF has rows (H_1,H_2) and (b(H_1+J_1),a(H_2+J_2)). The determinant has leading coefficient (a−b)y^{3β+s} at degree 3d.
* If a≠b and the β values differ, the V_i are distinguished by total L+s+β_j. The system on δF has rows (J_1,J_2) and (a(H_1+J_1),b(H_2+J_2)). The determinant has leading coefficient (b−a)y^{2(β_1+β_2+s)} at degree 4d.

For both unequal-stem systems the right hand sides are linear combinations of the ε_i with scalar coefficients. Thus each Cramer numerator has degree at most 3d, whereas a nonzero δF_i has degree at least one because it vanishes at x=0. Multiplying it by the determinant would give degree at least 3d+1. This proves equality of the F_i and therefore of S0.

## 4. No balanced edge

Write m for the largest smaller cut size. Root at the unique leaf centroid. Its branches have at most m leaves and exactly the m-leaf sides are the largest branches, since child sizes decrease strictly. Write r for their multiplicity, a_i for their stems, Z_i for their total lengths including stem, P_i for their rooted subset polynomials and U_i for their unrooted laws. F_i and p_i denote their planted word sums and primitive projections. The smaller branches form a residual forest at the same center with h=n−rm leaves. Use P_R and U_R for its rooted polynomial and unrooted law. The residual may be empty, with polynomials 1.

While more than 2m leaves remain, the last m test deletes one surviving largest branch. Each branch deletion preserves the center as an available point in the remaining hull since more than m leaves remain. Its total loss is Z_i. Dividing after p successive identical tests by p! gives sums over deletion sets weighted by the product of the chosen test values. In particular the elementary symmetric functions e_p of the stems are available in this range, padding by zeros for unavailable deletions. We call the last N−m test when N>2m leaves remain the **complement test**. It retains a single m-arm. With the length weight it yields the sum of its U_i weighted by a_i, even if only one m-arm survives. More generally it gives each U_i paired in a sum with the primitive projection of its complement, planted via that arm's stem.

### Determining r and the stems

Write n=qm+d with 0≤d<m. If d>0 the successive tests give e_1 through e_{q−1}. To obtain e_q apply the following linear observation on the residual mixture after q−2 deletions.

For a tree on N leaves and u+v<N, let D(u,v) be the sum of products of lengths over ordered disjoint oriented sides of sizes u,v. Assign independent uniform arrival times to all leaves. X(t), the sum of edge lengths weighted by the number of their two sides empty at t, is total length minus the span length after a first arrival, and twice the total at no arrivals. Thus the record law gives the two-time moment at t<t'. In the expansion in powers of 1−t and 1−t', ordered sides C,D give exponents |C minus D| and |D|. At u,v>0 let w=N−u−v>0. The coefficient M(u,v) equals D(u,v)+D(w,v). Indeed a nondisjoint contribution must have D strictly inside C by compatibility of the two edge cuts, and complementing C gives the second term. Therefore
```
2D(u,v)=M(u,v)+M(v,u)−M(u,w).
```
This is linear on tree laws since the total used is the actual final length of each record. On the mixture with 2m+d leaves after q−2 normalized deletions, D(m,m) gives q(q−1)e_q.

If d=0, then q≥3. The first q−2 deletions give e_p up to that order. Apply one more m length test to the resulting mixture on 2m leaves. Its mass is positive exactly if at least q−1 largest branches existed. With fewer branches there are too few possible deletions or the final 2m residual has no m-cut. With q−1 branches regard the remaining m leaves as a single virtual branch of stem zero, since they comprise smaller branches. For a retained pair i,j the final test yields
```
w (a_i+a_j)(U_i+U_j),   w=product of all other stems.
```
Both orientations of the balanced cut contribute. The sum of masses is 2(q−1)e_{q−1}. Using half the mass weighted by the pair total before the last test and subtracting the integrated distal totals yields
```
sum_{i<j} w(a_i+a_j)^2 = e_1 e_{q−1} + q(q−2)e_q.
```
The pair total is the sum of both distal totals and both stems. The equality follows by expansion, including when one stem is zero. This identifies the multiset of positive stems and r in every case. If r=1 use Section 2. Henceforth r≥2.

### A common factor and a selectable group

Write Q for the full rooted polynomial. Any individually identified m-arm finishes the argument. In fact Q−U has degree ≤m and zero constant, and a common factor of Q and Q' of degree ≥m and constant 1 forces equality.

Here is a second sufficient condition. Suppose a common test weight is positive on a nonempty group of m-arms, zero elsewhere, and the number g of positive arms is known with g≤r−2. This includes filtering the ordinary length test by the loss Z_i. Delete g, then separately g−1 of the group, normalizing masses. This gives the law U_D on the remainder D and the average U_{D+i} on it plus one arm of the group, with weights inversely proportional to the deletion weights. Let bars indicate those averages. We know
```
mean U_{D+i}=U_D+mean U_i−1+(P_D−1)(mean P_i−1).
```
The degree of U_D is at least 2m. Replacing P_D by U_D costs only degree ≤2m after multiplication. A difference in mean P_i therefore gives a difference of degree ≥2m+1, since its constant is fixed. Once mean P_i agrees, a difference in P_D produces degree ≥m+1, which cannot cancel against mean U_i. Hence P_D agrees, a common factor sufficient for reconstruction.

For r≥3, if the Z_i are not all equal, choose a smallest group according to Z_i, of size at most r/2. Its multiplicity is detected by repeated deletion, up to the cap r−2. For r≥5 a smallest group is strictly below that cap. For r=4 either a singleton is detected or both groups have size two (with positive residual one more deletion is available). For r=3 and positive residual the cap is actually two. With no residual the known full total distinguishes which of two Z values repeats. Thus the condition applies.

## 5. A large residual or two maximal branches

### 5.1. h>m, an optional shortcut

The Lean induction uses the argument in Section 5.2 for any h>0 when r=2, and Sections 7–9 for any h>0 when r≥3. The following alternative also covers large residuals.

We can perform r deletions, recovering U_R. After r−1 deletions we have the average law on the residual plus one i with weights w_i proportional to 1/a_i. After p=0,...,r−1 normalized deletions, apply the complement length test to get
```
sum_i a_i e_p(a excluding i) U_i.
```
These weights are polynomials in a_i with zero constant and leading coefficient ±1 in degree p+1, so interpolation on the positive stems gives sum_i w_i U_i even for repeated values. Thus we know
```
mean U_{R+i}−U_R−mean U_i+1 = (P_R−1)(mean P_i−1).
```
The difference P_R−U_R has degree <m. At y=1 the two factors become Q_h=(1+x)^h−1 and Q_m respectively. At a first differing Taylor order in y−1 of P_R between candidates, the difference at that order must be divisible by Q_h/gcd(Q_h,Q_m), of degree h−gcd(h,m)≥m. Indeed lower orders of the other factor agree by cancellation and polynomial gcd follows from Euclidean division of the exponents. This is impossible since the difference has degree <m. Thus P_R is a common factor of sufficient degree.

### 5.2. r=2 and h>0

Write a,b for the two stems and R for the residual rooted word sum. The complement primitive test gives the sum of the two planted projections on m+h leaves, planted via a and b respectively. The usual m length test gives the sum of the corresponding unrooted laws weighted by a and b respectively. In each complement the only size-m child is the other whole arm, since residual branches are strictly smaller. Apply the first-step identity of Section 2 with d=h to these sums. The observable result is
```
2[(a+b)R − a σ_b R − b σ_a R].
```
The least total gives R since the stems are positive. Therefore both P_R and U_R are known. Set X=P_1−1, Y=P_2−1 and H=P_R.

If Z_1 differs from Z_2 the m length test filtered by total loss gives the individual stems with their labels and U_{1+R},U_{2+R}. Also aU_1+bU_2 is known by the complement test. From
```
U_{1+R} = U_1+U_R−1+(H−1)X
```
and its counterpart obtain aX+bY, since H−1 is nonzero. Subtract the two residual laws from U and add back U_R to get HXY. Thus the unordered pair aX,bY is known. Their values at y=1 attach the weights if needed, identifying Q.

If both Z values equal Z, the complement test retains U_i at total Z−a_i. Thus U_1 and U_2 are separated for distinct stems, and their sum is known for equal stems. The ordinary m test now yields bX+aY. Subtracting all individual unrooted contributions from U gives HXY+(H−1)(X+Y). For a=b these suffice by sum and product. Otherwise a nonzero difference in X between candidates would imply
```
H(aY−bX')=(b−a)(H−1)
```
by using the common weighted sum and cancelling the difference. This contradicts divisibility by the nonconstant H. Hence Q is recovered.

For what follows assume r≥3. By Section 4 all Z_i can be assumed equal to Z. In particular the complement length test at any stage with more than 2m leaves separates the sums of U_i within each stem class, by the retained total Z−a_i.

## 6. Equal stems and no residual

Here all a_i=s. Products of words are shuffle products. Write H for the maximum height at the center, ∂ for removal of initial H, D_i=∂F_i. The m primitive test gives sum p_i, hence H and sum D_i. We have ∂D_i=0. Uniformly delete to any number of surviving arms from 2 to r.

On residual triples apply the final 2m Lie test. The complement of the retained arm has rooted word sum F_i F_j with s added to the first letter. Reading H+s gives B_1=sum_j F_j e_1(D excluding j) up to known multiplicity. Applying ∂ yields 2e_2(D). For each k≥3 retain k arms uniformly and restrict to initial distance 2H, keeping the rest of the word and using permutation counts. This gives ∂²e_k(F), since precisely the pairs at height H in distinct arms have that distance. Further differentiation gives e_k(D) and
```
B_{k−1}=sum_j F_j e_{k−1}(D excluding j)
```
by dividing the k-th and (k−1)-st derivatives by their factorials. Thus the multiset D is known. In comparisons match D_i across candidates. It follows that
```
sum_j ΔF_j product_{l≠j}(t−D_l) = t^{r−1} Δsum_j F_j.
```
If any nonzero D repeats, evaluation there identifies sum F_j. Thus sum P_j is known, as is sum U_j by the complement test, so Section 1 gives Q. A single zero D identifies its F_i by evaluation at zero, again enough. If at least two vanish, delete all positive D arms by testing for H followed by arbitrary gains (use constant-one tests in the bracket). Apply the selectable group argument of Section 4. The same reasoning works with the rooted subset polynomials decoded from D_i in place of D_i in this interpolation. They vanish exactly for zero D_i by nonnegativity, and the decoder respects shuffle on the homogeneous sums used here. This is the version used in Lean.

It remains to handle all D_i nonzero and distinct. Applying any m-letter Lie derivation to B_k kills each D factor of length m−1. Thus sum_j p_j e_k(D excluding j) is known for k=1,...,r−1 and also for k=0 by the original test. Polynomial interpolation at each D_i identifies every p_i. These projections are pairwise nonproportional by their common positive stem weight and distinct D_i.

Set B_i=P_i−1, now using polynomial notation. For a linear functional λ set z_i=λ(p_i). For a surviving set J of at least two arms, subtract 1 and sum_{i in J}(U_i−1) from its unrooted polynomial. The result is the sum of products of B_i over all subsets of J of size at least two. The subtraction is possible on every weighted aggregate after successive z-deletions. The complement test gives the required sum multiplied by s, or by 2s for a surviving pair. Thus on summing over numbers of deletions we obtain exactly the part of product_i(B_i+1+z_i) having at least two B factors. Since a constant weight is available we can translate λ to remove the 1. We know product B_i and all e_k(z_i/B_i) through k=r−2.

Work over the rational function field in y. The B_i have leading coefficient y^Z, a unit in the integrally closed ring of rational Laurent polynomials in y. They specialize at y=1 to the same squarefree polynomial (1+x)^m−1. Thus each monic irreducible factor f belongs to that Laurent ring adjoined x and occurs at most once in each B_i. Its multiplicity k in the full product is the number of incident arms. If k≤r−2, multiply e_k(z_i/B_i) by f^k and reduce at f in the residue field. Only the term on precisely the incident arms remains, a nonzero scalar times the product of their z_i. To decide if a particular arm is incident, choose a test vanishing on that arm and no other one. Such a test exists by subtracting a multiple of the constant stem test from a generic separating test. The reduced expression vanishes exactly for an incident mark. If k=r−1, multiply e_1 by f and reduce. Only incident arms remain with multipliers f/B_i. Clear the remaining denominators B_i/f in this quotient before setting y=1. They specialize to the same polynomial coprime to the specialization of f by squarefreeness. Thus the sum of the incident z_i is known and identifies the missing index. For k=r there is no ambiguity. The leading coefficients being fixed, every B_i is determined, proving reconstruction.

## 7. Positive residual, preliminary recovery

For any r≥3 when h>0, first use the length weights to retain just two largest branches and the residual. Section 5.2 recovers R itself on this mixture. Indeed the identity there sums, over the remaining pairs i,j, terms
```
2 w_ij [(a_i+a_j)R − a_i σ_{a_j}R − a_j σ_{a_i}R],
```
where w_ij is the product of all stems except those two. Hence the least total term gives R multiplied by a known positive scalar, since the stem multiset is known. This gives P_R and U_R by rooted reconstruction.

If all stems are equal, delete uniformly to one survivor. We know the average U* on it plus the residual and mean U_i from the complement test. Thus
```
U*=U_R+mean U_i−1+(P_R−1)(mean P_i−1)
```
determines mean P_i by cancellation. The correction identity of Section 1 gives Q. It remains to address unequal stems, with or without a residual.

## 8. Distinguishing maximal arms by primitive projections

Here r≥3, all Z_i equal Z, and there are at least two distinct stem lengths. Group the m-arms by their known stem lengths. In the complement length test the retained total equals Z−a_i, so we can restrict to any stem class. Do this after t deletions weighted by z_i=λ(p_i). For t from zero through b, where b=r−2 for h>0 and b=r−3 for h=0, we still have more than 2m leaves at that test. Dividing out the known stem and factorial gives
```
sum_{i in class} U_i e_t(z excluding i).
```
Since e_j(z) is known up to this order from deletion masses, these determine sum U_i z_i^t in each class by triangular inversion. Indeed e_t(z excluding i)=sum_{j=0}^t (−z_i)^j e_{t−j}(z). Thus both the power sums of z_i and their U_i-weighted versions are known through b within each class.

Here is a uniform way to obtain the possible missing moment at t=r−2 when h=0. For a set E of indices put
```
M_l(E) = sum_{i in E} a_i e_l(z on E minus i),
H_l(i) = M_l(E minus i) + a_i e_l(z on E minus i).
```
Take E to be all arms. We know M_l(E) for l<t by summing the class measurements with weights a_i. After t deletions, apply the length test to the last pair and sort by the retained stem as before. A surviving pair i,j contributes a_i+a_j for each of its two choices of retained arm. Hence the measured class mass is the sum of H_t(i) in that class. Its total over all classes is 2M_t(E). Now H_0(i)=M_0(E), and for l≥1,
```
H_l(i) = M_l(E) − z_i H_{l−1}(i) + a_i z_i e_{l−1}(z on E minus i).
```
Indeed, separate the monomials in M_l(E) using z_i. Thus H_t(i), within a single class, is a polynomial in z_i of degree at most t with known coefficients and coefficient of degree t equal to (−1)^t(M_0(E)−t a_i). This is nonzero for any proper class of size at least t since all stems are positive. We obtain the power sum at degree t for each such class by subtracting the known lower powers. This covers the case r=3, t=1 as well.

A singleton class now gives p_i and U_i, so Section 2 and the common factor criterion finish. Otherwise every class has cardinality d≤r−2. By Newton's identities the power sums through d determine the multiset of scores in the class for every λ.

Choose λ separating the distinct p_i and also the distinct normalized projections p_i/a_i among the two candidates, which is possible by avoiding finitely many proper hyperplanes. Since the U-weighted powers are known through at least d−1, interpolation gives the sum of U_i in each class with any given p_i. A p_i occurring just once identifies that arm as before. The stem itself is a functional of p_i, so equal projections always lie in the same class.

Now all projections repeat. Normalize each by its positive stem. If there are two or more distinct normalized projections, choose a linear functional with a unique minimum on the finite set of distinct normalized projections. Subtract its minimum times the stem functional when acting on the original p_i. This gives deletion weights vanishing on at least two arms and positive on the rest. All multiplicities are known. Section 4 applies. It remains only to handle the case p_i=a_i p for a common p.

## 9. Proportional projections and unequal stems

All heights are then the same H, since the highest first gain is detected by the primitive projection. Moreover ∂_H F_i=a_i D for one known nonzero D. Set G_i=F_i/a_i. Normalized deletions with weights a_i yield a mixture with weights proportional to the product of 1/a_i over the surviving indices. We use the exact inverse products by dividing out the known product of all stems.

### 9.1. Positive residual

R is already known by Section 7. Let M be the maximum of H and the residual height. Set ∂=∂_M, T=∂R, and D*=∂G_i, either D or zero. Retain k+1 maximal arms for k=1,2 and apply the complement test, sorting by the retained stem a_i via Z−a_i. The exposed planted sum for that i is obtained from the rooted shuffle product of the other k arms with R by adding a_i to the first letter. Thus reading M+a_i and multiplying back by a_i to cancel the retained inverse weight gives, averaged over i in each stem class,
```
C_{i,k} = ∂ [ R sum_{|J|=k, i outside J} product_{j in J} G_j ].
```
For k=1 this is T sum_{j≠i}G_j+(r−1)R D*. If T is nonzero, cancellation gives the class averages of the sums excluding i. If T=0 then D*=D and k=2 gives (r−2)R D sum_{j≠i}G_j, with the same conclusion. Summing with class multiplicities first gives the total sum of G_j, then every class average of G_i. Hence we have sum F_i and sum P_i. Together with the observed sum U_i and the known residual, this gives Q.

### 9.2. Empty residual

For 1≤k≤r−2 retain k+2 arms and restrict to first distance 2H as in Section 6. With the inverse weights the resulting suffix word sum is
```
∂_H² e_{k+2}(G) = (r−k)(r−k−1) D² e_k(G).
```
Indeed each derivative removes one different arm's first H and ∂_H G_i=D. Cancel in the shuffle domain, then convert rooted word sums into subset polynomials. This identifies e_k(B) for B_i=P_i/a_i.

For k=r−1,r use the inverse-weighted survivor laws. The difference between centered and unrooted polynomials is a sum of single-arm corrections of degree at most m. Consequently when comparing two candidates, the coefficients of
```
product_i (t−B_i) − product_i (t−B′_i)
```
have x-degree at most m and only the constant and linear coefficients in t can remain. At t=B_i this gives degree at most 2m. Our retained classes have size at most r−2, so at least two opposing factors B_i−B′_j have different stems and degree m by setting y=1. There is at least one same-stem factor, since the classes agree. Each such factor vanishes at x=0 and has positive degree unless it vanishes identically. The product would therefore have degree greater than 2m unless one of these factors vanishes. This identifies a common rooted arm polynomial and proves equality of Q by Section 4.

This exhausts the nonbalanced cases. All inductions used strictly smaller leaf counts, and the full centered polynomial or the individually identified sides in each case give the required length-preserving isomorphism. This proves the theorem. ∎
