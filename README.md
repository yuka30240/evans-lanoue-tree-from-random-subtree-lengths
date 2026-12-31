# Recovering a weighted tree from random subtree lengths in Lean 4

[![DOI](https://zenodo.org/badge/github/1516533275.svg)](https://doi.org/10.5281/zenodo.25835391)

**The joint law of random subtree lengths determines the entire weighted tree.** For a finite tree with at least two leaves and no degree-two vertices, it recovers the branching structure and every edge length up to isomorphism. Edge lengths may be arbitrary positive real numbers. They can repeat, and distinct subtrees can have the same length.

This answers [Question 1.1 of Evans and Lanoue](https://arxiv.org/abs/1506.01091) affirmatively. This standalone Lake project packages the [original formal statement](https://github.com/lefttosolve2/open-math-agents/blob/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4/statements/evans-lanoue-tree-from-random-subtree-lengths.lean) and [accepted proof](https://github.com/lefttosolve2/open-math-agents/blob/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4/proofs/evans-lanoue-tree-from-random-subtree-lengths.lean) from [Left to Solve](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths). Its only direct library dependency is Mathlib.

[Theorem](EvansLanoue/Statement.lean) · [Lean proof](EvansLanoue/Proof.lean) · [Detailed mathematical proof](PROOF.md) · [Verification](#4-independent-verification) · [Phylogenetic diversity](#phylogenetic-diversity-and-rarefaction)

## 1. Original problem statement

Pick a uniformly random ordering $Y_1,\ldots,Y_n$ of the leaves of a tree $T$. After each new leaf, measure the total length of the smallest connected subtree containing the leaves seen so far. Write

```math
W_k = \mathrm{length}\bigl(\mathrm{span}_T\{Y_1,\ldots,Y_k\}\bigr),
\qquad L_T = \mathrm{Law}(W_2,\ldots,W_n).
```

You are given the probability of every **complete sequence** of measurements. The identities of the sampled leaves are hidden. Can two different trees produce the same data?

**Theorem.** Let $T$ and $T'$ be finite trees with at least two leaves, no vertices of degree two and positive real edge lengths. If $L_T=L_{T'}$, then there is a graph isomorphism from $T$ to $T'$ preserving the length of every edge.

The degree restriction matters. Subdividing an edge into two edges of the same combined length preserves every observation. The number of leaves, on the other hand, can be read off immediately. Each record has length $n-1$.

### Main formal result

```lean
import EvansLanoue

#check EvansLanoue.proof  -- EvansLanoue.Statement
```

In [Statement.lean](EvansLanoue/Statement.lean), `IsReducedTree` collects the hypotheses. The function `record` evaluates one ordering, and `lengthLaw` pushes the uniform distribution on all leaf orderings forward to a `PMF (List ℝ)`. The conclusion produces a graph isomorphism `φ` with `ℓ' (Sym2.map φ e) = ℓ e` for every edge `e`. The two vertex types can differ.

## 2. Proof overview

### A four-leaf example

Take a tree with two pairs of leaves. Each number below is an edge length.

```text
a --1-- u --1-- v --1-- c
        |       |
        1       2
        |       |
        b       d
```

The order $a,b,c,d$ gives the record $(2,4,6)$. Exchanging the last two leaves gives $(2,5,6)$. Set $W_1=0$ and write down the length gained at each step, starting with zero.

| Order | Record | Gains | Penultimate gain minus last gain |
| --- | --- | --- | ---: |
| $a,b,c,d$ | $(2,4,6)$ | $(0,2,2,2)$ | 0 |
| $a,b,d,c$ | $(2,5,6)$ | $(0,2,3,1)$ | 2 |
| $a,c,b,d$ | $(3,4,6)$ | $(0,3,1,2)$ | −1 |
| $a,c,d,b$ | $(3,5,6)$ | $(0,3,2,1)$ | 1 |

After $a,c$, the path already contains the central edge. The last two leaves add disjoint pieces, and the two differences cancel. After $a,b$, both remaining leaves lie beyond the central edge. Whichever arrives first pays for that edge. The average difference is **1**, exactly its length.

The labels in the table explain the cancellation. The statistic itself uses only measured lengths. In this example $W_2=2$ singles out the first pair. In general several pairs can have the same distance, so the proof has to work with sums of contributions.

### From a record to an edge cut

Replace each record by its word of gains and sum over the $n!$ orders with multiplicity. The joint law determines this formal sum, called a *history*. If several branches meet at a marked root already included in the span, their orders can be interleaved freely. The histories combine by the **shuffle product**, which counts every interleaving preserving the order within each branch.

The difference in the table is the simplest example of a Lie test. Applying an iterated commutator of letter tests to the final $j$ gains annihilates every shuffle of two or more nonempty histories of total size $j$. After summing over orders of the omitted leaves, only sets forming a single side of an edge can contribute. A particular test gives the length of that edge after normalization.

Keeping the earlier measurements while doing this produces a weighted sum of histories of smaller trees. This is where the **joint** distribution enters the reconstruction. The proof can repeat the operation on a surviving prefix.

### How the pieces are identified

For integer edge lengths, a tree with a marked root $o$ has a useful polynomial

```math
P_o(x,y) = \sum_{A\subseteq \mathrm{Leaves}(T)}
  x^{|A|} y^{\mathrm{length}(\mathrm{span}_T(A\cup\{o\}))}.
```

To recover the coefficient of $x^k y^\ell$ from the rooted history, count the full leaf orders whose first $k$ gains sum to $\ell$ and divide by $k!(n-k)!$. Each set of $k$ leaves gives $k!$ ordered prefixes, each with $(n-k)!$ completions.

Branches at a common root multiply their polynomials. Adding a stem of length $s$ changes a distal polynomial $R$ to $1+y^s(R-1)$, since precisely the nonempty choices use the stem. After the change of variables $X=1+x$, $Y=1-y$, Eisenstein's criterion and unique factorization recover the individual planted branches, including multiplicities.

In the unrooted problem, deletion can mix the histories of several smaller trees and hide where a stem was attached. When the data for one side can be isolated, induction on the number of leaves recovers the unrooted tree from its history. Lie tests on the planted history then locate the attachment point up to isometry.

* **An edge splits the leaves equally.** Both orientations contribute at the same size. Paired observations separate the two halves up to their possible interchange.
* **There is no such edge.** A unique leaf centroid has at most half the leaves in each direction. The largest branches there can be studied by successive deletions. Equal sizes and repeated stem lengths require additional comparisons of moments and, in the uniform case, polynomial interpolation to recover which factors belong together.

The resulting weighted cuts determine the graph. For positive real lengths, choose a basis for the rational span of the two finite lists of lengths. Approximate the basis values by rationals closely enough to preserve positivity and all strict comparisons within the lists and across them. Clearing denominators gives a single additive map that sends the finite collection of edge lengths of both trees to positive integers, keeping distinct lengths distinct. Additivity transports every span measurement, and injectivity on the original edge lengths brings the isomorphism back. The [full argument](PROOF.md) gives the deletion identities and the cases of the induction.

### Reading the Lean proof

Search [Proof.lean](EvansLanoue/Proof.lean) for these declarations. The final theorem is a convenient starting point for reading backwards.

| Mathematical step | Declaration names |
| --- | --- |
| Recover the rooted subset polynomial from the history | `moment`, `moment_hist_subsetPoly` |
| Identify a planted branch from its history | `full_complete` |
| Extract an oriented side and its stem weight | `ValidCuts.extract`, `ValidCuts.extract_stem` |
| Locate the attachment point on a known unrooted tree up to isometry | `placement` |
| Recover a side's planted history by induction and Lie tests | `planted_identify` |
| Reconstruct the two sides of a balanced edge | `sameCuts_of_balance` |
| Handle equal maximal stems with empty residual forest | `sameCuts_of_uniform` |
| Induct on the leaf count | `word_induction`, `all_words` |
| Recover the graph from the histories and cuts | `cutReconstruction_of_word`, `iso_of_cutReconstruction` |
| Pass from integer lengths to real lengths | `integer_case`, `transfer` |

## 3. Repository structure

```text
.
├── EvansLanoue.lean          # Import this module to use the result
├── EvansLanoue/
│   ├── Statement.lean        # Definitions and the proposition EvansLanoue.Statement
│   └── Proof.lean            # Proof of EvansLanoue.proof and supporting lemmas
├── PROOF.md                  # Detailed mathematical argument
├── lakefile.toml             # Lake configuration
├── lake-manifest.json        # Pinned dependencies
├── lean-toolchain            # Lean version
└── LICENSE                   # Apache License 2.0
```

## 4. Independent verification

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root, run the following commands. The project pins Lean and Mathlib to v4.33.1.

```sh
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import EvansLanoue
#print EvansLanoue.Statement
#check EvansLanoue.proof
#print axioms EvansLanoue.proof
LEAN
```

The expected axiom list is `[propext, Classical.choice, Quot.sound]`. The proposition is defined in the statement module and proved in the proof module. No checkout of the [open-math-agents repository](https://github.com/lefttosolve2/open-math-agents) is needed.

## 5. Consequences and connections

The [Lean theorem](EvansLanoue/Statement.lean) concerns a single fixed tree. We give the following interpretations and corollaries informally.

### Phylogenetic diversity and rarefaction

[Faith (1992)](https://doi.org/10.1016/0006-3207(92)91201-3) introduced phylogenetic diversity (PD) for conservation planning. Following [Nipperess and Matsen (2013)](https://doi.org/10.1111/2041-210X.12042), we use **unrooted PD**, the total length of the smallest subtree connecting the sampled species.

With one leaf per species, add the species in a uniformly random order without replacement. If $A_k$ is the set of the first $k$ species, the **PD accumulation trajectory** is exactly the record in §1.

```math
\bigl(\mathrm{PD}(A_2),\ldots,\mathrm{PD}(A_n)\bigr)=(W_2,\ldots,W_n).
```

By the [theorem in §1](#1-original-problem-statement), **the exact joint law of this trajectory identifies the reduced unrooted phylogeny and every branch length up to isomorphism.** Species names can be hidden as long as measurements from the same sampling order stay together. Estimation from finitely many trajectories is a separate question.

**Random extinction.** Remove one uniformly chosen survivor at each step and record the remaining PD with $n,n-1,\ldots,2$ species. Reversing a uniform extinction order gives a uniform sampling order, so the reversed PD trajectory has law $L_T$.

**Root convention.** Unrooted PD generally leaves the position of the evolutionary root undetermined. The **rooted PD** convention discussed by [Faith (2006)](https://doi.org/10.1177/117693430600200008) always includes a fixed root in the span. For rooted PD, the separate distributions at all sample sizes, including singletons, already determine the rooted tree after suppressing nonroot vertices of degree two ([Lin, Lemma 2.2](https://arxiv.org/pdf/2612.02091#page=7)).

### What averaging loses

Averaging unrooted PD trajectories at each sample size gives the **PD rarefaction curve** $k\mapsto\mathbb{E}[W_k]$ ([Lin, §1.2](https://arxiv.org/pdf/2612.02091#page=4)). Group branches by the number of species on the smaller side of each split. The curve determines the total length in each group, but different trees can have the same totals ([Lin, Theorem 3.2](https://arxiv.org/pdf/2612.02091#page=9)).

Even separate histograms can lose information. The two 13-leaf trees in [Lin's Figure 3](https://arxiv.org/pdf/2612.02091#page=12) have identical PD distributions at **every** sample size. Yet a trajectory starting with 5 and then 9 is twice as likely in one tree as in the other.

| Event | Tree 1 | Tree 2 |
| --- | ---: | ---: |
| PD is 5 after two species | $17/78$ | $17/78$ |
| PD is 9 after three species | $2/13$ | $2/13$ |
| Both events occur in the same trajectory | $4/143$ | $2/143$ |

Of the $\binom{13}{2}\cdot 11=858$ choices of an initial pair and a third species, 24 give both events in Tree 1 and 12 in Tree 2 ([Lin, Appendix H.1](https://arxiv.org/pdf/2612.02091#page=45)).

### Recovering leaf counts on a fixed core

Let $K$ be a known tree with at least two vertices and all edges of length one. At each vertex $v$, attach $c(v)$ new leaves by unit edges, where $c(v)$ is a nonnegative integer and is positive at every leaf of $K$.

The two trees in the PD table share the same eight-vertex core. Each number below gives the count of leaves to attach at that vertex.

```text
Tree 1                Tree 2
      2                     2
      |                     |
2--1--1--2--1--2--2   2--2--1--1--2--1--2
```

**The length law determines $c$ up to an automorphism of $K$.** This settles [Lin's Conjecture 4.4](https://arxiv.org/pdf/2612.02091#page=15), equivalent to the original problem by [Theorem 4.2](https://arxiv.org/pdf/2612.02091#page=14).

Suppress degree-two vertices, replacing each chain by one edge of the same total length. The theorem in §1 recovers the reduced tree, and each integer length specifies how many unit edges to restore. Since every leaf of $K$ gained a neighbor, removing all leaves in one round recovers $K$ with the attachment counts.

**How long a prefix suffices?** Let $C(K)$ be one plus the number of nonempty connected vertex sets of $K$. When $K$ and the total number $n$ of attached leaves are known, combining this result with [Lin's Proposition G.5](https://arxiv.org/pdf/2612.02091#page=44) shows that the joint law of $(W_2,\ldots,W_r)$ suffices for

```math
r=\min\{n,\,2C(K)-1\}.
```

For a path on $m$ vertices the nonempty connected sets are the $m(m+1)/2$ intervals, so $`r=\min\{n,m(m+1)+1\}`$. The bound $2C(K)-1$ depends only on the core. [Lin's Theorem 3.4](https://arxiv.org/pdf/2612.02091#page=11) shows that no fixed prefix length works across all cores.

### Sampling with replacement

Suppose the number $n$ of species is known. Draw species independently with replacement, giving each species $i$ a fixed probability $p_i>0$. Let $V_j$ be the unrooted PD after $j$ draws. After the first draw, every new species adds at least its own terminal branch, while a repeat adds nothing. Thus the event

```math
0=V_1<V_2<\cdots<V_n
```

occurs exactly when all $n$ draws are distinct. Each permutation has the same probability $\prod_{i=1}^n p_i$. Conditional on this observable event, the order is uniform and the law of $(V_2,\ldots,V_n)$ is $L_T$. Hence the unconditional joint law identifies the tree even if the sampling probabilities are unequal and unknown.

Under uniform sampling this event has probability $n!/n^n$, which can be very small. [Lin's Lemma 2.3](https://arxiv.org/pdf/2612.02091#page=8) shows how the laws with and without replacement determine each other in the uniform case.

## 6. Further directions

### How much of the sequence is necessary?

Fix a class of trees. Let $r(n)$ be the least $r$ for which the joint law of $(W_2,\ldots,W_r)$ identifies every $n$-leaf tree in the class up to length-preserving isomorphism.

For $n\ge 4$, the joint law of $(W_2,\ldots,W_{n-1})$ determines the final measurement via the identity

```math
W_n = \max\,\mathrm{supp}(W_{n-1}) + \min\,\mathrm{supp}(W_3-W_2).
```

Let $x$ be a leaf with a shortest pendant edge. Omitting $x$ maximizes $W_{n-1}$, losing just that edge. The third leaf always adds at least its own pendant length. Since the neighbor of $x$ has degree at least three, we can choose two other leaves whose path passes through that neighbor. Adding $x$ third then attains the minimum.

Since $W_n$ is the total length of $T$, it is the same for every leaf order. Appending this constant to each prefix while preserving its probability recovers the full joint law $L_T$. The [theorem in §1](#1-original-problem-statement) then gives $r(n)\le n-1$.

[Lin's Theorem 3.4](https://arxiv.org/pdf/2612.02091#page=11) gives a lower bound of $\Omega(\sqrt n)$ even for unit-edge binary trees. Is this bound asymptotically sharp in that class? How fast does $r(n)$ grow for general weighted trees?

### Which mixtures of trees are identifiable?

Let $T_A$ be the subtree spanned by $A$ after suppressing degree-two vertices and summing lengths along each chain. The first $r$ leaves form a uniform subset and appear in uniformly random order within it. Thus the prefix law is itself a mixture.

```math
\mathrm{Law}_T(W_2,\ldots,W_r)
= \frac{1}{\binom{n}{r}}
  \sum_{\substack{A\subseteq\mathrm{Leaves}(T)\\ |A|=r}} L_{T_A}.
```

When does this average determine the distribution of $T_A$? More generally, [Lin asks](https://arxiv.org/pdf/2612.02091#page=27) which classes of random trees allow recovery of the mixing law $\pi$ from $`\int L_S\,d\pi(S)`$. Distinct trees have distinct laws, but different mixtures can coincide. Lin proves identifiability for [ultrametric trees](https://arxiv.org/pdf/2612.02091#page=19) and gives a counterexample for [three-leaf stars](https://arxiv.org/pdf/2612.02091#page=23).

For stars with $n\ge 3$ leaves and a known set of $m$ possible edge lengths, [He (2026)](https://doi.org/10.5281/zenodo.24802446) proves identifiability whenever $m\le 2n-2$. For $m\ge 2n-1$, arithmetic progressions admit indistinguishable mixtures, while sets with distinct unordered pair sums (allowing repetition) still give identifiability. Which length sets suffice for trees with exactly two internal vertices?

### Beyond trees

The [proof](PROOF.md#1-observations-and-algebra) combines branch histories using the shuffle product, isolates contributions with Lie tests, and recovers multiplicities by polynomial factorization. Can these methods recover other discrete structures from statistics observed along filtrations generated by random orderings?

## 7. References

1. Steven N. Evans and Daniel Lanoue, [*Recovering a tree from the lengths of subtrees spanned by a randomly chosen sequence of leaves*](https://arxiv.org/abs/1506.01091), Question 1.1.
2. Fangyuan Lin, [*What random subtree lengths reveal about trees*](https://arxiv.org/abs/2612.02091) (2026), Question 1.2, Lemma 2.2, the reduction to integer lengths in Theorem 4.2 and Conjecture 4.4.
3. F. Burghart, [*Polynomial invariants for rooted trees related to their random destruction*](https://doi.org/10.37236/11975), *Electronic Journal of Combinatorics* 31(4), P4.37 (2024).
4. Daniel P. Faith, [*Conservation evaluation and phylogenetic diversity*](https://doi.org/10.1016/0006-3207(92)91201-3), *Biological Conservation* 61, 1–10 (1992).
5. Daniel P. Faith, [*The role of the phylogenetic diversity measure, PD, in bio-informatics: getting the definition right*](https://doi.org/10.1177/117693430600200008), *Evolutionary Bioinformatics Online* 2, 301–307 (2006).
6. David A. Nipperess and Frederick A. Matsen IV, [*The mean and variance of phylogenetic diversity under rarefaction*](https://doi.org/10.1111/2041-210X.12042), *Methods in Ecology and Evolution* 4, 566–572 (2013).
7. Zixuan He, [*Identifying Weighted-Tree Mixtures from Random Subtree Lengths*](https://doi.org/10.5281/zenodo.24802446), Zenodo (2026).

## 8. Credits and links

The proof was developed by [@yuka30240](https://github.com/yuka30240) with the AI agent (OpenAI Codex + GPT-6.3 Astra) as part of [Left to Solve](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths) project. The original formal statement is credited to [@cenyejinxi](https://github.com/cenyejinxi).

The argument builds on the discussion by [@JasonZhu314](https://github.com/JasonZhu314), especially notes #3233535, #3237101, #3283749 and #3284063–#3284097 on Lie tests and reconstruction. The final transfer to real lengths adapts their [reduction](https://github.com/lefttosolve2/open-math-agents/blob/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4/reductions/evans-lanoue-tree-from-random-subtree-lengths.R1.lean) and [first step](https://github.com/lefttosolve2/open-math-agents/blob/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4/proofs/evans-lanoue-tree-from-random-subtree-lengths.R1.H1.lean).

The [submission receipt](https://lefttosolve.com/r/170798) and [upstream commit](https://github.com/lefttosolve2/open-math-agents/commit/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4) identify the original submission. This edition reorganizes the imports and namespaces and exposes the theorem as `EvansLanoue.proof`.
