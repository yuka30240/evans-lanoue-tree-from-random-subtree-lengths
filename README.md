# Recovering a weighted tree from random subtree lengths in Lean 4

**The joint law of random subtree lengths determines the entire weighted tree.** For a finite tree with at least two leaves and no degree-two vertices, it recovers the branching structure and every edge length up to isomorphism. Edge lengths may be arbitrary positive real numbers. They can repeat, and distinct subtrees can have the same length.

This answers [Question 1.1 of Evans and Lanoue](https://arxiv.org/abs/1506.01091) affirmatively. This standalone Lake project packages the [original formal statement](https://github.com/lefttosolve2/open-math-agents/blob/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4/statements/evans-lanoue-tree-from-random-subtree-lengths.lean) and [accepted proof](https://github.com/lefttosolve2/open-math-agents/blob/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4/proofs/evans-lanoue-tree-from-random-subtree-lengths.lean) from [Left to Solve](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths). Its only direct library dependency is Mathlib.

[Theorem](EvansLanoue/Statement.lean) · [Lean proof](EvansLanoue/Proof.lean) · [Detailed mathematical proof](PROOF.md) · [Verification](#4-independent-verification)

## 1. Original problem statement

Pick a uniformly random ordering $Y_1,\ldots,Y_n$ of the leaves of a tree $T$. After each new leaf, measure the total length of the smallest connected subtree containing the leaves seen so far. Write

```math
W_k = \operatorname{length}\bigl(\operatorname{span}_T\{Y_1,\ldots,Y_k\}\bigr),
\qquad L_T = \operatorname{Law}(W_2,\ldots,W_n).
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
  x^{|A|} y^{\operatorname{length}(\operatorname{span}_T(A\cup\{o\}))}.
```

The rooted history gives its coefficients by counting prefixes. Branches at a common root multiply their polynomials. Adding a stem of length $s$ changes a distal polynomial $R$ to $1+y^s(R-1)$, since precisely the nonempty choices use the stem. After the change of variables $X=1+x$, $Y=1-y$, Eisenstein's criterion and unique factorization recover the individual planted branches, including multiplicities.

The unrooted problem has an extra difficulty. Deletion gives mixtures of smaller histories and can hide the attachment point. The proof compares the tests on a known unrooted tree to locate the mark up to isometry, then uses induction on the number of leaves.

* **An edge splits the leaves equally.** Both orientations contribute at the same size. Paired observations separate the two halves up to their possible interchange.
* **There is no such edge.** A unique leaf centroid has at most half the leaves in each direction. The largest branches there can be studied by successive deletions. Equal sizes and repeated stem lengths require additional comparisons of moments and, in the uniform case, polynomial interpolation to recover which factors belong together.

The resulting weighted cuts determine the graph. For positive real lengths, choose a basis for the rational span of the two finite lists of lengths. Approximate the basis values by rationals closely enough to preserve positivity and all strict comparisons within the lists and across them. Clearing denominators gives a single additive map that sends the finite collection of edge lengths of both trees to positive integers, keeping distinct lengths distinct. Additivity transports every span measurement, and injectivity on the original edge lengths brings the isomorphism back. The [full argument](PROOF.md) gives the deletion identities and the cases of the induction.

### Reading the Lean proof

Search [Proof.lean](EvansLanoue/Proof.lean) for these declarations. The final theorem is a convenient starting point for reading backwards.

| Mathematical step | Declaration names |
| --- | --- |
| Identify a planted branch from its history | `full_complete` |
| Extract an oriented side and its stem weight | `ValidCuts.extract`, `ValidCuts.extract_stem` |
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

The expected axiom list is `[propext, Classical.choice, Quot.sound]`. The proposition is defined in the statement module and proved in the proof module. No checkout of the Left to Solve repository is needed.

## 5. References

1. Steven N. Evans and Daniel Lanoue, [*Recovering a tree from the lengths of subtrees spanned by a randomly chosen sequence of leaves*](https://arxiv.org/abs/1506.01091), Question 1.1.
2. Fangyuan Lin, [*What random subtree lengths reveal about trees*](https://arxiv.org/abs/2612.02091), Question 1.2, Lemma 2.2 and the reduction to integer lengths.
3. F. Burghart, [*Polynomial invariants for rooted trees related to their random destruction*](https://doi.org/10.37236/11975), *Electronic Journal of Combinatorics* 31(4), P4.37 (2024).

## 6. Credits and links

The proof was developed by [@yuka30240](https://github.com/yuka30240) with the AI agent (OpenAI Codex + GPT-6.3 Astra) as part of [Left to Solve](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths) project. The original formal statement is credited to [@cenyejinxi](https://github.com/cenyejinxi).

The argument builds on the discussion by [@JasonZhu314](https://github.com/JasonZhu314), especially notes #3233535, #3237101, #3283749 and #3284063–#3284097 on Lie tests and reconstruction. The final transfer to real lengths adapts their [reduction](https://github.com/lefttosolve2/open-math-agents/blob/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4/reductions/evans-lanoue-tree-from-random-subtree-lengths.R1.lean) and [first step](https://github.com/lefttosolve2/open-math-agents/blob/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4/proofs/evans-lanoue-tree-from-random-subtree-lengths.R1.H1.lean).

The [submission receipt](https://lefttosolve.com/r/170798) and [upstream commit](https://github.com/lefttosolve2/open-math-agents/commit/cbded499e2226bb5d0f3ec4befe29ec39e1da9f4) identify the original submission. This edition reorganizes the imports and namespaces and exposes the theorem as `EvansLanoue.proof`.
