# From the manuscript to Lean

The reference is Ruilin Shi’s [six-vertex paper](https://hexagonmath.org/2612.12049v1). The 75 numbered results and the five indexed claims are separate declarations. Unnumbered calculations and observations can occur inside those proofs. The Lean type checks test the chosen formal statements. Reading the TeX alongside them is still necessary to judge whether the interpretation captures the informal mathematics.

## Theorem 1.1

The statement quantifies over every small finite vertex type of cardinality six. It includes nonprime graphs. The four excluded possibilities are isomorphism of the graph or its complement to the six-cycle or to A. The definition of A uses the five-cycle with a sixth vertex joined to the two endpoints of one edge. The host graphs in the EH definition are on finite ordinals. The examples include a transport argument for arbitrary nonempty finite hosts.

The sufficient direction implements the substitution reduction and the census of prime cases up to complementation. For the six-vertex census, the fifteen unordered pairs receive Boolean values. Lean checks the finite case analysis and the proof that it covers an arbitrary six-vertex prime graph. The conclusion used for the classification is coverage. The manuscript’s numerical count of isomorphism types is not a separate result in the index.

The proof then combines the positive prime cases from Sections 3–16. The last input is the domino. Its proof uses the cuts of Sections 13–14, the transfer of Section 15 and the final induced-subgraph argument in Section 16. The necessary direction uses a single obstruction construction and its complements, as required by Sections 17 and 21.

## Counting arguments

Several probabilistic existence steps are expressed as finite sums over functions, tuples or permutations. In Sections 12 and 16 the averaging argument chooses subsets by deletion while preserving an average bound. Section 14 uses conditional expectations and weighted counts. In the proof of Theorem 12.9, retaining half in two successive restrictions gives a quarter at an intermediate step. The final statement retains its original powers. Section 13 uses finite minimization for a pruning estimate. These are choices of proof and retain the indexed conclusions.

## The word construction and Theorem 20.3

The pinned Dai–Ma–Wang–Zhao development supplies six-cycle construction lemmas. The proof keeps the word embedding when applying sampling, so the exclusions and the quantitative bounds hold for the same graph. The argument for A and the transport of the apex under a rotation are included in the local proof. The order of labels in Lemma 17.2 may be infinite. Attained labels can be represented by sets of oriented edges below them.

Section 18 translates the hierarchy to equal partitions and verifies the labels, including rule D. The simultaneous existence statement in Section 19 chooses the hierarchy before the alphabet grows. Lemma 20.1 establishes the degree estimate for the full range of subsets in the statement. The proof of the sample bound in Proposition 20.2 uses the pinned six-cycle construction directly. Its proof can therefore be checked separately from the general degree estimate.

For Theorem 20.3, the argument fixes an integer s at least 2¹⁰⁰¹. It chooses a power lying strictly between the exponents required for the order lower bound and the clique upper bound. Taking the integer part of the corresponding power of t gives both inequalities for all sufficiently large t. The threshold can depend on s. The lower bound uses the base-two logarithm and retains the coefficient 1/16.

Proposition 20.4 has a separate counting proof. It uses a degree estimate on the low-degree subset, counts failures in ordered tuples and applies a clique-doubling argument. The bound is stated for the greatest admissible order.
