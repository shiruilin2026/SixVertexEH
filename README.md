# The Erdős–Hajnal property for graphs on six vertices

**Ruilin Shi** · [Hexagon 2612.12049v1](https://hexagonmath.org/2612.12049v1) · [Paper PDF](https://hexagonmath.org/pdf/2612.12049v1) · [Proof index](ProofIndex.md) · [Verification record](Verification.md)

This repository contains Lean 4 proofs for the 75 numbered results of the paper and five additional claims used in the argument. The proof terms have been checked in a fresh Lean kernel. A separate review of how the formal statements capture the mathematics remains open.

| Result | Statement and proof |
| --- | --- |
| Theorem 1.1 | [Six-vertex classification](Proof27.lean#L1107). A six-vertex graph has the Erdős–Hajnal property exactly when neither it nor its complement is isomorphic to the six-cycle or to a pentagon with a triangle attached along one edge. |
| Theorem 20.3 | [Fixed-threshold lower bound](Proof27.lean#L1090). For fixed integers s ≥ 2¹⁰⁰¹ and all sufficiently large t, one graph satisfies the order bound, both homogeneous-set bounds and every required exclusion. |
| Proposition 20.4 | [Asymmetric Ramsey upper bound](Proof30.lean#L1067). The constant depends only on the size of the excluded graph. |

The [proof index](ProofIndex.md) connects every result to the source line in the paper, its Lean statement and its proof. [Methods](Methods.md) explains the choices of argument, including finite counting and averaging. [Dependencies](Dependencies.md) shows the links between proofs and the six-cycle construction.

## Verify from a checkout

Use Git, Python 3.10 or later and [Elan](https://github.com/leanprover/elan). From the repository root run

```sh
python3 verify.py
```

The command uses the pinned Lean 4.35.0 toolchain. The first run requires internet access to obtain the dependencies and Mathlib cache. For a prepared checkout, `python3 verify.py --no-cache` skips the cache download. The source build can also be run on its own with `lake build`.

The verifier builds both default Lake targets, checks the hashes of the 39 construction modules, and exports the 303 declarations listed in [roots.txt](roots.txt) together with their dependencies. It checks for missing results, unsafe dependencies and unexpected axioms. Finally, `leanchecker` reconstructs the export in an empty kernel environment. The only axioms accepted are `propext`, `Classical.choice` and `Quot.sound`. The generated export stays in the checkout.

To replay the last successful export with the same toolchain, run

```sh
leanchecker --from-export .replay/checked.jsonl
```

## What is checked

| Component | Check |
| --- | --- |
| [AllResults](AllResults.lean) | Axiom dependencies for 80 theorems and name resolution for 140 definitions, structures, instances and abbreviations |
| [StatementCheck](StatementCheck.lean) and [SignatureAudit](SignatureAudit.lean) | Applications to the original formal statements and comparison of the resulting types |
| [DefinitionAudit](DefinitionAudit.lean) | Comparison with [ReferenceDefs](ReferenceDefs.lean) in a separate Lean environment, including the eight structure constructors |
| [BoundaryChecks](BoundaryChecks.lean) | 132 examples and three named supporting proofs |
| [DependencyCheck](DependencyCheck.lean) | Which indexed results and construction modules each proof reaches through its helpers |

The anonymous examples are checked during compilation. The export contains the 80 proofs, 80 applications, 140 declarations and three named supporting proofs. The diagnostic modules supply no assumptions to the proofs. To use the results in Lean, import `SixVertexEH`. The namespace is also `SixVertexEH`.

## Manuscript versions

The TeX source of [Hexagon v1](https://hexagonmath.org/src/2612.12049v1) is the public reference. The original formalization input and the subsequent local revision differ from it only in the status paragraph at the end of Section 21. The local revision has not been deposited. The hashes below are for the uncompressed TeX files.

| Version | SHA-256 |
| --- | --- |
| Hexagon 2612.12049v1, `main.tex` | `3194fab1b498107496dc27513cb2fb60bd330f5c10c9956a0edb94858376204a` |
| Original formalization input | `07a3ec72c3bad382d9b66f019428f7622b781429b17a12dff9ff73931b4236fe` |
| Local revision after v1 | `bbb84199e54e174cd88540b97aec2dc581c42a8bb4392546f3a8655fbc6d0ed9` |

To include a local TeX file in the hash check, run `python3 verify.py --paper /path/to/main.tex`. A matching hash identifies the version. The mathematical interpretation still requires reading the statements alongside the paper.

## Dependencies and acknowledgments

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` and the [Lean six-cycle construction of T. Dai, J. Ma, Y. Wang and Z. Zhao](https://github.com/dct-cell/graph-theory-results/tree/a3a690cb91b5e7598a9222cd6c4045dc8edc2e20/erdos-hajnal/lean) at commit `a3a690cb91b5e7598a9222cd6c4045dc8edc2e20`. Lake obtains both from their original repositories. The word and obstruction arguments use and adapt parts of the six-cycle construction. No redistribution license was identified at the pinned revision. Review the terms for adapted portions and any proposed redistribution of the dependency or kernel export before a public release.

Ruilin Shi directed the investigation. OpenAI Codex assisted with the mathematical arguments, manuscript and Lean development.
