# BCD subtyping on finite shared syntax graphs

This repository contains a research paper and its Lean formalization.
It studies the **ground subtyping problem for Barendregt–Coppo–Dezani (BCD) intersection types represented by finite directed acyclic graphs (DAGs)**. Each graph denotes an ordinary finite BCD type by unfolding its shared subexpressions; no recursive types or unknown type variables are involved.

The paper establishes the following complexity boundaries:

| Representation / fragment | Complexity |
| --- | --- |
| Explicit syntax trees, full BCD | NC¹-hard under uniform AC⁰ reductions; logspace-uniform AC¹ (hence NC²) |
| Shared DAGs, full BCD | coNP-complete |
| Only one input shared, one atom, no ω | coNP-complete |
| Atomic domains, at least one input a tree | Polynomial time |
| Atomic domains, both DAGs and two atoms | coNP-complete |
| Atomic domains, both DAGs and one atom | Polynomial time |
| All arrows return the same atom, both DAGs | P-complete |

The explicit-tree bounds narrow, but do not fully settle, the exact complexity question. All hardness results concern ground subtyping, not unification or inference.

## Contents

| File | Description |
| --- | --- |
| [BCD-DAG.pdf](BCD-DAG.pdf) | Paper |
| [BCD-DAG.tex](BCD-DAG.tex) | Self-contained LaTeX source and bibliography |
| [BCD.lean](BCD.lean) | Formalization and executable checks |
| [lakefile.toml](lakefile.toml) | Lake package configuration |
| [lean-toolchain](lean-toolchain) | Pinned Lean version |
| [LICENSE](LICENSE) | Apache License 2.0 |

## Build

Install Lean via [Elan](https://github.com/leanprover/elan). The toolchain is pinned to **Lean 4.37.1**. The formalization uses only Lean's bundled `Std` library; no external package is required.

```sh
lake build
```

To replay the formalization and print the axiom dependencies and test results directly:

```sh
lake env lean BCD.lean
```

The executable controls report `true`, `false`, and `false` for a valid negative certificate, a certificate missing a required domain comparison, and a certificate containing a false negative claim. The final integer outputs are the node counts of two small compact encodings.

To build the paper using LaTeX, run `pdflatex BCD-DAG.tex` twice, or use `latexmk -pdf BCD-DAG.tex`.

## Formalization

- `Sub` is the inductive declarative BCD relation. The path characterization is proved for that judgment, including the universal type.
- The shared syntax representation is topologically numbered. Path expansion preserves the tree semantics, and domain identifiers strictly decrease along the recursive comparisons used in the proof.
- A table of negative node-pair judgments is sound and complete. The executable Boolean checker and its finite tabulation are verified against the path specification.
- The CNF reduction is proved in both directions. The compact instruction representation has a checked linear node bound and a checked conversion to acyclic graphs with the same denotation.
- The one-sided, one-atom reduction has a verified source tree bound and a verified target DAG construction.
- The layered monotone circuit and perfect alternating formula encodings have checked correctness proofs in the atomic-codomain fragment.
- The abstract heavy-path round schedule and unary transfer composition are verified; the component-pair encoding, logarithmic light-depth bound and uniform circuit construction are paper proofs.

The formalization checks these mathematical results, not a full Turing-machine or complexity-class library. The paper supplies the standard polynomial-time and bit-complexity accounting and uses the classical coNP-completeness of UNSAT. In particular, the recursive reference matching function is not itself a memoized implementation; the locally verified tabulation represents the polynomial computation.

All principal theorems are checked by Lean without admitted proofs or custom axioms. The source prints their standard axiom dependencies. See the paper for definitions, proofs, related work, and the limits of the result.

## License

Apache License, Version 2.0.
