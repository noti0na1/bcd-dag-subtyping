# BCD subtyping: trees and shared representations

This repository contains a research paper and its Lean formalization.
It studies **ground subtyping for Barendregt–Coppo–Dezani (BCD) intersection types** represented by explicit syntax trees or finite directed acyclic graphs (DAGs). Each DAG denotes an ordinary finite BCD type by unfolding its shared subexpressions. Recursive types, type inference, and unification are outside the scope.

## Results

| Representation / fragment | Complexity of subtyping |
| --- | --- |
| Full BCD, explicit bracketed terms | NC¹-hard; logspace-uniform AC¹ (hence NC²) upper bound |
| Full BCD, arbitrarily numbered child-pointer trees | L-hard; logspace-uniform AC¹ upper bound |
| Full BCD, DAGs | coNP-complete |
| Only one input shared, one atom, no ω | coNP-complete |
| Atomic domains, one DAG and one tree | NL-complete |
| Atomic domains, both DAGs and one atom | NL-complete |
| Atomic domains, both DAGs and two atoms | coNP-complete |
| Every arrow returns the same atom, DAGs, even with one tree | P-complete |
| Bounded target-polarity return-path branching, bracketed terms | NC¹-complete |
| Bounded target-polarity return-path branching, arbitrary pointers | L-complete |

The paper also gives parameterized results for the number of extra incoming references versus the number of shared vertices, bounded matching-ambiguity algorithms, and a weighted generalization of the bounded-branching tree fragment. The exact unrestricted explicit-term classification remains open.

### Counting and certificates

- Counting unmatched target path occurrences is #P-complete in the one-atom box fragment, parsimoniously from CNF; the general counting function lies in #P **if and only if NP = UP**, and is in FP^#P.
- Minimizing the number of rows of a valid negative certificate is polynomial-time for disjoint explicit syntax trees. It is NP-complete on DAGs even if every arrow has the same atomic codomain, where subtyping itself is polynomial-time.
- With fixed witness paths and all path lengths at most one, there is a unique least valid witness-preserving subtable. At path length two, minimum row count is already NP-complete.

All claims concern the stated representation, path occurrences, and cost metric. In particular, minimum certificate row count is not a claim about minimum serialized byte length or minimum number of distinct type subexpressions.

## Contents

| File | Description |
| --- | --- |
| [BCD-DAG.pdf](BCD-DAG.pdf) | Paper |
| [BCD-DAG.tex](BCD-DAG.tex) | Self-contained LaTeX source and bibliography |
| [BCD.lean](BCD.lean) | Declarative subtyping, path characterization, graph encodings, negative certificate checker and original hardness constructions |
| [Counting.lean](Counting.lean) | Exact fixed-path certificate predicate, path count, parsimonious occurrence-indexed CNF adapter, and singleton-path reduction |
| [Certificates.lean](Certificates.lean) | Certificate row-budget reductions on concrete DAGs and fixed-witness least-table theorem |
| [Sharing.lean](Sharing.lean) | One-atom subset labels and semantic Hitting Set reduction |
| [PathCounts.lean](PathCounts.lean) | Arithmetic path matching, bounded-ambiguity polynomial identities, and exact independent minimum-cost recurrence |
| [LengthPaths.lean](LengthPaths.lean) | One-atom atomic-domain reverse length inclusion and marked-line order reduction |
| [lakefile.toml](lakefile.toml) | Lake package configuration |
| [lean-toolchain](lean-toolchain) | Pinned Lean version |
| [LICENSE](LICENSE) | Apache License 2.0 |

## Build

Install Lean via [Elan](https://github.com/leanprover/elan). The toolchain is pinned to **Lean 4.37.1**. The formalization uses only Lean's bundled `Std` library; no external package is required.

```sh
lake build
```

The default target builds all six Lean modules. The source prints the axiom dependencies of principal theorems.

To replay a module directly:

```sh
lake env lean Counting.lean
lake env lean Certificates.lean
```

The original executable controls in `BCD.lean` report `true`, `false`, and `false` for a valid negative certificate, one missing a required comparison, and one containing a false negative claim. Two additional integers are the node counts of compact example encodings.

To build the paper, run `pdflatex BCD-DAG.tex` twice, or use `latexmk -pdf BCD-DAG.tex`.

## Verification boundary

The Lean development checks the declarative BCD path characterization, graph expansion, soundness and completeness of the negative-table checker, and the main reduction invariants and semantic counting identities. It includes concrete DAGs and exact certificate budgets for the Set Cover and Vertex Cover constructions. It also checks the fixed-witness closure property, the bijective correspondence between uncovered words and canonical CNF satisfying valuations, and the minimum-cost recurrence for independent local comparisons.

The companion paper proves the representation-dependent complexity-class and resource bounds, including uniform circuit constructions, logarithmic-space transducers, parameterized graph-size bounds, synchronization and moment tabulation, and disjointness of subcertificates for explicit trees. These are paper proofs, not a mechanized Turing-machine or circuit-complexity library. The reference recursive matching functions and finite path enumerations are specifications, not claims of efficient execution on shared inputs. The paper gives efficient tabulation or other algorithms where required.

The principal Lean theorems contain no admitted proofs or custom axioms. Inspect the printed standard axiom dependencies and the artifact section of the paper for the precise statement of each theorem.

## License

Apache License 2.0.
