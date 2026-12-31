# BCD subtyping on finite shared syntax graphs

Research note, 31 December 2026.

**Result:** Ground BCD subtyping of finite acyclic syntax graphs is coNP-complete (also with the standard universal type ω; hardness holds for the ω-free atomic-domain fragment). This is not a claim about the exact complexity of ordinary explicit syntax trees or recursive types.

## Files
- `BCD.lean`: self-contained Lean 4 formalization (imports only Std).
- `BCD-DAG.tex`: full paper-style proof, complexity accounting, examples and references.
- `BUILD.log`: actual Lean output, including axiom audits and executable controls.

## Replay
Use Lean 4.19.0 (pin in `lean-toolchain`), then run:
```sh
lean --version
lean BCD.lean
```
No external Lean packages are needed. Elan will respect the pin if installed. The development was successfully compiled using Lean 4.19.0, commit 6caaee842e94; exit status 0. The warnings in BUILD.log are harmless unused-variable/style lints, not proof holes. The final five values are the genuine/missing-entry/forged-entry certificate checks (true, false, false), and the node counts 7 and 11 for two small compact programs.

The major theorems print axiom dependencies. Only Lean's standard propext, Quot.sound and Classical.choice appear. There are no custom axioms or admitted proofs.

## Verification coverage
1. Declarative BCD path characterization, proved by induction rather than axiomatized.
2. Topologically numbered DAG paths, expansion correspondence, bounds on path length and strict descent of domain IDs.
3. Soundness/completeness of the negative comparison table and Boolean certificate checker.
4. Graph matching recurrence and soundness/completeness of locally checked tabulation.
5. CNF reduction correctness with validated polynomial-size compact instruction streams and explicit linear node count per clause.

The paper completes the complexity-class proof using standard UNSAT completeness, polynomial-time preprocessing and machine-model bit/time accounting. Lean does not import or formalize a Turing machine complexity-class library. The relative-offset instruction streams for the reduction are a standard equivalent representation of finite topological DAGs; the paper describes the index conversion. The recursive matchB is a reference recurrence, not a memoized implementation. The verified grid check is the local polynomial certificate alternative, and the paper describes deterministic tabulation of the same cells.

The literature comparison is scoped, and priority has not been established.
