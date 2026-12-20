# Lean 4 formalization: Farrell–Jones Surgery Injectivity Proven for Every Discrete Group Away from Two

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two).

This directory formalizes abstract conditional deductions of Theorems 1.1(a)–(c) and 1.2(a)–(b), Corollary 1.3, Lemmas 2.1, 2.2, and 4.1, and Propositions 3.1 and 4.2, together with abstract implication forms of the two Section 6 obstruction tests and 16 unconditional proofs of the paper's algebraic, combinatorial, and localization core (Gu's column projection and defect identities, mass-gap telescoping, pigeonhole and strict-gap atom matching, finite subset and tuple stabilizers, corner unitizations, coset cofinal enlargements, countable subgroup directedness, 2×2 realification matrix algebra and categorical descent inverse, 2-primary localization kernels, and odd-prime invertibility of 2). All outside analytic, equivariant KK-theoretic, homotopy-colimit, and surgery-theoretic inputs—including Gu (v2, Theorem 1.4)—as well as the unformalized analytic/homotopy components of the paper (including Lemma 3.2) enter as explicit named hypotheses rather than custom axioms.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the exact scope, distinction between paper-internal and outside inputs, and proof guide.

## How to verify

Install Lean via `elan` (the pinned toolchain is in `lean-toolchain`), then run from this directory:

```bash
./scripts/check.sh
```

On success the command ends with:

```text
Audited 29 distinct declarations across 29 mapped rows (1 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
