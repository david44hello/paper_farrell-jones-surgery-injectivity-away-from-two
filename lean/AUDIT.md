# Kernel axiom audit

Lean reported dependencies for 29 distinct declarations in 29 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `FarrellJonesAwayFrom2.banach_ltheory_properties` | 8 | `propext` |
| `FarrellJonesAwayFrom2.completed_assembly_complex` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.completed_assembly_real` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.corner_unitization_hom` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.coset_cofinal_enlargement_and_stab` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.countable_separable_assembly_equiv` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.countable_subgroups_directed` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.finite_isotropy_counterexample` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.finite_subset_stabilizer_finite` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.finite_tuple_stabilizer_finite` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.fj_composite_equiv` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.fj_split_injective` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.fj_torsion_free_novikov` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.gu_column_inner_product` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.gu_proj_idempotent_and_selfadjoint` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.gu_unitary_defect_identity` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.induction_assembly_equiv` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.integral_completion_not_surjective` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.kk_homological_extension` | 9 | `propext` |
| `FarrellJonesAwayFrom2.localized_away_two_kernel_iff` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.mass_gap_pigeonhole` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.mass_gap_sum_eq_total` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.normal_invariant_two_primary` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.odd_prime_two_is_unit_zmod` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.projection_intertwiner_eq` | 16 | None |
| `FarrellJonesAwayFrom2.realification_two_sided_inverse` | 29 | `Classical.choice`, `propext` |
| `FarrellJonesAwayFrom2.realify_star_ring_hom_and_double` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.strict_gap_atom_matching` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `FarrellJonesAwayFrom2.vanishing_finitely_generated` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
