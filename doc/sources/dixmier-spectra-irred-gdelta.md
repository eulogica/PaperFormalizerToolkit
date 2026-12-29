# Dixmier spectra: source record for the irreducibility Gδ

**Update, December 2026.** The results of Murphy listed below are now theorems, not axioms. See [`doc/proved-source-results.md`](../proved-source-results.md) for the results that are proved and those that are still assumed. The rest of this file is an older record.

## Paper locator

Martino Lupini, “Solution to Dixmier’s Problem about spectra of C*-algebras,” arXiv:2609.26319v2, §2.2. The passage states that irreducibility is tested by approximating a countable strongly dense family of contractions on finite lists of dense vectors by images of contractions from the algebra. It attributes the equivalence to the bicommutant theorem and Kaplansky density, and the open-set construction to the resulting countable intersection of unions. The audited TeX copy places the passage at lines 739–748; the official arXiv HTML has it at lines 329–333.

## Verified candidate source gates

| Candidate source result | Exact locator | As-used scope to encode if consumed |
|---|---|---|
| Murphy irreducibility/strong-density characterization | G. J. Murphy, C*-Algebras and Operator Theory, Academic Press, 1990, §4.1, Theorem 4.1.12, printed pp. 120–121. | For a nonzero C*-algebra acting on a Hilbert space, irreducibility is equivalent to scalar commutant and to strong density in all bounded operators. The likely as-used direction is irreducible action implies strong density. |
| Kaplansky unit-ball density | Murphy, §4.3, Theorem 4.3.3(3), printed pp. 131–132. | If a C*-subalgebra A of B(H) has strong closure B, the closed unit ball of A is strongly dense in the closed unit ball of B. |
| Closed range of a C*-homomorphism | Murphy, §3.1, Theorem 3.1.6, printed p. 81. | The range of a *-homomorphism between C*-algebras is a closed C*-subalgebra. Add this gate only if the Lean bridge uses closedness or near-minimal norm lifts from the representation image. |

Murphy §4.1 Lemma 4.1.4 (strong density in the double commutant) and Theorem 4.1.5 (the double-commutant criterion) are alternative direct bicommutant interfaces. Do not add them alongside Theorem 4.1.12 for the same implication unless the verified Lean proof separately consumes them. Keep all source gates separate by result.

## Formalization boundary

The local Lean proof must establish the countable finite-vector test and its Gδ shape from the explicitly supplied countable dense families, continuity of evaluation, and countable operations. Do not axiomatize the paper-specific equivalence between irreducibility and that test. Make the existence or hypotheses for the dense operator-unit-ball family, algebra-unit-ball family, and Hilbert-vector family explicit. Do not treat density in the whole algebra as automatically giving a dense subset of its unit ball.

No source gate is declared by this record alone. Add a named axiom to the certificate layer only after the checked Lean interface confirms that the corresponding published result is actually consumed. If a Lean proof locally reproduces one of these source results, record the exact declaration and replace that proof with the matching source gate, retaining the separate local representation and countable-test bridges.

## Source verification

The theorem labels and as-used statements above were checked against an accessible scan of Murphy’s book. The official Elsevier catalog identifies the book as the 1990 edition. The scan is hosted by the University of California, Irvine.

- Official arXiv v2: https://arxiv.org/abs/2609.26319v2
- Official Elsevier book record: https://shop.elsevier.com/books/c-algebras-and-operator-theory/unknown/978-0-08-092496-0
- Murphy text scan: https://bpb-us-e2.wpmucdn.com/sites.uci.edu/dist/9/3878/files/2023/10/Murphy.pdf

The source statements have not yet been converted into Lean signatures or audited against a candidate theorem declaration.
## PF-047 quotient/source-ball lift and audited source gates (2026-11-18)

The v10 source-ball helper is integrated at `Papers/DixmierSpectra260926319v2/Certificate/CollapseS2IrredSourceBallLift.lean` (SHA-256 `3CCAABD43051B3B48260FAB36276E3D5FA940B92608B76DAA03D010318A1D5EE`) and imported from root `Papers.lean` (SHA-256 `711FDA9043FB6E46BFBE05EE0CCEC07EE783F2769D963367E78083A284400B4C`). Its full `lake build Papers` passed 4,320 jobs. The integrated `#print axioms` audit passed; transcript `PF047-v10-integrated-axiom-audit.log`, SHA-256 `62D8525A454C0B45677CBED19620766602B2335998384198232B6B45252C1FE2`.

| Lean source gate | Published result | As-used scope |
|---|---|---|
| `murphy_3_1_4_closedIdeal_quotient_cstar` | Murphy (1990), §3.1, Theorem 3.1.4, pp. 80–81 | A closed ideal quotient carries the C*-algebra structure with the usual quotient operations and quotient norm. The formal package records compatibility with the canonical quotient ring/algebra/star and Mathlib's closed-submodule quotient norm. |
| `murphy_3_1_5_injective_starAlgHom_isometric` | Murphy (1990), §3.1, Theorem 3.1.5, p. 81 | An injective *-homomorphism between C*-algebras is isometric. |
| `murphy_3_1_6_starHom_range_closed` (shared bridge) | Murphy (1990), §3.1, Theorem 3.1.6, p. 81 | The range of a *-homomorphism is closed; this Lean gate asserts range closedness only. |

The audit confirms `normedMapOfContractiveStarAlgHom_isQuotient` depends on the separate §3.1.5 isometry gate while taking the §3.1.4 quotient package as a hypothesis. The local `representationRange_isQuotient` and `representationRange_sourceBall_finiteVector` use exactly the §3.1.4, §3.1.5 and shared §3.1.6 gates, plus standard Lean axioms. The generic near-preimage lemma itself uses only standard Lean axioms.

**Source-proof overlap flag.** The local `normedMapOfContractiveStarAlgHom_isQuotient` proof factors through the kernel quotient and uses §3.1.5 isometry, as Murphy's printed §3.1.6 proof does before concluding that the range is closed. The local theorem's conclusion is the stronger Mathlib `NormedAddGroupHom.IsQuotient` infimum-norm equation required by `IsQuotient.norm_lift`; it does not prove §3.1.6's closed-range conclusion. The certificate retains §3.1.6 as a separate named source axiom for range closedness. The reviewed source did not identify a separate published theorem with this exact norm-lift interface, so the local result remains a glue lemma and no fourth source axiom is added. The reviewed overlap record is `PF-047-irreducibility-bridge-review.md` in the audit folder.

The source statements were checked against Murphy's 1990 text, pp. 80–81. The book scan and official bibliographic records are linked above; the paper passage is in the official arXiv v2, §2.2. This closes the source record for the helper, not the full irreducibility criterion or paper certificate. The PaperFormalizer run remains halted at F2 (`ModelRelativeForcing`).
## PF-047 fixed-carrier irreducibility criterion bridge (2026-11-18)

The Dropbox candidate (SHA-256 `5F55363048AD1DAD7DFF0C4E135572FB0C759EAA6D0892473E145D0716B96100`) passed a focused `lake env lean` check with exit 0. It is integrated as `Papers/DixmierSpectra260926319v2/Certificate/CollapseS2IrredCriterionBridge.lean`; its public import follows the source-ball module in `Papers.lean`.

The criterion in Lupini, arXiv:2609.26319v2, §2.2 is proved as a local assembly. Its separately named published-result gates are Murphy (1990), §4.1, Theorem 4.1.12, pp. 120–121 (irreducibility and strong density), and §4.3, Theorem 4.3.3(3), pp. 131–132 (Kaplansky unit-ball density). It transitively uses the separately named §3.1 Theorems 3.1.4–3.1.6 quotient, isometry, and closed-range gates recorded above. The new module adds no axiom and does not reproduce those published results. Its additional proof content is paper-specific finite-vector assembly and scalar rescaling.

The focused imported-axiom audit exited 0. Transcript: `PF047-v4-criterion-axiom-audit.log`, SHA-256 `5B68114972EC7FD15379B54F862AB9C2A466DCF70322429F148A8672C294A5F3`. It reports only standard Lean axioms plus the distinct Murphy §3.1.4–3.1.6, §4.1.12, and §4.3.3(3) gates. Focused compile transcript: `PF047-irred-criterion-bridge-v4-focused-check.log`, SHA-256 `E4402CD0073AE7B27FEF4B0BDD8A091D1C3BBE6C7EF24DA316F2FBA8DB9B76F0`. The integrated `lake build Papers` completed successfully with 4,321 jobs (transcript `PF047-lake-build-Papers-irred-criterion-elevated.log`, SHA-256 `B0F42AD53913438AC6B9D2FAB230E9346663D2743A0FF8CAD5CDEE724B178DD3`). The post-build `import Papers` axiom audit exited 0 (wrapper SHA-256 `872212FCD62D399ECB00594A82837F901BD041366ED5D1D374F758158852E462`; transcript `PF047-integrated-criterion-axiom-audit.log`, SHA-256 `54A83A647A270976BE9391AE66BE0E862C0C28CCDD10385A5C3DD1F21DD37B60`). The paper workflow remains halted at F2 (`ModelRelativeForcing`).