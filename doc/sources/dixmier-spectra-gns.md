# GNS and Schur sources for the Dixmier spectra certificate

**Update, December 2026.** The two results of Dereziński and Gérard mentioned below are now theorems, not axioms. See [`doc/proved-source-results.md`](../proved-source-results.md) for the results that are proved and those that are still assumed. The rest of this file is an older record.

## Dereziński–Gérard, Theorem 6.36

**Source.** J. Dereziński and C. Gérard, *Mathematics of Quantization and Quantum Fields*,
Cambridge University Press, 2013, §6.2.6, Theorem 6.36, printed p. 148 (Definitions 6.34–6.35
on printed p. 147). Official publisher preview:
<https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3F2652F5759A09E8165EE08E3F91CC35/9781009290821AR.pdf>.

The theorem states existence of a cyclic *-representation for each state and uniqueness up to
unitary equivalence. The book defines a state in Definition 6.31 as a positive linear functional
of norm one; on a unital C*-algebra this is equivalent to having value one at the identity.

**Certificate gate.** The separate paper-only axiom
`Papers.DixmierSpectra260926319v2.Certificate.derezinskiGerard_theorem_6_36_gns_uniqueness`
records the uniqueness clause for two cyclic Hilbert representations with unit vectors inducing
the same vector functional. It concludes a unitary linear isometry carrying the cyclic vector
and intertwining every algebra element. The gate is in
`Papers/DixmierSpectra260926319v2/Certificate/PublishedResults.lean`; reusable `Helpers` and the
separate proof-only F2 project do not import it.

**Current use status.** The gate is declared but deliberately unused. The local theorem
`Helpers.CommonStateCyclic.unitizedVectorFunctional_eq` only says that equal unit-vector
functionals on `A` extend to `Unitization ℂ A`; it does not prove that the paper's two
trace-class densities induce equal functionals on `A`, nor that the concrete Hilbert-space
vectors have the required cyclicity. Those application interfaces must be checked before any
certificate theorem depends on this axiom.

## Dereziński–Gérard, Theorem 6.29

Section 6.2.4, Theorem 6.29, printed p. 147, is the separate irreducible-intertwiner alternative.
It is not declared in the current source layer and is not used by the GNS gate. The common-state
proof must first produce and check a nonzero intertwiner of the original irreducible
representations before adding this second gate.

## Lean declaration and source audit

The paper-only source gate is `Papers.DixmierSpectra260926319v2.Certificate.derezinskiGerard_theorem_6_36_gns_uniqueness` in `Papers/DixmierSpectra260926319v2/Certificate/PublishedResults.lean`. Its elaborated interface assumes two cyclic Hilbert representations of a nonunital C⋆-algebra, unit vectors, dense orbit spans, and equal vector functionals, and concludes a unitary linear isometry carrying the vectors and intertwining every algebra element. This records the uniqueness clause used from Theorem 6.36; it does not assume the paper's common-state result.

Focused verification passed: `lake build Papers.DixmierSpectra260926319v2.Certificate.PublishedResults` (Lean 4.33.0, Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`, exit 0, 2399 jobs). The audit wrapper is `{workspace}/output/dixmier-spectra-2609.26319v2-audit/DerezinskiGerardGNSAxiomAudit.lean`; `lake env lean` exited 0. Exact `#print axioms` output:

```text
'Papers.DixmierSpectra260926319v2.Certificate.derezinskiGerard_theorem_6_36_gns_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Papers.DixmierSpectra260926319v2.Certificate.derezinskiGerard_theorem_6_36_gns_uniqueness]
```

The gate is declared and audited but unused. The local `unitizedVectorFunctional_eq` only extends a vector-functional equality already proved on `A` to the unitization; it does not prove the equality from the trace-class densities or supply the concrete cyclicity hypotheses. The separate Theorem 6.29 gate remains undeclared until a checked nonzero intertwiner of the original irreducible representations is available.