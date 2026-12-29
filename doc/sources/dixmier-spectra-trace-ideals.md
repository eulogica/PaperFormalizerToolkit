# Dixmier-spectra trace-ideal source gates

**Update, December 2026.** The four results listed below, of Palmer and of Powers and Størmer, are now theorems, not axioms. See [`doc/proved-source-results.md`](../proved-source-results.md) for the results that are proved and those that are still assumed. The rest of this file is an older record.

This registry accompanies Toolkit.Foundations.Operator.Schatten. Each axiom is one distinct
published result actually used by the current trace foundation. The paper helper re-exports these
declarations; it does not redeclare them.

| Lean declaration | Published source and exact locator | As-used result |
|---|---|---|
| Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_32 | T. W. Palmer, Banach Algebras and the General Theory of *-Algebras, vol. II, Cambridge University Press, 2001, Theorem 9.1.32, pp. 826–829. | The Hilbert–Schmidt operators form a Hilbert space and a two-sided ideal; basis-sum norm identity, adjoint, bounded left/right multiplication estimates, and finite-rank density. |
| Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_35 | Palmer, vol. II, Definition 9.1.34 and Theorem 9.1.35, pp. 832–835; Equation (42), p. 835 (preview PDF p. 54). | Trace class is the linear span of products of two Hilbert–Schmidt operators and is a Banach *-ideal with trace, trace norm bound, cyclicity, bounded-operator actions, and finite-rank density; the interface also records the exact norm formula ‖T‖₁ = Tr(|T|), the positive-root Hilbert–Schmidt property, and Equation (42): in Mathlib's second-variable-linear convention, ⟪x,y⟫HS = Tr(x†y). |
| Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_39 | Palmer, vol. II, Theorem 9.1.39, pp. 838–839. | The bounded operators identify isometrically with the Banach dual of the trace class under the trace pairing. |
| Toolkit.Foundations.Operator.Schatten.powers_stormer_lemma_4_1 | R. T. Powers and E. Størmer, “Free states of the canonical anticommutation relations,” Communications in Mathematical Physics 16 (1970), Lemma 4.1, printed pp. 21–22, DOI 10.1007/BF01645492. | For positive trace-class operators with positive Hilbert–Schmidt square roots, the squared Hilbert–Schmidt distance of the roots is bounded by the trace norm of the difference. This gate replaces the paper draft's reproduced proof. |

The Palmer gates use a separable-Hilbert-space specialization of statements formulated for general
Hilbert spaces. The interface records the hypotheses and conclusion needed by this certificate.
The Powers–Størmer declaration is deliberately the positive trace-class specialization consumed by
the paper.

Source records checked for this interface: Palmer's publisher-hosted preview and Cambridge book
record; the Powers–Størmer journal record and the article scan noted in the companion research
source ledger. Reed–Simon, Methods of Modern Mathematical Physics I: Functional Analysis,
Theorems VI.22, VI.25(c), and VI.26(b), is supplementary citation guidance only and is not a
separate axiom here because the current formalized trace module does not use those as source gates.
The source ledger in the research workspace records the page-level comparison and draft locations.

The four source axioms are intentionally visible in Lean and must remain separately named. The
full paper certificate has additional literature gates; this module covers only its infinite
Schatten foundation.

The broader v2 citation-role and publication-status inventory, including pending proof inputs and reproduced-result flags, is catalogued in doc/sources/dixmier-spectra-citation-audit.md. That inventory does not establish exact Lean statement matches or completion of the global source-gate layer.



## Palmer 9.1.34–9.1.35 norm and positive-root interface (2026-11-16)

The Cambridge publisher preview confirms the exact norm and root statements used by the Lean
interface. Definition 9.1.34 (printed p. 833; preview PDF p. 52) defines the trace norm by
‖T‖₁ = Tr(|T|) = Σᵢ ⟨|T|eᵢ,eᵢ⟩. Theorem 9.1.35 states the trace-class Banach *-ideal result;
its proof on printed p. 834 (preview PDF p. 53) uses that |T|^(1/2) is Hilbert–Schmidt iff T is
trace class. For positive T, |T| = T, so the canonical positive CFC square root is Hilbert–Schmidt.
These are aspects of the existing Palmer 9.1.35 source gate, not additional source axioms.

In Toolkit.Foundations.Operator.Schatten.TraceClassIdeal, absoluteValue_operator identifies the
bundled absolute value with CFC.sqrt(T†T), and trace_norm_eq_trace_absoluteValue identifies the
bundled S1 norm with the real trace of that absolute value. positiveSqrt and
positiveSqrt_operator record the source-backed Hilbert–Schmidt representative of CFC.sqrt(T)
for positive trace-class T. The existing HilbertSchmidtIdeal.norm_sq_eq_tsum field already
identifies the S2 norm squared with the orthonormal-basis sum in Palmer 9.1.32. Thus the
Powers–Størmer conclusion ‖rS-rT‖₂² ≤ ‖S-T‖₁ uses the source norms at the interface.

The proved wrapper powers_stormer_positive_trace_class obtains its roots from positiveSqrt,
establishes their CStar-order positivity and square identities with the pinned Mathlib
CFC.sqrt_nonneg and CFC.sqrt_mul_sqrt_self, then invokes the single named
powers_stormer_lemma_4_1 source axiom. Both the wrapper and source axiom express positivity as
0 ≤ T in the pinned CStar order on bounded operators. The paper-facing powers_stormer_schatten1 theorem accepts ContinuousLinearMap.IsPositive
hypotheses and converts them to CStar-order positivity using the pinned Mathlib equivalence
ContinuousLinearMap.nonneg_iff_isPositive in Mathlib/Analysis/InnerProductSpace/Positive.lean:474
at Mathlib rev db584cd6d46c92f209a44c0f1c829460d327499d. This is a source/interface refinement, not a second Powers–Størmer axiom or a local
reproduction of its proof.

Pinned dependency: Lean 4.33.0, Mathlib rev
db584cd6d46c92f209a44c0f1c829460d327499d. The CFC declarations are in
Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic.

The same 9.1.35 gate now includes Palmer's Equation (42), printed p. 835 (preview PDF p. 54):
(S,T)_HS = Tr(T* S). Palmer's inner product is linear in its first variable, while Mathlib's
complex inner product is linear in its second variable; after swapping the arguments, the
formal field is inner ℂ x y = Tr(x† y). This is part of the already registered 9.1.35 result
and does not add a duplicate gate. The paper helper
Papers.DixmierSpectra260926319v2.Helpers.NormalStates.density_root_vector_state uses this
field together with the existing cyclic trace and multiplication fields to prove that a
positive trace-one density acts as a unit vector state on the left S2 action.

## Palmer 9.1.32 universe-polymorphic basis index (2026-11-16)

The source-backed Hilbert--Schmidt characterization and basis-sum norm use a basis index
`ι : Type u`, at the same universe as the Hilbert space `H : Type u`. The pinned Mathlib
`exists_hilbertBasis ℂ H` API returns an index type in that universe. Accordingly,
`IsHilbertSchmidt` and `HilbertSchmidtIdeal.norm_sq_eq_tsum` in
`Toolkit/Foundations/Operator/Schatten.lean` use `Type u` for their basis indices. This is a
universe-polymorphic presentation of Palmer Theorem 9.1.32's same orthonormal-basis statement;
it does not strengthen the mathematical assertion or introduce a new source axiom. The
existing single named gate `palmer_theorem_9_1_32` continues to cover the interface.

## Palmer Hilbert--Schmidt inner product and left-action structure (2026-11-16)

Palmer Theorem 9.1.35's Equation (42), printed p. 835 (preview PDF p. 54), is already recorded
above as part of `palmer_theorem_9_1_35`: with Palmer's first-variable-linear convention and
Mathlib's second-variable-linear convention, the used identity is
`inner ℂ x y = Tr(x† y)`. No second gate is introduced for this pairing.

The formal `HilbertSchmidtIdeal.Space` carries its additive normed group, complex inner product,
and completeness structures. It no longer carries a separate `NormedSpace ℂ` field: the normed
space structure is induced from the Hilbert inner product by
`InnerProductSpace.toNormedSpace`. This keeps the norm and inner-product structures coherent for
Mathlib's adjoint/star on bounded endomorphisms. The proved `leftMultiplyContinuous_star` uses
Equation (42) and trace cyclicity to identify the adjoint of left multiplication by `A` with left
multiplication by `A†`; `leftS2Representation` then packages the paper's left S₂ action as a
non-unital star-algebra hom. These are local interface proofs, not additional published-result
axioms. The generic action theorem takes Palmer's HS and trace-class structures as parameters;
canonical instantiation uses the already registered Palmer 9.1.32 and 9.1.35 source gates.

## Palmer 9.1.39 trace duality onto the Banach dual

Palmer, volume II, Theorem 9.1.39, printed pp. 838–839, identifies the
bounded operators with the Banach dual of the trace class by an
isometric linear isomorphism. Equation (46) gives the pairing as
`T ↦ Tr(TS)` for a bounded operator `S`. [Publisher preview](https://api.pageplace.de/preview/DT0400.9781107108189_A23760097/preview-9781107108189_A23760097.pdf#page=58).

The existing axiom `palmer_theorem_9_1_39` now includes the surjectivity
field of `TraceDuality` for that same pairing. Its consumers can
represent every continuous linear functional on `Schatten1 H` by a
bounded operator. Check 108 built `Toolkit.Foundations.Operator.Schatten`
with this field on the pinned Lean 4.33.0 and Mathlib revision
`db584cd6d46c92f209a44c0f1c829460d327499d`.
