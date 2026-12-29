module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeStandardBorel
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSQuotient
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseAveragingPureStateOrbit

/-!
# Borel intertwiners on the spaces of irreducible representations

Lemma 2.6 of the paper for the spaces of irreducible representations themselves: on the pairs of
equivalent representations of a fixed dimension there is a Borel choice of a unitary intertwiner.
That unitary equivalence is a Borel relation on the sum of these spaces is
`measurableSet_gnsCodeUnitaryEquivalent`.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace CollapseS2IrreducibleRepresentationGDelta
open CollapseS2StrongTopology CollapseS2ProjectiveAction

variable {A : Type} [CStarAlgebra A] [SeparableSpace A]

/-- The Hilbert space `ℂⁿ⁺¹` or `ℓ²(ℕ)` of the given dimension. -/
local notation "H[" i "]" => GNSModel (GNSPositiveDimensionIndex i)

/-- The strong operator topology on the unitary operators of the model space. -/
noncomputable local instance codeUnitaryTopology (i : Option ℕ) :
    TopologicalSpace (H[i] ≃ₗᵢ[ℂ] H[i]) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

/-- Its Borel sets. -/
noncomputable local instance codeUnitaryBorel (i : Option ℕ) :
    MeasurableSpace (H[i] ≃ₗᵢ[ℂ] H[i]) := borel _

/-- **Lemma 2.6.** The pairs of equivalent irreducible representations of a fixed dimension form a
Borel set, and on this set there is a map into the unitary group, Borel for the strong operator
topology, whose value at a pair is a unitary operator that intertwines the two representations. -/
theorem exists_measurable_codeIntertwiner (i : Option ℕ) :
    MeasurableSet {p : GNSIrreducibleCode A i × GNSIrreducibleCode A i |
      ∃ U : H[i] ≃ₗᵢ[ℂ] H[i], ∀ a x, U (p.1.val a x) = p.2.val a (U x)} ∧
    ∃ U : {p : GNSIrreducibleCode A i × GNSIrreducibleCode A i //
        ∃ U : H[i] ≃ₗᵢ[ℂ] H[i], ∀ a x, U (p.1.val a x) = p.2.val a (U x)} →
        (H[i] ≃ₗᵢ[ℂ] H[i]),
      Measurable U ∧ ∀ p a x, U p (p.val.1.val a x) = p.val.2.val a (U p x) := by
  obtain ⟨a, ha⟩ := exists_dense_seq A
  let : StandardBorelSpace (GNSIrreducibleCode A i) :=
    standardBorelSpace_gnsIrreducibleCode a ha i
  let : Nontrivial H[i] := gnsPositiveDimensionModel_nontrivial i
  let : Countable (GNSPositiveDimensionIndex i) := by
    cases i with
    | none => exact inferInstanceAs (Countable ℕ)
    | some n => exact inferInstanceAs (Countable (Fin (n + 1)))
  let := polishSpace_gnsModel (GNSPositiveDimensionIndex i)
  let : TopologicalSpace (RepOn A H[i]) := pointwiseSOTTopology A H[i]
  let : MeasurableSpace (RepOn A H[i]) := borel _
  let : BorelSpace (RepOn A H[i]) := ⟨rfl⟩
  let : MeasurableSpace H[i] := borel _
  let : BorelSpace H[i] := ⟨rfl⟩
  have hEval (b : A) (v : H[i]) :
      Measurable fun π : GNSIrreducibleCode A i => π.val b v :=
    (continuous_pointwiseSOTEval A H[i] b v).measurable.comp measurable_subtype_coe
  have hv : gnsPositiveDimensionFirstVector i ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_gnsPositiveDimensionFirstVector i).trans_ne one_ne_zero)
  exact exists_fixedCarrierBorelIntertwinerSelector
    (P := GNSIrreducibleCode A i × GNSIrreducibleCode A i)
    (fun p => p.1.val.toNonUnitalStarAlgHom) (fun p => p.2.val.toNonUnitalStarAlgHom)
    (fun p => fixedCollapseRepresentation_isIrreducible p.1.property)
    (fun p => fixedCollapseRepresentation_isIrreducible p.2.property)
    (fun b v => (hEval b v).comp measurable_fst) (fun b v => (hEval b v).comp measurable_snd)
    _ hv

end Papers.DixmierSpectra260926319v2.Certificate
