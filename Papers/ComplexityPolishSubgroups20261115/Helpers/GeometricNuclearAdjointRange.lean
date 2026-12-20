module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.GeometricNuclearOperator
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualAdjointTotal

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Set Filter Function TopologicalSpace CanonicalModels
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transpose of the geometric sum takes values in every norm-closed
linear subspace containing the coefficient functionals. -/
theorem strongTransposeRange_geometricNuclearOperator_le
    (M : Submodule ℝ (StrongDual ℝ E)) (hM : IsClosed (M : Set (StrongDual ℝ E)))
    (f : ℕ → StrongDual ℝ E) (hf : ∀ n, ‖f n‖ ≤ 1) (hfM : ∀ n, f n ∈ M) :
    strongTransposeRange (geometricNuclearOperator f) ≤ M := by
  rintro _ ⟨ψ, rfl⟩
  let A : (E →L[ℝ] RealSequenceHilbert) →L[ℝ] StrongDual ℝ E :=
    ContinuousLinearMap.compL ℝ E RealSequenceHilbert ℝ ψ
  change A (geometricNuclearOperator f) ∈ M
  refine hM.mem_of_tendsto ((A.continuous.tendsto _).comp
    (geometricNuclearOperator_hasSum f hf)) ?_
  apply Eventually.of_forall
  intro s
  change A (∑ n ∈ s, (f n).smulRight (nuclearCoordinateVector n)) ∈ M
  rw [map_sum]
  apply M.sum_mem
  intro n _
  have hRankOne : A ((f n).smulRight (nuclearCoordinateVector n)) =
      ψ (nuclearCoordinateVector n) • f n := by
    ext x
    change ψ (f n x • nuclearCoordinateVector n) = ψ (nuclearCoordinateVector n) • f n x
    rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hRankOne]
  exact M.smul_mem _ (hfM n)

/-- Each coefficient functional belongs to the literal transpose range. -/
theorem mem_strongTransposeRange_geometricNuclearOperator
    (f : ℕ → StrongDual ℝ E) (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    f n ∈ strongTransposeRange (geometricNuclearOperator f) := by
  refine ⟨(nuclearCoordinateWeight n)⁻¹ • nuclearCoordinateEval n, ?_⟩
  rw [map_smul]
  change (nuclearCoordinateWeight n)⁻¹ •
    (nuclearCoordinateEval n).comp (geometricNuclearOperator f) = f n
  rw [nuclearCoordinateEval_comp_geometricNuclearOperator f hf n, smul_smul,
    inv_mul_cancel₀ (nuclearCoordinateWeight_pos n).ne', one_smul]

/-- A norm-closed subspace of a separable dual is the norm closure of the
transpose range of a nuclear operator given by the manuscript's geometric sum.
If the subspace is total then this operator is injective. -/
theorem exists_geometricNuclearOperator_transposeClosure [CompleteSpace E]
    [SeparableSpace (StrongDual ℝ E)] (M : Submodule ℝ (StrongDual ℝ E))
    (hM : IsClosed (M : Set (StrongDual ℝ E))) :
    ∃ T : E →L[ℝ] RealSequenceHilbert, HasNuclearRepresentation T ∧ IsCompactOperator T ∧
      closure (strongTransposeRange T : Set (StrongDual ℝ E)) = M ∧
      (MTotal M → Injective T) := by
  let S : Set (StrongDual ℝ E) := {a | a ∈ M ∧ ‖a‖ ≤ 1}
  let : Nonempty S := ⟨⟨0, M.zero_mem, by simp⟩⟩
  let f : ℕ → StrongDual ℝ E := fun n ↦ (denseSeq S n : StrongDual ℝ E)
  have hf : ∀ n, ‖f n‖ ≤ 1 := fun n ↦ (denseSeq S n).property.2
  have hfM : ∀ n, f n ∈ M := fun n ↦ (denseSeq S n).property.1
  let T := geometricNuclearOperator f
  let Q := (strongTransposeRange T).topologicalClosure
  have hQ : (Q : Set (StrongDual ℝ E)) = closure (strongTransposeRange T : Set (StrongDual ℝ E)) :=
    Submodule.topologicalClosure_coe _
  have hRange : range f ⊆ (strongTransposeRange T : Set (StrongDual ℝ E)) := by
    rintro _ ⟨n, rfl⟩
    exact mem_strongTransposeRange_geometricNuclearOperator f hf n
  have hUnit : S ⊆ Q := by
    intro a ha
    let aS : S := ⟨a, ha⟩
    have hDense : aS ∈ closure (range (denseSeq S)) := denseRange_denseSeq S aS
    have hImage := mem_closure_image continuous_subtype_val.continuousAt hDense
    rw [hQ]
    apply closure_mono hRange
    rw [← Set.range_comp] at hImage
    exact hImage
  have hClosure : closure (strongTransposeRange T : Set (StrongDual ℝ E)) = M := by
    apply Subset.antisymm
    · exact closure_minimal (strongTransposeRange_geometricNuclearOperator_le M hM f hf hfM) hM
    · intro a ha
      let c : ℝ := max 1 ‖a‖
      have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
      have hs : c⁻¹ • a ∈ S := by
        refine ⟨M.smul_mem _ ha, ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hc).le]
        calc
          c⁻¹ * ‖a‖ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_pos.mpr hc).le
          _ = 1 := inv_mul_cancel₀ hc.ne'
      have haQ := Q.smul_mem c (hUnit hs)
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at haQ
      exact hQ ▸ haQ
  refine ⟨T, geometricNuclearOperator_hasNuclearRepresentation f hf,
    geometricNuclearOperator_isCompactOperator f hf, hClosure, ?_⟩
  intro hTotal
  apply (MTotal_strongTransposeRange_iff T).mp
  intro x hx
  let C : Set (StrongDual ℝ E) := {φ | φ x = 0}
  have hC : IsClosed C := isClosed_eq (ContinuousLinearMap.apply ℝ ℝ x).continuous continuous_const
  have hSub : (strongTransposeRange T : Set (StrongDual ℝ E)) ⊆ C := fun φ hφ ↦ hx ⟨φ, hφ⟩
  have hAll := closure_minimal hSub hC
  rw [hClosure] at hAll
  exact hTotal x (fun φ ↦ hAll φ.property)

end Papers.ComplexityPolishSubgroups20261115.BidualImages
