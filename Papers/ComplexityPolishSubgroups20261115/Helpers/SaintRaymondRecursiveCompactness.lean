module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SaintRaymondRecursiveModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SaintRaymondCompactBase
public import Mathlib.Topology.WithTopology

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations

open Set Topology TopologicalSpace Function BanachRealizations
open scoped ZeroAtInfty Ordinal

noncomputable section

attribute [local instance] PublishedModel.topology PublishedModel.hausdorff
  PublishedModel.locallyCompact PublishedModel.metrizable PublishedModel.countable

/-- The reciprocal base weights give norm-convergent finite-rank
truncations of the published initial operator. -/
theorem PublishedBase.compact_operator {M : PublishedModel CountableOrdinal.zero}
    (B : PublishedBase M) : IsCompactOperator M.operator := by
  let q : ℕ ↪ WithDiscreteTopology M.K :=
    ⟨fun n ↦ WithTopology.toTopology ⊥ (B.coordinates.symm (OnePoint.some n)), by
      intro m n h
      exact Option.some.inj (B.coordinates.symm.injective (congrArg WithTopology.ofTopology h))⟩
  let jInf : WithDiscreteTopology M.K := WithTopology.toTopology ⊥ M.distinguished
  have hDisjoint : jInf ∉ range q := by
    rintro ⟨n, hn⟩
    have he : B.coordinates.symm (OnePoint.some n) = M.distinguished :=
      congrArg WithTopology.ofTopology hn
    have hk := congrArg (fun x ↦ B.coordinates x) he
    rw [B.coordinates.apply_symm_apply, B.infinity] at hk
    cases hk
  have hCover (j : WithDiscreteTopology M.K) : j = jInf ∨ j ∈ range q := by
    rcases hj : B.coordinates j.ofTopology with _ | n
    · left
      apply WithTopology.ofTopology_injective
      apply B.coordinates.injective
      exact hj.trans B.infinity.symm
    · right
      refine ⟨n, ?_⟩
      apply WithTopology.ofTopology_injective
      apply B.coordinates.injective
      exact (B.coordinates.apply_symm_apply _).trans hj.symm
  apply compact_of_scalarBaseFormulas q jInf hDisjoint hCover M.operator B.valueAtInfinity
  intro x n
  change ‖M.operator x (WithTopology.toTopology ⊥ (B.coordinates.symm (OnePoint.some n)))‖ ≤ _
  rw [B.formula, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  have hPoint := x.toBCF.norm_coe_le_norm (B.coordinates.symm (OnePoint.some n))
  calc
    _ ≤ ‖x‖ / ((n : ℝ) + 1) := div_le_div_of_nonneg_right hPoint (by positivity)
    _ ≤ (2 * ‖x‖) / ((n : ℝ) + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [norm_nonneg x]
    _ = _ := by ring

/-- Every recursive step has compact finite-block truncations after a
bijective relabeling of the discrete coordinates. -/
theorem PublishedStep.compact_operator {M : ∀ a : CountableOrdinal, PublishedModel a}
    {a : CountableOrdinal} (d : PublishedStep M a)
    (hChild : ∀ n, IsCompactOperator (M (d.child n)).operator) :
    IsCompactOperator (M a).operator := by
  let A (n : ℕ) := (((n : ℝ) + 1)⁻¹) • ((M (d.child n)).operator.comp (d.blockRead n))
  let s (n : ℕ) := (coordinateEval (d.coordinates.symm (scalarCoordinate n))).comp (M a).operator
  let T := (insertCoordinatesCLM d.coordinates.toEmbedding).comp (M a).operator
  have hA n : IsCompactOperator (A n) := by
    change IsCompactOperator (fun x : C₀((M a).K, ℝ) ↦
      (((n : ℝ) + 1)⁻¹) • (M (d.child n)).operator (d.blockRead n x))
    exact ((hChild n).comp_clm (d.blockRead n)).smul (((n : ℝ) + 1)⁻¹)
  have hBlock (x : C₀((M a).K, ℝ)) n i :
      T x (blockCoordinate n i) = A n x i := by
    change insertCoordinatesCLM d.coordinates.toEmbedding ((M a).operator x) (blockCoordinate n i) = _
    rw [insertCoordinatesCLM_apply_equiv]
    change (M a).operator x (d.coordinates.symm (Sum.inl ⟨n, i⟩)) = _
    rw [d.blockFormula]
    simp [A, div_eq_inv_mul]
  have hScalar (x : C₀((M a).K, ℝ)) n : T x (scalarCoordinate n) = s n x := by
    change insertCoordinatesCLM d.coordinates.toEmbedding ((M a).operator x) (scalarCoordinate n) = _
    rw [insertCoordinatesCLM_apply_equiv]
    rfl
  have hInfinity (x : C₀((M a).K, ℝ)) : T x infinityCoordinate = 0 := by
    change insertCoordinatesCLM d.coordinates.toEmbedding ((M a).operator x) infinityCoordinate = 0
    rw [insertCoordinatesCLM_apply_equiv]
    have h : d.coordinates.symm infinityCoordinate = WithTopology.toTopology ⊥ (M a).distinguished := by
      apply d.coordinates.injective
      rw [d.coordinates.apply_symm_apply, d.distinguishedCoordinate]
      rfl
    rw [h, d.valueAtInfinity]
  have hBoundBlock n (x : C₀((M a).K, ℝ)) i : ‖A n x i‖ ≤ 2 / ((n : ℝ) + 1) * ‖x‖ := by
    rw [← hBlock]
    change ‖insertCoordinatesCLM d.coordinates.toEmbedding ((M a).operator x) (blockCoordinate n i)‖ ≤ _
    rw [insertCoordinatesCLM_apply_equiv]
    exact d.norm_block_le n x i
  have hBoundScalar n (x : C₀((M a).K, ℝ)) : ‖s n x‖ ≤ 2 / ((n : ℝ) + 1) * ‖x‖ :=
    d.norm_scalar_le n x
  exact (isCompactOperator_relabelCoordinates_iff d.coordinates (M a).operator).mp
    (compact_of_recursiveCoordinateFormulas A s T hA hBlock hScalar hInfinity hBoundBlock hBoundScalar)

/-- Compactness of all published operators follows by well-founded
induction over the actual earlier block indices. -/
theorem PublishedRecursiveSystem.compact_operator (S : PublishedRecursiveSystem)
    (a : CountableOrdinal) : IsCompactOperator (S.model a).operator := by
  apply (InvImage.wf (fun b : CountableOrdinal ↦ b.val) Ordinal.lt_wf).induction a
  intro b ih
  by_cases hb : b.val = 0
  · have hZero : b = CountableOrdinal.zero := Subtype.ext hb
    subst b
    exact S.base.compact_operator
  · let d := S.step b (pos_iff_ne_zero.mpr hb)
    exact d.compact_operator (fun n ↦ ih (d.child n) (d.childLt n))

theorem PublishedRecursiveSystem.nonempty_compactFactor (S : PublishedRecursiveSystem)
    (a : CountableOrdinal) : Nonempty (ExactMultiplicativeCompactFactor a.succ) :=
  (S.model a).nonempty_compactFactor (S.compact_operator a)

end

end Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations
