module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SaintRaymondCompactBorelTest
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachCompactRealizationAssembly
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations

open Set Topology TopologicalSpace BorelHierarchy BanachRealizations
open scoped ZeroAtInfty Ordinal

/-- The published operator indexed by its predecessor ordinal. The source
upper bound is stated in its completed range. The universal embeddings
from compact metrizable spaces land in the original discrete target. -/
structure PublishedModel (a : CountableOrdinal) where
  K : Type
  [topology : TopologicalSpace K]
  [hausdorff : T2Space K]
  [locallyCompact : LocallyCompactSpace K]
  [metrizable : MetrizableSpace K]
  [countable : Countable K]
  domainSeparable : SeparableSpace C₀(K, ℝ)
  targetSeparable : SeparableSpace C₀(WithDiscreteTopology K, ℝ)
  distinguished : K
  operator : C₀(K, ℝ) →L[ℝ] C₀(WithDiscreteTopology K, ℝ)
  operatorInjective : Function.Injective operator
  operatorBound : ‖operator‖ ≤ 2
  piCompletedRange : IsPi (closure (range operator)) (multiplicativeRank a)
    (Subtype.val ⁻¹' range operator)
  compactTests : CompactPiUniversal C₀(WithDiscreteTopology K, ℝ)
    (multiplicativeRank a) (range operator)

attribute [local instance] PublishedModel.topology PublishedModel.hausdorff
  PublishedModel.locallyCompact PublishedModel.metrizable PublishedModel.countable

/-- The initial coordinate formulas on the one-point compactification.
Natural index zero in the formula corresponds to positive index one. -/
structure PublishedBase (M : PublishedModel CountableOrdinal.zero) where
  coordinates : M.K ≃ₜ OnePoint ℕ
  infinity : coordinates M.distinguished = OnePoint.infty
  formula : ∀ (x : C₀(M.K, ℝ)) (n : ℕ),
    M.operator x (WithTopology.toTopology ⊥ (coordinates.symm (OnePoint.some n))) =
      x (coordinates.symm (OnePoint.some n)) / ((n : ℝ) + 1)
  valueAtInfinity : ∀ x : C₀(M.K, ℝ),
    M.operator x (WithTopology.toTopology ⊥ M.distinguished) = 0

/-- The successor and limit formulas have a countable family of earlier
blocks and a scalar row. The scalar display in the published construction
uses scale one or one half, with the same norm bound for this proof. -/
structure PublishedStep (M : ∀ a : CountableOrdinal, PublishedModel a) (a : CountableOrdinal) where
  child : ℕ → CountableOrdinal
  childLt : ∀ n, (child n).val < a.val
  childCofinal : ∀ b : CountableOrdinal, b.val < a.val → ∃ n, b.val ≤ (child n).val
  childAtSuccessor : ∀ b : CountableOrdinal, b.succ = a → ∀ n, child n = b
  childAtLimit : Order.IsSuccLimit a.val → StrictMono (fun n ↦ (child n).val)
  continuousCoordinates : (M a).K ≃ₜ ((Σ n, (M (child n)).K) ⊕ OnePoint ℕ)
  coordinates : WithDiscreteTopology (M a).K ≃
    ((Σ n, WithDiscreteTopology (M (child n)).K) ⊕ (ℕ ⊕ PUnit.{1}))
  continuousBlockCoordinate : ∀ n (k : (M (child n)).K),
    continuousCoordinates (coordinates.symm (Sum.inl ⟨n, WithTopology.toTopology ⊥ k⟩)).ofTopology =
      Sum.inl ⟨n, k⟩
  continuousScalarCoordinate : ∀ n,
    continuousCoordinates (coordinates.symm (Sum.inr (Sum.inl n))).ofTopology = Sum.inr (OnePoint.some n)
  continuousInfinityCoordinate :
    continuousCoordinates (M a).distinguished = Sum.inr OnePoint.infty
  distinguishedCoordinate :
    coordinates (WithTopology.toTopology ⊥ (M a).distinguished) = Sum.inr (Sum.inr PUnit.unit)
  blockRead : ∀ n, C₀((M a).K, ℝ) →L[ℝ] C₀((M (child n)).K, ℝ)
  blockRestriction : ∀ (x : C₀((M a).K, ℝ)) (n : ℕ) (k : (M (child n)).K),
    blockRead n x k = x (coordinates.symm (Sum.inl ⟨n, WithTopology.toTopology ⊥ k⟩)).ofTopology
  scalarScale : ℝ
  scalarScaleCases : scalarScale = 1 ∨ scalarScale = 1 / 2
  scalarScaleAtLimit : Order.IsSuccLimit a.val → scalarScale = 1 / 2
  blockFormula : ∀ (x : C₀((M a).K, ℝ)) (n : ℕ) (i : WithDiscreteTopology (M (child n)).K),
    (M a).operator x (coordinates.symm (Sum.inl ⟨n, i⟩)) =
      (M (child n)).operator (blockRead n x) i / ((n : ℝ) + 1)
  scalarFormula : ∀ (x : C₀((M a).K, ℝ)) (n : ℕ),
    (M a).operator x (coordinates.symm (Sum.inr (Sum.inl n))) =
      scalarScale * (x (coordinates.symm (Sum.inr (Sum.inl n))).ofTopology / (((n : ℝ) + 1) ^ 2) -
        blockRead n x (M (child n)).distinguished / ((n : ℝ) + 1))
  valueAtInfinity : ∀ x : C₀((M a).K, ℝ),
    (M a).operator x (WithTopology.toTopology ⊥ (M a).distinguished) = 0

/-- The data to be checked against Saint Raymond's published construction.
Compactness and strictness are consequences to prove from these data. -/
structure PublishedRecursiveSystem where
  model : ∀ a : CountableOrdinal, PublishedModel a
  base : PublishedBase (model CountableOrdinal.zero)
  step : ∀ a : CountableOrdinal, 0 < a.val → PublishedStep model a

theorem PublishedStep.norm_blockRead_le {M : ∀ a : CountableOrdinal, PublishedModel a}
    {a : CountableOrdinal} (d : PublishedStep M a) (n : ℕ) (x : C₀((M a).K, ℝ)) :
    ‖d.blockRead n x‖ ≤ ‖x‖ := by
  change ‖(d.blockRead n x).toBCF‖ ≤ ‖x.toBCF‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro k
  change ‖d.blockRead n x k‖ ≤ ‖x.toBCF‖
  rw [d.blockRestriction]
  exact x.toBCF.norm_coe_le_norm _

theorem PublishedStep.norm_block_le {M : ∀ a : CountableOrdinal, PublishedModel a}
    {a : CountableOrdinal} (d : PublishedStep M a) (n : ℕ) (x : C₀((M a).K, ℝ))
    (i : WithDiscreteTopology (M (d.child n)).K) :
    ‖(M a).operator x (d.coordinates.symm (Sum.inl ⟨n, i⟩))‖ ≤
      2 / ((n : ℝ) + 1) * ‖x‖ := by
  rw [d.blockFormula, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  have hPoint : ‖(M (d.child n)).operator (d.blockRead n x) i‖ ≤
      ‖(M (d.child n)).operator (d.blockRead n x)‖ :=
    ((M (d.child n)).operator (d.blockRead n x)).toBCF.norm_coe_le_norm _
  have hBound : ‖(M (d.child n)).operator (d.blockRead n x)‖ ≤ 2 * ‖x‖ :=
    ((M (d.child n)).operator.le_opNorm (d.blockRead n x)).trans
      (mul_le_mul (M (d.child n)).operatorBound (d.norm_blockRead_le n x)
        (norm_nonneg _) (by norm_num))
  calc
    _ ≤ (2 * ‖x‖) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (hPoint.trans hBound) (by positivity)
    _ = _ := by ring

theorem PublishedStep.norm_scalar_le {M : ∀ a : CountableOrdinal, PublishedModel a}
    {a : CountableOrdinal} (d : PublishedStep M a) (n : ℕ) (x : C₀((M a).K, ℝ)) :
    ‖(M a).operator x (d.coordinates.symm (Sum.inr (Sum.inl n)))‖ ≤
      2 / ((n : ℝ) + 1) * ‖x‖ := by
  let p := (n : ℝ) + 1
  have hp : 1 ≤ p := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hp₂ : p ≤ p ^ 2 := by nlinarith
  have hc : ‖d.scalarScale‖ ≤ 1 := by rcases d.scalarScaleCases with h | h <;> rw [h] <;> norm_num
  let r := x (d.coordinates.symm (Sum.inr (Sum.inl n))).ofTopology
  let s := d.blockRead n x (M (d.child n)).distinguished
  have hR : ‖r‖ ≤ ‖x‖ := x.toBCF.norm_coe_le_norm _
  have hS : ‖s‖ ≤ ‖x‖ :=
    ((d.blockRead n x).toBCF.norm_coe_le_norm _).trans (d.norm_blockRead_le n x)
  have hR' : ‖r / p ^ 2‖ ≤ ‖x‖ / p := by
    rw [norm_div, Real.norm_of_nonneg (sq_nonneg _)]
    exact (div_le_div_of_nonneg_right hR (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hp₀ hp₂)
  have hS' : ‖s / p‖ ≤ ‖x‖ / p := by
    rw [norm_div, Real.norm_of_nonneg hp₀.le]
    exact div_le_div_of_nonneg_right hS hp₀.le
  rw [d.scalarFormula]
  change ‖d.scalarScale * (r / p ^ 2 - s / p)‖ ≤ 2 / p * ‖x‖
  calc
    _ = ‖d.scalarScale‖ * ‖r / p ^ 2 - s / p‖ := norm_mul _ _
    _ ≤ ‖r / p ^ 2 - s / p‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ ≤ ‖r / p ^ 2‖ + ‖s / p‖ := norm_sub_le _ _
    _ ≤ ‖x‖ / p + ‖x‖ / p := add_le_add hR' hS'
    _ = _ := by ring

/-- The published bound in the completed range passes to the full ambient
space by closed inclusion. Its dual is excluded by the compact tests. -/
theorem PublishedModel.operator_exact_pi {a : CountableOrdinal} (M : PublishedModel a) :
    IsPi C₀(WithDiscreteTopology M.K, ℝ) (multiplicativeRank a) (range M.operator) ∧
      ¬ IsSigma C₀(WithDiscreteTopology M.K, ℝ) (multiplicativeRank a) (range M.operator) := by
  refine ⟨?_, not_isSigma_of_compactPiUniversal a M.compactTests⟩
  have hRange :
      (Subtype.val : closure (range M.operator) → C₀(WithDiscreteTopology M.K, ℝ)) ''
        (Subtype.val ⁻¹' range M.operator) = range M.operator := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, subset_closure hy⟩, hy, rfl⟩
  have h := M.piCompletedRange.image_of_isClosedEmbedding isClosed_closure.isClosedEmbedding_subtypeVal
  rwa [hRange] at h

theorem PublishedModel.nonempty_compactFactor {a : CountableOrdinal} (M : PublishedModel a)
    (hCompact : IsCompactOperator M.operator) : Nonempty (ExactMultiplicativeCompactFactor a.succ) := by
  let : SeparableSpace C₀(M.K, ℝ) := M.domainSeparable
  let : SeparableSpace C₀(WithDiscreteTopology M.K, ℝ) := M.targetSeparable
  have hRank : successorRank a.succ.val = multiplicativeRank a := by
    simp only [successorRank, CountableOrdinal.succ_val, multiplicativeRank, add_assoc,
      one_add_one_eq_two]
  exact ⟨⟨C₀(WithDiscreteTopology M.K, ℝ),
    ⟨C₀(M.K, ℝ), M.operator, M.operatorInjective, hCompact⟩,
    hRank.symm ▸ M.operator_exact_pi.1, hRank.symm ▸ M.operator_exact_pi.2⟩⟩

end Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations
