module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualCompactMaps
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Function Set
open scoped Pointwise

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A noncanonical bidual vector can be scaled into the unit ball, then translated
against any canonical image of norm two. Its difference from that image remains
noncanonical. -/
theorem exists_unitBall_fiber_of_noncanonical
    (h : ¬ Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    let j := NormedSpace.inclusionInDoubleDual ℝ E
    ∃ (x : E) (k : StrongBidual E), 1 < ‖x‖ ∧ ‖j x + k‖ ≤ 1 ∧ k ∉ range j := by
  let j := NormedSpace.inclusionInDoubleDual ℝ E
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ ∉ range j := by
    by_contra! hall
    exact h hall
  have hw₀ne : w₀ ≠ 0 := by
    intro hzero
    exact hw₀ ⟨0, j.map_zero.trans hzero.symm⟩
  have hE : Nontrivial E := by
    by_contra! hE
    have : Subsingleton E := hE
    apply hw₀ne
    ext φ
    have hφ : φ = 0 := by ext x; simp [Subsingleton.elim x 0]
    simp [hφ]
  obtain ⟨x, hx⟩ := exists_norm_eq E (by norm_num : 0 ≤ (2 : ℝ))
  let s : ℝ := ‖w₀‖⁻¹
  have hs : 0 < s := inv_pos.mpr (norm_pos_iff.mpr hw₀ne)
  let w : StrongBidual E := s • w₀
  have hw : w ∉ range j := by
    rintro ⟨y, hy⟩
    apply hw₀
    refine ⟨s⁻¹ • y, ?_⟩
    change j y = s • w₀ at hy
    rw [map_smul, hy, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  refine ⟨x, w - j x, by rw [hx]; norm_num, ?_, ?_⟩
  · have hn : ‖w‖ = 1 := by
      change ‖s • w₀‖ = 1
      rw [norm_smul, Real.norm_of_nonneg hs.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀ne)]
    rw [add_comm (j x), sub_add_cancel, hn]
  · rintro ⟨y, hy⟩
    apply hw
    exact ⟨y + x, by rw [map_add, hy, sub_add_cancel]⟩

/-- A continuous linear functional vanishing on the kernel of one functional
belongs to its one-dimensional linear span. -/
theorem mem_bidual_span_of_zero_on_kernel (k z : StrongBidual E)
    (h : ∀ φ : StrongDual ℝ E, k φ = 0 → z φ = 0) :
    z ∈ Submodule.span ℝ {k} := by
  by_cases hk : k = 0
  · have hz : z = 0 := by ext φ; exact h φ (by rw [hk]; rfl)
    rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨φ, hφ⟩ : ∃ φ : StrongDual ℝ E, k φ ≠ 0 := by
    by_contra! hall
    apply hk
    ext φ
    exact hall φ
  let a := (k φ)⁻¹ • φ
  have ha : k a = 1 := by
    change k ((k φ)⁻¹ • φ) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hφ]
  refine Submodule.mem_span_singleton.mpr ⟨z a, ?_⟩
  ext ψ
  have hker : k (ψ - k ψ • a) = 0 := by
    rw [map_sub, map_smul, ha, smul_eq_mul, mul_one, sub_self]
  have hψ := h _ hker
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hψ
  change z a * k ψ = z ψ
  rw [mul_comm, hψ]

/-- A noncanonical bidual vector's evaluation kernel is total on the original space. -/
theorem eq_zero_of_vanishing_on_noncanonical_kernel {k : StrongBidual E}
    (hk : k ∉ range (NormedSpace.inclusionInDoubleDual ℝ E)) (x : E)
    (hx : ∀ φ : StrongDual ℝ E, k φ = 0 → φ x = 0) : x = 0 := by
  let j := NormedSpace.inclusionInDoubleDual ℝ E
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (mem_bidual_span_of_zero_on_kernel k (j x) hx)
  apply (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).injective
  change j x = j 0
  rw [map_zero, ← hc]
  by_cases hc₀ : c = 0
  · simp [hc₀]
  · exfalso
    apply hk
    refine ⟨c⁻¹ • x, ?_⟩
    rw [map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc₀, one_smul]

/-- A finite-dimensional enlargement of the canonical image of a Banach space is closed. -/
theorem isClosed_canonical_range_add_span [CompleteSpace E] (k : StrongBidual E) :
    IsClosed (range (NormedSpace.inclusionInDoubleDual ℝ E) +
      (Submodule.span ℝ {k} : Set (StrongBidual E))) := by
  let j := NormedSpace.inclusionInDoubleDual ℝ E
  let J := LinearMap.range j.toLinearMap
  let K := Submodule.span ℝ {k}
  have hj : Isometry j := (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).isometry
  have hJ : IsClosed (J : Set (StrongBidual E)) := hj.isClosedEmbedding.isClosed_range
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (finite_singleton k)
  change IsClosed ((J : Set (StrongBidual E)) + (K : Set (StrongBidual E)))
  rw [← Submodule.coe_sup]
  exact Submodule.isClosed_sup_finiteDimensional J K hJ

end Papers.ComplexityPolishSubgroups20261115.BidualImages
