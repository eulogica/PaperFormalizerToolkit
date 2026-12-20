/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.Compact.Averaging
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Haar-averaged positive invariant Gram operator (extracted subsection)

Adapted from TauCeti commit a6027b1d24fcb935c53bd5b50d11b40991cda418.
This paper-owned port retains the declarations needed by the SU(2) proof.
Module imports are rewritten for PaperFormalizerToolkit; the Lean 4.33.0 pin is retained.
-/

public section

open MeasureTheory RCLike TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

section NormedField

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [Group G] [TopologicalSpace G]
  [CompactSpace G] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- If [a representation of a compact group is continuous](hyp:hπ), then [there is a positive
constant such that every action operator sends each vector to a vector whose norm is at least
that constant times the original norm](goal).

The bound comes from applying the inverse operator `π g⁻¹`, whose norm is bounded uniformly in `g`
because `G` is compact and `π` is continuous. Only the seminormed-space structure is involved,
so this is stated before the inner product enters. -/
theorem exists_pos_mul_norm_le_norm_map (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : G) (v : V), c * ‖v‖ ≤ ‖π g v‖ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun g : G ↦ π g)
    hπ.continuousOn
  set M' := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M'⁻¹, inv_pos.mpr hM'pos, fun g v ↦ ?_⟩
  have hcancel : π g⁻¹ (π g v) = v := Representation.inv_self_apply π.toRepresentation g v
  have hstep : ‖v‖ ≤ M' * ‖π g v‖ :=
    calc ‖v‖ = ‖π g⁻¹ (π g v)‖ := by rw [hcancel]
      _ ≤ ‖π g⁻¹‖ * ‖π g v‖ := (π g⁻¹).le_opNorm _
      _ ≤ M' * ‖π g v‖ :=
        mul_le_mul_of_nonneg_right ((hM g⁻¹ (Set.mem_univ _)).trans (le_max_left _ _))
          (norm_nonneg _)
  rw [inv_mul_le_iff₀ hM'pos]
  exact hstep

end NormedField

section Gram

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

include hπ

/-- The family `g ↦ (π g)† ∘ (π g)` of positive operators, as a continuous map on the group.

This is the integrand of the unitarian trick: its value at `g` is the Gram operator of the
pulled-back form `(v, w) ↦ ⟪π g v, π g w⟫`. -/
private noncomputable def gramFamily : C(G, V →L[𝕜] V) where
  toFun g := (ContinuousLinearMap.adjoint (π g)).comp (π g)
  continuous_toFun :=
    (ContinuousLinearMap.compL 𝕜 V V V).continuous₂.comp
      (((ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := V) (F := V)).continuous.comp hπ).prodMk hπ)

/-- For [a representation of a compact group on a Hilbert space](hyp:π) that
[is continuous](hyp:hπ), the [Gram operator](goal) represents the inner product averaged over
the group using normalized Haar measure. Its construction [uses the underlying real scalar
action](step:1), [records compatibility of real and original scalar multiplication](step:2),
and [averages the operators obtained by composing each action with its adjoint](step:3).

The averaged form is recorded through this operator rather than as a second
`InnerProductSpace` structure: Lean fixes one inner product on `V`, and it is the operator identity
`(π g)† ∘ gramOperator π hπ ∘ (π g) = gramOperator π hπ` that expresses `G`-invariance of the
averaged form. The real scalar action needed for integration is the canonical restriction of the
`𝕜`-action, so no additional scalar structure on `V` is required. -/
noncomputable def gramOperator : V →L[𝕜] V :=
  letI := NormedSpace.restrictScalars ℝ 𝕜 V
  letI := IsScalarTower.restrictScalars ℝ 𝕜 V
  haarAverage G (𝕜 := 𝕜) (gramFamily π hπ)

/-- If the representation is continuous, then [the inner product of a vector with
the Gram operator applied to a second vector equals the normalized Haar average of the inner
products of their images under the group action](goal). -/
theorem inner_gramOperator (v w : V) :
    ⟪v, gramOperator π hπ w⟫_𝕜 = ∫ g, ⟪π g v, π g w⟫_𝕜 ∂haarProb G := by
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  let := IsScalarTower.restrictScalars ℝ 𝕜 V
  have h := ((innerSL 𝕜 v).comp (ContinuousLinearMap.apply 𝕜 V w)).haarAverage_comp_comm
    (G := G) (gramFamily π hπ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h
  rw [gramOperator, ← innerSL_apply_apply, ← h, haarAverage_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [ContinuousMap.comp_apply]
  dsimp [gramFamily]
  exact ContinuousLinearMap.adjoint_inner_right (π g) v (π g w)

/-- If the representation is continuous, then [the inner product of the Gram
operator applied to a vector with a second vector equals the normalized Haar average of the
inner products of their images under the group action](goal). -/
theorem inner_gramOperator_left (v w : V) :
    ⟪gramOperator π hπ v, w⟫_𝕜 = ∫ g, ⟪π g v, π g w⟫_𝕜 ∂haarProb G := by
  rw [← inner_conj_symm, inner_gramOperator, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ inner_conj_symm _ _)

/-- If the representation is continuous, then [its Gram operator is symmetric:
applying it to either argument of the inner product gives the same result](goal). -/
theorem isSymmetric_gramOperator : (gramOperator π hπ : V →ₗ[𝕜] V).IsSymmetric := fun v w ↦ by
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_gramOperator_left, inner_gramOperator]

/-- If the representation is continuous, then [its Gram operator equals its
adjoint](goal). -/
theorem isSelfAdjoint_gramOperator : IsSelfAdjoint (gramOperator π hπ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_gramOperator π hπ)

/-! ### Positive definiteness

Nondegeneracy of the averaged form is where compactness of `G` enters a second time: the operator
norms `‖π g‖` are uniformly bounded, so `‖π g v‖` is bounded *below* by a positive multiple of
`‖v‖`, and the average of `‖π g v‖ ^ 2` cannot collapse to zero. -/

omit [CompleteSpace V] in
/-- Integrability of `g ↦ ‖π g v‖ ^ 2`: the integrand is continuous on a compact group carrying a
measure that is finite on compact sets. -/
private theorem integrable_norm_sq (v : V) :
    Integrable (fun g ↦ ‖π g v‖ ^ 2) (haarProb G) :=
  ((continuous_norm.comp (hπ.clm_apply continuous_const)).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- If the representation is continuous, then [the inner product of the Gram
operator applied to a vector with that vector equals the normalized Haar average of the
squared norms of its images under the group action, viewed in the scalar field](goal). -/
theorem inner_gramOperator_self (v : V) :
    ⟪gramOperator π hπ v, v⟫_𝕜 = ((∫ g, ‖π g v‖ ^ 2 ∂haarProb G : ℝ) : 𝕜) := by
  rw [inner_gramOperator_left, ← integral_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp [inner_self_eq_norm_sq_to_K]

-- keep: Preserve isPositive_gramOperator as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If the representation is continuous, then [its Gram operator is symmetric and
the real part of its inner product with the original vector is nonnegative for every
vector](goal). -/
theorem isPositive_gramOperator : (gramOperator π hπ).IsPositive := by
  refine ⟨isSymmetric_gramOperator π hπ, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_gramOperator_self, ofReal_re]
  exact integral_nonneg fun g ↦ by positivity

/-- If the representation is continuous, then [there is a positive constant such
that, for every vector, the real part of the inner product of its Gram-operator image with
itself is at least that constant times its original squared norm](goal). -/
theorem exists_pos_mul_norm_sq_le_re_inner_gramOperator :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V, c * ‖v‖ ^ 2 ≤ re ⟪gramOperator π hπ v, v⟫_𝕜 := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_le_norm_map π hπ
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun v ↦ ?_⟩
  rw [inner_gramOperator_self, ofReal_re, ← mul_pow]
  have h := integral_mono (integrable_const ((c * ‖v‖) ^ 2)) (integrable_norm_sq π hπ v)
    fun g ↦ pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) (hbound g v) 2
  simpa using h

/-- If the representation is continuous and [the vector is nonzero](hyp:hv), then
[the real part of the inner product of its Gram-operator image with the original vector is
strictly positive](goal). -/
theorem re_inner_gramOperator_self_pos {v : V} (hv : v ≠ 0) :
    0 < re ⟪gramOperator π hπ v, v⟫_𝕜 := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_sq_le_re_inner_gramOperator π hπ
  exact (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))).trans_le (hbound v)

-- keep: Preserve gramOperator_injective as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If the representation is continuous, then [its Gram operator is injective:
vectors with the same image are equal](goal). -/
theorem gramOperator_injective : Function.Injective (gramOperator π hπ) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  have := re_inner_gramOperator_self_pos π hπ hne
  rw [hv, inner_zero_left, map_zero] at this
  exact lt_irrefl 0 this

/-! ### Invariance -/

/-- If the representation is continuous, then [applying the same group element to
both vectors leaves their Gram-operator inner product unchanged](goal). -/
@[simp]
theorem inner_gramOperator_map_map (g : G) (v w : V) :
    ⟪π g v, gramOperator π hπ (π g w)⟫_𝕜 = ⟪v, gramOperator π hπ w⟫_𝕜 := by
  rw [inner_gramOperator, inner_gramOperator]
  simpa only [map_mul, mul_apply_eq_comp] using
    integral_mul_right_eq_self (μ := haarProb G) (fun h ↦ ⟪π h v, π h w⟫_𝕜) g

/-- If the representation is continuous, then [composing any action operator,
followed by the Gram operator and then by the adjoint of that action operator, gives the Gram
operator again](goal). -/
@[simp]
theorem adjoint_comp_gramOperator_comp (g : G) :
    (ContinuousLinearMap.adjoint (π g)).comp ((gramOperator π hπ).comp (π g)) =
      gramOperator π hπ := by
  ext w
  apply ext_inner_left 𝕜
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_gramOperator_map_map]

-- keep: Preserve isUnitarizable as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If a representation of a compact group on a Hilbert space is continuous, then
[there is a continuous linear self-adjoint operator whose inner product with every nonzero
original vector has strictly positive real part, and which is unchanged by composition with
any action operator on the right and its adjoint on the left](goal).

This operator is the input to unitarization: retopologizing `V` by `⟪S ·, ·⟫`, or conjugating `π`
by `S ^ (1 / 2)`, makes every `π g` unitary. Neither construction is carried out here, so this file
does not itself produce an `IsUnitary` representation;
`ContRepresentation.exists_isUnitary_congr` does, for a finite-dimensional carrier. -/
theorem isUnitarizable :
    ∃ S : V →L[𝕜] V, IsSelfAdjoint S ∧ (∀ v : V, v ≠ 0 → 0 < re ⟪S v, v⟫_𝕜) ∧
      ∀ g : G, (ContinuousLinearMap.adjoint (π g)).comp (S.comp (π g)) = S :=
  ⟨gramOperator π hπ, isSelfAdjoint_gramOperator π hπ,
    fun _ hv ↦ re_inner_gramOperator_self_pos π hπ hv, adjoint_comp_gramOperator_comp π hπ⟩


end Gram
end ContRepresentation
