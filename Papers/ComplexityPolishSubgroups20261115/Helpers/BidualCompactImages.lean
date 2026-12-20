module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualCompactMaps
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualImageSaturation
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Function Set Topology TopologicalSpace
open scoped Pointwise

/-- An open set in a separable normed space is a countable union of actual closed balls. -/
theorem exists_closedBall_cover {B : Type*} [NormedAddCommGroup B] [SeparableSpace B]
    {U : Set B} (hU : IsOpen U) :
    ∃ (c : ℕ → B) (r : ℕ → ℝ), U = ⋃ n, Metric.closedBall (c n) (r n) := by
  classical
  rcases U.eq_empty_or_nonempty with hEmpty | hNonempty
  · refine ⟨fun _ ↦ 0, fun _ ↦ -1, ?_⟩
    simp only [hEmpty, Metric.closedBall_of_neg (by norm_num : (-1 : ℝ) < 0), iUnion_empty]
  · let : Nonempty U := hNonempty.to_subtype
    have hRadius : ∀ u : U, ∃ r : ℝ, 0 < r ∧ Metric.ball (u : B) r ⊆ U :=
      fun u ↦ Metric.isOpen_iff.mp hU (u : B) u.property
    choose r hr hInside using hRadius
    have hCover : U ⊆ ⋃ u : U, Metric.ball (u : B) (r u / 2) := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr ⟨z, hz⟩))⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
      (fun u : U ↦ Metric.ball (u : B) (r u / 2)) (fun _ ↦ Metric.isOpen_ball) hCover
    refine ⟨fun n ↦ (v n : B), fun n ↦ r (v n) / 2, le_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hv hx)
      exact mem_iUnion.mpr ⟨n, Metric.ball_subset_closedBall hn⟩
    · refine iUnion_subset fun n ↦ ?_
      exact (Metric.closedBall_subset_ball (half_lt_self (hr (v n)))).trans (hInside (v n))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The actual bidual saturation is precisely the inverse image of the image. -/
theorem strongBidualAdjoint_saturation (R : E →L[ℝ] F) (S : Set (StrongBidual E)) :
    S + ((strongBidualAdjoint R).ker : Set (StrongBidual E)) =
      strongBidualAdjoint R ⁻¹' (strongBidualAdjoint R '' S) := by
  let T := strongBidualAdjoint R
  ext z
  constructor
  · rintro ⟨x, hx, k, hk, rfl⟩
    change T k = 0 at hk
    exact ⟨x, hx, by rw [map_add, hk, add_zero]⟩
  · rintro ⟨x, hx, hTx⟩
    refine ⟨x, hx, z - x, ?_, ?_⟩
    · change T (z - x) = 0
      apply DFunLike.ext
      intro φ
      have hEval := congrArg (fun w : StrongBidual F ↦ w φ) hTx
      change x (φ.comp R) = z (φ.comp R) at hEval
      change z (φ.comp R) - x (φ.comp R) = 0
      exact sub_eq_zero.mpr hEval.symm
    · change x + (z - x) = z
      apply DFunLike.ext
      intro ψ
      change x ψ + (z ψ - x ψ) = z ψ
      rw [add_comm, sub_add_cancel]

/-- The manuscript's correct-ball equality in the strong bidual. -/
theorem strongBidualAdjoint_correctBall (R : E →L[ℝ] F) {C : Set E} {D : Set (StrongBidual E)}
    (hCD : (NormedSpace.inclusionInDoubleDual ℝ E) '' C ⊆ D) :
    strongBidualAdjoint R '' ((NormedSpace.inclusionInDoubleDual ℝ E) '' C) =
      strongBidualAdjoint R '' D \ strongBidualAdjoint R ''
        (D \ ((NormedSpace.inclusionInDoubleDual ℝ E) '' C +
          ((strongBidualAdjoint R).ker : Set (StrongBidual E)))) := by
  rw [strongBidualAdjoint_saturation]
  let T := strongBidualAdjoint R
  let S := (NormedSpace.inclusionInDoubleDual ℝ E) '' C
  change T '' S = T '' D \ T '' (D \ T ⁻¹' (T '' S))
  ext y
  constructor
  · intro hy
    refine ⟨Set.image_mono hCD hy, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact hz.2 hy
  · rintro ⟨⟨z, hz, rfl⟩, hOut⟩
    by_contra hS
    exact hOut ⟨z, ⟨hz, hS⟩, rfl⟩

/-- Changing the bidual topology preserves the image set as a set of functionals. -/
theorem weakStarBidualAdjoint_image_eq (R : E →L[ℝ] F) (S : Set (StrongBidual E)) :
    weakStarBidualAdjoint R '' (WeakDual.toStrongDual ⁻¹' S) =
      StrongDual.toWeakDual '' (strongBidualAdjoint R '' S) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨strongBidualAdjoint R (WeakDual.toStrongDual z), ⟨_, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨StrongDual.toWeakDual z, ?_, ?_⟩
    · simpa only [mem_preimage, StrongDual.toStrongDual_toWeakDual] using hz
    · simp only [weakStarBidualAdjoint, StrongDual.toStrongDual_toWeakDual]

/-- Under the actual weak-star topology, a weakly compact source set has a closed
adjoint image. The original strong bidual appears only in the specification of S. -/
theorem isClosed_weakImage_of_isCompact (R : E →L[ℝ] F) {S : Set (StrongBidual E)}
    (hS : IsCompact (WeakDual.toStrongDual ⁻¹' S)) :
    IsClosed (StrongDual.toWeakDual '' (strongBidualAdjoint R '' S)) := by
  rw [← weakStarBidualAdjoint_image_eq]
  exact (hS.image (continuous_weakStarBidualAdjoint R)).isClosed

end Papers.ComplexityPolishSubgroups20261115.BidualImages
