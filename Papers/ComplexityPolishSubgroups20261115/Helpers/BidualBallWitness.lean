module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualBallWitnessGeometry
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualBallIdentityCorrection
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CompactHilbertCoordinates
public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesPublishedInputs

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Function Set TopologicalSpace
open scoped Pointwise

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

/-- Choose a noncanonical vector with a unit-ball representative as in Remark 12.7.
A compact coordinate operator built from its evaluation kernel has exactly the prescribed
one-dimensional bidual kernel. -/
theorem exists_compact_hilbert_strict_bidual_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace (StrongDual ℝ E)]
    (hE : ¬ Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    ∃ R : E →L[ℝ] RealSequenceHilbert, Injective R ∧ IsCompactOperator R ∧
      let j := NormedSpace.inclusionInDoubleDual ℝ E
      let T := strongBidualAdjoint R
      IsClosed (range j + (T.ker : Set (StrongBidual E))) ∧
        ∃ (x : E) (k : StrongBidual E), 1 < ‖x‖ ∧ ‖j x + k‖ ≤ 1 ∧
          k ∉ range j ∧ T.ker = Submodule.span ℝ {k} := by
  let j := NormedSpace.inclusionInDoubleDual ℝ E
  obtain ⟨x, k, hx, hBall, hk⟩ := exists_unitBall_fiber_of_noncanonical hE
  let M := k.ker
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq M
  obtain ⟨R, hCompact, hRk⟩ := exists_compact_hilbert_operator_with_bidual_kernel
    (fun n ↦ (d n : StrongDual ℝ E))
  let T := strongBidualAdjoint R
  have hZeroOn (z : StrongBidual E) (hz : ∀ n, z (d n : StrongDual ℝ E) = 0)
      (φ : StrongDual ℝ E) (hφ : k φ = 0) : z φ = 0 := by
    let g : M → ℝ := fun ψ ↦ z ψ
    have hg : Continuous g := z.continuous.comp continuous_subtype_val
    exact congrFun (hd.equalizer hg continuous_const (funext hz)) ⟨φ, hφ⟩
  have hK : T.ker = Submodule.span ℝ {k} := by
    apply le_antisymm
    · intro z hz
      exact mem_bidual_span_of_zero_on_kernel k z (hZeroOn z ((hRk z).mp hz))
    · apply Submodule.span_le.mpr
      intro z hz
      have hEq : z = k := Set.mem_singleton_iff.mp hz
      subst z
      exact (hRk k).mpr fun n ↦ (d n).property
  have hInj : Injective R := by
    intro y z hyz
    apply sub_eq_zero.mp
    apply eq_zero_of_vanishing_on_noncanonical_kernel hk (y - z)
    have hRZero : R (y - z) = 0 := by rw [map_sub, hyz, sub_self]
    have hTZero : T (j (y - z)) = 0 := by
      ext ψ
      change ψ (R (y - z)) = 0
      rw [hRZero, map_zero]
    exact hZeroOn (j (y - z)) ((hRk _).mp hTZero)
  refine ⟨R, hInj, hCompact, ?_, x, k, hx, hBall, hk, hK⟩
  change IsClosed (range j + (T.ker : Set (StrongBidual E)))
  rw [hK]
  exact isClosed_canonical_range_add_span k

/-- James's real Banach space and a compact injection into the separable Hilbert
space of real square-summable sequences witness the strictness in Remark 12.7. -/
theorem exists_james_compact_strict_bidual_ball :
    SeparableSpace (StrongBidual James.JamesSpace) ∧ SeparableSpace RealSequenceHilbert ∧
      ∃ R : James.JamesSpace →L[ℝ] RealSequenceHilbert, Injective R ∧ IsCompactOperator R ∧
        let j := NormedSpace.inclusionInDoubleDual ℝ James.JamesSpace
        let T := strongBidualAdjoint R
        let K := (T.ker : Set (StrongBidual James.JamesSpace))
        let D := Metric.closedBall (0 : StrongBidual James.JamesSpace) 1
        let C := Metric.closedBall (0 : James.JamesSpace) 1
        IsClosed (range j + K) ∧ T '' (D \ (range j + K)) ⊂ T '' D \ T '' (j '' C) := by
  have hSep := James.james_duals_separable
  have : SeparableSpace (StrongDual ℝ James.JamesSpace) := hSep.2.1
  have hE : ¬ Surjective (NormedSpace.inclusionInDoubleDual ℝ James.JamesSpace) := by
    intro h
    exact Literature.jamesCanonicalImageMaximal.ne_top (LinearMap.range_eq_top.mpr h)
  obtain ⟨R, hInj, hCompact, hClosed, x, k, hx, hBall, _, hK⟩ :=
    exists_compact_hilbert_strict_bidual_ball hE
  have hk : k ∈ (strongBidualAdjoint R).ker := hK.symm ▸ Submodule.mem_span_singleton_self k
  obtain ⟨hSubset, hWitness⟩ := unitBall_image_sdiff_of_full_saturation R hInj
  refine ⟨hSep.2.2.1, realSequenceHilbert_separable, R, hInj, hCompact, hClosed, ?_⟩
  refine lt_of_le_not_ge hSubset ?_
  obtain ⟨hMem, hNot⟩ := hWitness x hx k hk hBall
  exact fun h ↦ hNot (h hMem)

end Papers.ComplexityPolishSubgroups20261115.BidualImages
