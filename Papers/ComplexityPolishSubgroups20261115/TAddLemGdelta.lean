module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualCompactImages
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeFrechet
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelativeExtension
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Function Set Topology TopologicalSpace BorelHierarchy BidualImages
open scoped Pointwise Ordinal

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SeparableSpace (StrongBidual E)] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [BanachTree.FrechetSpace F]

set_option maxHeartbeats 1000000 in
-- @node: lem:add-lem-gdelta
lemma add_lem_gdelta (R : E →L[ℝ] F) (hR : Function.Injective R)
    (hW : IsClosed (((NormedSpace.inclusionInDoubleDual ℝ E).range ⊔
      (strongBidualAdjoint R).ker : Submodule ℝ (StrongBidual E)) : Set (StrongBidual E)))
    {C : Set E} (hC : IsClosed C) (hBound : Bornology.IsBounded C) : IsPi F 2 (R '' C) := by
  let j := NormedSpace.inclusionInDoubleDual ℝ E
  let T := strongBidualAdjoint R
  let K := T.ker
  let A := j '' C + (K : Set (StrongBidual E))
  have hj : Function.Injective j := (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).injective
  have hJK : Disjoint j.range K := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x, rfl⟩ hx
    have hx0 : R x = 0 := (strongBidualAdjoint_canonical_eq_zero_iff R x).mp hx
    rw [hR (hx0.trans R.map_zero.symm), map_zero]
  have hA : IsClosed A :=
    isClosed_image_add_submodule_of_isClosed_sup (B := StrongBidual E) j hj K T.isClosed_ker hJK hW hC
  obtain ⟨r, _, hCball⟩ := hBound.subset_closedBall_lt 0 (0 : E)
  let D := Metric.closedBall (0 : StrongBidual E) r
  have hCD : j '' C ⊆ D := by
    rintro _ ⟨x, hx, rfl⟩
    let e := NormedSpace.inclusionInDoubleDualLi (E := E) ℝ
    have hMap := e.isometry.mapsTo_closedBall (0 : E) r
    rw [e.map_zero] at hMap
    exact hMap (hCball hx)
  obtain ⟨c, ρ, hCover⟩ := exists_closedBall_cover (B := StrongBidual E) (U := Aᶜ)
    hA.isOpen_compl
  have hDA : D \ A = ⋃ n, D ∩ Metric.closedBall (c n) (ρ n) := by
    rw [sdiff_eq, hCover, inter_iUnion]
  let wImage (S : Set (StrongBidual E)) : Set (WeakStarBidual F) :=
    StrongDual.toWeakDual '' (T '' S)
  have hWD : IsClosed (wImage D) :=
    isClosed_weakImage_of_isCompact R (WeakDual.isCompact_closedBall _ _)
  have hWDB (n : ℕ) : IsClosed (wImage (D ∩ Metric.closedBall (c n) (ρ n))) := by
    apply isClosed_weakImage_of_isCompact R
    rw [preimage_inter]
    exact (WeakDual.isCompact_closedBall _ _).inter_right (WeakDual.isClosed_closedBall _ _)
  have hWDA : wImage (D \ A) = ⋃ n, wImage (D ∩ Metric.closedBall (c n) (ρ n)) := by
    simp only [wImage, hDA, image_iUnion]
  let i := canonicalWeakStarBidual (F := F)
  have hi : Function.Injective i := canonicalWeakStarBidual_injective
  have hJR : i '' (R '' C) = wImage (j '' C) := by
    simpa only [wImage, image_image] using
      congrArg (fun f : E → WeakStarBidual F ↦ f '' C) (funext (canonicalWeakStarBidual_comp R))
  have hCorrect : i '' (R '' C) = wImage D \ wImage (D \ A) := by
    rw [hJR]
    change StrongDual.toWeakDual '' (T '' (j '' C)) = _
    rw [strongBidualAdjoint_correctBall R hCD,
      Set.image_sdiff (StrongDual.toWeakDual (𝕜 := ℝ) (E := StrongDual ℝ F)).injective]
  have hPre : R '' C = i ⁻¹' (wImage D) \ i ⁻¹' (wImage (D \ A)) := by
    rw [← preimage_sdiff, ← hCorrect, preimage_image_eq _ hi]
  have hClosedF : IsClosed (i ⁻¹' wImage D) := hWD.preimage i.continuous
  have hSigma : IsSigma F 2 (i ⁻¹' wImage (D \ A)) := by
    apply (isSigma_two_iff_exists_closed (X := F)).mpr
    refine ⟨fun n ↦ i ⁻¹' wImage (D ∩ Metric.closedBall (c n) (ρ n)),
      fun n ↦ (hWDB n).preimage i.continuous, ?_⟩
    rw [hWDA, preimage_iUnion]
  let : PseudoMetricSpace F := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F
  rw [hPre]
  simpa only [IsPi, sdiff_eq, compl_inter, compl_compl, union_comm] using
    hSigma.union_isOpen hClosedF.isOpen_compl

end Papers.ComplexityPolishSubgroups20261115
