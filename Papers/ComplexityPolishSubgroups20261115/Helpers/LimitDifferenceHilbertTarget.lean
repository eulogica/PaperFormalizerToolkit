module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceCofinalAssembly
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceStageFunctoriality
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSuccessorExactClassification
public import Mathlib.Logic.Denumerable

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Set Topology TopologicalSpace BidualImages BorelHierarchy
open scoped ENNReal

noncomputable section

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem nonempty_linearIsometryEquiv_realSequenceHilbert
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] (hE : ¬ FiniteDimensional ℝ E) :
    Nonempty (E ≃ₗᵢ[ℝ] RealSequenceHilbert) := by
  classical
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have : DiscreteTopology w := by
    apply DiscreteTopology.of_forall_le_dist (r := 1) zero_lt_one
    intro i j hij
    change 1 ≤ dist (i : E) (j : E)
    rw [dist_eq_norm, ← congrFun hb i, ← congrFun hb j]
    have hs : ‖b i - b j‖ ^ 2 = (2 : ℝ) := by
      rw [norm_sub_sq_real, b.orthonormal.inner_eq_zero hij,
        b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j]
      norm_num
    by_contra! hd
    have hh := mul_le_mul hd.le hd.le (norm_nonneg (b i - b j)) zero_le_one
    nlinarith
  have : Countable w := separableSpace_iff_countable.mp inferInstance
  have : Infinite w := by
    apply not_finite_iff_infinite.mp
    intro hw
    let : Fintype w := Fintype.ofFinite w
    exact hE b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  let : Denumerable w := (nonempty_denumerable w).some
  let e : ℕ ≃ w := (Denumerable.eqv w).symm
  have hRange : Set.range (b ∘ e) = Set.range b :=
    e.surjective.range_comp b
  refine ⟨(HilbertBasis.mk (b.orthonormal.comp e e.injective) ?_).repr⟩
  rw [hRange, b.dense_span]

namespace CofinalAssembly

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

/-- Completeness of the assembled ℓ₂ sum follows from the complete closed
target blocks. -/
theorem completeSpace_ambient : CompleteSpace A.Ambient := inferInstance

/-- A single closed Hilbert block embeds linearly and injectively into the assembly. -/
theorem ambient_not_finiteDimensional : ¬ FiniteDimensional ℝ A.Ambient := by
  intro h
  let f := lp.singleContinuousLinearMap ℝ A.targetBlock 2 0
  have hf : Function.Injective f := (lp.isometry_single (p := 2) (i := 0)).injective
  exact A.targetBlock_not_finiteDimensional 0 (FiniteDimensional.of_injective f.toLinearMap hf)

/-- Identify the actual ambient Hilbert sum with real ℓ₂ by reindexing a Hilbert
basis. Separability is inherited from the countable sum of the separable blocks. -/
def hilbertTargetLinearIsometryEquiv : A.Ambient ≃ₗᵢ[ℝ] RealSequenceHilbert :=
  (nonempty_linearIsometryEquiv_realSequenceHilbert A.Ambient A.ambient_not_finiteDimensional).some

end CofinalAssembly

section StageTransfer

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [PolishSpace K]

private theorem soleckiRank_le_of_stageHom (H : PolishSubgroup G) (L : PolishSubgroup K)
    (f : G →* K) (hf : Continuous f) (h : ∀ x, f x ∈ L.subgroup ↔ x ∈ H.subgroup) :
    soleckiRank H ≤ soleckiRank L := by
  obtain ⟨a, ha, hA⟩ := exists_soleckiRank_stage_eq L
  rw [← ha]
  apply soleckiRank_le_of_stage_eq
  apply PolishSubgroup.eq_of_subgroup_eq
  refine le_antisymm ?_ (soleckiStage_contains H a)
  intro x hx
  have hMap := soleckiStage_mapsTo H L f hf (fun x hx ↦ (h x).mpr hx) a hx
  rw [hA] at hMap
  exact (h x).mp hMap

private theorem sourceInStage_pointclasses_preimage (H : PolishSubgroup G) (L : PolishSubgroup K)
    (f : G →* K) (hf : Continuous f) (h : ∀ x, f x ∈ L.subgroup ↔ x ∈ H.subgroup)
    (a : CountableOrdinal) (i : Ordinal.{0}) :
    (sourceInStageDifferencePi L a i → sourceInStageDifferencePi H a i) ∧
      (sourceInStageSigma L a i → sourceInStageSigma H a i) := by
  let : TopologicalSpace (soleckiStage H a).subgroup := (soleckiStage H a).topology
  let : TopologicalSpace (soleckiStage L a).subgroup := (soleckiStage L a).topology
  let hMap : MapsTo f (H.subgroup : Set G) (L.subgroup : Set K) := fun x hx ↦ (h x).mpr hx
  let fStage := soleckiStageHom H L f hf hMap a
  have hCont : Continuous fStage := continuous_soleckiStageHom H L f hf hMap a
  have hPre : fStage ⁻¹' {y : (soleckiStage L a).subgroup | y.val ∈ L.subgroup} =
      {x : (soleckiStage H a).subgroup | x.val ∈ H.subgroup} := Set.ext fun x ↦ h x.val
  constructor
  · intro hD
    change IsDifferencePi _ i {y : (soleckiStage L a).subgroup | y.val ∈ L.subgroup} at hD
    change IsDifferencePi _ i {x : (soleckiStage H a).subgroup | x.val ∈ H.subgroup}
    simpa only [hPre] using hD.preimage hCont
  · intro hS
    change IsSigma _ i {y : (soleckiStage L a).subgroup | y.val ∈ L.subgroup} at hS
    change IsSigma _ i {x : (soleckiStage H a).subgroup | x.val ∈ H.subgroup}
    simpa only [hPre] using hS.preimage hCont

/-- A bicontinuous isomorphism of the ambient groups that identifies the source
subgroups preserves their rank and their relative pointclasses in the actual stages. -/
theorem soleckiRank_and_sourceInStage_of_mulEquiv (H : PolishSubgroup G) (L : PolishSubgroup K)
    (e : G ≃* K) (he : Continuous e) (hei : Continuous e.symm)
    (h : ∀ x, e x ∈ L.subgroup ↔ x ∈ H.subgroup) (a : CountableOrdinal) (i : Ordinal.{0}) :
    soleckiRank L = soleckiRank H ∧
      (sourceInStageDifferencePi L a i ↔ sourceInStageDifferencePi H a i) ∧
      (sourceInStageSigma L a i ↔ sourceInStageSigma H a i) := by
  have hInv (y : K) : e.symm y ∈ H.subgroup ↔ y ∈ L.subgroup := by
    simpa only [e.apply_symm_apply] using (h (e.symm y)).symm
  have hForward := sourceInStage_pointclasses_preimage H L e.toMonoidHom he h a i
  have hBackward := sourceInStage_pointclasses_preimage L H e.symm.toMonoidHom hei hInv a i
  exact ⟨le_antisymm (soleckiRank_le_of_stageHom L H e.symm.toMonoidHom hei hInv)
    (soleckiRank_le_of_stageHom H L e.toMonoidHom he h),
    ⟨hForward.1, hBackward.1⟩, ⟨hForward.2, hBackward.2⟩⟩

end StageTransfer

section OperatorTransfer

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Transfer the codomain of a continuous linear operator by a linear isometry equivalence. -/
def isometricTargetOperator (e : E ≃ₗᵢ[ℝ] F) (R : D →L[ℝ] E) : D →L[ℝ] F :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp R

@[simp] theorem isometricTargetOperator_apply (e : E ≃ₗᵢ[ℝ] F) (R : D →L[ℝ] E) (x : D) :
    isometricTargetOperator e R x = e (R x) := rfl

theorem isCompactOperator_isometricTargetOperator (e : E ≃ₗᵢ[ℝ] F) (R : D →L[ℝ] E)
    (hR : IsCompactOperator R) : IsCompactOperator (isometricTargetOperator e R) :=
  hR.clm_comp e.toContinuousLinearEquiv.toContinuousLinearMap

theorem injective_isometricTargetOperator (e : E ≃ₗᵢ[ℝ] F) (R : D →L[ℝ] E)
    (hR : Function.Injective R) : Function.Injective (isometricTargetOperator e R) :=
  e.injective.comp hR

variable [CompleteSpace D] [SeparableSpace D]
  [PolishSpace (Multiplicative E)] [PolishSpace (Multiplicative F)]

/-- The transported operator range is the literal ambient image of the original carrier. -/
theorem operatorPolishRange_isometricTargetOperator (e : E ≃ₗᵢ[ℝ] F) (R : D →L[ℝ] E)
    (hR : Function.Injective R) :
    ((operatorPolishRange (isometricTargetOperator e R)
      (injective_isometricTargetOperator e R hR)).subgroup : Set (Multiplicative F)) =
      e.toLinearEquiv.toAddEquiv.toMultiplicative ''
        ((operatorPolishRange R hR).subgroup : Set (Multiplicative E)) := by
  change range (fun x : D ↦ e (R x)) = e '' range R
  exact range_comp e R

/-- The isometric transfer of a compact injective operator preserves the rank
and relative additive and difference classes of its intrinsic Polish range. -/
theorem operatorPolishRange_isometricTarget_rank_classes (e : E ≃ₗᵢ[ℝ] F) (R : D →L[ℝ] E)
    (hR : Function.Injective R) (a : CountableOrdinal) (i : Ordinal.{0}) :
    let H := operatorPolishRange R hR
    let L := operatorPolishRange (isometricTargetOperator e R) (injective_isometricTargetOperator e R hR)
    soleckiRank L = soleckiRank H ∧
      (sourceInStageDifferencePi L a i ↔ sourceInStageDifferencePi H a i) ∧
      (sourceInStageSigma L a i ↔ sourceInStageSigma H a i) := by
  let f := e.toLinearEquiv.toAddEquiv.toMultiplicative
  apply soleckiRank_and_sourceInStage_of_mulEquiv _ _ f e.continuous e.symm.continuous _ a i
  intro x
  change (∃ z : D, e (R z) = e (Multiplicative.toAdd x)) ↔
    ∃ z : D, R z = Multiplicative.toAdd x
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, e.injective hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, congrArg e hz⟩

end OperatorTransfer

end

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
