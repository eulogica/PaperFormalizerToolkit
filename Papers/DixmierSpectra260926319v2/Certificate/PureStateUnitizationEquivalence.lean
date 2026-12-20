module

public import Papers.DixmierSpectra260926319v2.Certificate.NormalizedUnitizationQuasiStateHomeomorph

/-!
# Pure states and exclusion of augmentation

The affine restriction homeomorphism on normalized quasi-states
identifies their extreme points. Under that homeomorphism the
augmentation restriction is precisely the zero functional.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology
open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

local notation "U" => Unitization ℂ A
local notation "NonAug" => (unitizationNonAugmentationSubMulAction (A := A))
local notation "PureA" => {f : WeakDual ℂ A // IsPureState f}
local notation "Face" => normalizedQuasiStateSpace U

/-- Among the actual pure states of the unitization, the open restriction
carrier is the complement of the scalar augmentation functional. -/
theorem unitizationNonAugmentation_eq_puncture :
    unitizationNonAugmentation (A := A) =
      {F : {f : WeakDual ℂ U // IsPureState f} | F.val ≠ unitizationAugmentation A} := by
  ext F
  exact mem_unitizationNonAugmentation_iff
    (isPureState_iff_mem_extremePoints_normalizedQuasiStateSpace.mp F.property).1.2

/-- A pure unitization state with nonzero restriction gives a pure
state on the original algebra. -/
theorem isPureState_unitizationRestrictDual (F : NonAug) :
    IsPureState (unitizationRestrictDual F.val.val) := by
  have he := (isPureState_iff_mem_extremePoints_normalizedQuasiStateSpace.mp F.val.property)
  refine ⟨?_, (extreme_normalizedUnitization_iff ⟨F.val.val, he.1⟩).mp he⟩
  intro hZero
  obtain ⟨a, ha⟩ := F.property
  exact ha (congrArg (fun f : WeakDual ℂ A => f a) hZero)

/-- Restriction along the original-algebra inclusion on pure states. -/
noncomputable def unitizationPureStateRestrictionMap (F : NonAug) : PureA :=
  ⟨unitizationRestrictDual F.val.val, isPureState_unitizationRestrictDual F⟩

theorem continuous_unitizationPureStateRestrictionMap :
    Continuous (unitizationPureStateRestrictionMap (A := A)) := by
  apply continuous_induced_rng.mpr
  apply WeakDual.continuous_of_continuous_eval
  intro a
  exact (WeakDual.eval_continuous (a : U)).comp
    (continuous_subtype_val.comp continuous_subtype_val)

/-- Take the unique normalized extension of a pure state through the
affine homeomorphism of quasi-state carriers. -/
noncomputable def unitizationPureStateLift (f : PureA) : NonAug := by
  classical
  let q : quasiStateSpace A := ⟨f.val, extremePoints_subset f.property.2⟩
  let F : Face := normalizedUnitizationQuasiStateHomeomorph.symm q
  have hRestrict : unitizationRestrictDual F.val = f.val :=
    unitizationRestrictDual_normalizedUnitizationQuasiStateHomeomorph_symm q
  have he : F.val ∈ (Face).extremePoints ℝ := by
    apply (extreme_normalizedUnitization_iff F).mpr
    rw [hRestrict]
    exact f.property.2
  refine ⟨⟨F.val, isPureState_iff_mem_extremePoints_normalizedQuasiStateSpace.mpr he⟩, ?_⟩
  change ∃ a : A, F.val (a : U) ≠ 0
  by_contra hVanishing
  apply f.property.1
  rw [← hRestrict]
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro a
  change F.val (a : U) = 0
  by_contra hValue
  exact hVanishing ⟨a, hValue⟩

@[simp] theorem unitizationRestrictDual_pureStateLift (f : PureA) :
    unitizationRestrictDual (unitizationPureStateLift f).val.val = f.val :=
  unitizationRestrictDual_normalizedUnitizationQuasiStateHomeomorph_symm
    ⟨f.val, extremePoints_subset f.property.2⟩

theorem continuous_unitizationPureStateLift : Continuous (unitizationPureStateLift (A := A)) := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  let q (f : PureA) : quasiStateSpace A := ⟨f.val, extremePoints_subset f.property.2⟩
  have hQuasi : Continuous q := continuous_subtype_val.subtype_mk _
  have hFace : Continuous (fun f : PureA =>
      (normalizedUnitizationQuasiStateHomeomorph.symm (q f) : Face)) :=
    normalizedUnitizationQuasiStateHomeomorph.symm.continuous.comp hQuasi
  change Continuous (fun f : PureA =>
    (normalizedUnitizationQuasiStateHomeomorph.symm (q f) : Face).val)
  exact hFace.subtype_val

/-- The original nonunital pure-state space is homeomorphic to the
pure-state space of the unitization with augmentation removed. -/
noncomputable def unitizationNonAugmentationPureStateHomeomorph : NonAug ≃ₜ PureA where
  toFun := unitizationPureStateRestrictionMap
  invFun := unitizationPureStateLift
  left_inv F := by
    apply Subtype.ext
    apply Subtype.ext
    apply unitizationRestrictDual_injOn
    · exact (isPureState_iff_mem_extremePoints_normalizedQuasiStateSpace.mp
        (unitizationPureStateLift (unitizationPureStateRestrictionMap F)).val.property).1
    · exact (isPureState_iff_mem_extremePoints_normalizedQuasiStateSpace.mp F.val.property).1
    · exact unitizationRestrictDual_pureStateLift (unitizationPureStateRestrictionMap F)
  right_inv f := Subtype.ext (unitizationRestrictDual_pureStateLift f)
  continuous_toFun := continuous_unitizationPureStateRestrictionMap
  continuous_invFun := continuous_unitizationPureStateLift

end Papers.DixmierSpectra260926319v2.Certificate
