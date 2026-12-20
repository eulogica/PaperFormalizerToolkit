module

public import Papers.DixmierSpectra260926319v2.Certificate.UnitizationPureStateRestriction
public import Papers.DixmierSpectra260926319v2.Certificate.UnitizationQuasiStateExtension
public import Papers.DixmierSpectra260926319v2.Certificate.NormalizedQuasiStateFace
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStatePullback

/-!
# Restriction of normalized states of the unitization

Restriction is a weak-star homeomorphism from the normalized face
onto the original algebra's quasi-states. It preserves open segments
and thus preserves the extreme points of these two convex sets.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology
open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

local notation "U" => Unitization ℂ A
local notation "Face" => normalizedQuasiStateSpace U

/-- Restrict a continuous complex functional along the original ideal.
The map is in particular linear for real convex combinations. -/
noncomputable def unitizationRestrictDual : WeakDual ℂ U →ₗ[ℝ] WeakDual ℂ A where
  toFun := quasiStatePullback (Unitization.inrNonUnitalStarAlgHom ℂ A)
  map_add' _ _ := WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun _ => rfl)
  map_smul' _ _ := WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun _ => rfl)

@[simp] theorem unitizationRestrictDual_apply (F : WeakDual ℂ U) (a : A) :
    unitizationRestrictDual F a = F (a : U) := rfl

theorem unitizationRestrictDual_mem {F : WeakDual ℂ U} (hF : F ∈ Face) :
    unitizationRestrictDual F ∈ quasiStateSpace A :=
  quasiStatePullback_mem (Unitization.inrNonUnitalStarAlgHom ℂ A) F hF.1

theorem unitizationRestrictDual_injOn : InjOn (unitizationRestrictDual (A := A)) Face := by
  intro F hF G hG h
  apply weakDual_unitization_ext (hF.2.trans hG.2.symm)
  intro a
  exact congrArg (fun f : WeakDual ℂ A => f a) h

/-- On the normalized face, restriction is a homeomorphism onto the
quasi-state space of the original algebra. -/
noncomputable def normalizedUnitizationQuasiStateHomeomorph :
    Face ≃ₜ quasiStateSpace A := by
  let restrict (F : Face) : quasiStateSpace A :=
    ⟨unitizationRestrictDual F.val, unitizationRestrictDual_mem F.property⟩
  have hInj : Function.Injective restrict := by
    intro F G h
    exact Subtype.ext
      (unitizationRestrictDual_injOn F.property G.property (congrArg Subtype.val h))
  have hSurj : Function.Surjective restrict := by
    intro f
    obtain ⟨F, hF, hOne, hRestrict⟩ := exists_unitization_quasiState_extension f.val f.property
    refine ⟨⟨F, hF, hOne⟩, Subtype.ext ?_⟩
    apply WeakDual.toStrongDual.injective
    exact ContinuousLinearMap.ext hRestrict
  have hCont : Continuous restrict := by
    apply Continuous.subtype_mk
    apply WeakDual.continuous_of_continuous_eval
    intro a
    exact (WeakDual.eval_continuous (a : U)).comp continuous_subtype_val
  letI : CompactSpace Face := isCompact_iff_compactSpace.mp
    (isCompact_quasiStateSpace.inter_right
      (isClosed_eq (WeakDual.eval_continuous (1 : U)) continuous_const))
  let e := Equiv.ofBijective restrict ⟨hInj, hSurj⟩
  exact e.toHomeomorphOfContinuousClosed hCont hCont.isClosedMap

@[simp] theorem normalizedUnitizationQuasiStateHomeomorph_apply (F : Face) :
    (normalizedUnitizationQuasiStateHomeomorph F).val = unitizationRestrictDual F.val := rfl

@[simp] theorem unitizationRestrictDual_normalizedUnitizationQuasiStateHomeomorph_symm
    (f : quasiStateSpace A) :
    unitizationRestrictDual (normalizedUnitizationQuasiStateHomeomorph.symm f).val = f.val := by
  rw [← normalizedUnitizationQuasiStateHomeomorph_apply,
    Homeomorph.apply_symm_apply]

/-- An extreme point of the normalized face restricts to an extreme
quasi-state and every extreme quasi-state arises this way. -/
theorem extreme_normalizedUnitization_iff (F : Face) :
    F.val ∈ (Face).extremePoints ℝ ↔
      unitizationRestrictDual F.val ∈ (quasiStateSpace A).extremePoints ℝ := by
  constructor
  · intro h
    apply mem_extremePoints_iff_left.mpr
    refine ⟨unitizationRestrictDual_mem F.property, ?_⟩
    intro x hx y hy hSeg
    let X := normalizedUnitizationQuasiStateHomeomorph.symm ⟨x, hx⟩
    let Y := normalizedUnitizationQuasiStateHomeomorph.symm ⟨y, hy⟩
    have hX : unitizationRestrictDual X.val = x :=
      unitizationRestrictDual_normalizedUnitizationQuasiStateHomeomorph_symm ⟨x, hx⟩
    have hY : unitizationRestrictDual Y.val = y :=
      unitizationRestrictDual_normalizedUnitizationQuasiStateHomeomorph_symm ⟨y, hy⟩
    obtain ⟨s, t, hs, ht, hst, hVal⟩ := hSeg
    have hCombo : s • X.val + t • Y.val ∈ Face :=
      convex_normalizedQuasiStateSpace U X.property Y.property hs.le ht.le hst
    have hFull : s • X.val + t • Y.val = F.val := by
      apply unitizationRestrictDual_injOn hCombo F.property
      simpa only [map_add, map_smul, hX, hY] using hVal
    have hEq : X.val = F.val := (mem_extremePoints_iff_left.mp h).2
      X.val X.property Y.val Y.property ⟨s, t, hs, ht, hst, hFull⟩
    exact hX.symm.trans (congrArg unitizationRestrictDual hEq)
  · intro h
    apply mem_extremePoints_iff_left.mpr
    refine ⟨F.property, ?_⟩
    intro X hX Y hY hSeg
    obtain ⟨s, t, hs, ht, hst, hVal⟩ := hSeg
    have hImage : unitizationRestrictDual F.val ∈ openSegment ℝ
        (unitizationRestrictDual X) (unitizationRestrictDual Y) := by
      refine ⟨s, t, hs, ht, hst, ?_⟩
      simpa only [map_add, map_smul] using congrArg unitizationRestrictDual hVal
    exact unitizationRestrictDual_injOn hX F.property
      ((mem_extremePoints_iff_left.mp h).2 _ (unitizationRestrictDual_mem hX) _
        (unitizationRestrictDual_mem hY) hImage)

end Papers.DixmierSpectra260926319v2.Certificate
