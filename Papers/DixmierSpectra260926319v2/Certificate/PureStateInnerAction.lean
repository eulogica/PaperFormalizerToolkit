module

public import Papers.DixmierSpectra260926319v2.Certificate.QuasiStateJointEvaluation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStatePullback
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.MetricSpace.Polish

/-!
# The inner unitary action on pure states

An algebra automorphism acts by inverse pullback. Its linear pullback
preserves the quasi-state space and its extreme points. Joint evaluation
on the norm-bounded dual gives weak-star continuity of the action.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace Topology
open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [CStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

private theorem weakDual_ext_eval {f g : WeakDual ℂ A} (h : ∀ a : A, f a = g a) : f = g :=
  WeakDual.toStrongDual.injective (ContinuousLinearMap.ext h)

/-- Precomposition by a star algebra automorphism acts linearly over the
real scalars used in the quasi-state convexity. -/
@[no_expose] noncomputable def weakDualPullbackLinearEquiv (e : A ≃⋆ₐ[ℂ] A) :
    WeakDual ℂ A ≃ₗ[ℝ] WeakDual ℂ A where
  toFun := quasiStatePullback e.toNonUnitalStarAlgHom
  invFun := quasiStatePullback e.symm.toNonUnitalStarAlgHom
  left_inv f := weakDual_ext_eval fun a => congrArg f (e.apply_symm_apply a)
  right_inv f := weakDual_ext_eval fun a => congrArg f (e.symm_apply_apply a)
  map_add' _ _ := weakDual_ext_eval fun _ => rfl
  map_smul' _ _ := weakDual_ext_eval fun _ => rfl

@[simp] theorem weakDualPullbackLinearEquiv_apply_eval (e : A ≃⋆ₐ[ℂ] A)
    (f : WeakDual ℂ A) (a : A) : weakDualPullbackLinearEquiv e f a = f (e a) := by
  unfold weakDualPullbackLinearEquiv
  rfl

/-- Inverse pullback preserves the nonzero extreme points of the closed
positive dual unit ball. -/
theorem isPureState_weakDualPullbackLinearEquiv (e : A ≃⋆ₐ[ℂ] A)
    {f : WeakDual ℂ A} (hf : IsPureState f) :
    IsPureState (weakDualPullbackLinearEquiv e f) := by
  let E := weakDualPullbackLinearEquiv e
  change IsPureState (E f)
  have hImage : E '' quasiStateSpace A = quasiStateSpace A := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact quasiStatePullback_mem e.toNonUnitalStarAlgHom x hx
    · intro x hx
      refine ⟨E.symm x, ?_, E.apply_symm_apply x⟩
      exact quasiStatePullback_mem e.symm.toNonUnitalStarAlgHom x hx
  refine ⟨fun h => hf.1 (E.injective (h.trans (map_zero E).symm)), ?_⟩
  rw [← hImage, ← image_extremePoints (𝕜 := ℝ) E (quasiStateSpace A)]
  exact mem_image_of_mem E hf.2

/-- The left action of the norm unitary group by inverse conjugation. -/
@[no_expose] noncomputable def unitaryPureStateAction : MulAction (unitary A) Pure where
  smul u f :=
    let e := (Unitary.conjStarAlgAut ℂ A u).symm
    ⟨weakDualPullbackLinearEquiv e f.val, isPureState_weakDualPullbackLinearEquiv e f.property⟩
  one_smul f := by
    apply Subtype.ext
    apply weakDual_ext_eval
    intro a
    change f.val ((Unitary.conjStarAlgAut ℂ A 1).symm a) = f.val a
    rw [Unitary.conjStarAlgAut_symm_apply]
    simp
  mul_smul u v f := by
    apply Subtype.ext
    apply weakDual_ext_eval
    intro a
    change f.val ((Unitary.conjStarAlgAut ℂ A (u * v)).symm a) =
      f.val ((Unitary.conjStarAlgAut ℂ A v).symm ((Unitary.conjStarAlgAut ℂ A u).symm a))
    simp only [Unitary.conjStarAlgAut_symm_apply, Submonoid.coe_mul, star_mul, mul_assoc]

/-- Read a weak-star coordinate of the inner action. -/
theorem unitaryPureStateAction_smul_eval (u : unitary A) (f : Pure) (a : A) :
    letI : MulAction (unitary A) Pure := unitaryPureStateAction
    (u • f).val a = f.val (star (u : A) * a * (u : A)) := by
  change f.val ((Unitary.conjStarAlgAut ℂ A u).symm a) = _
  rw [Unitary.conjStarAlgAut_symm_apply]

/-- The norm unitary group acts continuously in the weak-star topology. -/
theorem continuousSMul_unitaryPureStateAction :
    letI : MulAction (unitary A) Pure := unitaryPureStateAction
    ContinuousSMul (unitary A) Pure := by
  letI : MulAction (unitary A) Pure := unitaryPureStateAction
  constructor
  apply continuous_induced_rng.mpr
  apply WeakDual.continuous_of_continuous_eval
  intro a
  let inQuasi (f : Pure) : quasiStateSpace A :=
    ⟨f.val, extremePoints_subset f.property.2⟩
  have hInQuasi : Continuous inQuasi := continuous_subtype_val.subtype_mk _
  have hPair : Continuous (fun p : unitary A × Pure => (p.1, inQuasi p.2)) :=
    continuous_fst.prodMk (hInQuasi.comp continuous_snd)
  exact (continuous_quasiState_conjugated_evaluation a).comp hPair |>.congr fun p =>
    (unitaryPureStateAction_smul_eval p.1 p.2 a).symm

/-- The unitary group of a separable unital C*-algebra is Polish with
its original norm topology. -/
theorem polishSpace_normUnitary [SeparableSpace A] : PolishSpace (unitary A) := by
  exact (isClosed_unitary (R := A)).polishSpace

end Papers.DixmierSpectra260926319v2.Certificate
