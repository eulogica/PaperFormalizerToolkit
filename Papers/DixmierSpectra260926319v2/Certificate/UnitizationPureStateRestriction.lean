module

public import Papers.DixmierSpectra260926319v2.Certificate.PureStateInnerAction
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateWeakStarPolish
public import Papers.DixmierSpectra260926319v2.Certificate.ClopenResidualClosure
public import Mathlib.Analysis.CStarAlgebra.Unitization

/-!
# The open pure-state carrier of a nonunital algebra

The scalar character of the unitization annihilates the original
algebra. A pure state whose restriction to that ideal is nonzero
stays in this open part under inverse unitary conjugation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace
open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

local notation "U" => Unitization ℂ A
local notation "PureU" => {f : WeakDual ℂ U // IsPureState f}

/-- The norm topology of the complex unitization is Polish in the
separable case. -/
theorem polishSpace_complexUnitization [SeparableSpace A] : PolishSpace U :=
  (Unitization.uniformEquivProd : U ≃ᵤ (ℂ × A)).toHomeomorph.isClosedEmbedding.polishSpace

/-- Every unitization element is its scalar part times the identity plus
its original-algebra part. -/
theorem unitization_smul_one_add_inr (x : U) : x.fst • (1 : U) + (x.snd : U) = x := by
  apply Unitization.ext
  · simp only [Unitization.fst_add, Unitization.fst_smul, Unitization.fst_one,
      Unitization.fst_inr, smul_eq_mul, mul_one, add_zero]
  · simp only [Unitization.snd_add, Unitization.snd_smul, Unitization.snd_one,
      Unitization.snd_inr, smul_zero, zero_add]

/-- A continuous functional on the unitization is determined by its
value at the identity and its restriction to the original algebra. -/
theorem weakDual_unitization_ext {f g : WeakDual ℂ U}
    (hOne : f 1 = g 1) (hRestrict : ∀ a : A, f (a : U) = g (a : U)) : f = g := by
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro x
  rw [← unitization_smul_one_add_inr x, map_add, map_add, map_smul, map_smul]
  simp only [WeakDual.toStrongDual_apply, hOne, hRestrict]

/-- The augmentation character as a continuous complex functional. -/
noncomputable def unitizationAugmentation (A : Type u) [NonUnitalCStarAlgebra A] :
    WeakDual ℂ (Unitization ℂ A) :=
  WeakDual.toStrongDual.symm
    { toFun := fun x => x.fst
      map_add' := Unitization.fst_add
      map_smul' := Unitization.fst_smul
      cont := Unitization.continuous_fst }

@[simp] theorem unitizationAugmentation_apply (x : U) :
    unitizationAugmentation A x = x.fst := rfl

/-- The open part of the unitization carrier whose states do not vanish
on the original algebra. -/
def unitizationNonAugmentation : Set PureU :=
  {f | ∃ a : A, f.val (a : U) ≠ 0}

theorem isOpen_unitizationNonAugmentation : IsOpen (unitizationNonAugmentation (A := A)) := by
  have hEq : unitizationNonAugmentation (A := A) =
      ⋃ a : A, {f : PureU | f.val (a : U) ≠ 0} := by
    ext f
    change (∃ a : A, f.val (a : U) ≠ 0) ↔
      f ∈ ⋃ a : A, {g : PureU | g.val (a : U) ≠ 0}
    simpa only [Set.mem_ofPred_eq] using
      (Set.mem_iUnion (x := f) (s := fun a : A => {g : PureU | g.val (a : U) ≠ 0})).symm
  rw [hEq]
  exact isOpen_iUnion fun a =>
    (isClosed_eq ((WeakDual.eval_continuous (a : U)).comp continuous_subtype_val)
      continuous_const).isOpen_compl

/-- For a normalized functional, a nonzero restriction is exactly
exclusion of the augmentation character. -/
theorem mem_unitizationNonAugmentation_iff {f : PureU} (hOne : f.val 1 = 1) :
    f ∈ unitizationNonAugmentation (A := A) ↔ f.val ≠ unitizationAugmentation A := by
  constructor
  · rintro ⟨a, ha⟩ h
    exact ha (by rw [h, unitizationAugmentation_apply, Unitization.fst_inr])
  · intro h
    classical
    by_contra hOutside
    apply h
    apply weakDual_unitization_ext
    · rw [hOne, unitizationAugmentation_apply, Unitization.fst_one]
    · intro a
      rw [unitizationAugmentation_apply, Unitization.fst_inr]
      by_contra ha
      exact hOutside ⟨a, ha⟩

/-- Conjugating an element of the original ideal by a unitary of the
unitization stays in that ideal. The inverse operation transfers
a witness of nonzero restriction to the translated state. -/
theorem unitizationNonAugmentation_smul_mem (u : unitary U) {f : PureU}
    (hf : f ∈ unitizationNonAugmentation (A := A)) :
    letI : MulAction (unitary U) PureU := unitaryPureStateAction
    u • f ∈ unitizationNonAugmentation (A := A) := by
  letI : MulAction (unitary U) PureU := unitaryPureStateAction
  obtain ⟨a, ha⟩ := hf
  let w : U := (u : U) * (a : U) * star (u : U)
  have hzero : w.fst = 0 := by
    simp only [w, Unitization.fst_mul, Unitization.fst_inr, mul_zero, zero_mul]
  have hInr : (w.snd : U) = w :=
    Unitization.ext ((Unitization.fst_inr ℂ w.snd).trans hzero.symm) rfl
  have hConjugate : star (u : U) * w * (u : U) = (a : U) := by
    calc
      _ = (star (u : U) * (u : U)) * (a : U) * (star (u : U) * (u : U)) := by
        simp only [w, mul_assoc]
      _ = _ := by simp only [Unitary.coe_star_mul_self, one_mul, mul_one]
  refine ⟨w.snd, ?_⟩
  rw [unitaryPureStateAction_smul_eval, hInr, hConjugate]
  exact ha

/-- The invariant nonaugmentation part with its inherited action. -/
noncomputable def unitizationNonAugmentationSubMulAction :
    letI : MulAction (unitary U) PureU := unitaryPureStateAction
    SubMulAction (unitary U) PureU :=
  letI : MulAction (unitary U) PureU := unitaryPureStateAction
  { carrier := unitizationNonAugmentation
    smul_mem' := fun u _ hf => unitizationNonAugmentation_smul_mem u hf }

/-- The restricted pure-state carrier is Polish in the actual weak-star
topology from the unitization. -/
theorem polishSpace_unitizationNonAugmentation [SeparableSpace A] :
    PolishSpace (unitizationNonAugmentationSubMulAction (A := A)) := by
  letI : PolishSpace U := polishSpace_complexUnitization
  letI : PolishSpace PureU := polishSpace_pureStateWeakStar U
  exact isOpen_unitizationNonAugmentation.polishSpace

theorem continuousSMul_unitizationNonAugmentation :
    ContinuousSMul (unitary U) (unitizationNonAugmentationSubMulAction (A := A)) := by
  letI : MulAction (unitary U) PureU := unitaryPureStateAction
  letI : ContinuousSMul (unitary U) PureU := continuousSMul_unitaryPureStateAction
  exact continuousSMul_subMulAction unitizationNonAugmentationSubMulAction

end Papers.DixmierSpectra260926319v2.Certificate
