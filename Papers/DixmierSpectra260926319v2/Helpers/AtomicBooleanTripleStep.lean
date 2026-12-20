module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanReflexivity

/-!
# The simultaneous step for the atomic Boolean laws

The step separates the Boolean algebra argument from the model-internal induction. Each
induction hypothesis replaces one name with an immediate subname and supplies the laws for
all reorderings. The full induction must form its counterexamples inside a coded name stage.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleStep

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanReflexivity
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula

universe v

variable (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
variable (P : InternalPreorder M.1)

local notation "Names" => Subtype (IsInternalName P)
local notation "value" => atomicBooleanValuationOfNames M A defaultOutputPair P

/-- The three atomic inequalities at one ordered triple of names. -/
structure AtomicLaws (x y z : Names) : Prop where
  transitivity : (value x y).1 ⊓ (value y z).1 ≤ (value x z).1
  memberCongr : (value x y).2 ⊓ (value x z).1 ≤ (value z y).2
  containerCongr : (value x y).2 ⊓ (value y z).1 ≤ (value x z).2

/-- The atomic inequalities for all six orders of the displayed names. -/
structure AtomicLawsAtReorderings (x y z : Names) : Prop where
  abc : AtomicLaws M A defaultOutputPair P x y z
  acb : AtomicLaws M A defaultOutputPair P x z y
  bac : AtomicLaws M A defaultOutputPair P y x z
  bca : AtomicLaws M A defaultOutputPair P y z x
  cab : AtomicLaws M A defaultOutputPair P z x y
  cba : AtomicLaws M A defaultOutputPair P z y x

theorem AtomicLawsAtReorderings.swapLast {x y z : Names}
    (h : AtomicLawsAtReorderings M A defaultOutputPair P x y z) :
    AtomicLawsAtReorderings M A defaultOutputPair P x z y :=
  ⟨h.acb, h.abc, h.cab, h.cba, h.bac, h.bca⟩

theorem AtomicLawsAtReorderings.rotate {x y z : Names}
    (h : AtomicLawsAtReorderings M A defaultOutputPair P x y z) :
    AtomicLawsAtReorderings M A defaultOutputPair P y z x :=
  ⟨h.bca, h.bac, h.cba, h.cab, h.abc, h.acb⟩

/-- Induction hypotheses for replacing any one name by a subname from a graph entry. -/
structure AtomicChildLaws (x y z : Names) : Prop where
  first : ∀ (sub : Names) (c : B), IsNameEntry M.1 x.1 sub.1 (A.encode c) →
    AtomicLawsAtReorderings M A defaultOutputPair P sub y z
  second : ∀ (sub : Names) (c : B), IsNameEntry M.1 y.1 sub.1 (A.encode c) →
    AtomicLawsAtReorderings M A defaultOutputPair P x sub z
  third : ∀ (sub : Names) (c : B), IsNameEntry M.1 z.1 sub.1 (A.encode c) →
    AtomicLawsAtReorderings M A defaultOutputPair P x y sub

private theorem AtomicChildLaws.swapLast {x y z : Names}
    (h : AtomicChildLaws M A defaultOutputPair P x y z) :
    AtomicChildLaws M A defaultOutputPair P x z y :=
  ⟨fun sub c he ↦ (h.first sub c he).swapLast M A defaultOutputPair P,
    fun sub c he ↦ (h.third sub c he).swapLast M A defaultOutputPair P,
    fun sub c he ↦ (h.second sub c he).swapLast M A defaultOutputPair P⟩

private theorem AtomicChildLaws.rotate {x y z : Names}
    (h : AtomicChildLaws M A defaultOutputPair P x y z) :
    AtomicChildLaws M A defaultOutputPair P y z x :=
  ⟨fun sub c he ↦ (h.second sub c he).rotate M A defaultOutputPair P,
    fun sub c he ↦ (h.third sub c he).rotate M A defaultOutputPair P,
    fun sub c he ↦ (h.first sub c he).rotate M A defaultOutputPair P⟩

/-- Eliminate an infimum with a membership value by bounding each term of its join. -/
private theorem membership_inf_le_of_entries (x y : Names) (d b : B)
    (h : ∀ (sub : Names) (c : B), IsNameEntry M.1 y.1 sub.1 (A.encode c) →
      (c ⊓ (value x sub).1) ⊓ d ≤ b) :
    (value x y).2 ⊓ d ≤ b := by
  apply le_himp_iff.mp
  apply (atomicBooleanValuationOfNames_equations M A defaultOutputPair P x y).1.2
  rintro _ ⟨sub, c, hEntry, rfl⟩
  exact le_himp_iff.mpr (h sub c hEntry)

/-- Prove a bound on equality by proving the two corresponding entry bounds. -/
private theorem le_equality_of_entries (x y : Names) (b : B)
    (hLeft : ∀ (sub : Names) (c : B), IsNameEntry M.1 x.1 sub.1 (A.encode c) →
      b ⊓ c ≤ (value sub y).2)
    (hRight : ∀ (sub : Names) (c : B), IsNameEntry M.1 y.1 sub.1 (A.encode c) →
      b ⊓ c ≤ (value sub x).2) :
    b ≤ (value x y).1 := by
  obtain ⟨_, left, right, hL, hR, hValue⟩ :=
    atomicBooleanValuationOfNames_equations M A defaultOutputPair P x y
  rw [hValue]
  apply le_inf
  · apply hL.2
    rintro _ ⟨sub, c, hEntry, rfl⟩
    simpa only [himp_eq, sup_comm] using le_himp_iff.mpr (hLeft sub c hEntry)
  · apply hR.2
    rintro _ ⟨sub, c, hEntry, rfl⟩
    simpa only [himp_eq, sup_comm] using le_himp_iff.mpr (hRight sub c hEntry)

/-- One oriented step of the simultaneous proof of transitivity and membership congruence. -/
theorem atomicLaws_of_childLaws (x y z : Names)
    (h : AtomicChildLaws M A defaultOutputPair P x y z) :
    AtomicLaws M A defaultOutputPair P x y z := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_equality_of_entries M A defaultOutputPair P x z
    · intro sub c hEntry
      refine le_trans ?_ (h.first sub c hEntry).abc.containerCongr
      apply le_inf
      · exact (inf_le_inf_right c inf_le_left).trans
          (atomicEquality_inf_coefficient_le_membership M A defaultOutputPair P x y sub c hEntry)
      · exact inf_le_left.trans inf_le_right
    · intro sub c hEntry
      refine le_trans ?_ (h.third sub c hEntry).cba.containerCongr
      apply le_inf
      · refine (inf_le_inf_right c inf_le_right).trans ?_
        rw [atomicBooleanValuationOfNames_equality_symm M A defaultOutputPair P y z]
        exact atomicEquality_inf_coefficient_le_membership M A defaultOutputPair P z y sub c hEntry
      · rw [atomicBooleanValuationOfNames_equality_symm M A defaultOutputPair P y x]
        exact inf_le_left.trans inf_le_left
  · apply membership_inf_le_of_entries M A defaultOutputPair P x y
    intro sub c hEntry
    calc
      (c ⊓ (value x sub).1) ⊓ (value x z).1 =
          c ⊓ ((value z x).1 ⊓ (value x sub).1) := by
        rw [atomicBooleanValuationOfNames_equality_symm M A defaultOutputPair P x z]
        ac_rfl
      _ ≤ c ⊓ (value z sub).1 :=
        inf_le_inf_left c (h.second sub c hEntry).cab.transitivity
      _ ≤ (value z y).2 :=
        atomicMembership_coefficient_inf_le M A defaultOutputPair P z y sub c hEntry
  · apply membership_inf_le_of_entries M A defaultOutputPair P x y
    intro sub c hEntry
    calc
      (c ⊓ (value x sub).1) ⊓ (value y z).1 =
          ((value y z).1 ⊓ c) ⊓ (value sub x).1 := by
        rw [atomicBooleanValuationOfNames_equality_symm M A defaultOutputPair P x sub]
        ac_rfl
      _ ≤ (value sub z).2 ⊓ (value sub x).1 := inf_le_inf_right _
        (atomicEquality_inf_coefficient_le_membership M A defaultOutputPair P y z sub c hEntry)
      _ ≤ (value x z).2 := (h.second sub c hEntry).bca.memberCongr

/-- The same simultaneous step covers all reorderings of the parent triple. -/
theorem atomicLawsAtReorderings_of_childLaws (x y z : Names)
    (h : AtomicChildLaws M A defaultOutputPair P x y z) :
    AtomicLawsAtReorderings M A defaultOutputPair P x y z := by
  have hRotate := h.rotate M A defaultOutputPair P
  have hRotateTwice := hRotate.rotate M A defaultOutputPair P
  exact ⟨atomicLaws_of_childLaws M A defaultOutputPair P x y z h,
    atomicLaws_of_childLaws M A defaultOutputPair P x z y (h.swapLast M A defaultOutputPair P),
    atomicLaws_of_childLaws M A defaultOutputPair P y x z
      (hRotate.swapLast M A defaultOutputPair P),
    atomicLaws_of_childLaws M A defaultOutputPair P y z x hRotate,
    atomicLaws_of_childLaws M A defaultOutputPair P z x y hRotateTwice,
    atomicLaws_of_childLaws M A defaultOutputPair P z y x
      (hRotateTwice.swapLast M A defaultOutputPair P)⟩

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleStep

end
