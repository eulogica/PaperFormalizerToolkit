module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.FractionalOrdinal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Tactic.SplitIfs

/-!
# Actual Borel pointclasses and the fractional cumulative table

The additive hierarchy starts with open sets at1 and takes countable unions of complements
of positive strictly lower levels. The multiplicative class is its dual. This implements
the ordinary Borel hierarchy, rather than axiomatizing class membership or its desired results.
The cumulative table is the frozen manuscript188–247. Its exact-class column for Polish
subgroups is NOT part of this definition and remains a classification theorem to prove.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set

namespace BorelHierarchy

universe u

variable (X : Type u) [TopologicalSpace X]

/-- The actual additive Borel hierarchy. Only positive lower levels can generate a higher
level; in particular the union constructor cannot generate level1. -/
inductive IsSigma : Ordinal.{0} → Set X → Prop where
  | openSet {A : Set X} (hA : IsOpen A) : IsSigma 1 A
  | lowerUnion {α : Ordinal.{0}} (β : ℕ → Ordinal.{0}) (A : ℕ → Set X)
      (hβ : ∀ n, 0 < β n ∧ β n < α)
      (hA : ∀ n, IsSigma (β n) ((A n)ᶜ)) : IsSigma α (⋃ n, A n)

/-- The multiplicative Borel class, defined by actual complementation. -/
def IsPi (α : Ordinal.{0}) (A : Set X) : Prop := IsSigma X α Aᶜ

/-- The first difference class of the multiplicative class: one actual set difference. -/
def IsDifferencePi (α : Ordinal.{0}) (A : Set X) : Prop :=
  ∃ B C : Set X, IsPi X α B ∧ IsPi X α C ∧ A = B \ C

theorem isSigma_one_iff {A : Set X} : IsSigma X 1 A ↔ IsOpen A := by
  constructor
  · intro h
    cases h with
    | openSet hA => exact hA
    | lowerUnion β A hβ hA =>
      have hz : β 0 = 0 := Order.lt_one_iff.mp (hβ 0).2
      exfalso
      simpa [hz] using (hβ 0).1
  · exact IsSigma.openSet

theorem isPi_one_iff {A : Set X} : IsPi X 1 A ↔ IsClosed A := by
  rw [IsPi, isSigma_one_iff]
  exact isOpen_compl_iff

variable [MeasurableSpace X] [BorelSpace X]

/-- Every generated additive-class set is Borel measurable, on any Borel space. -/
theorem IsSigma.measurable {α : Ordinal.{0}} {A : Set X} (h : IsSigma X α A) :
    MeasurableSet A := by
  induction h with
  | openSet hA => exact hA.measurableSet
  | lowerUnion β A hβ hA ih =>
    exact MeasurableSet.iUnion fun n ↦ by simpa only [compl_compl] using (ih n).compl

theorem IsPi.measurable {α : Ordinal.{0}} {A : Set X} (h : IsPi X α A) :
    MeasurableSet A :=
  (IsSigma.measurable X h).of_compl

theorem IsDifferencePi.measurable {α : Ordinal.{0}} {A : Set X}
    (h : IsDifferencePi X α A) : MeasurableSet A := by
  obtain ⟨B, C, hB, hC, rfl⟩ := h
  exact (IsPi.measurable X hB).diff (IsPi.measurable X hC)

end BorelHierarchy

namespace FractionalOrdinal

universe u

/-- Whether the actual countable ordinal base is a successor. -/
def HasSuccessorBase (ξ : FractionalOrdinal) : Prop :=
  ∃ β : Ordinal.{0}, (base ξ).val = β + 1

variable (X : Type u) [TopologicalSpace X]

/-- The cumulative pointclass Gamma of the fractional table, evaluated on an actual set.
The lower-half row is membership in EITHER pointclass, not a union of two sets. -/
noncomputable def Cumulative (ξ : FractionalOrdinal) (A : Set X) : Prop := by
  classical
  let α := (base ξ).val
  exact if tag ξ = 0 then
    if HasSuccessorBase ξ then BorelHierarchy.IsPi X (1 + α + 1) A
    else BorelHierarchy.IsPi X (1 + α) A
  else if tag ξ = 1 then
    BorelHierarchy.IsPi X (1 + α + 1) A ∨ BorelHierarchy.IsSigma X (1 + α + 1) A
  else if tag ξ = 2 then
    if HasSuccessorBase ξ then BorelHierarchy.IsDifferencePi X (1 + α + 1) A
    else BorelHierarchy.IsSigma X (1 + α + 1) A
  else BorelHierarchy.IsDifferencePi X (1 + α + 1) A

theorem cumulative_whole_of_successor (σ : CountableOrdinal)
    (hσ : ∃ β : Ordinal.{0}, σ.val = β + 1) (A : Set X) :
    Cumulative X (whole σ) A ↔ BorelHierarchy.IsPi X (1 + σ.val + 1) A := by
  simp [Cumulative, HasSuccessorBase, hσ]

theorem cumulative_whole_of_not_successor (α : CountableOrdinal)
    (hα : ¬∃ β : Ordinal.{0}, α.val = β + 1) (A : Set X) :
    Cumulative X (whole α) A ↔ BorelHierarchy.IsPi X (1 + α.val) A := by
  simp [Cumulative, HasSuccessorBase, hα]

theorem cumulative_half_of_not_successor (α : CountableOrdinal)
    (hα : ¬∃ β : Ordinal.{0}, α.val = β + 1) (A : Set X) :
    Cumulative X (half α) A ↔ BorelHierarchy.IsSigma X (1 + α.val + 1) A := by
  simp [Cumulative, HasSuccessorBase, hα]

theorem cumulative_upper (α : CountableOrdinal) (A : Set X) :
    Cumulative X (upper α) A ↔ BorelHierarchy.IsDifferencePi X (1 + α.val + 1) A := by
  simp [Cumulative]

theorem cumulative_lower (σ : CountableOrdinal) (hσ) (A : Set X) :
    Cumulative X (lower σ hσ) A ↔
      BorelHierarchy.IsPi X (1 + σ.val + 1) A ∨
        BorelHierarchy.IsSigma X (1 + σ.val + 1) A := by
  simp [Cumulative]

/-- The lower-half cumulative row is selfdual, for the actual set complement. -/
theorem cumulative_lower_compl_iff (σ : CountableOrdinal) (hσ) (A : Set X) :
    Cumulative X (lower σ hσ) Aᶜ ↔ Cumulative X (lower σ hσ) A := by
  rw [cumulative_lower, cumulative_lower]
  simp [BorelHierarchy.IsPi, or_comm]

/-- The repeated successor upper half-step has exactly the SAME actual pointclass. -/
theorem cumulative_half_eq_upper_of_successor (σ : CountableOrdinal)
    (hσ : ∃ β : Ordinal.{0}, σ.val = β + 1) :
    Cumulative X (half σ) = Cumulative X (upper σ) := by
  funext A
  simp [Cumulative, HasSuccessorBase, hσ]

/-- A repeated upper successor half-step can never be the least membership index. This
does not assume that membership indices are nonempty or prove the full Borel invariant. -/
theorem not_isLeast_upper_of_successor (σ : CountableOrdinal)
    (hσ : ∃ β : Ordinal.{0}, σ.val = β + 1) (A : Set X) :
    ¬IsLeast {ξ | Cumulative X ξ A} (upper σ) := by
  intro h
  have hhalf : Cumulative X (half σ) A := by
    rw [cumulative_half_eq_upper_of_successor X σ hσ]
    exact h.1
  exact (not_le_of_gt (half_lt_upper σ)) (h.2 hhalf)

/-- Table membership implies actual Borel measurability; no hierarchy monotonicity or
classification assertion is assumed as a field. -/
theorem cumulative_measurable [MeasurableSpace X] [BorelSpace X]
    (ξ : FractionalOrdinal) (A : Set X) (h : Cumulative X ξ A) : MeasurableSet A := by
  classical
  unfold Cumulative at h
  dsimp only at h
  split_ifs at h
  · exact BorelHierarchy.IsPi.measurable X h
  · exact BorelHierarchy.IsPi.measurable X h
  · rcases h with h | h
    · exact BorelHierarchy.IsPi.measurable X h
    · exact BorelHierarchy.IsSigma.measurable X h
  · exact BorelHierarchy.IsDifferencePi.measurable X h
  · exact BorelHierarchy.IsSigma.measurable X h
  · exact BorelHierarchy.IsDifferencePi.measurable X h

#check BorelHierarchy.IsSigma
#check BorelHierarchy.isSigma_one_iff
#check BorelHierarchy.isPi_one_iff
#check Cumulative
#print axioms BorelHierarchy.IsSigma.measurable
#print axioms BorelHierarchy.isSigma_one_iff
#print axioms cumulative_half_eq_upper_of_successor
#print axioms cumulative_lower_compl_iff
#print axioms not_isLeast_upper_of_successor
#print axioms cumulative_measurable

end FractionalOrdinal

end Papers.ComplexityPolishSubgroups20261115
