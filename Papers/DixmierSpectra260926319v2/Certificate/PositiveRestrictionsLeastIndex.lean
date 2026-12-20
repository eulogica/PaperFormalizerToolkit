module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictions

open MeasureTheory

variable {X : Type*}

/-- The least natural-number index at which a measurable family of predicates holds. -/
def leastIndex (P : ℕ → X → Prop) (x : {x : X // ∃ n, P n x}) : ℕ := by
  classical
  exact Nat.find x.property

theorem leastIndex_spec (P : ℕ → X → Prop) (x : {x : X // ∃ n, P n x}) :
    P (leastIndex P x) x.1 :=
  by classical exact Nat.find_spec x.property

theorem leastIndex_min (P : ℕ → X → Prop) (x : {x : X // ∃ n, P n x})
    {m : ℕ} (hm : P m x.1) : leastIndex P x ≤ m :=
  by classical exact Nat.find_min' x.property hm

/-- Measurability of the least-index selector follows from measurability of each branch. -/
theorem measurable_leastIndex [MeasurableSpace X] (P : ℕ → X → Prop)
    (hP : ∀ n, MeasurableSet {x | P n x}) :
    Measurable (leastIndex P) := by
  classical
  change Measurable fun x : {x : X // ∃ n, P n x} => Nat.find x.property
  have hf : ∀ n : ℕ, Measurable (fun _x : {x : X // ∃ n, P n x} => (n : ℕ)) := by
    intro n
    exact measurable_const
  have hp : ∀ n, MeasurableSet {x : {x : X // ∃ n, P n x} | P n x.1} :=
    fun n => (hP n).preimage measurable_subtype_coe
  have h := Measurable.find (α := {x : X // ∃ n, P n x}) (β := ℕ)
    (f := fun n (_x : {x : X // ∃ n, P n x}) => n)
    (p := fun n x => P n x.1)
    hf hp
    (fun x => x.property)
  simpa using h

end Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictions

end
