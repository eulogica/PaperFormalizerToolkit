module

public import Mathlib.Data.Countable.Defs
public import Mathlib.Order.RelClasses
public import Mathlib.Order.RelIso.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Countable initial segments of the ordinal index below `ω₁`

The recursion uses stages represented by the subtype `Set.Iio ω₁`.  This
file records the initial-segment coercion, countability and well-foundedness
for every such stage, including successor and zero stages.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set
open scoped Cardinal Ordinal

universe u

/-- An ordinal below the first uncountable ordinal in the chosen universe. -/
abbrev CHOrdinalStage := Set.Iio (Ordinal.omega (1 : Ordinal.{u}))

/-- The initial segment below a chosen stage, viewed as an initial segment
of the ambient ordinal. -/
def ordinalInitialSegmentOrderIso (α : Set.Iio ω₁) : Set.Iio α ≃o Set.Iio α.val where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, Set.mem_Iio.mpr
        (lt_trans (Set.mem_Iio.mp x.property) (Set.mem_Iio.mp α.property))⟩, x.property⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun x ↦ Subtype.ext rfl }
  map_rel_iff' := fun {x y} ↦
    (Iff.rfl : x.val.val ≤ y.val.val ↔ x.val.val ≤ y.val.val)

@[simp]
theorem ordinalInitialSegmentOrderIso_apply_val (α : Set.Iio ω₁)
    (x : Set.Iio α) : (ordinalInitialSegmentOrderIso α x).val = x.val.val := rfl

@[simp]
theorem ordinalInitialSegmentOrderIso_symm_apply_val (α : Set.Iio ω₁)
    (x : Set.Iio α.val) : ((ordinalInitialSegmentOrderIso α).symm x).val.val = x.val := rfl

/-- The cardinal calculation for an ordinary ordinal initial segment below
`ω₁`; this is the same calculation used by the alternating cofinal selection. -/
theorem countable_ordinalIio_of_lt_omegaOne (η : Ordinal) (hη : η < ω₁) :
    Countable (Set.Iio η) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
  exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hη)

/-- Countability is transported from the ambient ordinal initial segment;
the stage argument may be zero, a successor, or a limit. -/
theorem countable_ordinalInitialSegment (α : Set.Iio ω₁) : Countable (Set.Iio α) := by
  exact (ordinalInitialSegmentOrderIso α).toEquiv.countable_iff.mpr
    (countable_ordinalIio_of_lt_omegaOne α.val α.property)

/-- The inherited strict order on every stage's predecessor type is
well-founded. -/
theorem wellFounded_ordinalInitialSegment (α : Set.Iio ω₁) :
    WellFounded ((· < ·) : Set.Iio α → Set.Iio α → Prop) :=
  wellFounded_lt

/-- At an actual ordinal successor, its predecessor is the greatest member
of the initial segment. -/
theorem ordinalInitialSegment_hasGreatest_of_succ (α : Set.Iio ω₁)
    {β : Ordinal} (hα : α.val = Order.succ β) :
    ∃ b : Set.Iio α, b.val.val = β ∧ ∀ c : Set.Iio α, c ≤ b := by
  have hβStage : β < α.val := by
    rw [hα]
    exact Order.lt_succ β
  let b : Set.Iio α := ⟨⟨β, hβStage.trans α.property⟩, hβStage⟩
  refine ⟨b, rfl, ?_⟩
  intro c
  change c.val.val ≤ β
  have hc : c.val.val < Order.succ β := by
    have hc' : c.val.val < α.val := c.property
    rw [hα] at hc'
    exact hc'
  exact Order.le_of_lt_succ hc

/-- The zero stage has no predecessors. -/
theorem isEmpty_ordinalInitialSegment_of_eq_zero (α : Set.Iio ω₁)
    (hα : α.val = 0) : IsEmpty (Set.Iio α) := by
  refine ⟨fun c ↦ ?_⟩
  have hc : c.val.val < 0 := by
    have hc' : c.val.val < α.val := c.property
    simpa only [hα] using hc'
  exact (not_lt_of_ge (bot_le : (0 : Ordinal) ≤ c.val.val)) hc

end Papers.DixmierSpectra260926319v2.Certificate

end
