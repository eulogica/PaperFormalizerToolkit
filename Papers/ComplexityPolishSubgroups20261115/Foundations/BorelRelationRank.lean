module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.FractionalOrdinal
public import Mathlib.SetTheory.Ordinal.Rank
public import Mathlib.MeasureTheory.MeasurableSpace.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures

open Set
open scoped Ordinal Cardinal

/-- A pathwise test for bounded well-founded rank on the domain of natural numbers.
Every predecessor must pass a common strictly smaller rank bound. -/
noncomputable def relationRankBelow (R : ℕ → ℕ → Prop) (α : Ordinal.{0}) (n : ℕ) : Prop :=
  wellFounded_lt.fix (C := fun _ : Ordinal.{0} ↦ ℕ → Prop)
    (fun γ earlier k ↦ ∃ β : Iio γ, ∀ m, R m k → earlier β.val β.property m) α n

theorem relationRankBelow_eq (R : ℕ → ℕ → Prop) (α : Ordinal.{0}) (n : ℕ) :
    relationRankBelow R α n ↔ ∃ β : Iio α, ∀ m, R m n → relationRankBelow R β.val m := by
  conv_lhs => unfold relationRankBelow; rw [WellFounded.fix_eq]
  rfl

/-- The concrete test recognizes exactly the accessible nodes of rank below the bound. -/
theorem relationRankBelow_iff_rank_lt (R : ℕ → ℕ → Prop) (α : Ordinal.{0}) (n : ℕ) :
    relationRankBelow R α n ↔ ∃ h : Acc R n, h.rank < α := by
  refine wellFounded_lt.induction (C := fun α ↦ ∀ n,
    relationRankBelow R α n ↔ ∃ h : Acc R n, h.rank < α) α ?_ n
  intro γ ih k
  rw [relationRankBelow_eq]
  constructor
  · rintro ⟨β, hβ⟩
    have hKid (m : ℕ) (hm : R m k) : ∃ h : Acc R m, h.rank < β.val :=
      (ih β.val β.property m).mp (hβ m hm)
    let hAcc := Acc.intro k (fun m hm ↦ (hKid m hm).choose)
    refine ⟨hAcc, lt_of_le_of_lt ?_ β.property⟩
    rw [hAcc.rank_eq]
    refine Ordinal.iSup_le fun m ↦ ?_
    exact Order.succ_le_iff.mpr (hKid m.val m.property).choose_spec
  · rintro ⟨h, hh⟩
    exact ⟨⟨h.rank, hh⟩, fun m hm ↦ (ih h.rank hh m).mpr ⟨h.inv hm, h.rank_lt_of_rel hm⟩⟩

/-- Every strict initial segment of a countable ordinal is a countable index type. -/
theorem countable_predecessors (α : CountableOrdinal) : Countable (Iio α.val) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  rw [Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le]
  exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp α.property)

/-- For a family of countable relations with measurable edge predicates, the set of codes
where a fixed node has bounded well-founded rank is measurable. -/
theorem measurableSet_relationRankBelow {X : Type*} [MeasurableSpace X]
    (R : X → ℕ → ℕ → Prop) (hR : ∀ m n, MeasurableSet {x | R x m n})
    (α : CountableOrdinal) (n : ℕ) : MeasurableSet {x | relationRankBelow (R x) α.val n} := by
  classical
  refine wellFounded_lt.induction (C := fun γ : Ordinal.{0} ↦ ∀ (hγ : γ < ω₁) n,
    MeasurableSet {x | relationRankBelow (R x) γ n}) α.val ?_ α.property n
  intro γ ih hγ k
  let : Countable (Iio γ) := countable_predecessors ⟨γ, hγ⟩
  have hEq : {x | relationRankBelow (R x) γ k} =
      ⋃ β : Iio γ, ⋂ m : ℕ, {x | R x m k → relationRankBelow (R x) β.val m} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact relationRankBelow_eq (R x) γ k
  rw [hEq]
  exact MeasurableSet.iUnion fun β ↦ MeasurableSet.iInter fun m ↦
    (hR m k).imp (ih β.val β.property (β.property.trans hγ) m)

end Papers.ComplexityPolishSubgroups20261115.CountableStructures
