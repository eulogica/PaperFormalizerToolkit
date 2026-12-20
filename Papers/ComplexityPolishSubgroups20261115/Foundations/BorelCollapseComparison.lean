module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelationRank
public import Mathlib.SetTheory.ZFC.Rank

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures

open Set
open scoped Ordinal Cardinal

/-- The collapse of a countable well-founded relation, allowing repetitions in the code. -/
noncomputable def relationCollapse {R : ℕ → ℕ → Prop} (h : WellFounded R) (n : ℕ) : ZFSet.{0} :=
  h.fix (C := fun _ ↦ ZFSet.{0})
    (fun k earlier ↦ ZFSet.range (fun m : {m // R m k} ↦ earlier m.val m.property)) n

theorem relationCollapse_eq {R : ℕ → ℕ → Prop} (h : WellFounded R) (n : ℕ) :
    relationCollapse h n = ZFSet.range (fun m : {m // R m n} ↦ relationCollapse h m.val) := by
  conv_lhs => unfold relationCollapse; rw [WellFounded.fix_eq]
  rfl

theorem mem_relationCollapse_iff {R : ℕ → ℕ → Prop} (h : WellFounded R) (n : ℕ) (x : ZFSet.{0}) :
    x ∈ relationCollapse h n ↔ ∃ m, R m n ∧ relationCollapse h m = x := by
  rw [relationCollapse_eq, ZFSet.mem_range]
  exact ⟨fun ⟨⟨m, hm⟩, he⟩ ↦ ⟨m, hm, he⟩, fun ⟨m, hm, he⟩ ↦ ⟨⟨m, hm⟩, he⟩⟩

theorem rank_relationCollapse {R : ℕ → ℕ → Prop} (h : WellFounded R) (n : ℕ) :
    (relationCollapse h n).rank = (h.apply n).rank := by
  refine h.induction (C := fun k ↦ (relationCollapse h k).rank = (h.apply k).rank) n ?_
  intro k ih
  rw [relationCollapse_eq, ZFSet.rank_range, Acc.rank_eq]
  congr 1
  funext m
  rw [ih m.val m.property]

/-- The bounded-rank comparison matches predecessors in both directions at a common
lower rank. It therefore compares the sets named by the nodes even with duplicate names. -/
noncomputable def collapseEqBelow (R S : ℕ → ℕ → Prop) (α : Ordinal.{0}) (n m : ℕ) : Prop :=
  wellFounded_lt.fix (C := fun _ : Ordinal.{0} ↦ ℕ → ℕ → Prop)
    (fun γ earlier k l ↦ ∃ β : Iio γ,
      (∀ i, R i k → ∃ j, S j l ∧ earlier β.val β.property i j) ∧
      (∀ j, S j l → ∃ i, R i k ∧ earlier β.val β.property i j)) α n m

theorem collapseEqBelow_eq (R S : ℕ → ℕ → Prop) (α : Ordinal.{0}) (n m : ℕ) :
    collapseEqBelow R S α n m ↔ ∃ β : Iio α,
      (∀ i, R i n → ∃ j, S j m ∧ collapseEqBelow R S β.val i j) ∧
      (∀ j, S j m → ∃ i, R i n ∧ collapseEqBelow R S β.val i j) := by
  conv_lhs => unfold collapseEqBelow; rw [WellFounded.fix_eq]
  rfl

theorem collapseEqBelow_iff {R S : ℕ → ℕ → Prop} (hR : WellFounded R) (hS : WellFounded S)
    (α : Ordinal.{0}) (n m : ℕ) : collapseEqBelow R S α n m ↔
      (hR.apply n).rank < α ∧ (hS.apply m).rank < α ∧ relationCollapse hR n = relationCollapse hS m := by
  refine wellFounded_lt.induction (C := fun γ ↦ ∀ n m, collapseEqBelow R S γ n m ↔
    (hR.apply n).rank < γ ∧ (hS.apply m).rank < γ ∧ relationCollapse hR n = relationCollapse hS m)
    α ?_ n m
  intro γ ih k l
  rw [collapseEqBelow_eq]
  constructor
  · rintro ⟨β, hF, hB⟩
    have hRanksR : (hR.apply k).rank ≤ β.val := by
      rw [Acc.rank_eq]
      apply Ordinal.iSup_le
      intro z
      obtain ⟨w, _, hEq⟩ := hF z.val z.property
      exact Order.succ_le_iff.mpr ((ih β.val β.property z.val w).mp hEq).1
    have hRanksS : (hS.apply l).rank ≤ β.val := by
      rw [Acc.rank_eq]
      apply Ordinal.iSup_le
      intro w
      obtain ⟨z, _, hEq⟩ := hB w.val w.property
      exact Order.succ_le_iff.mpr ((ih β.val β.property z w.val).mp hEq).2.1
    refine ⟨hRanksR.trans_lt β.property, hRanksS.trans_lt β.property, ?_⟩
    ext A
    rw [mem_relationCollapse_iff, mem_relationCollapse_iff]
    constructor
    · rintro ⟨i, hi, hA⟩
      obtain ⟨j, hj, hEq⟩ := hF i hi
      exact ⟨j, hj, (((ih β.val β.property i j).mp hEq).2.2).symm.trans hA⟩
    · rintro ⟨j, hj, hA⟩
      obtain ⟨i, hi, hEq⟩ := hB j hj
      exact ⟨i, hi, ((ih β.val β.property i j).mp hEq).2.2.trans hA⟩
  · rintro ⟨hk, hl, hEq⟩
    let β := max (hR.apply k).rank (hS.apply l).rank
    have hβ : β < γ := max_lt hk hl
    refine ⟨⟨β, hβ⟩, ?_, ?_⟩
    · intro i hi
      have hA : relationCollapse hR i ∈ relationCollapse hS l := hEq ▸
        (mem_relationCollapse_iff hR k _).mpr ⟨i, hi, rfl⟩
      obtain ⟨j, hj, he⟩ := (mem_relationCollapse_iff hS l _).mp hA
      refine ⟨j, hj, (ih β hβ i j).mpr ⟨?_, ?_, he.symm⟩⟩
      · exact ((hR.apply k).rank_lt_of_rel hi).trans_le (le_max_left _ _)
      · exact ((hS.apply l).rank_lt_of_rel hj).trans_le (le_max_right _ _)
    · intro j hj
      have hA : relationCollapse hS j ∈ relationCollapse hR k := hEq.symm ▸
        (mem_relationCollapse_iff hS l _).mpr ⟨j, hj, rfl⟩
      obtain ⟨i, hi, he⟩ := (mem_relationCollapse_iff hR k _).mp hA
      refine ⟨i, hi, (ih β hβ i j).mpr ⟨?_, ?_, he⟩⟩
      · exact ((hR.apply k).rank_lt_of_rel hi).trans_le (le_max_left _ _)
      · exact ((hS.apply l).rank_lt_of_rel hj).trans_le (le_max_right _ _)

theorem measurable_countable_forall {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {F : X → ι → Prop} (h : ∀ i, MeasurableSet {x | F x i}) : MeasurableSet {x | ∀ i, F x i} := by
  have hEq : {x | ∀ i, F x i} = ⋂ i, {x | F x i} := by ext x; simp
  exact hEq ▸ MeasurableSet.iInter h

theorem measurable_countable_exists {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {F : X → ι → Prop} (h : ∀ i, MeasurableSet {x | F x i}) : MeasurableSet {x | ∃ i, F x i} := by
  have hEq : {x | ∃ i, F x i} = ⋃ i, {x | F x i} := by ext x; simp
  exact hEq ▸ MeasurableSet.iUnion h

/-- Bounded collapse comparison is Borel for any two Borel families of edge predicates. -/
theorem measurableSet_collapseEqBelow {X : Type*} [MeasurableSpace X] (R S : X → ℕ → ℕ → Prop)
    (hR : ∀ i j, MeasurableSet {x | R x i j}) (hS : ∀ i j, MeasurableSet {x | S x i j})
    (α : CountableOrdinal) (n m : ℕ) : MeasurableSet {x | collapseEqBelow (R x) (S x) α.val n m} := by
  refine wellFounded_lt.induction (C := fun γ : Ordinal.{0} ↦ ∀ (hγ : γ < ω₁) n m,
    MeasurableSet {x | collapseEqBelow (R x) (S x) γ n m}) α.val ?_ α.property n m
  intro γ ih hγ k l
  let : Countable (Iio γ) := countable_predecessors ⟨γ, hγ⟩
  simp only [collapseEqBelow_eq (α := γ)]
  apply measurable_countable_exists
  intro β
  have prev (i j : ℕ) := ih β.val β.property (β.property.trans hγ) i j
  have hF : MeasurableSet {x | ∀ i, R x i k → ∃ j, S x j l ∧ collapseEqBelow (R x) (S x) β.val i j} :=
    measurable_countable_forall fun i ↦ (hR i k).imp
      (measurable_countable_exists fun j ↦ (hS j l).inter (prev i j))
  have hB : MeasurableSet {x | ∀ j, S x j l → ∃ i, R x i k ∧ collapseEqBelow (R x) (S x) β.val i j} :=
    measurable_countable_forall fun j ↦ (hS j l).imp
      (measurable_countable_exists fun i ↦ (hR i k).inter (prev i j))
  exact hF.inter hB

end Papers.ComplexityPolishSubgroups20261115.CountableStructures
