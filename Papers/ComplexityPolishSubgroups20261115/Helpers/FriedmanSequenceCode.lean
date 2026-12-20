module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.MembershipCodeNormalize
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode

open Set Topology

/-- A component node in a sequence of raw codes. Zero is reserved for the new root. -/
def address (k n : ℕ) : ℕ := (Nat.pair k n).succ

/-- A raw code for the set of the roots of a sequence of codes. Each component keeps
its internal edges, and only the roots of components point to the new root. -/
def sequenceCode (C : ℕ → MembershipCode) : MembershipCode :=
  ((fun
    | 0 => true
    | k + 1 => (C (Nat.unpair k).1).1.1 (Nat.unpair k).2, 0),
    fun
      | 0, _ => false
      | k + 1, 0 => decide ((C (Nat.unpair k).1).root = (Nat.unpair k).2)
      | k + 1, l + 1 =>
          if (Nat.unpair k).1 = (Nat.unpair l).1 then
            (C (Nat.unpair l).1).2 (Nat.unpair k).2 (Nat.unpair l).2
          else false)

@[simp] theorem sequenceCode_root (C : ℕ → MembershipCode) : (sequenceCode C).root = 0 := rfl

@[simp] theorem sequenceCode_active_zero (C : ℕ → MembershipCode) : (sequenceCode C).active 0 := rfl

@[simp] theorem sequenceCode_active_address (C : ℕ → MembershipCode) (k n : ℕ) :
    (sequenceCode C).active (address k n) ↔ (C k).active n := by
  simp [sequenceCode, address, active, Nat.unpair_pair]

@[simp] theorem sequenceCode_not_edge_zero (C : ℕ → MembershipCode) (n : ℕ) :
    ¬(sequenceCode C).edge 0 n := by cases n <;> simp [sequenceCode, edge]

@[simp] theorem sequenceCode_edge_root (C : ℕ → MembershipCode) (k n : ℕ) :
    (sequenceCode C).edge (address k n) 0 ↔ (C k).root = n := by
  simp [sequenceCode, address, edge, Nat.unpair_pair]

@[simp] theorem sequenceCode_edge_address (C : ℕ → MembershipCode) (k l m n : ℕ) :
    (sequenceCode C).edge (address k m) (address l n) ↔ k = l ∧ (C l).edge m n := by
  by_cases h : k = l <;> simp [sequenceCode, address, edge, Nat.unpair_pair, h]

theorem eq_zero_or_address (n : ℕ) : n = 0 ∨ ∃ k i, n = address k i := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨(Nat.unpair n).1, (Nat.unpair n).2, by simp [address, Nat.pair_unpair]⟩

theorem continuous_sequenceCode : Continuous sequenceCode := by
  apply Continuous.prodMk
  · apply Continuous.prodMk
    · apply continuous_pi
      intro n
      cases n with
      | zero => exact continuous_const
      | succ n =>
          exact (continuous_apply (Nat.unpair n).2).comp
            (continuous_fst.comp (continuous_fst.comp (continuous_apply (Nat.unpair n).1)))
    · exact continuous_const
  · apply continuous_pi
    intro m
    apply continuous_pi
    intro n
    cases m with
    | zero => cases n <;> exact continuous_const
    | succ m =>
        cases n with
        | zero =>
            have h : Continuous (fun i : ℕ ↦ decide (i = (Nat.unpair m).2)) := continuous_of_discreteTopology
            exact h.comp (continuous_snd.comp (continuous_fst.comp (continuous_apply (Nat.unpair m).1)))
        | succ n =>
            by_cases h : (Nat.unpair m).1 = (Nat.unpair n).1
            · simpa only [sequenceCode, if_pos h, Function.comp_def] using
                (continuous_apply (Nat.unpair n).2).comp ((continuous_apply (Nat.unpair m).2).comp
                  (continuous_snd.comp (continuous_apply (Nat.unpair n).1)))
            · simpa only [sequenceCode, if_neg h] using (continuous_const : Continuous (fun _ : ℕ → MembershipCode ↦ false))

section Correctness

variable {C : ℕ → MembershipCode} {α : CountableOrdinal} (h : ∀ k, (C k).RawValid α)

private noncomputable def sequenceSets (C : ℕ → MembershipCode) (h : ∀ k, (C k).RawValid α) :
    ℕ → ZFSet.{0}
  | 0 => ZFSet.range (fun k ↦ relationCollapse (h k).wellFounded (C k).root)
  | n + 1 => relationCollapse (h (Nat.unpair n).1).wellFounded (Nat.unpair n).2

private theorem sequenceSets_address (k n : ℕ) :
    sequenceSets C h (address k n) = relationCollapse (h k).wellFounded n := by
  simp [sequenceSets, address, Nat.unpair_pair]

private theorem sequenceSets_mem {m n : ℕ} (he : (sequenceCode C).edge m n) :
    sequenceSets C h m ∈ sequenceSets C h n := by
  rcases eq_zero_or_address m with rfl | ⟨k, i, rfl⟩
  · exact (sequenceCode_not_edge_zero C n he).elim
  rcases eq_zero_or_address n with rfl | ⟨l, j, rfl⟩
  · have hRoot := (sequenceCode_edge_root C k i).mp he
    rw [sequenceSets_address, ← hRoot]
    exact ZFSet.mem_range_self k
  · obtain ⟨ht, he'⟩ := (sequenceCode_edge_address C k l i j).mp he
    subst l
    rw [sequenceSets_address, sequenceSets_address]
    exact (mem_relationCollapse_iff (h k).wellFounded j _).mpr ⟨i, he', rfl⟩

include h in
private theorem sequence_wellFounded : WellFounded (sequenceCode C).edge :=
  (InvImage.wf (sequenceSets C h) ZFSet.mem_wf).mono (fun _ _ he ↦ sequenceSets_mem h he)

private theorem sequenceSets_mem_iff (n : ℕ) (A : ZFSet.{0}) :
    A ∈ sequenceSets C h n ↔ ∃ m, (sequenceCode C).edge m n ∧ sequenceSets C h m = A := by
  refine ⟨?_, fun ⟨m, he, hA⟩ ↦ hA ▸ sequenceSets_mem h he⟩
  intro hA
  rcases eq_zero_or_address n with rfl | ⟨k, j, rfl⟩
  · obtain ⟨k, hk⟩ := ZFSet.mem_range.mp hA
    exact ⟨address k (C k).root, (sequenceCode_edge_root C k _).mpr rfl,
      (sequenceSets_address h _ _).trans hk⟩
  · rw [sequenceSets_address] at hA
    obtain ⟨i, he, hi⟩ := (mem_relationCollapse_iff (h k).wellFounded j A).mp hA
    exact ⟨address k i, (sequenceCode_edge_address C k k i j).mpr ⟨rfl, he⟩,
      (sequenceSets_address h _ _).trans hi⟩

private theorem collapse_sequenceSets (n : ℕ) :
    relationCollapse (sequence_wellFounded h) n = sequenceSets C h n := by
  refine (sequence_wellFounded h).induction
    (C := fun n ↦ relationCollapse (sequence_wellFounded h) n = sequenceSets C h n) n ?_
  intro k ih
  ext A
  rw [mem_relationCollapse_iff, sequenceSets_mem_iff]
  exact ⟨fun ⟨m, hm, he⟩ ↦ ⟨m, hm, (ih m hm).symm.trans he⟩,
    fun ⟨m, hm, he⟩ ↦ ⟨m, hm, (ih m hm).trans he⟩⟩

include h in
/-- The successor step of the Friedman hierarchy has a uniform countable rank bound. -/
theorem rawValid_sequenceCode : (sequenceCode C).RawValid (CountableOrdinal.succ α) := by
  refine ⟨sequenceCode_active_zero C, ?_, ?_, ?_⟩
  · intro m n he
    rcases eq_zero_or_address m with rfl | ⟨k, i, rfl⟩
    · exact (sequenceCode_not_edge_zero C _ he).elim
    rcases eq_zero_or_address n with rfl | ⟨l, j, rfl⟩
    · have hRoot := (sequenceCode_edge_root C k i).mp he
      exact ⟨(sequenceCode_active_address C k i).mpr (hRoot ▸ (h k).active_root), sequenceCode_active_zero C⟩
    · obtain ⟨hh, he'⟩ := (sequenceCode_edge_address C k l i j).mp he
      subst l
      obtain ⟨hi, hj⟩ := (h k).endpoints i j he'
      exact ⟨(sequenceCode_active_address C k i).mpr hi, (sequenceCode_active_address C k j).mpr hj⟩
  · intro n hn
    apply (relationRankBelow_iff_rank_lt _ _ _).mpr
    refine ⟨(sequence_wellFounded h).apply n, ?_⟩
    rw [← rank_relationCollapse (sequence_wellFounded h) n, collapse_sequenceSets h, CountableOrdinal.succ_val]
    rcases eq_zero_or_address n with rfl | ⟨k, i, rfl⟩
    · change (ZFSet.range (fun k ↦ relationCollapse (h k).wellFounded (C k).root)).rank < α.val + 1
      rw [ZFSet.rank_range]
      apply lt_of_le_of_lt _ (lt_add_one _)
      exact Ordinal.iSup_le (fun k ↦ Order.succ_le_iff.mpr (by
        rw [rank_relationCollapse]
        exact (h k).rank_lt (h k).active_root))
    · rw [sequenceSets_address, rank_relationCollapse]
      exact ((h k).rank_lt ((sequenceCode_active_address C k i).mp hn)).trans (lt_add_one _)
  · intro n hn
    rcases eq_zero_or_address n with rfl | ⟨k, i, rfl⟩
    · exact .refl
    · have hPath := (h k).rooted i ((sequenceCode_active_address C k i).mp hn)
      have hLift := hPath.lift (address k) (fun x y he ↦
        (sequenceCode_edge_address C k k x y).mpr ⟨rfl, he⟩)
      exact hLift.tail ((sequenceCode_edge_root C k (C k).root).mpr rfl)

theorem collapse_sequenceCode_root :
    relationCollapse (rawValid_sequenceCode h).wellFounded (sequenceCode C).root =
      ZFSet.range (fun k ↦ relationCollapse (h k).wellFounded (C k).root) :=
  collapse_sequenceSets h 0

/-- The successor code identifies sequences exactly when they have the same
set of collapsed terms. This is the nonempty countable-set operation. -/
theorem collapse_sequenceCode_eq_iff {D : ℕ → MembershipCode} (hD : ∀ k, (D k).RawValid α) :
    relationCollapse (rawValid_sequenceCode h).wellFounded (sequenceCode C).root =
      relationCollapse (rawValid_sequenceCode hD).wellFounded (sequenceCode D).root ↔
    (∀ i, ∃ j, relationCollapse (h i).wellFounded (C i).root = relationCollapse (hD j).wellFounded (D j).root) ∧
      (∀ j, ∃ i, relationCollapse (h i).wellFounded (C i).root = relationCollapse (hD j).wellFounded (D j).root) := by
  rw [collapse_sequenceCode_root h, collapse_sequenceCode_root hD]
  constructor
  · intro he
    constructor
    · intro i
      have hi : relationCollapse (h i).wellFounded (C i).root ∈
          ZFSet.range (fun j ↦ relationCollapse (hD j).wellFounded (D j).root) := he ▸ ZFSet.mem_range_self i
      obtain ⟨j, hj⟩ := ZFSet.mem_range.mp hi
      exact ⟨j, hj.symm⟩
    · intro j
      have hj : relationCollapse (hD j).wellFounded (D j).root ∈
          ZFSet.range (fun i ↦ relationCollapse (h i).wellFounded (C i).root) := he.symm ▸ ZFSet.mem_range_self j
      exact ZFSet.mem_range.mp hj
  · rintro ⟨hForward, hBackward⟩
    ext A
    rw [ZFSet.mem_range, ZFSet.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hForward i
      exact ⟨j, hj.symm.trans hi⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := hBackward j
      exact ⟨i, hi.trans hj⟩

end Correctness

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode
