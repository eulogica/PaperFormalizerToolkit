module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceGroups

/-!
# Existence of the manuscript's fixed countable cofinal sequences

This constructs an actual CofinalSystem from the pinned ordinal fundamental-sequence
API and classical choice. No existence/nonemptiness assumption is added to the paper.
The selected values are fixed simultaneously for all countable ordinals, constant at
successors and strictly increasing/cofinal at positive limits.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Order
open scoped Ordinal Cardinal

theorem countableSucc_injective : Function.Injective CountableOrdinal.succ := by
  intro α β h
  apply Subtype.ext
  apply (Ordinal.add_right_cancel 1).1
  simpa using congrArg Subtype.val h

/-- A countable limit has a genuine increasing cofinal sequence of countable ordinals. -/
theorem exists_limit_sequence (α : CountableOrdinal) (hα : IsSuccLimit α.val) :
    ∃ f : ℕ → CountableOrdinal, StrictMono f ∧
      (∀ n, (f n).val < α.val) ∧
      ∀ β : Ordinal, β < α.val → ∃ n, β ≤ (f n).val := by
  have hc : α.val.cof.ord = ω := by
    rw [Ordinal.cof_eq_aleph0_of_isSuccLimit hα α.property, Cardinal.ord_aleph0]
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq hc
  let g : ℕ → CountableOrdinal := fun n ↦
    ⟨(f ⟨(n : Ordinal), Ordinal.natCast_lt_omega0 n⟩).val,
      (f ⟨(n : Ordinal), Ordinal.natCast_lt_omega0 n⟩).property.trans α.property⟩
  refine ⟨g, ?_, fun n ↦ (f ⟨n, Ordinal.natCast_lt_omega0 n⟩).property, ?_⟩
  · intro m n hmn
    change (f ⟨(m : Ordinal), Ordinal.natCast_lt_omega0 m⟩).val <
      (f ⟨(n : Ordinal), Ordinal.natCast_lt_omega0 n⟩).val
    apply hf.strictMono
    change (m : Ordinal) < (n : Ordinal)
    exact_mod_cast hmn
  · intro β hβ
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.isCofinal_range ⟨β, hβ⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 i.property
    have heq : i = (⟨(n : Ordinal), Ordinal.natCast_lt_omega0 n⟩ : Iio ω) :=
      Subtype.ext hn
    have hi' : β ≤ (f i).val := hi
    exact ⟨n, by simpa only [g, heq] using hi'⟩

/-- Only the predecessor/cofinal-sequence convention is encoded in this choice data. -/
structure DescentChoice (α : CountableOrdinal) where
  values : ℕ → CountableOrdinal
  below : α.val ≠ 0 → ∀ n, (values n).val < α.val
  successor : ∀ β : CountableOrdinal, α = CountableOrdinal.succ β → ∀ n, values n = β
  increasing : IsSuccLimit α.val → StrictMono values
  cofinal : IsSuccLimit α.val → ∀ β : Ordinal, β < α.val → ∃ n, β ≤ (values n).val

theorem descentChoice_nonempty (α : CountableOrdinal) : Nonempty (DescentChoice α) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit α.val with hzero | hsucc | hlim
  · refine ⟨{
      values := fun _ ↦ α
      below := ?_
      successor := ?_
      increasing := ?_
      cofinal := ?_ }⟩
    · intro h _
      exact (h hzero).elim
    · intro β h _
      have hval : α.val = β.val + 1 := congrArg Subtype.val h
      have hne : β.val + 1 ≠ 0 := by simp
      exact (hne (hval.symm.trans hzero)).elim
    · intro h
      exact (Ordinal.not_isSuccLimit_zero (hzero ▸ h)).elim
    · intro h
      exact (Ordinal.not_isSuccLimit_zero (hzero ▸ h)).elim
  · obtain ⟨β, hβ⟩ := hsucc
    have hβ' : β + 1 = α.val := by simpa only [succ_eq_add_one] using hβ
    have hβlt : β < α.val := (lt_add_one β).trans_eq hβ'
    let b : CountableOrdinal := ⟨β, hβlt.trans α.property⟩
    have hab : α = CountableOrdinal.succ b := Subtype.ext hβ'.symm
    have hn : ¬ IsSuccLimit α.val := by
      rw [← hβ']
      simpa only [succ_eq_add_one] using (Order.not_isSuccLimit_succ β)
    refine ⟨{
      values := fun _ ↦ b
      below := ?_
      successor := ?_
      increasing := ?_
      cofinal := ?_ }⟩
    · intro _ _
      exact hβlt
    · intro δ h _
      exact countableSucc_injective (hab.symm.trans h)
    · intro h
      exact (hn h).elim
    · intro h
      exact (hn h).elim
  · obtain ⟨f, hf, hbelow, hcofinal⟩ := exists_limit_sequence α hlim
    refine ⟨{
      values := f
      below := fun _ ↦ hbelow
      successor := ?_
      increasing := fun _ ↦ hf
      cofinal := fun _ ↦ hcofinal }⟩
    intro β h _
    have hval : α.val = β.val + 1 := congrArg Subtype.val h
    have hn : ¬ IsSuccLimit (β.val + 1) := by
      simpa only [succ_eq_add_one] using (Order.not_isSuccLimit_succ β.val)
    exact (hn (hval ▸ hlim)).elim

/-- A simultaneous concrete choice of the fixed sequence data used by every tree. -/
noncomputable def chosenCofinalSystem : CofinalSystem :=
  let d : ∀ α : CountableOrdinal, DescentChoice α :=
    fun α ↦ Classical.choice (descentChoice_nonempty α)
  { childLevel := fun α ↦ (d α).values
    childLevel_lt := fun α ↦ (d α).below
    child_succ := fun α n ↦ (d (CountableOrdinal.succ α)).successor α rfl n
    increasing := fun α ↦ (d α).increasing
    cofinal := fun α ↦ (d α).cofinal }

theorem cofinalSystem_nonempty : Nonempty CofinalSystem := ⟨chosenCofinalSystem⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
