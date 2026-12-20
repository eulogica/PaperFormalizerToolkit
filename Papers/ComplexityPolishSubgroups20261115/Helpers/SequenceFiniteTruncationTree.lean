module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceGroups
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.Cofinite

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter

variable (s : CofinalSystem) {α : CountableOrdinal}

/-- A selected node is retained together with all its descendants. -/
def selectedDescendant (F : Set (s.Node α)) (u : s.Node α) : Prop :=
  ∃ v ∈ F, v.val <+: u.val

theorem selectedDescendant_of_mem {F : Set (s.Node α)} {u : s.Node α} (hu : u ∈ F) :
    s.selectedDescendant F u :=
  ⟨u, hu, ⟨[], List.append_nil _⟩⟩

theorem selectedDescendant_child {F : Set (s.Node α)} {u : s.Node α}
    (h : s.selectedDescendant F u) (hu : (s.level u).val ≠ 0) (i : ℕ) :
    s.selectedDescendant F (s.child u hu i) := by
  obtain ⟨v, hv, hp⟩ := h
  exact ⟨v, hv, hp.trans (u.val.prefix_append [i])⟩

private theorem prefix_append_singleton_cases {u v : List ℕ} {i : ℕ}
    (h : v <+: u ++ [i]) : v <+: u ∨ v = u ++ [i] := by
  by_cases hl : v.length ≤ u.length
  · exact Or.inl ((List.isPrefix_append_of_length hl).mp h)
  · right
    obtain ⟨w, hw⟩ := h
    have hs := congrArg List.length hw
    simp only [List.length_append, List.length_singleton] at hs
    have hw0 : w.length = 0 := by omega
    simpa only [List.length_eq_zero_iff.mp hw0, List.append_nil] using hw

/-- A retained child of a nonretained node must itself have been selected. -/
theorem child_mem_of_selectedDescendant_of_not_selectedDescendant {F : Set (s.Node α)}
    {u : s.Node α} (h : ¬ s.selectedDescendant F u)
    (hu : (s.level u).val ≠ 0) {i : ℕ}
    (hi : s.selectedDescendant F (s.child u hu i)) : s.child u hu i ∈ F := by
  obtain ⟨v, hv, hp⟩ := hi
  rcases prefix_append_singleton_cases hp with hp | he
  · exact (h ⟨v, hv, hp⟩).elim
  · exact (Subtype.ext he : v = s.child u hu i) ▸ hv

theorem child_index_injective (u : s.Node α) (hu : (s.level u).val ≠ 0) :
    Function.Injective (s.child u hu) := by
  intro i j hij
  have he : u.val ++ [i] = u.val ++ [j] := congrArg Subtype.val hij
  simpa using he

theorem eventually_child_not_selectedDescendant {F : Set (s.Node α)} (hF : F.Finite)
    {u : s.Node α} (h : ¬ s.selectedDescendant F u) (hu : (s.level u).val ≠ 0) :
    ∀ᶠ i : ℕ in atTop, ¬ s.selectedDescendant F (s.child u hu i) := by
  have hFinite := hF.preimage (s.child_index_injective u hu).injOn
  exact (hFinite.eventually_cofinite_notMem.filter_mono atTop_le_cofinite).mono fun i hi hRet ↦
    hi (s.child_mem_of_selectedDescendant_of_not_selectedDescendant h hu hRet)

private theorem pathLevel_le_of_valid (δ : CountableOrdinal) (p : List ℕ)
    (hp : s.Valid δ p) : (s.pathLevel δ p).val ≤ δ.val := by
  induction p generalizing δ with
  | nil => exact le_rfl
  | cons i p ih =>
    exact (ih (s.childLevel δ i) hp.2).trans (s.childLevel_lt δ hp.1 i).le

theorem level_le_of_path_prefix {u v : s.Node α} (h : u.val <+: v.val) :
    (s.level v).val ≤ (s.level u).val := by
  obtain ⟨q, hq⟩ := h
  have hValid : s.Valid α (u.val ++ q) := by rw [hq]; exact v.property
  change (s.pathLevel α v.val).val ≤ (s.pathLevel α u.val).val
  rw [← hq, s.pathLevel_append]
  exact pathLevel_le_of_valid s _ q ((s.valid_append α u.val q).mp hValid).2

theorem level_le_of_selectedDescendant {F : Set (s.Node α)} {σ : Ordinal.{0}}
    (hLevels : ∀ v ∈ F, (s.level v).val ≤ σ) {u : s.Node α}
    (hu : s.selectedDescendant F u) : (s.level u).val ≤ σ := by
  obtain ⟨v, hv, hp⟩ := hu
  exact (s.level_le_of_path_prefix hp).trans (hLevels v hv)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
