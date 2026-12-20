module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootPolish

/-!
# The root is the only node at full height

These actual path/rank facts supply the strict-rank versus root decomposition
needed for the source S/D topology comparison. No topology identity is assumed.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology

variable (s : CofinalSystem)

theorem pathLevel_le_start (α : CountableOrdinal) (p : List ℕ) (hp : s.Valid α p) :
    (s.pathLevel α p).val ≤ α.val := by
  induction p generalizing α with
  | nil => exact le_rfl
  | cons n p ih =>
    exact (ih (s.childLevel α n) hp.2).trans (s.childLevel_lt α hp.1 n).le

theorem pathLevel_lt_start_of_ne_nil (α : CountableOrdinal) (p : List ℕ)
    (hp : s.Valid α p) (hn : p ≠ []) : (s.pathLevel α p).val < α.val := by
  cases p with
  | nil => exact (hn rfl).elim
  | cons n p =>
    exact (s.pathLevel_le_start (s.childLevel α n) p hp.2).trans_lt
      (s.childLevel_lt α hp.1 n)

theorem nodeLevel_le_height {α : CountableOrdinal} (u : s.Node α) :
    (s.level u).val ≤ α.val := s.pathLevel_le_start α u.val u.property

theorem nodeLevel_eq_height_iff_root {α : CountableOrdinal} (u : s.Node α) :
    (s.level u).val = α.val ↔ u = s.root α := by
  constructor
  · intro he
    apply Subtype.ext
    by_contra hn
    exact (ne_of_lt (s.pathLevel_lt_start_of_ne_nil α u.val u.property hn)) he
  · rintro rfl
    rfl

theorem nodeLevel_lt_or_root {α : CountableOrdinal} (u : s.Node α) :
    (s.level u).val < α.val ∨ u = s.root α := by
  rcases lt_or_eq_of_le (s.nodeLevel_le_height u) with h | h
  · exact Or.inl h
  · exact Or.inr ((s.nodeLevel_eq_height_iff_root u).1 h)

variable {G : Type*} [Group G] [TopologicalSpace G] {α : CountableOrdinal}

theorem mem_stage_top_iff_before_root (x : s.Ambient α G) (hα : α.val ≠ 0) :
    x ∈ s.stageCarrier α.val ↔ x ∈ s.beforeCarrier α.val ∧
      ∃ g : G, Tendsto (s.rootRow x hα) atTop (𝓝 g) := by
  constructor
  · intro hx
    exact ⟨s.stageCarrier_subset_before α.val hx, hx (s.root α) hα le_rfl⟩
  · rintro ⟨hx, hr⟩
    apply (s.mem_stageCarrier_iff x α.val).2
    refine ⟨hx, ?_⟩
    intro u hu he
    have hur := (s.nodeLevel_eq_height_iff_root u).1 he
    subst u
    exact hr

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
