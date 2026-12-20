module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncationTree

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

variable (s : CofinalSystem) {α γ : CountableOrdinal}

/-- The manuscript's input coordinates (I_{<\gamma}^\alpha). -/
abbrev InteriorInsertionIndex (α γ : CountableOrdinal) :=
  {u : s.Node α // (s.level u).val < γ.val}

/-- A child of a node of rank gamma is a strict-rank input coordinate. -/
def interiorInsertionChild (hγ : 0 < γ.val) (u : s.Node α) (hu : (s.level u).val = γ.val)
    (i : ℕ) : s.InteriorInsertionIndex α γ := by
  have hPos : (s.level u).val ≠ 0 := ne_of_gt (hu.symm ▸ hγ)
  exact ⟨s.child u hPos i, (s.child_lt u hPos i).trans_eq hu⟩

/-- A branch starts immediately beneath a node of rank gamma. -/
def InteriorInsertionBranch (hγ : 0 < γ.val) (b : s.InteriorInsertionIndex α γ) : Prop :=
  ∃ u : s.Node α, ∃ hu : (s.level u).val = γ.val, ∃ i : ℕ,
    b = s.interiorInsertionChild hγ u hu i

/-- The input coordinate for the entire subtree rooted at that branch. -/
def InteriorInsertionBranchFor (hγ : 0 < γ.val) (u : s.Node α)
    (b : s.InteriorInsertionIndex α γ) : Prop :=
  s.InteriorInsertionBranch hγ b ∧ b.val.val <+: u.val

private theorem prefix_child_cases {u b : s.Node α} (hu : (s.level u).val ≠ 0) (i : ℕ)
    (hp : b.val <+: (s.child u hu i).val) :
    b.val <+: u.val ∨ b = s.child u hu i := by
  change b.val <+: u.val ++ [i] at hp
  by_cases hl : b.val.length ≤ u.val.length
  · exact Or.inl ((List.isPrefix_append_of_length hl).mp hp)
  · right
    apply Subtype.ext
    change b.val = u.val ++ [i]
    apply hp.eq_of_length_le
    simp only [List.length_append, List.length_singleton]
    omega

private theorem parent_eq_of_child_eq {u v : s.Node α}
    {hu : (s.level u).val ≠ 0} {hv : (s.level v).val ≠ 0} {i j : ℕ}
    (heq : s.child u hu i = s.child v hv j) : u = v := by
  apply Subtype.ext
  have h : u.val ++ [i] = v.val ++ [j] := congrArg Subtype.val heq
  have hRev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hRev
  exact List.reverse_injective hRev.2

private theorem eq_of_prefix_interiorInsertionBranch (hγ : 0 < γ.val)
    {a b : s.InteriorInsertionIndex α γ} (hb : s.InteriorInsertionBranch hγ b)
    (hp : a.val.val <+: b.val.val) : a = b := by
  obtain ⟨u, hu, i, rfl⟩ := hb
  rcases s.prefix_child_cases (ne_of_gt (hu.symm ▸ hγ)) i hp with hp' | he
  · have hlt := (s.level_le_of_path_prefix hp').trans_lt a.property
    rw [hu] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact Subtype.ext he

/-- The branch subtrees are disjoint, so the manuscript's value rule is unambiguous. -/
theorem interiorInsertionBranch_unique (hγ : 0 < γ.val) {u : s.Node α}
    {a b : s.InteriorInsertionIndex α γ}
    (ha : s.InteriorInsertionBranchFor hγ u a) (hb : s.InteriorInsertionBranchFor hγ u b) :
    a = b := by
  rcases List.prefix_or_prefix_of_prefix ha.2 hb.2 with hab | hba
  · exact s.eq_of_prefix_interiorInsertionBranch hγ hb.1 hab
  · exact (s.eq_of_prefix_interiorInsertionBranch hγ ha.1 hba).symm

/-- Below gamma, passing to a child preserves the branch coordinate,
including when there is no branch under a gamma-node on the path. -/
theorem interiorInsertionBranchFor_child_iff (hγ : 0 < γ.val) {u : s.Node α}
    (hu : (s.level u).val ≠ 0) (hlt : (s.level u).val < γ.val) (i : ℕ)
    (b : s.InteriorInsertionIndex α γ) :
    s.InteriorInsertionBranchFor hγ (s.child u hu i) b ↔
      s.InteriorInsertionBranchFor hγ u b := by
  constructor
  · rintro ⟨hb, hp⟩
    rcases s.prefix_child_cases hu i hp with hp' | he
    · exact ⟨hb, hp'⟩
    · obtain ⟨v, hv, j, hvb⟩ := hb
      have hc : s.child v (ne_of_gt (hv.symm ▸ hγ)) j = s.child u hu i :=
        (congrArg Subtype.val hvb).symm.trans he
      have hParent := s.parent_eq_of_child_eq hc
      exact (ne_of_lt hlt (hParent ▸ hv)).elim
  · rintro ⟨hb, hp⟩
    exact ⟨hb, hp.trans (u.val.prefix_append [i])⟩

theorem interiorInsertionBranchFor_child_self (hγ : 0 < γ.val) (u : s.Node α)
    (hu : (s.level u).val = γ.val) (i : ℕ) :
    s.InteriorInsertionBranchFor hγ (s.interiorInsertionChild hγ u hu i).val
      (s.interiorInsertionChild hγ u hu i) :=
  ⟨⟨u, hu, i, rfl⟩, ⟨[], List.append_nil _⟩⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
