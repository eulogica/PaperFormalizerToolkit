module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.TreeFiniteForest
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePositiveLabels

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

variable (s : CofinalSystem) {α : CountableOrdinal}

private theorem pathRanks_prefix (height : CountableOrdinal) {p q : List ℕ}
    (h : p <+: q) : s.pathRanks height p <+: s.pathRanks height q := by
  obtain ⟨r, rfl⟩ := h
  induction p generalizing height with
  | nil => exact List.nil_prefix
  | cons n p ih =>
    exact List.cons_prefix_cons.mpr ⟨rfl, ih (s.childLevel height n)⟩

/-- The actual ancestor relation is the suffix relation on the printed leaf-first tuples. -/
theorem descendant_iff_positiveTuple_suffix (u v : s.Node α) :
    s.Descendant u v ↔
      (v.val.map BanachTree.positiveIndexEquiv.symm).reverse <:+
        (u.val.map BanachTree.positiveIndexEquiv.symm).reverse ∧
      (s.pathRanks α v.val).reverse <:+ (s.pathRanks α u.val).reverse := by
  change v.val <+: u.val ↔ _
  rw [List.reverse_suffix, List.reverse_suffix,
    List.prefix_map_iff_of_injective BanachTree.positiveIndexEquiv.symm.injective]
  exact ⟨fun h ↦ ⟨h, s.pathRanks_prefix α h⟩, And.left⟩

/-- Every actual ranked node has a finite set of ancestors, including itself. -/
theorem finite_ancestors (u : s.Node α) : Set.Finite {v : s.Node α | s.Descendant u v} := by
  have hfin := u.val.inits.finite_toSet.preimage
    (f := fun v : s.Node α ↦ v.val) Subtype.val_injective.injOn
  apply hfin.subset
  intro v hv
  exact (List.mem_inits v.val u.val).2 hv

/-- The proper ancestors are finite with the same node and ordinal quantifiers. -/
theorem finite_proper_ancestors (u : s.Node α) :
    Set.Finite {v : s.Node α | s.Descendant u v ∧ v ≠ u} :=
  (s.finite_ancestors u).subset fun _ h ↦ h.1

/-- The empty root path has only its reflexive ancestor. -/
theorem ancestors_root (α : CountableOrdinal) :
    {v : s.Node α | s.Descendant (s.root α) v} = {s.root α} := by
  ext v
  change v.val <+: ([] : List ℕ) ↔ v = s.root α
  exact List.prefix_nil.trans ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

#print axioms descendant_iff_positiveTuple_suffix
#print axioms finite_ancestors
#print axioms finite_proper_ancestors
#print axioms ancestors_root

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
