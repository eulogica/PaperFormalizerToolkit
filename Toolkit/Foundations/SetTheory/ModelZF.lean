module

public import Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF

/-!
# Semantic ZF models

The first-order membership structure includes the finite-parameter
Separation and Replacement schemes. The semantic ZFC model supplies
all nine of these fields by direct projection.
-/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.ModelZF

open FirstOrder.Language Papers.DixmierSpectra260926319v2.ModelTheory

/-- The semantic membership axioms of ZF, using the same schemes as
`SatisfiesZFC` without its choice field. -/
structure SatisfiesZF (M : MembershipModel) : Prop where
  extensionality : ∀ x y,
    (∀ z, M.mem z x ↔ M.mem z y) → x = y
  empty_set : ∃ e, M.IsEmptySet e
  pairing : ∀ x y, ∃ p, M.IsUnorderedPair x y p
  union : ∀ a, ∃ u, M.IsUnionSet a u
  power_set : ∀ a, ∃ p, M.IsPowerSet a p
  infinity : ∃ i, M.IsInductiveSet i
  separation : ∀ {n : ℕ} (formula : MembershipLanguage.BoundedFormula Empty (n + 1))
    (params : Fin n → M.Carrier) (a : M.Carrier),
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ M.realizesBounded formula (Fin.snoc params x)
  replacement : ∀ {n : ℕ} (formula : MembershipLanguage.BoundedFormula Empty (n + 2))
    (params : Fin n → M.Carrier) (a : M.Carrier),
    (∀ x, M.mem x a → ∃! y, M.realizesBounded formula (Fin.snoc (Fin.snoc params x) y)) →
    ∃ b, ∀ y, M.mem y b ↔
      ∃ x, M.mem x a ∧ M.realizesBounded formula (Fin.snoc (Fin.snoc params x) y)
  foundation : ∀ a, (∃ x, M.mem x a) →
    ∃ x, M.mem x a ∧ ∀ y, M.mem y x → ¬ M.mem y a

theorem satisfiesZF_of_satisfiesZFC {M : MembershipModel} (h : M.SatisfiesZFC) :
    SatisfiesZF M where
  extensionality := h.extensionality
  empty_set := h.empty_set
  pairing := h.pairing
  union := h.union
  power_set := h.power_set
  infinity := h.infinity
  separation := h.separation
  replacement := h.replacement
  foundation := h.foundation

end Toolkit.Foundations.SetTheory.ModelZF
