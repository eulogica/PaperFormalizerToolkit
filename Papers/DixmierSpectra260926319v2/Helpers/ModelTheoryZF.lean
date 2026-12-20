module

public import Papers.DixmierSpectra260926319v2.Helpers.MembershipModel

/-!
# Semantic ZFC structures on arbitrary membership models

This file gives a semantic presentation of the ZFC axioms for an arbitrary first-order
membership structure. No transitivity or external well-foundedness is built into the definition.
Separation and replacement range over Mathlib's actual bounded-formula syntax, with arbitrary
finite parameter tuples.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.ModelTheory

open FirstOrder.Language
open FirstOrder.Language.BoundedFormula

/-- Realization of a bounded membership formula in the given membership structure. -/
def MembershipModel.realizesBounded (M : MembershipModel) {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → M.Carrier) : Prop :=
  φ.Realize (fun e => nomatch e) xs

/-- The membership relation says that `e` is empty. -/
def MembershipModel.IsEmptySet (M : MembershipModel) (e : M.Carrier) : Prop :=
  ∀ x, ¬ M.mem x e

/-- The membership relation says that `p` is the unordered pair `{a,b}`. -/
def MembershipModel.IsUnorderedPair (M : MembershipModel)
    (a b p : M.Carrier) : Prop :=
  ∀ x, M.mem x p ↔ x = a ∨ x = b

/-- The membership relation says that `u` is the union of `a`. -/
def MembershipModel.IsUnionSet (M : MembershipModel)
    (a u : M.Carrier) : Prop :=
  ∀ x, M.mem x u ↔ ∃ y, M.mem y a ∧ M.mem x y

/-- The membership relation says that `p` is the power set of `a`. -/
def MembershipModel.IsPowerSet (M : MembershipModel)
    (a p : M.Carrier) : Prop :=
  ∀ x, M.mem x p ↔ ∀ y, M.mem y x → M.mem y a

/-- The membership relation says that `s` is the successor `x ∪ {x}`. -/
def MembershipModel.IsSuccessor (M : MembershipModel)
    (x s : M.Carrier) : Prop :=
  ∀ y, M.mem y s ↔ M.mem y x ∨ y = x

/-- An inductive set contains an empty set and the successor of each of its members. -/
def MembershipModel.IsInductiveSet (M : MembershipModel)
    (i : M.Carrier) : Prop :=
  (∃ e, M.IsEmptySet e ∧ M.mem e i) ∧
    ∀ x, M.mem x i → ∃ s, M.IsSuccessor x s ∧ M.mem s i

/-- The Kuratowski pair relation, expressed entirely in the membership structure. -/
def MembershipModel.IsKuratowskiPair (M : MembershipModel)
    (a b pair : M.Carrier) : Prop :=
  ∃ singleton unorderedPair,
    (∀ x, M.mem x singleton ↔ x = a) ∧
    M.IsUnorderedPair a b unorderedPair ∧
    (∀ x, M.mem x pair ↔ x = singleton ∨ x = unorderedPair)

/-- A set-coded function choosing one element from each member of a family. -/
def MembershipModel.IsChoiceFunctionFor (M : MembershipModel)
    (family choiceFn : M.Carrier) : Prop :=
  (∀ pair, M.mem pair choiceFn →
    ∃ x y, M.mem x family ∧ M.mem y x ∧ M.IsKuratowskiPair x y pair) ∧
  (∀ x, M.mem x family →
    ∃! y, M.mem y x ∧
      ∃ pair, M.mem pair choiceFn ∧ M.IsKuratowskiPair x y pair)

/-- The semantic ZFC axioms for an arbitrary membership structure.

The separation and replacement fields are the full first-order schemes: each ranges over every
bounded membership formula and every finite tuple of parameters. `MembershipLanguage.BoundedFormula`
represents all first-order formulas in this relational language with a finite free-variable
context. -/
structure MembershipModel.SatisfiesZFC (M : MembershipModel) : Prop where
  extensionality : ∀ x y,
    (∀ z, M.mem z x ↔ M.mem z y) → x = y
  empty_set : ∃ e, M.IsEmptySet e
  pairing : ∀ x y, ∃ p, M.IsUnorderedPair x y p
  union : ∀ a, ∃ u, M.IsUnionSet a u
  power_set : ∀ a, ∃ p, M.IsPowerSet a p
  infinity : ∃ i, M.IsInductiveSet i
  separation : ∀ {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty (n + 1))
    (params : Fin n → M.Carrier) (a : M.Carrier),
    ∃ b, ∀ x, M.mem x b ↔
      M.mem x a ∧ M.realizesBounded φ (Fin.snoc params x)
  replacement : ∀ {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty (n + 2))
    (params : Fin n → M.Carrier) (a : M.Carrier),
    (∀ x, M.mem x a →
      ∃! y, M.realizesBounded φ (Fin.snoc (Fin.snoc params x) y)) →
    ∃ b, ∀ y, M.mem y b ↔
      ∃ x, M.mem x a ∧ M.realizesBounded φ (Fin.snoc (Fin.snoc params x) y)
  foundation : ∀ a, (∃ x, M.mem x a) →
    ∃ x, M.mem x a ∧ ∀ y, M.mem y x → ¬ M.mem y a
  choice : ∀ family,
    (∀ x, M.mem x family → ∃ y, M.mem y x) →
    ∃ choiceFn, M.IsChoiceFunctionFor family choiceFn

/-- A carrier with the semantic ZFC axioms above. -/
abbrev ZFCModel := { M : MembershipModel // M.SatisfiesZFC }

namespace ZFCModel

/-- Every semantic ZFC model is extensional. -/
theorem extensionality (M : ZFCModel) :
    ExtensionalityProperty M.1 := by
  exact M.2.extensionality

/-- The carrier of a semantic ZFC model is nonempty, since it contains an empty set. -/
theorem nonemptyCarrier (M : ZFCModel) : Nonempty M.1.Carrier := by
  obtain ⟨e, _⟩ := M.2.empty_set
  exact ⟨e⟩

end ZFCModel
end Papers.DixmierSpectra260926319v2.ModelTheory

end