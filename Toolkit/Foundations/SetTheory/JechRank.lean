module

public import Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF

/-!
# Jech's definable ordinal rank

This file isolates the as-used model-theoretic consequence of Jech's rank theorem. The source
statement is about the cumulative hierarchy `Vα`; it is not itself a set-coded rank-graph theorem.
The named source gate below packages Jech's definable class rank as a first-order formula, with
unique ordinal values and strict decrease along membership. Set-sized graphs are constructed
separately by the ZFC Replacement scheme in the paper helper.
-/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.JechRank

universe u

open Papers.DixmierSpectra260926319v2.ModelTheory
open FirstOrder.Language

/-- Transitivity in the membership relation of a model. -/
def IsTransitiveSet (M : MembershipModel) (s : M.Carrier) : Prop :=
  ∀ x, M.mem x s → ∀ y, M.mem y x → M.mem y s

/-- The membership-theoretic von Neumann ordinal predicate used by the source boundary. -/
def IsVonNeumannOrdinal (M : MembershipModel) (α : M.Carrier) : Prop :=
  IsTransitiveSet M α ∧
    (∀ x, M.mem x α → IsTransitiveSet M x) ∧
    (∀ x, M.mem x α → ∀ y, M.mem y α →
      x = y ∨ M.mem x y ∨ M.mem y x)

/-- A formula-defined class rank with exactly the properties of Jech's rank used downstream.
The formula's free variables are `(x, α)`. -/
structure DefinableRank where
  formula : MembershipLanguage.Formula (Fin 2)
  unique_value : ∀ (Z : ZFCModel.{u}) (x : Z.1.Carrier),
    ∃! α : Z.1.Carrier, formula.Realize ![x, α]
  ordinal_value : ∀ (Z : ZFCModel.{u}) (x α : Z.1.Carrier),
    formula.Realize ![x, α] → IsVonNeumannOrdinal Z.1 α
  lowers_membership : ∀ (Z : ZFCModel.{u}) (x y α β : Z.1.Carrier), Z.1.mem y x →
    formula.Realize ![x, α] → formula.Realize ![y, β] → Z.1.mem β α

/-- **Source axiom (as-used definable-rank corollary of Jech Lemma 6.3).**

Thomas Jech, *Set Theory: The Third Millennium Edition, revised and expanded* (Springer, 2003),
§6, Lemma 6.3, pp. 64–65, proves that every set belongs to some cumulative-hierarchy stage `Vα`,
defines `rank(x)` as the least α with `x ∈ V_{α+1}`, and states that `x ∈ y` implies
`rank(x) < rank(y)`. The publisher record is https://doi.org/10.1007/3-540-44761-X.

The source uses a definable class function. This gate records its as-used first-order
internalization: a formula uniquely assigning an internal ordinal rank to each element of any
semantic ZFC model, with strict membership decrease. It is a rank-class corollary of the cited
lemma and definition, not the literal `Vα` sentence and not a set-graph conclusion. The graph on
a chosen domain must still be constructed from the model's Replacement scheme. -/
axiom jech_ch6_lemma6_3_definable_rank : DefinableRank

end Toolkit.Foundations.SetTheory.JechRank

end
