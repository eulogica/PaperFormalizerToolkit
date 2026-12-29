module

public import Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF
public import Toolkit.Foundations.SetTheory.MembershipRank

/-!
# Jech's definable ordinal rank

One first-order formula defines the rank of a set in all models of ZFC. The rank has unique ordinal
values and decreases strictly along membership (T. Jech, *Set Theory*, Third Millennium Edition,
Springer, 2003, §6, Lemma 6.3 and the definition after it). The rank function on a set is then a set
by Replacement; this is carried out in the paper helper. The construction of the rank is in
`Toolkit.Foundations.SetTheory.MembershipRank`.
-/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.JechRank

universe u

open Papers.DixmierSpectra260926319v2.ModelTheory
open FirstOrder.Language

/-- Transitivity in the membership relation of a model. -/
def IsTransitiveSet (M : MembershipModel) (s : M.Carrier) : Prop :=
  ∀ x, M.mem x s → ∀ y, M.mem y x → M.mem y s

/-- The membership-theoretic von Neumann ordinal predicate. -/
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

/-- **The rank is definable**: there is [a first-order formula which defines the rank function in
every model of ZFC](goal). T. Jech, *Set Theory* (Third Millennium Edition, Springer, 2003), §6, pp.
64–65, defines rank(x) as the least α with x ∈ V_{α+1}, by Lemma 6.3, and notes that x ∈ y implies
rank(x) < rank(y). Here the rank is defined by its recursion equation, without the sets V_α. -/
noncomputable def jech_ch6_lemma6_3_definable_rank : DefinableRank.{u} where
  formula := MembershipRank.uniformlyDefinable_isRank.{u}.choose
  unique_value Z x := by
    have hM := ModelZF.satisfiesZF_of_satisfiesZFC Z.2
    have h := MembershipRank.uniformlyDefinable_isRank.{u}.choose_spec Z.1
    obtain ⟨α, hα⟩ := MembershipRank.exists_isRank hM x
    exact ⟨α, (h ![x, α]).mpr hα, fun β hβ ↦ ((h ![x, β]).mp hβ).unique hM hα⟩
  ordinal_value Z x α hα :=
    ((MembershipRank.uniformlyDefinable_isRank.{u}.choose_spec Z.1 ![x, α]).mp hα).isOrdinal
      (ModelZF.satisfiesZF_of_satisfiesZFC Z.2)
  lowers_membership Z x y α β hyx hα hβ :=
    ((MembershipRank.uniformlyDefinable_isRank.{u}.choose_spec Z.1 ![x, α]).mp hα).mem
      (ModelZF.satisfiesZF_of_satisfiesZFC Z.2)
      ((MembershipRank.uniformlyDefinable_isRank.{u}.choose_spec Z.1 ![y, β]).mp hβ) hyx

end Toolkit.Foundations.SetTheory.JechRank

end
