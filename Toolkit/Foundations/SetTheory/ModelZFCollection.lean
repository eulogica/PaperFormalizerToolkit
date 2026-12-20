module

public import Toolkit.Foundations.SetTheory.ModelZF
public import Papers.DixmierSpectra260926319v2.Helpers.ForcingSemantics

/-!
# Separation and Replacement in semantic ZF models

The two lemmas apply the membership-language schemes to formulas whose
variables are indexed by finite sets. The final variables designate the
elements being separated or the arguments and values of a represented map.
-/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.ModelZF

open FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics

theorem separateMembershipFormula {n : ℕ} (M : MembershipModel) (hZF : SatisfiesZF M)
    (formula : MembershipLanguage.Formula (Fin (n + 1)))
    (params : Fin n → M.Carrier) (domain : M.Carrier) :
    ∃ s, ∀ x, M.mem x s ↔ M.mem x domain ∧ formula.Realize (Fin.snoc params x) := by
  obtain ⟨s, hs⟩ := hZF.separation (formula := NameRankFormula.asBounded formula)
    (params := params) domain
  exact ⟨s, fun x => (hs x).trans
    (and_congr Iff.rfl (NameRankFormula.realize_asBounded formula M (Fin.snoc params x)))⟩

theorem replacementImageWithParams {n : ℕ} (M : MembershipModel) (hZF : SatisfiesZF M)
    (formula : MembershipLanguage.Formula (Fin (n + 2)))
    (params : Fin n → M.Carrier) (domain : M.Carrier)
    (hFunction : ∀ x, M.mem x domain → ∃! y, formula.Realize (Fin.snoc (Fin.snoc params x) y)) :
    ∃ image, ∀ y, M.mem y image ↔
      ∃ x, M.mem x domain ∧ formula.Realize (Fin.snoc (Fin.snoc params x) y) := by
  have hRealizes (x y : M.Carrier) :
      M.realizesBounded (NameRankFormula.asBounded formula) (Fin.snoc (Fin.snoc params x) y) ↔
        formula.Realize (Fin.snoc (Fin.snoc params x) y) :=
    NameRankFormula.realize_asBounded formula M (Fin.snoc (Fin.snoc params x) y)
  obtain ⟨image, hImage⟩ := hZF.replacement (formula := NameRankFormula.asBounded formula)
    (params := params) domain (by
      intro x hx
      obtain ⟨y, hy, hUnique⟩ := hFunction x hx
      exact ⟨y, (hRealizes x y).mpr hy, fun y' hy' => hUnique y' ((hRealizes x y').mp hy')⟩)
  refine ⟨image, fun y => (hImage y).trans ?_⟩
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, (hRealizes x y).mp hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, (hRealizes x y).mpr hy⟩

end Toolkit.Foundations.SetTheory.ModelZF
