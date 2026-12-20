module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelQuotientPresentationSyntax

/-!
# Internal comparison of two Borel quotients

The free variables are the model's omega and the two representative
carriers, relations, and topologies. The generated Borel families and the
quotient presentations are existentially bound inside the formula.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

/-- The comparison with all eight presentation witnesses bound. -/
@[no_expose] noncomputable def internalBorelQuotientComparisonFormula {α : Type*}
    (omega a₀ relation₀ topology₀ a₁ relation₁ topology₁ : α) :
    MembershipLanguage.Formula α :=
  Formula.iExs (Fin 8)
    (internalBorelQuotientPresentationFormula (.inl omega) (.inl a₀) (.inl relation₀)
        (.inl topology₀) (.inr 0) (.inr 1) (.inr 2) (.inr 3) ⊓
      (internalBorelQuotientPresentationFormula (.inl omega) (.inl a₁) (.inl relation₁)
          (.inl topology₁) (.inr 4) (.inr 5) (.inr 6) (.inr 7) ⊓
        internalQuotientBorelIsoFormula (.inr 1) (.inr 3) (.inr 5) (.inr 7)))

theorem internalBorelQuotientComparisonFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega a₀ relation₀ topology₀ a₁ relation₁ topology₁ : α) :
    (internalBorelQuotientComparisonFormula omega a₀ relation₀ topology₀
      a₁ relation₁ topology₁).Realize v ↔
    ∃ family₀ q₀ graph₀ quotientFamily₀ family₁ q₁ graph₁ quotientFamily₁ : M.Carrier,
      IsInternalBorelQuotientPresentation M (v omega) (v a₀) (v relation₀) (v topology₀)
        family₀ q₀ graph₀ quotientFamily₀ ∧
      IsInternalBorelQuotientPresentation M (v omega) (v a₁) (v relation₁) (v topology₁)
        family₁ q₁ graph₁ quotientFamily₁ ∧
      HasInternalQuotientBorelIso M q₀ quotientFamily₀ q₁ quotientFamily₁ := by
  simp only [internalBorelQuotientComparisonFormula, Formula.realize_iExs, Formula.realize_inf,
    internalBorelQuotientPresentationFormula_realizes M, internalQuotientBorelIsoFormula_realizes M,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨w, h₀, h₁, hIso⟩
    exact ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, h₀, h₁, hIso⟩
  · rintro ⟨family₀, q₀, graph₀, quotientFamily₀, family₁, q₁, graph₁, quotientFamily₁,
      h₀, h₁, hIso⟩
    exact ⟨![family₀, q₀, graph₀, quotientFamily₀, family₁, q₁, graph₁, quotientFamily₁],
      h₀, h₁, hIso⟩

end Papers.DixmierSpectra260926319v2.Certificate
