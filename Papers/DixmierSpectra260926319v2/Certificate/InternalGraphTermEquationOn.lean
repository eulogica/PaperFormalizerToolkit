module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalGraphTerm

/-!
# Equations universally quantified over represented carriers

A finite family of term variables may have different domains inside the
model. Universally close the term equation, with a membership condition
at each variable.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.InternalGraphTerm

open FirstOrder.Language ModelTheory

/-- The equation holds for all variable assignments in the specified represented domains. -/
@[no_expose] noncomputable def equationOnFormula {ι κ ρ σ α : Type*} [Finite ι]
    (left right : InternalGraphTerm ι κ ρ σ) (domains : ι → α)
    (constants : κ → α) (unaries : ρ → α) (binaries : σ → α) :
    MembershipLanguage.Formula α :=
  Formula.iAlls ι
    ((Formula.iInf fun i : ι => memAt (Sum.inr i) (Sum.inl (domains i))).imp
      (equationFormula left right Sum.inr (Sum.inl ∘ constants) (Sum.inl ∘ unaries)
        (Sum.inl ∘ binaries)))

theorem equationOnFormula_realizes {ι κ ρ σ α : Type*} [Finite ι]
    (M : MembershipModel) (v : α → M.Carrier)
    (left right : InternalGraphTerm ι κ ρ σ) (domains : ι → α)
    (constants : κ → α) (unaries : ρ → α) (binaries : σ → α) :
    (equationOnFormula left right domains constants unaries binaries).Realize v ↔
      ∀ values : ι → M.Carrier, (∀ i, M.mem (values i) (v (domains i))) →
        SameValue M values (v ∘ constants) (v ∘ unaries) (v ∘ binaries) left right := by
  simp only [equationOnFormula, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iInf, realize_memAt M, equationFormula_realizes M,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]

end Papers.DixmierSpectra260926319v2.Certificate.InternalGraphTerm
