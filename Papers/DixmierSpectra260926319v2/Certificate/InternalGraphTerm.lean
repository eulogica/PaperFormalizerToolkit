module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace

/-!
# Evaluating algebraic terms in represented operation graphs

A finite algebraic term gives a formula in the membership language.
Its variable, constant and operation symbols are interpreted by
specified elements of the model. In particular an operation symbol
is interpreted by its represented function graph.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

/-- Finite terms with nullary, unary and binary operation symbols. -/
inductive InternalGraphTerm (ι κ ρ σ : Type*) where
  | var : ι → InternalGraphTerm ι κ ρ σ
  | const : κ → InternalGraphTerm ι κ ρ σ
  | unary : ρ → InternalGraphTerm ι κ ρ σ → InternalGraphTerm ι κ ρ σ
  | binary : σ → InternalGraphTerm ι κ ρ σ → InternalGraphTerm ι κ ρ σ →
      InternalGraphTerm ι κ ρ σ

namespace InternalGraphTerm

/-- Evaluate by the specified member values and operation graph lookups. -/
def Evaluates {ι κ ρ σ : Type*} (M : MembershipModel)
    (variableValues : ι → M.Carrier) (constants : κ → M.Carrier)
    (unaries : ρ → M.Carrier) (binaries : σ → M.Carrier) :
    InternalGraphTerm ι κ ρ σ → M.Carrier → Prop
  | .var i, value => value = variableValues i
  | .const c, value => value = constants c
  | .unary u t, value =>
    ∃ x : M.Carrier, Evaluates M variableValues constants unaries binaries t x ∧
      InternalFunctionValue M (unaries u) x value
  | .binary b t s, value =>
    ∃ x y : M.Carrier, Evaluates M variableValues constants unaries binaries t x ∧
      Evaluates M variableValues constants unaries binaries s y ∧
      InternalBinaryOperationValue M (binaries b) x y value

/-- A membership formula expressing that the term evaluates to the specified value. -/
@[no_expose] noncomputable def formula {ι κ ρ σ : Type*} :
    InternalGraphTerm ι κ ρ σ →
      {α : Type*} → (ι → α) → (κ → α) → (ρ → α) → (σ → α) → α →
      MembershipLanguage.Formula α
  | .var i, _, variableValues, _, _, _, value =>
    (Term.var value).equal (Term.var (variableValues i))
  | .const c, _, _, constants, _, _, value =>
    (Term.var value).equal (Term.var (constants c))
  | .unary u t, _, variableValues, constants, unaries, binaries, value =>
    exOne fun lift x =>
      formula t (lift ∘ variableValues) (lift ∘ constants) (lift ∘ unaries) (lift ∘ binaries) x ⊓
        valueAt (lift (unaries u)) x (lift value)
  | .binary b t s, _, variableValues, constants, unaries, binaries, value =>
    exOne fun i x => exOne fun j y =>
      let lift := j ∘ i
      formula t (lift ∘ variableValues) (lift ∘ constants) (lift ∘ unaries) (lift ∘ binaries) (j x) ⊓
        (formula s (lift ∘ variableValues) (lift ∘ constants) (lift ∘ unaries) (lift ∘ binaries) y ⊓
          binaryValueAt (lift (binaries b)) (j x) y (lift value))

theorem formula_realizes {ι κ ρ σ α : Type*} (M : MembershipModel)
    (t : InternalGraphTerm ι κ ρ σ) (v : α → M.Carrier)
    (variableValues : ι → α) (constants : κ → α) (unaries : ρ → α) (binaries : σ → α)
    (value : α) :
    (t.formula variableValues constants unaries binaries value).Realize v ↔
      t.Evaluates M (v ∘ variableValues) (v ∘ constants) (v ∘ unaries) (v ∘ binaries) (v value) := by
  induction t generalizing α with
  | var i =>
    simp only [formula, Evaluates, Formula.realize_equal, Term.realize_var, Function.comp_apply]
  | const c =>
    simp only [formula, Evaluates, Formula.realize_equal, Term.realize_var, Function.comp_apply]
  | unary u t ih =>
    simp only [formula, Evaluates, realize_exOne M, Formula.realize_inf, ih, realize_valueAt M,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  | binary b t s ihT ihS =>
    simp only [formula, Evaluates, realize_exOne M, Formula.realize_inf, ihT, ihS,
      realize_binaryValueAt M, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

/-- Two algebraic terms agree when their graph evaluations have a common value. -/
def SameValue {ι κ ρ σ : Type*} (M : MembershipModel)
    (variableValues : ι → M.Carrier) (constants : κ → M.Carrier)
    (unaries : ρ → M.Carrier) (binaries : σ → M.Carrier)
    (left right : InternalGraphTerm ι κ ρ σ) : Prop :=
  ∃ value : M.Carrier, left.Evaluates M variableValues constants unaries binaries value ∧
    right.Evaluates M variableValues constants unaries binaries value

/-- Compile a term equation as the existence of a common value. -/
@[no_expose] noncomputable def equationFormula {ι κ ρ σ α : Type*}
    (left right : InternalGraphTerm ι κ ρ σ)
    (variableValues : ι → α) (constants : κ → α) (unaries : ρ → α) (binaries : σ → α) :
    MembershipLanguage.Formula α :=
  exOne fun lift value =>
    left.formula (lift ∘ variableValues) (lift ∘ constants) (lift ∘ unaries) (lift ∘ binaries) value ⊓
      right.formula (lift ∘ variableValues) (lift ∘ constants) (lift ∘ unaries) (lift ∘ binaries) value

theorem equationFormula_realizes {ι κ ρ σ α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (left right : InternalGraphTerm ι κ ρ σ)
    (variableValues : ι → α) (constants : κ → α) (unaries : ρ → α) (binaries : σ → α) :
    (equationFormula left right variableValues constants unaries binaries).Realize v ↔
      SameValue M (v ∘ variableValues) (v ∘ constants) (v ∘ unaries) (v ∘ binaries) left right := by
  simp only [equationFormula, SameValue, realize_exOne M, Formula.realize_inf, formula_realizes,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]

end InternalGraphTerm

end Papers.DixmierSpectra260926319v2.Certificate
