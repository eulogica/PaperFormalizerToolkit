module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalCHSyntax

/-!
# Quotient Borel isomorphisms in the membership language

A graph between the two quotient sets must be a bijection. Pullback along
that graph must carry the second measurable family onto the first. For
internal quotient Borel structures, this expresses measurability of the
bijection and its inverse directly on the quotient sets.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

/-- The model's set `u` is the pullback of `v` along `g`, restricted to `q`. -/
def IsInternalPullback (M : MembershipModel) (q g v u : M.Carrier) : Prop :=
  ∀ x : M.Carrier, M.mem x u ↔
    M.mem x q ∧ ∃ y : M.Carrier, M.mem y v ∧ InternalFunctionValue M g x y

/-- The model has a bijection graph between the two quotient sets whose
pullback carries the second measurable family onto the first. -/
def HasInternalQuotientBorelIso (M : MembershipModel)
    (q₀ σ₀ q₁ σ₁ : M.Carrier) : Prop :=
  ∃ g : M.Carrier, IsInternalBijection M q₀ q₁ g ∧
    (∀ v : M.Carrier, M.mem v σ₁ → ∃ u : M.Carrier,
      M.mem u σ₀ ∧ IsInternalPullback M q₀ g v u) ∧
    (∀ u : M.Carrier, M.mem u σ₀ → ∃ v : M.Carrier,
      M.mem v σ₁ ∧ IsInternalPullback M q₀ g v u)

/-- The pullback relation is definable uniformly in every membership model. -/
@[no_expose] noncomputable def internalPullbackFormula {α : Type*}
    (q g v u : α) : MembershipLanguage.Formula α :=
  allOne fun i x => (memAt x (i u)).iff
    (memAt x (i q) ⊓ exOne fun j y =>
      memAt y (j (i v)) ⊓ valueAt (j (i g)) (j x) y)

theorem internalPullbackFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (q g v u : α) :
    (internalPullbackFormula q g v u).Realize valuation ↔
      IsInternalPullback M (valuation q) (valuation g) (valuation v) (valuation u) := by
  simp only [internalPullbackFormula, realize_allOne M, Formula.realize_iff,
    Formula.realize_inf, realize_memAt M, realize_exOne M, realize_valueAt M,
    Sum.elim_inl, Sum.elim_inr, IsInternalPullback]

/-- The condition for an isomorphism of two internally represented quotient
Borel spaces. The four variables supply their carriers and measurable families. -/
@[no_expose] noncomputable def internalQuotientBorelIsoFormula {α : Type*}
    (q₀ σ₀ q₁ σ₁ : α) : MembershipLanguage.Formula α :=
  exOne fun i g => bijectionAt (i q₀) (i q₁) g ⊓
    ((allOne fun j v => (memAt v (j (i σ₁))).imp
      (exOne fun k u => memAt u (k (j (i σ₀))) ⊓
        internalPullbackFormula (k (j (i q₀))) (k (j g)) (k v) u)) ⊓
    (allOne fun j u => (memAt u (j (i σ₀))).imp
      (exOne fun k v => memAt v (k (j (i σ₁))) ⊓
        internalPullbackFormula (k (j (i q₀))) (k (j g)) v (k u))))

/-- Every membership model interprets the formula using its own graphs and
sets. The presentation of a specific quotient and its Borel sets is a separate
input. -/
theorem internalQuotientBorelIsoFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (q₀ σ₀ q₁ σ₁ : α) :
    (internalQuotientBorelIsoFormula q₀ σ₀ q₁ σ₁).Realize valuation ↔
      HasInternalQuotientBorelIso M (valuation q₀) (valuation σ₀)
        (valuation q₁) (valuation σ₁) := by
  simp only [internalQuotientBorelIsoFormula, realize_exOne M, Formula.realize_inf,
    realize_bijectionAt M, realize_allOne M, Formula.realize_imp, realize_memAt M,
    internalPullbackFormula_realizes M, Sum.elim_inl, Sum.elim_inr, HasInternalQuotientBorelIso]

end Papers.DixmierSpectra260926319v2.Certificate
