module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeMembershipArithmeticAtoms

/-!
# Compiling number terms to membership formulas

The formula for a function application binds its argument values
inside omega, then reads the corresponding graph. Sum inclusions
preserve all previously named variables under the new binders.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u v w

variable {ρ : Type v} {n : ℕ} {carrier : Set ZFSet.{u}}

/-- A membership formula asserting the value of an arithmetic term. -/
noncomputable def termValueFormula (t : Term ρ n) {α : Type w}
    (params : ArithmeticParameter ρ → α) (vars : Fin n → α) (out : α) : MemFormula α :=
  match t with
  | .var (.inl impossible) => impossible.elim
  | .var (.inr i) => equalAt (vars i) out
  | .func f args =>
      existsNumbers (params .omega)
        (FirstOrder.Language.Formula.iInf (fun i =>
            termValueFormula (args i) (Sum.inl ∘ params) (Sum.inl ∘ vars) (.inr i)) ⊓
          symbolValueFormula f (.inl (params (.symbol f))) Sum.inr (.inl out))

/-- Correctness of the term compiler under the explicit numeral and
graph assignments in the transitive carrier. -/
theorem termValueFormula_realizes (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) {reals : ρ → ℕ → ℕ}
    (graphs : ContainsArithmeticGraphs carrier reals) (t : Term ρ n) :
    let M := setMembershipModel carrier
    let N := standardOmegaOfTransitive carrier hTrans hOmega
    letI : MembershipLanguage.Structure carrier := M.instMembershipLanguageStructure
    ∀ {α : Type w} (v : α → carrier) (params : ArithmeticParameter ρ → α) (vars : Fin n → α)
      (out : α) (xs : Fin n → ℕ) (result : ℕ),
      (∀ p, v (params p) = setArithmeticParameters hTrans hOmega graphs p) →
      (∀ i, v (vars i) = N.numeral (xs i)) →
      v out = N.numeral result →
      ((termValueFormula t params vars out).Realize v ↔ eval reals t xs = result) := by
  dsimp only
  let M := setMembershipModel carrier
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  letI : MembershipLanguage.Structure carrier := M.instMembershipLanguageStructure
  induction t with
  | var x =>
      intro α v params vars out xs result hParams hVars hOut
      rcases x with impossible | i
      · exact impossible.elim
      · change v (vars i) = v out ↔ _
        rw [hVars i, hOut]
        exact N.numeral_injective.eq_iff
  | @func arity f args ih =>
      intro α v params vars out xs result hParams hVars hOut
      let assignment (ys : Fin arity → ℕ) : (α ⊕ Fin arity) → carrier :=
        Sum.elim v (N.numeral ∘ ys)
      have hTerm (ys : Fin arity → ℕ) (i : Fin arity) :
          (termValueFormula (args i) (Sum.inl ∘ params) (Sum.inl ∘ vars) (.inr i)).Realize
              (assignment ys) ↔ eval reals (args i) xs = ys i :=
        ih i (assignment ys) (Sum.inl ∘ params) (Sum.inl ∘ vars) (.inr i) xs (ys i)
          (fun p => hParams p) (fun j => hVars j) rfl
      have hSymbol (ys : Fin arity → ℕ) :
          (symbolValueFormula f (.inl (params (.symbol f))) Sum.inr (.inl out)).Realize
              (assignment ys) ↔ (natStructure reals).funMap f ys = result :=
        symbolValueFormula_realizes hTrans hOmega graphs f (assignment ys)
          (.inl (params (.symbol f))) Sum.inr (.inl out) ys result
          (hParams (.symbol f)) (fun _ => rfl) hOut
      have hAll (ys : Fin arity → ℕ) :
          (FirstOrder.Language.Formula.iInf (fun i =>
            termValueFormula (args i) (Sum.inl ∘ params) (Sum.inl ∘ vars) (.inr i))).Realize
              (assignment ys) ↔ ∀ i, eval reals (args i) xs = ys i :=
        (finiteConjunction_realizes M _ _).trans (forall_congr' (hTerm ys))
      rw [termValueFormula]
      refine (existsNumbers_realizes N v (hParams .omega) _).trans ?_
      change (∃ ys : Fin arity → ℕ,
        (FirstOrder.Language.Formula.iInf (fun i =>
            termValueFormula (args i) (Sum.inl ∘ params) (Sum.inl ∘ vars) (.inr i)) ⊓
          symbolValueFormula f (.inl (params (.symbol f))) Sum.inr (.inl out)).Realize (assignment ys)) ↔ _
      simp only [FirstOrder.Language.Formula.realize_inf, hAll, hSymbol]
      constructor
      · rintro ⟨ys, hArgs, hGraph⟩
        change (natStructure reals).funMap f (fun i => eval reals (args i) xs) = result
        rw [funext hArgs]
        exact hGraph
      · intro h
        exact ⟨fun i => eval reals (args i) xs, fun _ => rfl, h⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
