module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeMembershipArithmeticTerms

/-!
# The arithmetic witness matrix in the membership language

Comparisons bind the values of their two arithmetic terms and compare
those finite ordinals. Each number quantifier is relativized to omega.
Only the designated set parameters remain free in the resulting matrix.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u v w

variable {ρ : Type v} {n : ℕ} {carrier : Set ZFSet.{u}} {α : Type w}

noncomputable def numberComparisonFormula (strict : Bool) (t s : Term ρ n)
    (params : ArithmeticParameter ρ → α) (vars : Fin n → α) : MemFormula α :=
  existsNumbers (params .omega)
    (termValueFormula t (Sum.inl ∘ params) (Sum.inl ∘ vars) (.inr (0 : Fin 2)) ⊓
      (termValueFormula s (Sum.inl ∘ params) (Sum.inl ∘ vars) (.inr (1 : Fin 2)) ⊓
        (if strict then memAt (.inr 0) (.inr 1) else equalAt (.inr 0) (.inr 1))))

theorem numberComparisonFormula_realizes (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) {reals : ρ → ℕ → ℕ}
    (graphs : ContainsArithmeticGraphs carrier reals) (strict : Bool) (t s : Term ρ n)
    (v : α → carrier) (params : ArithmeticParameter ρ → α) (vars : Fin n → α) (xs : Fin n → ℕ)
    (hParams : ∀ p, v (params p) = setArithmeticParameters hTrans hOmega graphs p)
    (hVars : ∀ i, v (vars i) = (standardOmegaOfTransitive carrier hTrans hOmega).numeral (xs i)) :
    letI : MembershipLanguage.Structure carrier :=
      (setMembershipModel carrier).instMembershipLanguageStructure
    (numberComparisonFormula strict t s params vars).Realize v ↔
      if strict then eval reals t xs < eval reals s xs else eval reals t xs = eval reals s xs := by
  let M := setMembershipModel carrier
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  let _ : MembershipLanguage.Structure carrier := M.instMembershipLanguageStructure
  let assignment (ys : Fin 2 → ℕ) : (α ⊕ Fin 2) → carrier := Sum.elim v (N.numeral ∘ ys)
  have hTerm (q : Term ρ n) (ys : Fin 2 → ℕ) (i : Fin 2) :
      (termValueFormula q (Sum.inl ∘ params) (Sum.inl ∘ vars) (.inr i)).Realize (assignment ys) ↔
        eval reals q xs = ys i :=
    termValueFormula_realizes hTrans hOmega graphs q (assignment ys) (Sum.inl ∘ params)
      (Sum.inl ∘ vars) (.inr i) xs (ys i) (fun p => hParams p) (fun j => hVars j) rfl
  have hCompare (ys : Fin 2 → ℕ) :
      (if strict then memAt (.inr 0) (.inr 1) else equalAt (.inr 0) (.inr 1)).Realize
          (assignment ys) ↔ if strict then ys 0 < ys 1 else ys 0 = ys 1 := by
    cases strict with
    | false =>
        change N.numeral (ys 0) = N.numeral (ys 1) ↔ ys 0 = ys 1
        exact N.numeral_injective.eq_iff
    | true =>
        change (memAt (.inr 0) (.inr 1)).Realize (assignment ys) ↔ ys 0 < ys 1
        exact (memAt_realizes M (assignment ys) (.inr 0) (.inr 1)).trans
          (N.numeral_mem_iff (ys 0) (ys 1))
  rw [numberComparisonFormula]
  refine (existsNumbers_realizes N v (hParams .omega) _).trans ?_
  change (∃ ys : Fin 2 → ℕ,
    (termValueFormula t (Sum.inl ∘ params) (Sum.inl ∘ vars) (.inr 0) ⊓
      (termValueFormula s (Sum.inl ∘ params) (Sum.inl ∘ vars) (.inr 1) ⊓
        (if strict then memAt (.inr 0) (.inr 1) else equalAt (.inr 0) (.inr 1)))).Realize
      (assignment ys)) ↔ _
  simp only [FirstOrder.Language.Formula.realize_inf, hTerm, hCompare]
  constructor
  · rintro ⟨ys, ht, hs, hc⟩
    rwa [← ht, ← hs] at hc
  · intro h
    exact ⟨![eval reals t xs, eval reals s xs], rfl, rfl, h⟩

/-- Translate the expanded number formula into pure membership syntax. -/
noncomputable def membershipArithmeticFormula {n : ℕ} (φ : Formula ρ n) {α : Type w}
    (params : ArithmeticParameter ρ → α) (vars : Fin n → α) : MemFormula α :=
  match φ with
  | .falsum => ⊥
  | .equal t s => numberComparisonFormula false t s params vars
  | .rel .less args => numberComparisonFormula true (args 0) (args 1) params vars
  | .imp p q => (membershipArithmeticFormula p params vars).imp
      (membershipArithmeticFormula q params vars)
  | .all p => forallNumber (params .omega)
      (membershipArithmeticFormula p (Sum.inl ∘ params) (Fin.snoc (Sum.inl ∘ vars) (.inr 0)))

/-- Realization of the membership translation agrees with the original
number formula under its displayed set assignments. -/
theorem membershipArithmeticFormula_realizes (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) {reals : ρ → ℕ → ℕ}
    (graphs : ContainsArithmeticGraphs carrier reals) (φ : Formula ρ n) :
    let N := standardOmegaOfTransitive carrier hTrans hOmega
    letI : MembershipLanguage.Structure carrier :=
      (setMembershipModel carrier).instMembershipLanguageStructure
    ∀ {α : Type w} (v : α → carrier) (params : ArithmeticParameter ρ → α) (vars : Fin n → α)
      (xs : Fin n → ℕ),
      (∀ p, v (params p) = setArithmeticParameters hTrans hOmega graphs p) →
      (∀ i, v (vars i) = N.numeral (xs i)) →
      ((membershipArithmeticFormula φ params vars).Realize v ↔ Holds reals φ xs) := by
  dsimp only
  let M := setMembershipModel carrier
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  let _ : MembershipLanguage.Structure carrier := M.instMembershipLanguageStructure
  induction φ with
  | falsum =>
      intro α v params vars xs hParams hVars
      exact Iff.rfl
  | equal t s =>
      intro α v params vars xs hParams hVars
      exact numberComparisonFormula_realizes hTrans hOmega graphs false t s v params vars xs hParams hVars
  | rel symbol args =>
      intro α v params vars xs hParams hVars
      cases symbol
      exact numberComparisonFormula_realizes hTrans hOmega graphs true (args 0) (args 1)
        v params vars xs hParams hVars
  | imp p q ihp ihq =>
      intro α v params vars xs hParams hVars
      rw [membershipArithmeticFormula, holds_imp]
      refine FirstOrder.Language.Formula.realize_imp.trans ?_
      exact imp_congr (ihp v params vars xs hParams hVars) (ihq v params vars xs hParams hVars)
  | all p ih =>
      intro α v params vars xs hParams hVars
      rw [membershipArithmeticFormula, holds_all]
      refine (forallNumber_realizes N v (hParams .omega) _).trans ?_
      apply forall_congr'
      intro k
      apply ih (Sum.elim v (fun _ : Fin 1 => N.numeral k)) (Sum.inl ∘ params)
        (Fin.snoc (Sum.inl ∘ vars) (.inr 0)) (Fin.snoc xs k)
      · intro param
        exact hParams param
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.snoc_last]
          rfl
        · simp only [Fin.snoc_castSucc, Function.comp_apply]
          exact hVars i

/-- The actual packed quotient-witness number matrix expressed in the
membership language with omega, numerals, and graph parameters. -/
noncomputable def membershipQuotientWitnessFormula :
    MemFormula (ArithmeticParameter (QuotientReal ⊕ Unit)) :=
  membershipArithmeticFormula packedQuotientWitnessFormula id Fin.elim0

theorem membershipQuotientWitnessFormula_realizes (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (codes : QuotientReal → ℕ → ℕ) (counterexample : ℕ → ℕ)
    (graphs : ContainsArithmeticGraphs carrier (Sum.elim codes (fun _ : Unit => counterexample))) :
    letI : MembershipLanguage.Structure carrier :=
      (setMembershipModel carrier).instMembershipLanguageStructure
    membershipQuotientWitnessFormula.Realize (setArithmeticParameters hTrans hOmega graphs) ↔
      Holds (Sum.elim codes (fun _ : Unit => counterexample)) packedQuotientWitnessFormula Fin.elim0 := by
  exact membershipArithmeticFormula_realizes hTrans hOmega graphs packedQuotientWitnessFormula
    (setArithmeticParameters hTrans hOmega graphs) id Fin.elim0 Fin.elim0
    (fun _ => rfl) (fun i => i.elim0)

/-- The parameters that actually occur in the membership matrix. -/
noncomputable def quotientWitnessParameterSupport :
    Finset (ArithmeticParameter (QuotientReal ⊕ Unit)) := by
  classical
  exact membershipQuotientWitnessFormula.freeVarFinset

/-- The same membership matrix indexed by its finite parameter support. -/
noncomputable def finiteMembershipQuotientWitnessFormula :
    MemFormula (↥quotientWitnessParameterSupport) := by
  classical
  exact membershipQuotientWitnessFormula.restrictFreeVar id

theorem finiteMembershipQuotientWitnessFormula_realizes (M : MembershipModel.{u})
    (v : ArithmeticParameter (QuotientReal ⊕ Unit) → M.Carrier) :
    finiteMembershipQuotientWitnessFormula.Realize (v ∘ Subtype.val) ↔
      membershipQuotientWitnessFormula.Realize v := by
  classical
  unfold finiteMembershipQuotientWitnessFormula
  exact FirstOrder.Language.BoundedFormula.realize_restrictFreeVar
    (φ := membershipQuotientWitnessFormula) v (fun _ => rfl)

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
