module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeMembershipArithmeticFormula
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeQuotientProjective
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTransitiveReals

/-!
# The internal acceptance formula for one quotient proposal

The four presentation codes and three unpacked witness codes are fixed
free graph parameters. The counterexample real is a bound set variable
whose graph must be an internal function from omega to omega.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open FirstOrder
open Papers.DixmierSpectra260926319v2.ModelTheory

universe u
variable {carrier : Set ZFSet.{u}}

/-- The counterexample graph becomes the next bound real variable. All
other parameters of the number matrix retain their interpretation. -/
def bindQuotientCounterexample :
    ArithmeticParameter (QuotientReal ⊕ Unit) → ArithmeticParameter QuotientReal ⊕ Fin 1
  | .omega => .inl .omega
  | .symbol (.numeral k) => .inl (.symbol (.numeral k))
  | .symbol (.unary f hf) => .inl (.symbol (.unary f hf))
  | .symbol (.binary f hf) => .inl (.symbol (.binary f hf))
  | .symbol (.read (.inl r)) => .inl (.symbol (.read r))
  | .symbol (.read (.inr _)) => .inr 0

/-- Every counterexample real of the model satisfies the number matrix. -/
noncomputable def internalQuotientAcceptanceFormula : MemFormula (ArithmeticParameter QuotientReal) :=
  forallBaireGraph .omega (membershipQuotientWitnessFormula.relabel bindQuotientCounterexample)

private theorem containsCounterexampleGraphs {codes : QuotientReal → ℕ → ℕ}
    (graphs : ContainsArithmeticGraphs carrier codes) (counterexample : ContainedBaire carrier) :
    ContainsArithmeticGraphs carrier (Sum.elim codes (fun _ : Unit => counterexample.val)) where
  real_mem
    | .inl r => graphs.real_mem r
    | .inr _ => counterexample.property
  unary_mem := graphs.unary_mem
  binary_mem := graphs.binary_mem

private theorem bindQuotientCounterexample_parameters (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) {codes : QuotientReal → ℕ → ℕ}
    (graphs : ContainsArithmeticGraphs carrier codes) (b : ContainedBaire carrier) :
    Sum.elim (setArithmeticParameters hTrans hOmega graphs)
        (fun _ : Fin 1 => (⟨unarySetGraph b.val, b.property⟩ : carrier)) ∘
        bindQuotientCounterexample =
      setArithmeticParameters hTrans hOmega (containsCounterexampleGraphs graphs b) := by
  funext param
  cases param with
  | omega => rfl
  | symbol f =>
      cases f with
      | numeral => rfl
      | unary => rfl
      | binary => rfl
      | read r => cases r <;> rfl

theorem internalQuotientAcceptanceFormula_realizes (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (codes : QuotientReal → ℕ → ℕ)
    (graphs : ContainsArithmeticGraphs carrier codes) :
    letI : MembershipLanguage.Structure carrier :=
      (setMembershipModel carrier).instMembershipLanguageStructure
    internalQuotientAcceptanceFormula.Realize (setArithmeticParameters hTrans hOmega graphs) ↔
      ∀ b : ContainedBaire carrier,
        Holds (Sum.elim codes (fun _ : Unit => b.val)) packedQuotientWitnessFormula Fin.elim0 := by
  let _ : MembershipLanguage.Structure carrier :=
    (setMembershipModel carrier).instMembershipLanguageStructure
  rw [internalQuotientAcceptanceFormula]
  refine (forallBaireGraph_realizes hTrans hOmega (setArithmeticParameters hTrans hOmega graphs)
    (omega := .omega) rfl _).trans ?_
  refine forall_congr' fun b => ?_
  refine (Language.Formula.realize_relabel).trans ?_
  rw [bindQuotientCounterexample_parameters hTrans hOmega graphs b]
  exact membershipQuotientWitnessFormula_realizes hTrans hOmega codes b.val
    (containsCounterexampleGraphs graphs b)

/-- The seven fixed reals of a proposal in the arithmetic matrix. -/
def quotientProposalCodes (p : QuotientProposal) : QuotientReal → ℕ → ℕ :=
  quotientCodeParameters (p.1 0) (p.1 1) (p.1 2) (p.1 3)
    (unpackRealTuple p.2 (0 : Fin 3)) (unpackRealTuple p.2 (1 : Fin 3))
    (unpackRealTuple p.2 (2 : Fin 3))

theorem internalQuotientAcceptance_onProposal (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (p : QuotientProposal)
    (graphs : ContainsArithmeticGraphs carrier (quotientProposalCodes p)) :
    letI : MembershipLanguage.Structure carrier :=
      (setMembershipModel carrier).instMembershipLanguageStructure
    internalQuotientAcceptanceFormula.Realize (setArithmeticParameters hTrans hOmega graphs) ↔
      ∀ b : ContainedBaire carrier, (p, b.val) ∈ quotientAcceptanceMatrix := by
  exact internalQuotientAcceptanceFormula_realizes hTrans hOmega (quotientProposalCodes p) graphs

theorem internalQuotientAcceptance_of_ambient (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) {p : QuotientProposal}
    (graphs : ContainsArithmeticGraphs carrier (quotientProposalCodes p))
    (hAccepted : p ∈ acceptedQuotientProposals) :
    letI : MembershipLanguage.Structure carrier :=
      (setMembershipModel carrier).instMembershipLanguageStructure
    internalQuotientAcceptanceFormula.Realize (setArithmeticParameters hTrans hOmega graphs) := by
  exact (internalQuotientAcceptance_onProposal hTrans hOmega p graphs).mpr
    (fun b => hAccepted b.val)

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
