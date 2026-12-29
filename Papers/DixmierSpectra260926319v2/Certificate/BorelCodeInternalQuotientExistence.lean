module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeInternalQuotientAcceptance

/-!
# The internal existence of a coded quotient embedding

The image, forward map, and backward map codes are existentially bound
as three reals of the model. The counterexample real is universally
bound. The four presentation codes and the arithmetic graphs retain
their roles as parameters.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open FirstOrder
open Papers.DixmierSpectra260926319v2.ModelTheory

universe u w
variable {carrier : Set ZFSet.{u}} {α : Type w}

/-- Existential quantification over a finite tuple of functions from
omega to omega, in the literal membership language. -/
noncomputable def existsBaireGraphs {k : ℕ} (omega : α) (body : MemFormula (α ⊕ Fin k)) :
    MemFormula α :=
  Language.Formula.iExs (Fin k)
    (Language.Formula.iInf (fun i : Fin k => omegaFunctionGraphAt (.inl omega) (.inr i)) ⊓ body)

theorem existsBaireGraphs_realizes (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (v : α → carrier) {omega : α}
    (hParam : v omega = (standardOmegaOfTransitive carrier hTrans hOmega).omega)
    {k : ℕ} (body : MemFormula (α ⊕ Fin k)) :
    letI : MembershipLanguage.Structure carrier :=
      (setMembershipModel carrier).instMembershipLanguageStructure
    (existsBaireGraphs omega body).Realize v ↔
      ∃ bs : Fin k → ContainedBaire carrier,
        body.Realize (Sum.elim v (fun i => ⟨unarySetGraph (bs i).val, (bs i).property⟩)) := by
  let M := setMembershipModel carrier
  let _ : MembershipLanguage.Structure carrier := M.instMembershipLanguageStructure
  have hGraph (values : Fin k → carrier) :
      (Language.Formula.iInf (fun i : Fin k => omegaFunctionGraphAt (α := α ⊕ Fin k)
        (.inl omega) (.inr i))).Realize (Sum.elim v values) ↔
        ∀ i, IsOmegaFunctionGraph M (standardOmegaOfTransitive carrier hTrans hOmega).omega
          (values i) := by
    refine (finiteConjunction_realizes M _ _).trans (forall_congr' fun i => ?_)
    refine (omegaFunctionGraphAt_realizes M _ _ _).trans ?_
    rw [Sum.elim_inl, Sum.elim_inr, hParam]
  rw [existsBaireGraphs]
  refine (Language.Formula.realize_iExs).trans ?_
  refine (exists_congr fun values => (Language.Formula.realize_inf).trans
    (and_congr_left' (hGraph values))).trans ?_
  constructor
  · rintro ⟨values, hGraphs, hBody⟩
    have hReal (i : Fin k) : ∃ b : ℕ → ℕ, (values i).val = unarySetGraph b :=
      (isOmegaFunctionGraph_iff hTrans hOmega (values i)).mp (hGraphs i)
    let bs (i : Fin k) : ContainedBaire carrier :=
      ⟨(hReal i).choose, (hReal i).choose_spec ▸ (values i).property⟩
    have hValues : values = fun i => (⟨unarySetGraph (bs i).val, (bs i).property⟩ : carrier) :=
      funext fun i => Subtype.ext (hReal i).choose_spec
    refine ⟨bs, ?_⟩
    rw [← hValues]
    exact hBody
  · rintro ⟨bs, hBody⟩
    let values (i : Fin k) : carrier := ⟨unarySetGraph (bs i).val, (bs i).property⟩
    refine ⟨values, fun i => ?_, hBody⟩
    exact (isOmegaFunctionGraph_iff hTrans hOmega (values i)).mpr ⟨(bs i).val, rfl⟩

/-- Bind the three proof codes, retaining the presentation and numeric
parameters as free variables. -/
def bindQuotientWitness :
    ArithmeticParameter QuotientReal → ArithmeticParameter (Fin 4) ⊕ Fin 3
  | .omega => .inl .omega
  | .symbol (.numeral k) => .inl (.symbol (.numeral k))
  | .symbol (.unary f hf) => .inl (.symbol (.unary f hf))
  | .symbol (.binary f hf) => .inl (.symbol (.binary f hf))
  | .symbol (.read .sourceCarrier) => .inl (.symbol (.read 0))
  | .symbol (.read .targetCarrier) => .inl (.symbol (.read 1))
  | .symbol (.read .sourceRelation) => .inl (.symbol (.read 2))
  | .symbol (.read .targetRelation) => .inl (.symbol (.read 3))
  | .symbol (.read .image) => .inr 0
  | .symbol (.read .forward) => .inr 1
  | .symbol (.read .backward) => .inr 2

/-- The two real quantifier blocks of the coded embedding problem,
represented by one membership formula. -/
noncomputable def internalQuotientWitnessExistenceFormula : MemFormula (ArithmeticParameter (Fin 4)) :=
  existsBaireGraphs .omega (internalQuotientAcceptanceFormula.relabel bindQuotientWitness)

/-- The inputs to the arithmetic matrix, with the witness tuple kept separate. -/
def combineQuotientCodes (presentation : PresentationReals) (witness : Fin 3 → ℕ → ℕ) :
    QuotientReal → ℕ → ℕ :=
  quotientCodeParameters (presentation 0) (presentation 1) (presentation 2) (presentation 3)
    (witness 0) (witness 1) (witness 2)

private theorem containsWitnessGraphs {presentation : PresentationReals}
    (graphs : ContainsArithmeticGraphs carrier presentation) (witness : Fin 3 → ContainedBaire carrier) :
    ContainsArithmeticGraphs carrier (combineQuotientCodes presentation (fun i => (witness i).val)) where
  real_mem
    | .sourceCarrier => graphs.real_mem 0
    | .targetCarrier => graphs.real_mem 1
    | .sourceRelation => graphs.real_mem 2
    | .targetRelation => graphs.real_mem 3
    | .image => (witness 0).property
    | .forward => (witness 1).property
    | .backward => (witness 2).property
  unary_mem := graphs.unary_mem
  binary_mem := graphs.binary_mem

private theorem bindQuotientWitness_parameters (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) {presentation : PresentationReals}
    (graphs : ContainsArithmeticGraphs carrier presentation) (witness : Fin 3 → ContainedBaire carrier) :
    Sum.elim (setArithmeticParameters hTrans hOmega graphs)
      (fun i => (⟨unarySetGraph (witness i).val, (witness i).property⟩ : carrier)) ∘ bindQuotientWitness =
      setArithmeticParameters hTrans hOmega (containsWitnessGraphs graphs witness) := by
  funext param
  cases param with
  | omega => rfl
  | symbol f =>
      cases f with
      | numeral => rfl
      | unary => rfl
      | binary => rfl
      | read r => cases r <;> rfl

theorem internalQuotientWitnessExistenceFormula_realizes (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (presentation : PresentationReals)
    (graphs : ContainsArithmeticGraphs carrier presentation) :
    letI : MembershipLanguage.Structure carrier :=
      (setMembershipModel carrier).instMembershipLanguageStructure
    internalQuotientWitnessExistenceFormula.Realize (setArithmeticParameters hTrans hOmega graphs) ↔
      ∃ witness : Fin 3 → ContainedBaire carrier, ∀ b : ContainedBaire carrier,
        Holds (Sum.elim (combineQuotientCodes presentation (fun i => (witness i).val))
          (fun _ : Unit => b.val)) packedQuotientWitnessFormula Fin.elim0 := by
  let _ : MembershipLanguage.Structure carrier :=
    (setMembershipModel carrier).instMembershipLanguageStructure
  rw [internalQuotientWitnessExistenceFormula]
  refine (existsBaireGraphs_realizes hTrans hOmega (setArithmeticParameters hTrans hOmega graphs)
    (omega := .omega) rfl _).trans ?_
  refine exists_congr fun witness => ?_
  refine (Language.Formula.realize_relabel).trans ?_
  rw [bindQuotientWitness_parameters hTrans hOmega graphs witness]
  exact internalQuotientAcceptanceFormula_realizes hTrans hOmega
    (combineQuotientCodes presentation (fun i => (witness i).val)) (containsWitnessGraphs graphs witness)

/-- On the actual presentation, the two literal real quantifiers recover
the same packed matrix, restricted to the reals of the carrier. -/
theorem internalQuotientWitnessExistence_onPresentation (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (presentation : PresentationReals)
    (graphs : ContainsArithmeticGraphs carrier presentation) :
    letI : MembershipLanguage.Structure carrier :=
      (setMembershipModel carrier).instMembershipLanguageStructure
    internalQuotientWitnessExistenceFormula.Realize (setArithmeticParameters hTrans hOmega graphs) ↔
      ∃ witness : Fin 3 → ContainedBaire carrier, ∀ b : ContainedBaire carrier,
        ((presentation, packRealTuple (fun i => (witness i).val)), b.val) ∈ quotientAcceptanceMatrix := by
  let _ : MembershipLanguage.Structure carrier :=
    (setMembershipModel carrier).instMembershipLanguageStructure
  refine
    (internalQuotientWitnessExistenceFormula_realizes hTrans hOmega presentation graphs).trans ?_
  simp only [quotientAcceptanceMatrix, Set.mem_ofPred_eq, quotientMatrixParameters,
    combineQuotientCodes, unpackRealTuple_packRealTuple]

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
