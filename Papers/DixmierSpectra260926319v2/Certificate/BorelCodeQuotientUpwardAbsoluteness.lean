module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeInternalQuotientExistence
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedSetTheoryResults

/-!
# Pointwise upward transfer of a coded quotient witness

After fixing the inner witness, its presentation and witness reals
are the parameters of a single universally quantified counterexample
test. The upward absolute direction preserves those same reals.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u v
variable {carrier : Set ZFSet.{u}}

private theorem quotientReal_finite : Finite QuotientReal := by
  let roles : Fin 7 → QuotientReal :=
    ![.sourceCarrier, .targetCarrier, .sourceRelation, .targetRelation, .image, .forward, .backward]
  apply Finite.of_surjective roles
  intro r
  cases r with
  | sourceCarrier => exact ⟨0, rfl⟩
  | targetCarrier => exact ⟨1, rfl⟩
  | sourceRelation => exact ⟨2, rfl⟩
  | targetRelation => exact ⟨3, rfl⟩
  | image => exact ⟨4, rfl⟩
  | forward => exact ⟨5, rfl⟩
  | backward => exact ⟨6, rfl⟩

/-- A fixed proposal accepted in the transitive model passes the same
matrix for every ambient counterexample real. -/
theorem mem_acceptedQuotientProposals_of_internal (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier)
    (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    (p : QuotientProposal) (graphs : ContainsArithmeticGraphs carrier (quotientProposalCodes p))
    (hInternal : letI := (setMembershipModel carrier).instMembershipLanguageStructure
      internalQuotientAcceptanceFormula.Realize (setArithmeticParameters hTrans hOmega graphs)) :
    p ∈ acceptedQuotientProposals := by
  letI : Finite QuotientReal := quotientReal_finite
  have hMatrix := (internalQuotientAcceptanceFormula_realizes hTrans hOmega
      (quotientProposalCodes p) graphs).mp hInternal
  exact kanamori_theorem_13_15_upward_pi11 hTrans hOmega hZFC
    packedQuotientWitnessFormula (quotientProposalCodes p) graphs.real_mem hMatrix

/-- The existential real block in the inner model produces an ambient
witness with exactly the same three presentation-relative code values. -/
theorem internalQuotientWitness_upward_same_codes (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier)
    (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    (presentation : PresentationReals) (graphs : ContainsArithmeticGraphs carrier presentation)
    (hInternal : letI := (setMembershipModel carrier).instMembershipLanguageStructure
      internalQuotientWitnessExistenceFormula.Realize (setArithmeticParameters hTrans hOmega graphs)) :
    ∃ witness : Fin 3 → ContainedBaire carrier,
      (presentation, packRealTuple (fun i => (witness i).val)) ∈ acceptedQuotientProposals := by
  letI : Finite QuotientReal := quotientReal_finite
  obtain ⟨witness, hMatrix⟩ :=
    (internalQuotientWitnessExistenceFormula_realizes hTrans hOmega presentation graphs).mp hInternal
  let slots : Fin 3 → ℕ → ℕ := fun i => (witness i).val
  have hParameters (r : QuotientReal) :
      unarySetGraph (combineQuotientCodes presentation slots r) ∈ carrier := by
    cases r with
    | sourceCarrier => exact graphs.real_mem 0
    | targetCarrier => exact graphs.real_mem 1
    | sourceRelation => exact graphs.real_mem 2
    | targetRelation => exact graphs.real_mem 3
    | image => exact (witness 0).property
    | forward => exact (witness 1).property
    | backward => exact (witness 2).property
  have hAmbient := kanamori_theorem_13_15_upward_pi11 hTrans hOmega hZFC
    packedQuotientWitnessFormula (combineQuotientCodes presentation slots) hParameters hMatrix
  refine ⟨witness, ?_⟩
  change ∀ b : ℕ → ℕ,
    Holds (quotientMatrixParameters ((presentation, packRealTuple slots), b))
      packedQuotientWitnessFormula Fin.elim0
  intro b
  simpa only [quotientMatrixParameters, unpackRealTuple_packRealTuple, combineQuotientCodes]
    using hAmbient b

/-- Upward transfer for the witness-set predicate at a fixed presentation. -/
theorem mem_quotientWitnessPresentationSet_of_internal (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier)
    (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    (presentation : PresentationReals) (graphs : ContainsArithmeticGraphs carrier presentation)
    (hInternal : letI := (setMembershipModel carrier).instMembershipLanguageStructure
      internalQuotientWitnessExistenceFormula.Realize (setArithmeticParameters hTrans hOmega graphs)) :
    presentation ∈ quotientWitnessPresentationSet := by
  obtain ⟨witness, hAccepted⟩ :=
    internalQuotientWitness_upward_same_codes hTrans hOmega hZFC presentation graphs hInternal
  exact ⟨(presentation, packRealTuple (fun i => (witness i).val)), hAccepted, rfl⟩

theorem ContainsArithmeticGraphs.mono {outer : Set ZFSet.{u}} {ρ : Type v}
    {reals : ρ → ℕ → ℕ} (graphs : ContainsArithmeticGraphs carrier reals)
    (hSubset : carrier ⊆ outer) : ContainsArithmeticGraphs outer reals where
  real_mem r := hSubset (graphs.real_mem r)
  unary_mem f hf := hSubset (graphs.unary_mem f hf)
  binary_mem f hf := hSubset (graphs.binary_mem f hf)

/-- The same witness also realizes the literal formula in any larger
transitive carrier. -/
theorem internalQuotientWitnessExistence_of_subset {outer : Set ZFSet.{u}}
    (hSubset : carrier ⊆ outer) (hTrans : IsTransitiveCarrier carrier)
    (hOuter : IsTransitiveCarrier outer) (hOmega : ZFSet.omega.{u} ∈ carrier)
    (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    (presentation : PresentationReals) (graphs : ContainsArithmeticGraphs carrier presentation)
    (hInternal : letI := (setMembershipModel carrier).instMembershipLanguageStructure
      internalQuotientWitnessExistenceFormula.Realize (setArithmeticParameters hTrans hOmega graphs)) :
    letI := (setMembershipModel outer).instMembershipLanguageStructure
    internalQuotientWitnessExistenceFormula.Realize
      (setArithmeticParameters hOuter (hSubset hOmega) (graphs.mono hSubset)) := by
  obtain ⟨witness, hAccepted⟩ :=
    internalQuotientWitness_upward_same_codes hTrans hOmega hZFC presentation graphs hInternal
  exact (internalQuotientWitnessExistence_onPresentation hOuter (hSubset hOmega)
    presentation (graphs.mono hSubset)).mpr
      ⟨fun i => ⟨(witness i).val, hSubset (witness i).property⟩, fun b => hAccepted b.val⟩

/-- The transferred codes give the actual coded embedding between the
two represented quotient presentations. -/
theorem codedQuotientEmbeddingWitness_of_internal
    {X Y : Set (ℕ → ℕ)} [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (presentation : PresentationReals)
    (hX : Represents baireGenerator (presentation 0) X)
    (hY : Represents baireGenerator (presentation 1) Y)
    (hE : Represents (baireCarrierPairGenerator X X) (presentation 2) {p | P.relation.r p.1 p.2})
    (hR : Represents (baireCarrierPairGenerator Y Y) (presentation 3) {p | R.relation.r p.1 p.2})
    (hTrans : IsTransitiveCarrier carrier) (hOmega : ZFSet.omega.{u} ∈ carrier)
    (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    (graphs : ContainsArithmeticGraphs carrier presentation)
    (hInternal : letI := (setMembershipModel carrier).instMembershipLanguageStructure
      internalQuotientWitnessExistenceFormula.Realize (setArithmeticParameters hTrans hOmega graphs)) :
    Nonempty (CodedQuotientEmbeddingWitness P R (baireCarrierGenerator X) (baireCarrierGenerator Y)) :=
  (mem_quotientWitnessPresentationSet_iff P R presentation hX hY hE hR).mp
    (mem_quotientWitnessPresentationSet_of_internal hTrans hOmega hZFC presentation graphs hInternal)

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
