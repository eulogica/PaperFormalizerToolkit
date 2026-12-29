module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticQuotientWitness
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticMeasurability
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The boldface projective class of the coded witness problem

The arithmetic matrix is Borel in the four presentation codes, the
packed proposed witness, and the packed counterexample. Projecting the
failed matrix gives an analytic set. Its complement gives the coanalytic
set of accepted proposals whose projection is the witness set.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open MeasureTheory Set

local notation "Baire" => (ℕ → ℕ)

/-- The source carrier, target carrier, source relation and target relation codes. -/
abbrev PresentationReals := Fin 4 → Baire

/-- A presentation together with the three proposed codes packed into one real. -/
abbrev QuotientProposal := PresentationReals × Baire

/-- Get the named parameters from the presentation, proposal and counterexample. -/
def quotientMatrixParameters (p : QuotientProposal × Baire) : QuotientReal ⊕ Unit → Baire :=
  Sum.elim (quotientCodeParameters (p.1.1 0) (p.1.1 1) (p.1.1 2) (p.1.1 3)
    (unpackRealTuple p.1.2 (0 : Fin 3)) (unpackRealTuple p.1.2 (1 : Fin 3))
    (unpackRealTuple p.1.2 (2 : Fin 3))) (fun _ => p.2)

theorem measurable_unpackRealTuple {k : ℕ} (slot : Fin k) :
    Measurable (fun witness : Baire => unpackRealTuple witness slot) := by
  apply measurable_pi_lambda
  intro n
  exact measurable_pi_apply (Nat.pair slot.val n)

theorem measurable_quotientMatrixParameters : Measurable quotientMatrixParameters := by
  apply measurable_pi_lambda
  intro symbol
  cases symbol with
  | inl symbol =>
      cases symbol with
      | sourceCarrier =>
          exact (measurable_pi_apply (0 : Fin 4)).comp
            (measurable_fst.comp measurable_fst)
      | targetCarrier =>
          exact (measurable_pi_apply (1 : Fin 4)).comp
            (measurable_fst.comp measurable_fst)
      | sourceRelation =>
          exact (measurable_pi_apply (2 : Fin 4)).comp
            (measurable_fst.comp measurable_fst)
      | targetRelation =>
          exact (measurable_pi_apply (3 : Fin 4)).comp
            (measurable_fst.comp measurable_fst)
      | image =>
          exact (measurable_unpackRealTuple (0 : Fin 3)).comp
            (measurable_snd.comp measurable_fst)
      | forward =>
          exact (measurable_unpackRealTuple (1 : Fin 3)).comp
            (measurable_snd.comp measurable_fst)
      | backward =>
          exact (measurable_unpackRealTuple (2 : Fin 3)).comp
            (measurable_snd.comp measurable_fst)
  | inr counterexample => exact measurable_snd

/-- The matrix holds for this proposed witness and this counterexample input. -/
def quotientAcceptanceMatrix : Set (QuotientProposal × Baire) :=
  {p | Holds (quotientMatrixParameters p) packedQuotientWitnessFormula Fin.elim0}

theorem measurableSet_quotientAcceptanceMatrix : MeasurableSet quotientAcceptanceMatrix :=
  measurable_quotientMatrixParameters
    (measurableSet_arithmeticHolds packedQuotientWitnessFormula Fin.elim0)

/-- Proposals accepted for every real used as a potential counterexample. -/
def acceptedQuotientProposals : Set QuotientProposal :=
  {p | ∀ counterexample : Baire, (p, counterexample) ∈ quotientAcceptanceMatrix}

theorem compl_acceptedQuotientProposals :
    acceptedQuotientProposalsᶜ = Prod.fst '' quotientAcceptanceMatrixᶜ := by
  classical
  ext p
  constructor
  · intro h
    change ¬ ∀ counterexample : Baire, (p, counterexample) ∈ quotientAcceptanceMatrix at h
    obtain ⟨counterexample, hFail⟩ := not_forall.mp h
    exact ⟨(p, counterexample), hFail, rfl⟩
  · rintro ⟨⟨q, counterexample⟩, hFail, hq⟩
    change q = p at hq
    subst q
    intro h
    exact hFail (h counterexample)

theorem analyticSet_compl_acceptedQuotientProposals :
    AnalyticSet acceptedQuotientProposalsᶜ := by
  rw [compl_acceptedQuotientProposals]
  have : PolishSpace (QuotientProposal × Baire) := { }
  have : BorelSpace QuotientProposal := inferInstance
  have : BorelSpace (QuotientProposal × Baire) := inferInstance
  exact measurableSet_quotientAcceptanceMatrix.compl.analyticSet.image_of_continuous continuous_fst

/-- Presentation codes with an accepted proposal. -/
def quotientWitnessPresentationSet : Set PresentationReals :=
  Prod.fst '' acceptedQuotientProposals

/-- The witness set is the projection of a coanalytic set, giving the
boldface `Σ¹₂` upper bound. -/
theorem quotientWitnessPresentationSet_projection_coanalytic :
    ∃ s : Set QuotientProposal, AnalyticSet sᶜ ∧ quotientWitnessPresentationSet = Prod.fst '' s :=
  ⟨acceptedQuotientProposals, analyticSet_compl_acceptedQuotientProposals, rfl⟩

/-- On actual fixed presentation codes, membership in that projection
is exactly existence of the coded quotient witness. -/
theorem mem_quotientWitnessPresentationSet_iff
    {X Y : Set Baire} [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (codes : PresentationReals)
    (hX : Represents baireGenerator (codes 0) X) (hY : Represents baireGenerator (codes 1) Y)
    (hE : Represents (baireCarrierPairGenerator X X) (codes 2) {p | P.relation.r p.1 p.2})
    (hR : Represents (baireCarrierPairGenerator Y Y) (codes 3) {p | R.relation.r p.1 p.2}) :
    codes ∈ quotientWitnessPresentationSet ↔
      Nonempty (CodedQuotientEmbeddingWitness P R (baireCarrierGenerator X) (baireCarrierGenerator Y)) := by
  constructor
  · rintro ⟨⟨fixed, proposal⟩, hProposal, hFixed⟩
    change fixed = codes at hFixed
    subst fixed
    apply (nonempty_codedQuotientWitness_iff_exists_forall_packed P R hX hY hE hR).mpr
    exact ⟨unpackRealTuple proposal (0 : Fin 3), unpackRealTuple proposal (1 : Fin 3),
      unpackRealTuple proposal (2 : Fin 3), fun counterexample => hProposal counterexample⟩
  · intro h
    obtain ⟨image, forward, backward, hFormula⟩ :=
      (nonempty_codedQuotientWitness_iff_exists_forall_packed P R hX hY hE hR).mp h
    let slots : Fin 3 → Baire := Fin.cases image (Fin.cases forward (fun _ : Fin 1 => backward))
    refine ⟨(codes, packRealTuple slots), ?_, rfl⟩
    intro counterexample
    change Holds (quotientMatrixParameters ((codes, packRealTuple slots), counterexample))
      packedQuotientWitnessFormula Fin.elim0
    simp only [quotientMatrixParameters, unpackRealTuple_packRealTuple]
    exact hFormula counterexample

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
