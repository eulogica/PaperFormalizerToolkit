module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue

/-!
# The atomic Boolean step reads only its actual child dependencies

Agreement of predecessor graphs on atomic child nodes preserves the full first-order operation.
In particular, extra earlier rank values can be removed before evaluating the operation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepLocality

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B)

/-- Two input graphs have the same Boolean-value reads on every actual atomic child node. -/
def AtomicInputsAgree (carrier node left right : M.1.Carrier) : Prop :=
  ∀ child, IsAtomicChildDependency M.1 child node → ∀ eqCode memCode,
    IsAtomicValueGraphEntry M.1 carrier left child eqCode memCode ↔
      IsAtomicValueGraphEntry M.1 carrier right child eqCode memCode

/-- Restriction preserves every atomic read whose input node is retained. -/
theorem atomicValueGraphEntry_restrict
    (carrier graph domain restricted node eqCode memCode : M.1.Carrier)
    (hRestricted : IsGraphRestriction M.1 graph domain restricted)
    (hNode : M.1.mem node domain) :
    IsAtomicValueGraphEntry M.1 carrier graph node eqCode memCode ↔
      IsAtomicValueGraphEntry M.1 carrier restricted node eqCode memCode := by
  constructor
  · rintro ⟨heq, hmem, pair, hp, entry, he, hEntryPair⟩
    exact ⟨heq, hmem, pair, hp, entry,
      (hRestricted entry).mpr ⟨he, node, pair, hEntryPair, hNode⟩, hEntryPair⟩
  · rintro ⟨heq, hmem, pair, hp, entry, he, hEntryPair⟩
    exact ⟨heq, hmem, pair, hp, entry, ((hRestricted entry).mp he).1, hEntryPair⟩

private theorem membershipTerm_congr
    (carrier node sigma tau left right infGraph term : M.1.Carrier)
    (hParent : IsKuratowskiPair M.1 sigma tau node)
    (hInputs : AtomicInputsAgree M carrier node left right) :
    IsMembershipTerm M.1 tau sigma carrier left infGraph term ↔
      IsMembershipTerm M.1 tau sigma carrier right infGraph term := by
  constructor
  · rintro ⟨name, coefficient, child, e, m, hName, hp, hRead, hInf⟩
    exact ⟨name, coefficient, child, e, m, hName, hp,
      (hInputs child ⟨sigma, tau, name, coefficient, hParent,
        Or.inr (Or.inr ⟨hName, hp⟩)⟩ e m).mp hRead, hInf⟩
  · rintro ⟨name, coefficient, child, e, m, hName, hp, hRead, hInf⟩
    exact ⟨name, coefficient, child, e, m, hName, hp,
      (hInputs child ⟨sigma, tau, name, coefficient, hParent,
        Or.inr (Or.inr ⟨hName, hp⟩)⟩ e m).mpr hRead, hInf⟩

private theorem inclusionTerm_congr
    (carrier node sigma tau left right complGraph supGraph term : M.1.Carrier)
    (hDependency : ∀ name coefficient child, IsNameEntry M.1 sigma name coefficient →
      IsKuratowskiPair M.1 name tau child → IsAtomicChildDependency M.1 child node)
    (hInputs : AtomicInputsAgree M carrier node left right) :
    IsEqualityImplicationTerm M.1 sigma tau carrier left complGraph supGraph term ↔
      IsEqualityImplicationTerm M.1 sigma tau carrier right complGraph supGraph term := by
  constructor
  · rintro ⟨name, coefficient, e, m, child, complement, hName, hp, hRead, hCompl, hSup⟩
    exact ⟨name, coefficient, e, m, child, complement, hName, hp,
      (hInputs child (hDependency name coefficient child hName hp) e m).mp hRead, hCompl, hSup⟩
  · rintro ⟨name, coefficient, e, m, child, complement, hName, hp, hRead, hCompl, hSup⟩
    exact ⟨name, coefficient, e, m, child, complement, hName, hp,
      (hInputs child (hDependency name coefficient child hName hp) e m).mpr hRead, hCompl, hSup⟩

/-- The semantic witnesses for the atomic step are unchanged by agreement on child reads. -/
theorem atomicStepWitnessData_congr
    (node left right output sigma tau membershipTerms membershipValue leftTerms leftInf
      rightTerms rightInf equalityMeetCode : M.1.Carrier)
    (hInputs : AtomicInputsAgree M A.carrierCode node left right) :
    AtomicStepWitnessData M A node left output sigma tau membershipTerms membershipValue
      leftTerms leftInf rightTerms rightInf equalityMeetCode ↔
    AtomicStepWitnessData M A node right output sigma tau membershipTerms membershipValue
      leftTerms leftInf rightTerms rightInf equalityMeetCode := by
  have transfer (p q : M.1.Carrier) (hPQ : AtomicInputsAgree M A.carrierCode node p q) :
      AtomicStepWitnessData M A node p output sigma tau membershipTerms membershipValue
        leftTerms leftInf rightTerms rightInf equalityMeetCode →
      AtomicStepWitnessData M A node q output sigma tau membershipTerms membershipValue
        leftTerms leftInf rightTerms rightInf equalityMeetCode := by
    rintro ⟨hp, ⟨hMem, hMemBound⟩, ⟨hLeft, hLeftBound⟩, ⟨hRight, hRightBound⟩, hOutput⟩
    refine ⟨hp, ⟨?_, hMemBound⟩, ⟨?_, hLeftBound⟩, ⟨?_, hRightBound⟩, hOutput⟩
    · intro term
      exact (hMem term).trans (and_congr Iff.rfl
        (membershipTerm_congr M A.carrierCode node sigma tau p q A.infGraph term hp hPQ))
    · intro term
      exact (hLeft term).trans (and_congr Iff.rfl
        (inclusionTerm_congr M A.carrierCode node sigma tau p q A.complGraph A.supGraph term
          (fun name coefficient child hn hc ↦
            ⟨sigma, tau, name, coefficient, hp, Or.inl ⟨hn, hc⟩⟩) hPQ))
    · intro term
      exact (hRight term).trans (and_congr Iff.rfl
        (inclusionTerm_congr M A.carrierCode node tau sigma p q A.complGraph A.supGraph term
          (fun name coefficient child hn hc ↦
            ⟨sigma, tau, name, coefficient, hp, Or.inr (Or.inl ⟨hn, hc⟩)⟩) hPQ))
  exact ⟨transfer left right hInputs,
    transfer right left (fun child hc e m ↦ (hInputs child hc e m).symm)⟩

/-- The valid-pair formula has exactly its explicit semantic witness tuples. -/
theorem validPair_iff_witnessData (fallback node previous output : M.1.Carrier) :
    (atomicStepValidPairFormula A.orderFormula).Realize
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback, node, previous, output] ↔
      ∃ sigma tau membershipTerms membershipValue leftTerms leftInf rightTerms rightInf meet,
        AtomicStepWitnessData M A node previous output sigma tau membershipTerms membershipValue
          leftTerms leftInf rightTerms rightInf meet := by
  constructor
  · exact atomicStepValidPairFormula_witness_data M A fallback node previous output
  · rintro ⟨sigma, tau, mt, mv, lt, li, rt, ri, meet, hData⟩
    obtain ⟨candidate, hValid⟩ := atomicStepValidPairFormula_total_at_node M A fallback node previous
      ⟨sigma, tau, hData.1⟩
    obtain ⟨s, t, mt', mv', lt', li', rt', ri', meet', hCandidate⟩ :=
      atomicStepValidPairFormula_witness_data M A fallback node previous candidate hValid
    have hOutput := atomicStepWitnessData_output_unique M A node previous output candidate
      sigma tau mt mv lt li rt ri meet s t mt' mv' lt' li' rt' ri' meet' hData hCandidate
    exact hOutput.symm ▸ hValid

/-- Child-read agreement preserves the valid-pair formula. -/
theorem atomicStepValidPair_congr (fallback node left right output : M.1.Carrier)
    (hInputs : AtomicInputsAgree M A.carrierCode node left right) :
    (atomicStepValidPairFormula A.orderFormula).Realize
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback, node, left, output] ↔
      (atomicStepValidPairFormula A.orderFormula).Realize
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback, node, right, output] := by
  have transfer (p q : M.1.Carrier) (hPQ : AtomicInputsAgree M A.carrierCode node p q) :
      (∃ s t mt mv lt li rt ri meet,
        AtomicStepWitnessData M A node p output s t mt mv lt li rt ri meet) →
      ∃ s t mt mv lt li rt ri meet,
        AtomicStepWitnessData M A node q output s t mt mv lt li rt ri meet := by
    rintro ⟨s, t, mt, mv, lt, li, rt, ri, meet, hData⟩
    exact ⟨s, t, mt, mv, lt, li, rt, ri, meet,
      (atomicStepWitnessData_congr M A node p q output s t mt mv lt li rt ri meet hPQ).mp hData⟩
  exact (validPair_iff_witnessData M A fallback node left output).trans
    ((Iff.intro (transfer left right hInputs)
      (transfer right left (fun child hc e m ↦ (hInputs child hc e m).symm))).trans
      (validPair_iff_witnessData M A fallback node right output).symm)

/-- The full bounded operation reads no graph values outside its child dependencies. -/
theorem atomicStepOperation_congr (fallback node left right output : M.1.Carrier)
    (hInputs : AtomicInputsAgree M A.carrierCode node left right) :
    OperationFormulaRealizes M.1
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback]
        (atomicBooleanStepOperationFormula A.orderFormula) node left output ↔
      OperationFormulaRealizes M.1
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback]
        (atomicBooleanStepOperationFormula A.orderFormula) node right output := by
  let xs (p out : M.1.Carrier) : StepFree → M.1.Carrier :=
    ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback, node, p, out]
  have default_output (p out : M.1.Carrier)
      (hDefault : atomicStepDefaultFormula.Realize (xs p out)) : out = fallback := by
    have hCoordinate := (atomicStepDefaultFormula_realizes M.1 (xs p out)).mp hDefault |>.2
    have hlast : (7 : Fin 8) = Fin.last 7 := by
      apply Fin.ext
      rfl
    have hfour : (4 : Fin 8) = Fin.castSucc (4 : Fin 7) := by
      apply Fin.ext
      rfl
    rw [hlast, hfour] at hCoordinate
    simpa [xs] using hCoordinate
  have hTotal := atomicBooleanStepOperationFormula_totalFunctional_for_A M A fallback
  constructor
  · intro hLeft
    obtain ⟨candidate, hRight⟩ := hTotal.1 node right
    have hLeftFormula :=
      (atomicBooleanStepOperationFormula_realizes_iff M A fallback node left output).mp hLeft
    have hRightFormula :=
      (atomicBooleanStepOperationFormula_realizes_iff M A fallback node right candidate).mp hRight
    rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula (xs left output)
        hLeftFormula with hValidLeft | hDefaultLeft
    · have hValidRight :=
        (atomicStepValidPair_congr M A fallback node left right output hInputs).mp hValidLeft
      rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula (xs right candidate)
          hRightFormula with hValidCandidate | hDefaultCandidate
      · obtain ⟨s₁, t₁, mt₁, mv₁, lt₁, li₁, rt₁, ri₁, meet₁, hData₁⟩ :=
          atomicStepValidPairFormula_witness_data M A fallback node right output hValidRight
        obtain ⟨s₂, t₂, mt₂, mv₂, lt₂, li₂, rt₂, ri₂, meet₂, hData₂⟩ :=
          atomicStepValidPairFormula_witness_data M A fallback node right candidate hValidCandidate
        have hOutput := atomicStepWitnessData_output_unique M A node right output candidate
          s₁ t₁ mt₁ mv₁ lt₁ li₁ rt₁ ri₁ meet₁ s₂ t₂ mt₂ mv₂ lt₂ li₂ rt₂ ri₂ meet₂
          hData₁ hData₂
        exact hOutput.symm ▸ hRight
      · exact False.elim (atomicStepValidDefault_noOverlap M A fallback node right output
          candidate hValidRight hDefaultCandidate)
    · have hOutput := default_output left output hDefaultLeft
      rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula (xs right candidate)
          hRightFormula with hValidCandidate | hDefaultCandidate
      · have hValidLeft :=
          (atomicStepValidPair_congr M A fallback node right left candidate
            (fun child hChild e m ↦ (hInputs child hChild e m).symm)).mp hValidCandidate
        exact False.elim (atomicStepValidDefault_noOverlap M A fallback node left candidate output
          hValidLeft hDefaultLeft)
      · have hCandidate := default_output right candidate hDefaultCandidate
        exact (hOutput.trans hCandidate.symm).symm ▸ hRight
  · intro hRight
    obtain ⟨candidate, hLeft⟩ := hTotal.1 node left
    have hRightFormula :=
      (atomicBooleanStepOperationFormula_realizes_iff M A fallback node right output).mp hRight
    have hLeftFormula :=
      (atomicBooleanStepOperationFormula_realizes_iff M A fallback node left candidate).mp hLeft
    rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula (xs right output)
        hRightFormula with hValidRight | hDefaultRight
    · have hValidLeft :=
        (atomicStepValidPair_congr M A fallback node right left output
          (fun child hChild e m ↦ (hInputs child hChild e m).symm)).mp hValidRight
      rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula (xs left candidate)
          hLeftFormula with hValidCandidate | hDefaultCandidate
      · obtain ⟨s₁, t₁, mt₁, mv₁, lt₁, li₁, rt₁, ri₁, meet₁, hData₁⟩ :=
          atomicStepValidPairFormula_witness_data M A fallback node left output hValidLeft
        obtain ⟨s₂, t₂, mt₂, mv₂, lt₂, li₂, rt₂, ri₂, meet₂, hData₂⟩ :=
          atomicStepValidPairFormula_witness_data M A fallback node left candidate hValidCandidate
        have hOutput := atomicStepWitnessData_output_unique M A node left output candidate
          s₁ t₁ mt₁ mv₁ lt₁ li₁ rt₁ ri₁ meet₁ s₂ t₂ mt₂ mv₂ lt₂ li₂ rt₂ ri₂ meet₂
          hData₁ hData₂
        exact hOutput.symm ▸ hLeft
      · exact False.elim (atomicStepValidDefault_noOverlap M A fallback node left output
          candidate hValidLeft hDefaultCandidate)
    · have hOutput := default_output right output hDefaultRight
      rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula (xs left candidate)
          hLeftFormula with hValidCandidate | hDefaultCandidate
      · have hValidRight :=
          (atomicStepValidPair_congr M A fallback node left right candidate hInputs).mp hValidCandidate
        exact False.elim (atomicStepValidDefault_noOverlap M A fallback node right candidate output
          hValidRight hDefaultRight)
      · have hCandidate := default_output left candidate hDefaultCandidate
        exact (hOutput.trans hCandidate.symm).symm ▸ hLeft

/-- Restricting an input graph to a set retaining every actual child preserves the operation. -/
theorem atomicStepOperation_restrict_to_dependencies
    (fallback node previous domain restricted output : M.1.Carrier)
    (hRestricted : IsGraphRestriction M.1 previous domain restricted)
    (hKept : ∀ child, IsAtomicChildDependency M.1 child node → M.1.mem child domain) :
    OperationFormulaRealizes M.1
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback]
        (atomicBooleanStepOperationFormula A.orderFormula) node previous output ↔
      OperationFormulaRealizes M.1
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback]
        (atomicBooleanStepOperationFormula A.orderFormula) node restricted output := by
  apply atomicStepOperation_congr M A fallback node previous restricted output
  intro child hChild e m
  exact atomicValueGraphEntry_restrict M A.carrierCode previous domain restricted child e m
    hRestricted (hKept child hChild)

/-- The malformed-node fallback parameter has no effect at a genuine pair node. -/
theorem atomicStepOperation_fallback_congr
    (leftFallback rightFallback node previous output : M.1.Carrier)
    (hNode : ∃ sigma tau, IsKuratowskiPair M.1 sigma tau node) :
    OperationFormulaRealizes M.1
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, leftFallback]
        (atomicBooleanStepOperationFormula A.orderFormula) node previous output ↔
      OperationFormulaRealizes M.1
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, rightFallback]
        (atomicBooleanStepOperationFormula A.orderFormula) node previous output := by
  let xs (fallback out : M.1.Carrier) : StepFree → M.1.Carrier :=
    ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback, node, previous, out]
  have hTotalLeft :=
    atomicBooleanStepOperationFormula_totalFunctional_for_A M A leftFallback
  have hTotalRight :=
    atomicBooleanStepOperationFormula_totalFunctional_for_A M A rightFallback
  constructor
  · intro hLeft
    obtain ⟨candidate, hRight⟩ := hTotalRight.1 node previous
    have hLeftFormula :=
      (atomicBooleanStepOperationFormula_realizes_iff M A leftFallback node previous output).mp hLeft
    have hRightFormula :=
      (atomicBooleanStepOperationFormula_realizes_iff M A rightFallback node previous candidate).mp hRight
    rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula
        (xs leftFallback output) hLeftFormula with hValidLeft | hDefaultLeft
    · have hData :=
        (validPair_iff_witnessData M A leftFallback node previous output).mp hValidLeft
      have hValidRight := (validPair_iff_witnessData M A rightFallback node previous output).mpr hData
      rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula
          (xs rightFallback candidate) hRightFormula with hValidCandidate | hDefaultCandidate
      · obtain ⟨s₁, t₁, mt₁, mv₁, lt₁, li₁, rt₁, ri₁, meet₁, hData₁⟩ :=
          atomicStepValidPairFormula_witness_data M A rightFallback node previous output hValidRight
        obtain ⟨s₂, t₂, mt₂, mv₂, lt₂, li₂, rt₂, ri₂, meet₂, hData₂⟩ :=
          atomicStepValidPairFormula_witness_data M A rightFallback node previous candidate
            hValidCandidate
        have hOutput := atomicStepWitnessData_output_unique M A node previous output candidate
          s₁ t₁ mt₁ mv₁ lt₁ li₁ rt₁ ri₁ meet₁ s₂ t₂ mt₂ mv₂ lt₂ li₂ rt₂ ri₂ meet₂
          hData₁ hData₂
        exact hOutput.symm ▸ hRight
      · exact False.elim
          (atomicStepValidDefault_noOverlap M A rightFallback node previous output candidate
            hValidRight hDefaultCandidate)
    · exact False.elim
        (((atomicStepDefaultFormula_realizes M.1 (xs leftFallback output)).mp hDefaultLeft).1 hNode)
  · intro hRight
    obtain ⟨candidate, hLeft⟩ := hTotalLeft.1 node previous
    have hRightFormula :=
      (atomicBooleanStepOperationFormula_realizes_iff M A rightFallback node previous output).mp hRight
    have hLeftFormula :=
      (atomicBooleanStepOperationFormula_realizes_iff M A leftFallback node previous candidate).mp hLeft
    rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula
        (xs rightFallback output) hRightFormula with hValidRight | hDefaultRight
    · have hData :=
        (validPair_iff_witnessData M A rightFallback node previous output).mp hValidRight
      have hValidLeft := (validPair_iff_witnessData M A leftFallback node previous output).mpr hData
      rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula
          (xs leftFallback candidate) hLeftFormula with hValidCandidate | hDefaultCandidate
      · obtain ⟨s₁, t₁, mt₁, mv₁, lt₁, li₁, rt₁, ri₁, meet₁, hData₁⟩ :=
          atomicStepValidPairFormula_witness_data M A leftFallback node previous output hValidLeft
        obtain ⟨s₂, t₂, mt₂, mv₂, lt₂, li₂, rt₂, ri₂, meet₂, hData₂⟩ :=
          atomicStepValidPairFormula_witness_data M A leftFallback node previous candidate
            hValidCandidate
        have hOutput := atomicStepWitnessData_output_unique M A node previous output candidate
          s₁ t₁ mt₁ mv₁ lt₁ li₁ rt₁ ri₁ meet₁ s₂ t₂ mt₂ mv₂ lt₂ li₂ rt₂ ri₂ meet₂
          hData₁ hData₂
        exact hOutput.symm ▸ hLeft
      · exact False.elim
          (atomicStepValidDefault_noOverlap M A leftFallback node previous output candidate
            hValidLeft hDefaultCandidate)
    · exact False.elim
        (((atomicStepDefaultFormula_realizes M.1 (xs rightFallback output)).mp hDefaultRight).1 hNode)

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepLocality

end
