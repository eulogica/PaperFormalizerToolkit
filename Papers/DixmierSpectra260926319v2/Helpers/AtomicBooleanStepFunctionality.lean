module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula

/-!
# Functionality of Corazza's atomic Boolean recursion step

This proof layer extracts the existential witnesses for valid pair nodes, proves output uniqueness,
handles the malformed-node default branch, and packages totality/functionality for the fixed codes
supplied by an external complete Boolean algebra. The model-relative Jech set-stage application and
proper-class coherence remain separate obligations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
/-- A valid-branch realization determines semantic witness data for the atomic step. -/
theorem atomicStepValidPairFormula_witness_data
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B)
    (defaultOutputPair node previousValues output : M.1.Carrier)
    (hvalid : (atomicStepValidPairFormula A.orderFormula).Realize
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, previousValues, output]) :
    ∃ sigma tau membershipTerms membershipValue leftTerms leftInf rightTerms rightInf
      equalityMeetCode,
      AtomicStepWitnessData M A node previousValues output sigma tau membershipTerms
        membershipValue leftTerms leftInf rightTerms rightInf equalityMeetCode := by
  rw [atomicStepValidPairFormula, Formula.realize_iExs] at hvalid
  rcases hvalid with ⟨witnesses, hWitness⟩
  have hmap : witnesses =
      ![witnesses 0, witnesses 1, witnesses 2, witnesses 3, witnesses 4,
        witnesses 5, witnesses 6, witnesses 7, witnesses 8] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ i =>
                cases i using Fin.cases with
                | zero => rfl
                | succ i =>
                  cases i using Fin.cases with
                  | zero => rfl
                  | succ i =>
                    cases i using Fin.cases with
                    | zero => rfl
                    | succ j => exact Fin.elim0 j
  rw [hmap] at hWitness
  exact ⟨witnesses 0, witnesses 1, witnesses 2, witnesses 3, witnesses 4, witnesses 5,
    witnesses 6, witnesses 7, witnesses 8,
    (atomicStepWitnessFormula_realizes M A defaultOutputPair node previousValues output
      (witnesses 0) (witnesses 1) (witnesses 2) (witnesses 3) (witnesses 4) (witnesses 5)
      (witnesses 6) (witnesses 7) (witnesses 8)).mp hWitness⟩

/-- Two valid-branch outputs at the same node and predecessor code agree. -/
theorem atomicStepValidPairFormula_functional_for_A
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair node previousValues output₁ output₂ :
      M.1.Carrier)
    (h₁ : (atomicStepValidPairFormula A.orderFormula).Realize
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, previousValues, output₁])
    (h₂ : (atomicStepValidPairFormula A.orderFormula).Realize
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, previousValues, output₂]) : output₁ = output₂ := by
  obtain ⟨sigma₁, tau₁, membershipTerms₁, membershipValue₁, leftTerms₁, leftInf₁,
      rightTerms₁, rightInf₁, equalityMeetCode₁, hData₁⟩ :=
    atomicStepValidPairFormula_witness_data M A defaultOutputPair node previousValues output₁ h₁
  obtain ⟨sigma₂, tau₂, membershipTerms₂, membershipValue₂, leftTerms₂, leftInf₂,
      rightTerms₂, rightInf₂, equalityMeetCode₂, hData₂⟩ :=
    atomicStepValidPairFormula_witness_data M A defaultOutputPair node previousValues output₂ h₂
  exact atomicStepWitnessData_output_unique M A node previousValues output₁ output₂
    sigma₁ tau₁ membershipTerms₁ membershipValue₁ leftTerms₁ leftInf₁ rightTerms₁ rightInf₁
    equalityMeetCode₁ sigma₂ tau₂ membershipTerms₂ membershipValue₂ leftTerms₂ leftInf₂
    rightTerms₂ rightInf₂ equalityMeetCode₂ hData₁ hData₂

/-- The valid and default branches cannot both hold at a fixed node. -/
theorem atomicStepValidDefault_noOverlap
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B)
    (defaultOutputPair node previousValues outputValid outputDefault : M.1.Carrier)
    (hvalid : (atomicStepValidPairFormula A.orderFormula).Realize
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, previousValues, outputValid])
    (hdefault : atomicStepDefaultFormula.Realize
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, previousValues, outputDefault]) : False := by
  obtain ⟨sigma, tau, _, _, _, _, _, _, _, hData⟩ :=
    atomicStepValidPairFormula_witness_data M A defaultOutputPair node previousValues outputValid
      hvalid
  have hDefault := (atomicStepDefaultFormula_realizes M
    ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
      node, previousValues, outputDefault]).mp hdefault
  exact hDefault.1 ⟨sigma, tau, hData.1⟩

/-- The composite full formula is the disjunction of its valid-pair and explicit default
branches after realization. -/
theorem atomicBooleanStepFormula_realizes_branches
    (M : MembershipModel) (order : MembershipLanguage.BoundedFormula Empty 2)
    (free : StepFree → M.Carrier)
    (h : (atomicBooleanStepFormula order).Realize free) :
    (atomicStepValidPairFormula order).Realize free ∨ atomicStepDefaultFormula.Realize free := by
  rw [atomicBooleanStepFormula, Formula.realize_sup] at h
  exact h

/-- Generic functionality lemma for an operation given by two disjoint functional branches. -/
private theorem unique_of_disjoint_branches {α : Type*} {P Q : α → Prop} {x y : α}
    (hP : ∀ ⦃a b⦄, P a → P b → a = b)
    (hQ : ∀ ⦃a b⦄, Q a → Q b → a = b)
    (hPQ : ∀ ⦃a b⦄, P a → Q b → False)
    (hx : P x ∨ Q x) (hy : P y ∨ Q y) : x = y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hP hx hy
  · exact False.elim (hPQ hx hy)
  · exact False.elim (hPQ hy hx)
  · exact hQ hx hy

/-- The malformed-node default branch is functional for any fixed seven-code prefix. -/
theorem atomicStepDefaultFormula_functional
    (M : MembershipModel) (base : Fin 7 → M.Carrier)
    (output₁ output₂ : M.Carrier)
    (h₁ : atomicStepDefaultFormula.Realize (Fin.snoc base output₁))
    (h₂ : atomicStepDefaultFormula.Realize (Fin.snoc base output₂)) : output₁ = output₂ := by
  have hDefault₁ := (atomicStepDefaultFormula_realizes M (Fin.snoc base output₁)).mp h₁
  have hDefault₂ := (atomicStepDefaultFormula_realizes M (Fin.snoc base output₂)).mp h₂
  have h₁' : output₁ = base 4 := by
    have hcoord := hDefault₁.2
    have hlast : (7 : Fin 8) = Fin.last 7 := by
      apply Fin.ext
      rfl
    have hfour : (4 : Fin 8) = Fin.castSucc (4 : Fin 7) := by
      apply Fin.ext
      rfl
    rw [hlast, hfour] at hcoord
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hcoord
  have h₂' : output₂ = base 4 := by
    have hcoord := hDefault₂.2
    have hlast : (7 : Fin 8) = Fin.last 7 := by
      apply Fin.ext
      rfl
    have hfour : (4 : Fin 8) = Fin.castSucc (4 : Fin 7) := by
      apply Fin.ext
      rfl
    rw [hlast, hfour] at hcoord
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hcoord
  exact h₁'.trans h₂'.symm
/-- At fixed A codes, the composite atomic step formula is functional on every node and
predecessor-restriction input. Its two branches are individually functional and disjoint. -/
theorem atomicBooleanStepFormula_functional_for_A
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier) :
    ∀ (node previousValues output₁ output₂ : M.1.Carrier),
      (atomicBooleanStepFormula A.orderFormula).Realize
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
          node, previousValues, output₁] →
      (atomicBooleanStepFormula A.orderFormula).Realize
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
          node, previousValues, output₂] → output₁ = output₂ := by
  intro node previousValues output₁ output₂ h₁ h₂
  have hbranches₁ := atomicBooleanStepFormula_realizes_branches M A.orderFormula
    ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
      node, previousValues, output₁] h₁
  have hbranches₂ := atomicBooleanStepFormula_realizes_branches M A.orderFormula
    ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
      node, previousValues, output₂] h₂
  exact unique_of_disjoint_branches
    (P := fun output => (atomicStepValidPairFormula A.orderFormula).Realize
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, previousValues, output])
    (Q := fun output => atomicStepDefaultFormula.Realize
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, previousValues, output])
    (hP := by
      intro output₁ output₂ hvalid₁ hvalid₂
      exact atomicStepValidPairFormula_functional_for_A M A defaultOutputPair node previousValues
        output₁ output₂ hvalid₁ hvalid₂)
    (hQ := by
      intro output₁ output₂ hdefault₁ hdefault₂
      have assignment_eq (output : M.1.Carrier) :
          Fin.snoc ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
            defaultOutputPair, node, previousValues] output =
          ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
            node, previousValues, output] := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ i =>
                cases i using Fin.cases with
                | zero => rfl
                | succ i =>
                  cases i using Fin.cases with
                  | zero => rfl
                  | succ i =>
                    cases i using Fin.cases with
                    | zero => rfl
                    | succ i =>
                      cases i using Fin.cases with
                      | zero => rfl
                      | succ j => exact Fin.elim0 j

      have h₁' : atomicStepDefaultFormula.Realize
          (Fin.snoc ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
            defaultOutputPair, node, previousValues] output₁) := by
        rw [assignment_eq output₁]
        exact hdefault₁
      have h₂' : atomicStepDefaultFormula.Realize
          (Fin.snoc ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
            defaultOutputPair, node, previousValues] output₂) := by
        rw [assignment_eq output₂]
        exact hdefault₂
      exact atomicStepDefaultFormula_functional M
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
          defaultOutputPair, node, previousValues] output₁ output₂ h₁' h₂')
    (hPQ := by
      intro outputValid outputDefault hvalid hdefault
      exact atomicStepValidDefault_noOverlap M A defaultOutputPair node previousValues
        outputValid outputDefault hvalid hdefault)
    hbranches₁ hbranches₂
/-- The bounded operation-formula interface has the same realization as the explicit full
formula on the fixed five-code parameter vector. -/
theorem atomicBooleanStepOperationFormula_realizes_iff
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair node previousValues output : M.1.Carrier) :
    OperationFormulaRealizes M.1
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
        (atomicBooleanStepOperationFormula A.orderFormula) node previousValues output ↔
      (atomicBooleanStepFormula A.orderFormula).Realize
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
          node, previousValues, output] := by
  change OperationFormulaRealizes M.1
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
      (asOperationFormula (atomicBooleanStepFormula A.orderFormula)) node previousValues output ↔ _
  rw [OperationFormulaRealizes_asOperationFormula]
  have hindex :
      Fin.snoc
        (Fin.snoc
          (Fin.snoc
            ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair] node)
          previousValues)
        output =
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, previousValues, output] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ i =>
                cases i using Fin.cases with
                | zero => rfl
                | succ i =>
                  cases i using Fin.cases with
                  | zero => rfl
                  | succ j => exact Fin.elim0 j
  rw [hindex]

/-- For the parameter vector supplied by a fixed external `MCompleteBooleanAlgebra` record, the
bounded atomic-step formula satisfies Jech's in-model totality and functionality predicate. -/
theorem atomicBooleanStepOperationFormula_totalFunctional_for_A
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier) :
    IsTotalFunctionalOperationFormula M.1
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
      (atomicBooleanStepOperationFormula A.orderFormula) := by
  constructor
  · intro node previousValues
    obtain ⟨output, houtput⟩ :=
      atomicBooleanStepFormula_total_for_A M A defaultOutputPair node previousValues
    exact ⟨output,
      (atomicBooleanStepOperationFormula_realizes_iff M A defaultOutputPair node previousValues
        output).2 houtput⟩
  · intro node previousValues output₁ output₂ h₁ h₂
    exact atomicBooleanStepFormula_functional_for_A M A defaultOutputPair node previousValues
      output₁ output₂
      ((atomicBooleanStepOperationFormula_realizes_iff M A defaultOutputPair node previousValues
        output₁).mp h₁)
      ((atomicBooleanStepOperationFormula_realizes_iff M A defaultOutputPair node previousValues
        output₂).mp h₂)

/-- Set-stage recursion certificate for one pair of internal names. The unique graph belongs to the
coded name-pair stage obtained from their common closure; this is a stage-local application of the
recursion theorem inside a model (Jech 6.11), not a recursion on the proper class of all names. -/
theorem zfcModel_atomicBooleanStep_setStage_recursion_for_pair
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1) (sigma tau : M.1.Carrier)
    (hSigma : IsInternalName P sigma) (hTau : IsInternalName P tau) :
    ∃ domain rankGraph namePairs nameRelation node,
      M.1.mem sigma domain ∧
      M.1.mem tau domain ∧
      IsForcingNameClosure P domain ∧
      IsInternalNameRankGraph M.1 domain rankGraph ∧
      IsNamePairRankRelationCode M.1 rankGraph namePairs nameRelation ∧
      IsRelationCodeOn M.1 namePairs nameRelation ∧
      IsInternallyWellFounded M.1 namePairs nameRelation ∧
      IsKuratowskiPair M.1 sigma tau node ∧
      M.1.mem node namePairs ∧
      ∃! graph, IsModelRelativeRecursionSolution M namePairs nameRelation graph
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
        (atomicBooleanStepOperationFormula A.orderFormula) := by
  obtain ⟨domain, rankGraph, namePairs, nameRelation, hSigmaMember, hTauMember,
    hClosure, hRankGraph, hNamePairs, hNameRelation, hRelationOn, hWellFounded⟩ :=
    zfcModel_commonNamePairRelation_internallyWellFounded_with_relationOn
      M P sigma tau hSigma hTau
  obtain ⟨node, hNodePair⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists M sigma tau
  have hNodeMember : M.1.mem node namePairs :=
    (hNamePairs node).2 ⟨sigma, tau, hSigmaMember, hTauMember, hNodePair⟩
  have hOperation := atomicBooleanStepOperationFormula_totalFunctional_for_A
    M A defaultOutputPair
  have hRecursion := jech_ch6_theorem6_11_model_relative
    M namePairs nameRelation
    ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
    (atomicBooleanStepOperationFormula A.orderFormula)
    hRelationOn hWellFounded hOperation
  exact ⟨domain, rankGraph, namePairs, nameRelation, node,
    hSigmaMember, hTauMember, hClosure, hRankGraph, hNameRelation, hRelationOn,
    hWellFounded, hNodePair, hNodeMember, hRecursion⟩
end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula

end
