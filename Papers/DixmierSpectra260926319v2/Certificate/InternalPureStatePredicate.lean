module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalEvaluationCylinders
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace
public import Mathlib.Analysis.Convex.Extreme

/-!
# Extremality of represented state graphs

The parameters are a represented state carrier, the algebra coordinates,
the positive real scalars, real addition and real one, and the addition and
real-scaling graphs for scalar values. The open-segment test uses a pair of
positive real coefficients adding to one and computes the combination at
each algebra coordinate. Separation inside the state carrier forms the set
of extreme state graphs. A second separation can remove the augmentation
graph of a unitization.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

/-- `z` is the scalar multiple of the state's value at one coordinate. -/
def InternalWeightedEvaluation (M : MembershipModel)
    (scale weight state coordinate z : M.Carrier) : Prop :=
  ∃ value : M.Carrier, InternalFunctionValue M state coordinate value ∧
    InternalBinaryOperationValue M scale weight value z

/-- The values of `left` and `right` combine to the value of `state` at `coordinate`. -/
def InternalStateCombinationAt (M : MembershipModel)
    (scalarAdd scale r s left right state coordinate : M.Carrier) : Prop :=
  ∃ u v z : M.Carrier, InternalWeightedEvaluation M scale r left coordinate u ∧
    InternalWeightedEvaluation M scale s right coordinate v ∧
    InternalFunctionValue M state coordinate z ∧ InternalBinaryOperationValue M scalarAdd u v z

/-- The candidate state lies on the open segment between the two endpoint graphs. -/
def IsInternalConvexDecomposition (M : MembershipModel)
    (coordinates positiveReals realAdd one scalarAdd scale left right state : M.Carrier) : Prop :=
  ∃ r s : M.Carrier, M.mem r positiveReals ∧ M.mem s positiveReals ∧
    InternalBinaryOperationValue M realAdd r s one ∧
    ∀ coordinate : M.Carrier, M.mem coordinate coordinates →
      InternalStateCombinationAt M scalarAdd scale r s left right state coordinate

/-- All strict convex decompositions into states in the full carrier are trivial. -/
def SatisfiesInternalStateExtremality (M : MembershipModel)
    (states coordinates positiveReals realAdd one scalarAdd scale state : M.Carrier) : Prop :=
  ∀ left : M.Carrier, M.mem left states → ∀ right : M.Carrier, M.mem right states →
    IsInternalConvexDecomposition M coordinates positiveReals realAdd one scalarAdd scale
      left right state → left = state ∧ right = state

def IsInternalPureStateSubset (M : MembershipModel)
    (states coordinates positiveReals realAdd one scalarAdd scale pure : M.Carrier) : Prop :=
  ∀ state : M.Carrier, M.mem state pure ↔ M.mem state states ∧
    SatisfiesInternalStateExtremality M states coordinates positiveReals realAdd one scalarAdd
      scale state

private noncomputable def weightedEvaluationAt {α : Type*}
    (scale weight state coordinate z : α) : MembershipLanguage.Formula α :=
  exOne fun i value => valueAt (i state) (i coordinate) value ⊓
    binaryValueAt (i scale) (i weight) value (i z)

private theorem weightedEvaluationAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (scale weight state coordinate z : α) :
    (weightedEvaluationAt scale weight state coordinate z).Realize v ↔
      InternalWeightedEvaluation M (v scale) (v weight) (v state) (v coordinate) (v z) := by
  simp only [weightedEvaluationAt, realize_exOne M, Formula.realize_inf, realize_valueAt M,
    realize_binaryValueAt M, Sum.elim_inl, Sum.elim_inr, InternalWeightedEvaluation]

private noncomputable def stateCombinationAt {α : Type*}
    (scalarAdd scale r s left right state coordinate : α) : MembershipLanguage.Formula α :=
  exOne fun i u => exOne fun j v => exOne fun k z =>
    let lift := k ∘ j ∘ i
    weightedEvaluationAt (lift scale) (lift r) (lift left) (lift coordinate) (k (j u)) ⊓
      (weightedEvaluationAt (lift scale) (lift s) (lift right) (lift coordinate) (k v) ⊓
        (valueAt (lift state) (lift coordinate) z ⊓
          binaryValueAt (lift scalarAdd) (k (j u)) (k v) z))

private theorem stateCombinationAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (scalarAdd scale r s left right state coordinate : α) :
    (stateCombinationAt scalarAdd scale r s left right state coordinate).Realize v ↔
      InternalStateCombinationAt M (v scalarAdd) (v scale) (v r) (v s) (v left) (v right)
        (v state) (v coordinate) := by
  simp only [stateCombinationAt, realize_exOne M, Formula.realize_inf,
    weightedEvaluationAt_realizes M, realize_valueAt M, realize_binaryValueAt M,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, InternalStateCombinationAt]

@[no_expose] noncomputable def internalConvexDecompositionFormula {α : Type*}
    (coordinates positiveReals realAdd one scalarAdd scale left right state : α) :
    MembershipLanguage.Formula α :=
  exOne fun i r => exOne fun j s =>
    let lift := j ∘ i
    memAt (j r) (lift positiveReals) ⊓
      (memAt s (lift positiveReals) ⊓
        (binaryValueAt (lift realAdd) (j r) s (lift one) ⊓
          allOne fun k coordinate => (memAt coordinate (k (lift coordinates))).imp
            (stateCombinationAt (k (lift scalarAdd)) (k (lift scale)) (k (j r)) (k s)
              (k (lift left)) (k (lift right)) (k (lift state)) coordinate)))

theorem internalConvexDecompositionFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (coordinates positiveReals realAdd one scalarAdd scale left right state : α) :
    (internalConvexDecompositionFormula coordinates positiveReals realAdd one scalarAdd scale
      left right state).Realize v ↔
      IsInternalConvexDecomposition M (v coordinates) (v positiveReals) (v realAdd) (v one)
        (v scalarAdd) (v scale) (v left) (v right) (v state) := by
  simp only [internalConvexDecompositionFormula, realize_exOne M, Formula.realize_inf,
    realize_memAt M, realize_binaryValueAt M, realize_allOne M, Formula.realize_imp,
    stateCombinationAt_realizes M, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    IsInternalConvexDecomposition]

private def stateEqAt {α : Type*} (x y : α) : MembershipLanguage.Formula α :=
  (Term.var x).equal (Term.var y)

private theorem stateEqAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (x y : α) : (stateEqAt x y).Realize v ↔ v x = v y := by
  simp only [stateEqAt, Formula.realize_equal, Term.realize_var]

@[no_expose] noncomputable def internalStateExtremalityFormula {α : Type*}
    (states coordinates positiveReals realAdd one scalarAdd scale state : α) :
    MembershipLanguage.Formula α :=
  allOne fun i left => (memAt left (i states)).imp
    (allOne fun j right =>
      let lift := j ∘ i
      (memAt right (lift states)).imp
        ((internalConvexDecompositionFormula (lift coordinates) (lift positiveReals)
          (lift realAdd) (lift one) (lift scalarAdd) (lift scale) (j left) right (lift state)).imp
          (stateEqAt (j left) (lift state) ⊓ stateEqAt right (lift state))))

theorem internalStateExtremalityFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (states coordinates positiveReals realAdd one scalarAdd scale state : α) :
    (internalStateExtremalityFormula states coordinates positiveReals realAdd one scalarAdd
      scale state).Realize v ↔
      SatisfiesInternalStateExtremality M (v states) (v coordinates) (v positiveReals)
        (v realAdd) (v one) (v scalarAdd) (v scale) (v state) := by
  simp only [internalStateExtremalityFormula, realize_allOne M, Formula.realize_imp,
    realize_memAt M, internalConvexDecompositionFormula_realizes M, Formula.realize_inf,
    stateEqAt_realizes M, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    SatisfiesInternalStateExtremality]

/-- Separate the extreme graphs from a represented full state carrier. -/
theorem zfcModel_internalPureStateSubset (Z : ZFCModel)
    (states coordinates positiveReals realAdd one scalarAdd scale : Z.1.Carrier) :
    ∃ pure, IsInternalPureStateSubset Z.1 states coordinates positiveReals realAdd one
      scalarAdd scale pure := by
  let formula : MembershipLanguage.Formula (Fin 8) :=
    internalStateExtremalityFormula 0 1 2 3 4 5 6 7
  let params : Fin 7 → Z.1.Carrier := ![states, coordinates, positiveReals, realAdd, one,
    scalarAdd, scale]
  obtain ⟨pure, hPure⟩ := zfcModel_separateMembershipFormula Z formula params states
  refine ⟨pure, fun state => ?_⟩
  have hTruth : formula.Realize (Fin.snoc params state) ↔
      SatisfiesInternalStateExtremality Z.1 states coordinates positiveReals realAdd one
        scalarAdd scale state :=
    internalStateExtremalityFormula_realizes Z.1 (Fin.snoc params state) 0 1 2 3 4 5 6 7
  exact (hPure state).trans (and_congr Iff.rfl hTruth)

/-- The represented pure-state carrier has the evaluation-cylinder generators. -/
theorem zfcModel_internalPureStateEvaluationCylinders (Z : ZFCModel)
    (states coordinates positiveReals realAdd one scalarAdd scale scalarOpens : Z.1.Carrier) :
    ∃ pure cylinders,
      IsInternalPureStateSubset Z.1 states coordinates positiveReals realAdd one
        scalarAdd scale pure ∧
      IsInternalEvaluationCylinderFamily Z.1 pure coordinates scalarOpens cylinders := by
  obtain ⟨pure, hPure⟩ :=
    zfcModel_internalPureStateSubset Z states coordinates positiveReals realAdd one scalarAdd scale
  obtain ⟨cylinders, hCylinders⟩ :=
    zfcModel_internalEvaluationCylinderFamily Z pure coordinates scalarOpens
  exact ⟨pure, cylinders, hPure, hCylinders⟩

/-- Remove the supplied augmentation graph after testing extremality in all states. -/
theorem zfcModel_internalPureStateSubsetWithoutAugmentation (Z : ZFCModel)
    (states coordinates positiveReals realAdd one scalarAdd scale augmentation : Z.1.Carrier) :
    ∃ pure, ∀ state : Z.1.Carrier, Z.1.mem state pure ↔
      (Z.1.mem state states ∧
        SatisfiesInternalStateExtremality Z.1 states coordinates positiveReals realAdd one
          scalarAdd scale state) ∧ state ≠ augmentation := by
  obtain ⟨allPure, hAllPure⟩ :=
    zfcModel_internalPureStateSubset Z states coordinates positiveReals realAdd one scalarAdd scale
  let formula : MembershipLanguage.Formula (Fin 2) := (stateEqAt 1 0).not
  obtain ⟨pure, hPure⟩ :=
    zfcModel_separateMembershipFormula Z formula ![augmentation] allPure
  refine ⟨pure, fun state => ?_⟩
  have hTruth : formula.Realize (Fin.snoc ![augmentation] state) ↔ state ≠ augmentation := by
    change ((stateEqAt (1 : Fin 2) 0).not).Realize (Fin.snoc ![augmentation] state) ↔ _
    rw [Formula.realize_not, stateEqAt_realizes Z.1] <;> rfl
  exact (hPure state).trans (and_congr (hAllPure state) hTruth)

/-- A faithful state interpretation that identifies the computed open segments
transports the separated carrier to the ordinary extreme points. -/
theorem internalPureStateSubset_iff_extremePoints
    (M : MembershipModel) {states coordinates positiveReals realAdd one scalarAdd scale pure : M.Carrier}
    (hPure : IsInternalPureStateSubset M states coordinates positiveReals realAdd one
      scalarAdd scale pure) {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] (K : Set E)
    (e : {g : M.Carrier // M.mem g states} ≃ K)
    (hSegment : ∀ left right state : {g : M.Carrier // M.mem g states},
      IsInternalConvexDecomposition M coordinates positiveReals realAdd one scalarAdd scale
        left.val right.val state.val ↔ (e state).val ∈ openSegment 𝕜 (e left).val (e right).val)
    (state : {g : M.Carrier // M.mem g states}) :
    M.mem state.val pure ↔ (e state).val ∈ K.extremePoints 𝕜 := by
  rw [hPure state.val, mem_extremePoints]
  constructor
  · rintro ⟨_, hExtreme⟩
    refine ⟨(e state).property, ?_⟩
    intro x hx y hy hSeg
    let left := e.symm ⟨x, hx⟩
    let right := e.symm ⟨y, hy⟩
    have hLeft : (e left).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hRight : (e right).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    have hInternal := (hSegment left right state).mpr (by simpa only [hLeft, hRight] using hSeg)
    obtain ⟨hl, hr⟩ := hExtreme left.val left.property right.val right.property hInternal
    exact ⟨hLeft.symm.trans (congrArg (fun s => (e s).val) (Subtype.ext hl)),
      hRight.symm.trans (congrArg (fun s => (e s).val) (Subtype.ext hr))⟩
  · rintro ⟨_, hExtreme⟩
    refine ⟨state.property, ?_⟩
    intro x hx y hy hInternal
    let left : {g : M.Carrier // M.mem g states} := ⟨x, hx⟩
    let right : {g : M.Carrier // M.mem g states} := ⟨y, hy⟩
    obtain ⟨hl, hr⟩ := hExtreme (e left).val (e left).property (e right).val (e right).property
      ((hSegment left right state).mp hInternal)
    exact ⟨congrArg Subtype.val (e.injective (Subtype.ext hl)),
      congrArg Subtype.val (e.injective (Subtype.ext hr))⟩

end Papers.DixmierSpectra260926319v2.Certificate
