module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace

/-!
# Unital states of a represented algebra

With the algebra and scalar carriers, operation graphs, positive cones and units
represented in the model, its positive normalized linear functionals form an internal set.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

/-- Preservation of addition, expressed as commutation of represented graphs. -/
def InternalPreservesAddition (M : MembershipModel)
    (domain addDomain addScalar f : M.Carrier) : Prop :=
  ∀ x, M.mem x domain → ∀ y, M.mem y domain →
    ∃ z, InternalBinaryOperationValue M addDomain x y z ∧
      ∃ u, InternalFunctionValue M f x u ∧
        ∃ v, InternalFunctionValue M f y v ∧
          ∃ w, InternalFunctionValue M f z w ∧ InternalBinaryOperationValue M addScalar u v w

private noncomputable def preservesAdditionAt {α : Type*} (domain addDomain addScalar f : α) :
    MembershipLanguage.Formula α :=
  allOne fun i x => (memAt x (i domain)).imp <|
    allOne fun j y => (memAt y (j (i domain))).imp <|
      exOne fun k z => binaryValueAt (k (j (i addDomain))) (k (j x)) (k y) z ⊓
        exOne fun l u => valueAt (l (k (j (i f)))) (l (k (j x))) u ⊓
          exOne fun m v => valueAt (m (l (k (j (i f))))) (m (l (k y))) v ⊓
            exOne fun n w => valueAt (n (m (l (k (j (i f)))))) (n (m (l z))) w ⊓
              binaryValueAt (n (m (l (k (j (i addScalar)))))) (n (m u)) (n v) w

private theorem realize_preservesAdditionAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (domain addDomain addScalar f : α) :
    (preservesAdditionAt domain addDomain addScalar f).Realize v ↔
      InternalPreservesAddition M (v domain) (v addDomain) (v addScalar) (v f) := by
  simp only [preservesAdditionAt, realize_allOne M, realize_exOne M, Formula.realize_imp,
    Formula.realize_inf, realize_memAt M, realize_valueAt M, realize_binaryValueAt M,
    Sum.elim_inl, Sum.elim_inr, InternalPreservesAddition]

/-- Preservation of scalar multiplication on the represented algebra. -/
def InternalPreservesScalarAction (M : MembershipModel)
    (domain scalar smulDomain mulScalar f : M.Carrier) : Prop :=
  ∀ c, M.mem c scalar → ∀ x, M.mem x domain →
    ∃ z, InternalBinaryOperationValue M smulDomain c x z ∧
      ∃ u, InternalFunctionValue M f x u ∧
        ∃ w, InternalFunctionValue M f z w ∧ InternalBinaryOperationValue M mulScalar c u w

private noncomputable def preservesScalarActionAt {α : Type*}
    (domain scalar smulDomain mulScalar f : α) : MembershipLanguage.Formula α :=
  allOne fun i c => (memAt c (i scalar)).imp <|
    allOne fun j x => (memAt x (j (i domain))).imp <|
      exOne fun k z => binaryValueAt (k (j (i smulDomain))) (k (j c)) (k x) z ⊓
        exOne fun l u => valueAt (l (k (j (i f)))) (l (k x)) u ⊓
          exOne fun m w => valueAt (m (l (k (j (i f))))) (m (l z)) w ⊓
            binaryValueAt (m (l (k (j (i mulScalar))))) (m (l (k (j c)))) (m u) w

private theorem realize_preservesScalarActionAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (domain scalar smulDomain mulScalar f : α) :
    (preservesScalarActionAt domain scalar smulDomain mulScalar f).Realize v ↔
      InternalPreservesScalarAction M (v domain) (v scalar) (v smulDomain) (v mulScalar) (v f) := by
  simp only [preservesScalarActionAt, realize_allOne M, realize_exOne M, Formula.realize_imp,
    Formula.realize_inf, realize_memAt M, realize_valueAt M, realize_binaryValueAt M,
    Sum.elim_inl, Sum.elim_inr, InternalPreservesScalarAction]

private noncomputable def positiveAt {α : Type*} (coneDomain coneScalar f : α) :
    MembershipLanguage.Formula α :=
  allOne fun i x => (memAt x (i coneDomain)).imp <|
    exOne fun j y => valueAt (j (i f)) (j x) y ⊓ memAt y (j (i coneScalar))

/-- The state conditions on a graph in a represented function space. -/
def InternalUnitalStateCondition (M : MembershipModel)
    (domain scalar addDomain addScalar smulDomain mulScalar coneDomain coneScalar
      oneDomain oneScalar f : M.Carrier) : Prop :=
  InternalPreservesAddition M domain addDomain addScalar f ∧
    InternalPreservesScalarAction M domain scalar smulDomain mulScalar f ∧
    (∀ x, M.mem x coneDomain → ∃ y, InternalFunctionValue M f x y ∧ M.mem y coneScalar) ∧
    InternalFunctionValue M f oneDomain oneScalar

/-- The membership-language state equations for a represented function. -/
@[no_expose] noncomputable def internalUnitalStateConditionFormula {α : Type*}
    (domain scalar addDomain addScalar smulDomain mulScalar coneDomain coneScalar
      oneDomain oneScalar f : α) : MembershipLanguage.Formula α :=
  preservesAdditionAt domain addDomain addScalar f ⊓
    (preservesScalarActionAt domain scalar smulDomain mulScalar f ⊓
      (positiveAt coneDomain coneScalar f ⊓ valueAt f oneDomain oneScalar))

theorem internalUnitalStateConditionFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier)
    (domain scalar addDomain addScalar smulDomain mulScalar coneDomain coneScalar
      oneDomain oneScalar f : α) :
    (internalUnitalStateConditionFormula domain scalar addDomain addScalar smulDomain mulScalar
      coneDomain coneScalar oneDomain oneScalar f).Realize v ↔
    InternalUnitalStateCondition M (v domain) (v scalar) (v addDomain) (v addScalar)
      (v smulDomain) (v mulScalar) (v coneDomain) (v coneScalar) (v oneDomain) (v oneScalar)
      (v f) := by
  simp only [internalUnitalStateConditionFormula, Formula.realize_inf, positiveAt,
    realize_preservesAdditionAt M, realize_preservesScalarActionAt M, realize_allOne M,
    realize_exOne M, Formula.realize_imp, realize_memAt M, realize_valueAt M,
    Sum.elim_inl, Sum.elim_inr, InternalUnitalStateCondition]

/-- Membership in the state carrier includes the function-graph condition. -/
def IsInternalUnitalStateSpace (M : MembershipModel)
    (domain scalar addDomain addScalar smulDomain mulScalar coneDomain coneScalar
      oneDomain oneScalar states : M.Carrier) : Prop :=
  ∀ f, M.mem f states ↔ IsInternalFunctionGraphInto M domain scalar f ∧
    InternalUnitalStateCondition M domain scalar addDomain addScalar smulDomain mulScalar
      coneDomain coneScalar oneDomain oneScalar f

/-- Separate the positive normalized linear graphs from the represented function space. -/
theorem zfcModel_internalUnitalStateSpace (Z : ZFCModel)
    (domain scalar addDomain addScalar smulDomain mulScalar coneDomain coneScalar
      oneDomain oneScalar : Z.1.Carrier) :
    ∃ states, IsInternalUnitalStateSpace Z.1 domain scalar addDomain addScalar smulDomain
      mulScalar coneDomain coneScalar oneDomain oneScalar states := by
  obtain ⟨space, hSpace⟩ := zfcModel_internalFunctionSpace Z domain scalar
  let formula : MembershipLanguage.Formula (Fin 11) :=
    internalUnitalStateConditionFormula 0 1 2 3 4 5 6 7 8 9 10
  let params : Fin 10 → Z.1.Carrier :=
    ![domain, scalar, addDomain, addScalar, smulDomain, mulScalar, coneDomain, coneScalar,
      oneDomain, oneScalar]
  obtain ⟨states, hStates⟩ := zfcModel_separateMembershipFormula Z formula params space
  refine ⟨states, fun f => (hStates f).trans (and_congr (hSpace f) ?_)⟩
  exact internalUnitalStateConditionFormula_realizes Z.1 (Fin.snoc params f) 0 1 2 3 4 5 6 7 8 9 10

end Papers.DixmierSpectra260926319v2.Certificate
