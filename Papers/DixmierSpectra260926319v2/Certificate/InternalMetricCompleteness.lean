module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace

/-!
# Cauchy sequences, convergence and completeness in represented carriers

The distance and strict comparison are supplied graph codes. The tests
use the supplied radii and the internal membership order on omega.
Completeness concerns the function graphs represented in the model.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

/-- A sequence value at a model natural at or after the cutoff. -/
def IsInternalMetricTailValue (M : MembershipModel)
    (omega sequence cutoff index value : M.Carrier) : Prop :=
  M.mem index omega ∧ (index = cutoff ∨ M.mem cutoff index) ∧
    InternalFunctionValue M sequence index value

/-- The represented distance from the first point to the second is below the given radius. -/
def IsInternalMetricDistanceLess (M : MembershipModel)
    (distance strictLess x y radius : M.Carrier) : Prop :=
  ∃ d : M.Carrier, InternalBinaryOperationValue M distance x y d ∧
    InternalRelation M strictLess d radius

private noncomputable def metricTailValueAt {α : Type*}
    (omega sequence cutoff index value : α) : MembershipLanguage.Formula α :=
  memAt index omega ⊓ (((Term.var index).equal (Term.var cutoff) ⊔ memAt cutoff index) ⊓
    valueAt sequence index value)

private theorem realize_metricTailValueAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega sequence cutoff index value : α) :
    (metricTailValueAt omega sequence cutoff index value).Realize v ↔
      IsInternalMetricTailValue M (v omega) (v sequence) (v cutoff) (v index) (v value) := by
  simp only [metricTailValueAt, IsInternalMetricTailValue, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_equal, Term.realize_var, realize_memAt M, realize_valueAt M]

private noncomputable def metricDistanceLessAt {α : Type*}
    (distance strictLess x y radius : α) : MembershipLanguage.Formula α :=
  exOne fun i d => binaryValueAt (i distance) (i x) (i y) d ⊓
    valueAt (i strictLess) d (i radius)

private theorem realize_metricDistanceLessAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (distance strictLess x y radius : α) :
    (metricDistanceLessAt distance strictLess x y radius).Realize v ↔
      IsInternalMetricDistanceLess M (v distance) (v strictLess) (v x) (v y) (v radius) := by
  simp only [metricDistanceLessAt, IsInternalMetricDistanceLess, realize_exOne M,
    Formula.realize_inf, realize_binaryValueAt M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr,
    InternalFunctionValue, InternalRelation,
    ForcingSemantics.IsKuratowskiPair, ForcingSemantics.IsSingleton, ForcingSemantics.IsUnorderedPair,
    MembershipModel.IsKuratowskiPair, MembershipModel.IsUnorderedPair]

/-- For each supplied radius, all pairs of sequence values at or after some internal cutoff
have represented distance below that radius. -/
def IsInternalMetricCauchySequence (M : MembershipModel)
    (omega carrier distance strictLess radii sequence : M.Carrier) : Prop :=
  IsInternalSequenceIn M omega carrier sequence ∧
    ∀ radius : M.Carrier, M.mem radius radii →
      ∃ cutoff : M.Carrier, M.mem cutoff omega ∧
        ∀ i j x y : M.Carrier,
          IsInternalMetricTailValue M omega sequence cutoff i x →
          IsInternalMetricTailValue M omega sequence cutoff j y →
            IsInternalMetricDistanceLess M distance strictLess x y radius

private noncomputable def metricCauchyTailAt {α : Type*}
    (omega distance strictLess sequence cutoff radius : α) : MembershipLanguage.Formula α :=
  allOne fun i first => allOne fun j second => allOne fun k x => allOne fun l y =>
    let liftOld := l ∘ k ∘ j ∘ i
    let first' := l (k (j first))
    let second' := l (k second)
    let x' := l x
    (metricTailValueAt (liftOld omega) (liftOld sequence) (liftOld cutoff) first' x').imp
      ((metricTailValueAt (liftOld omega) (liftOld sequence) (liftOld cutoff) second' y).imp
        (metricDistanceLessAt (liftOld distance) (liftOld strictLess) x' y (liftOld radius)))

private theorem realize_metricCauchyTailAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega distance strictLess sequence cutoff radius : α) :
    (metricCauchyTailAt omega distance strictLess sequence cutoff radius).Realize v ↔
      ∀ i j x y : M.Carrier,
        IsInternalMetricTailValue M (v omega) (v sequence) (v cutoff) i x →
        IsInternalMetricTailValue M (v omega) (v sequence) (v cutoff) j y →
          IsInternalMetricDistanceLess M (v distance) (v strictLess) x y (v radius) := by
  simp only [metricCauchyTailAt, realize_allOne M, Formula.realize_imp,
    realize_metricTailValueAt M, realize_metricDistanceLessAt M, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]

/-- First-order syntax for a represented Cauchy sequence. -/
@[no_expose] noncomputable def internalMetricCauchySequenceFormula {α : Type*}
    (omega carrier distance strictLess radii sequence : α) : MembershipLanguage.Formula α :=
  internalFunctionGraphIntoFormula omega carrier sequence ⊓
    (allOne fun i radius => (memAt radius (i radii)).imp
      (exOne fun j cutoff => memAt cutoff (j (i omega)) ⊓
        metricCauchyTailAt (j (i omega)) (j (i distance)) (j (i strictLess))
          (j (i sequence)) cutoff (j radius)))

theorem internalMetricCauchySequenceFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega carrier distance strictLess radii sequence : α) :
    (internalMetricCauchySequenceFormula omega carrier distance strictLess radii sequence).Realize v ↔
      IsInternalMetricCauchySequence M (v omega) (v carrier) (v distance) (v strictLess)
        (v radii) (v sequence) := by
  simp only [internalMetricCauchySequenceFormula, IsInternalMetricCauchySequence,
    internalFunctionGraphIntoFormula_realizes M, IsInternalFunctionGraphInto, IsInternalSequenceIn,
    Formula.realize_inf, realize_allOne M, Formula.realize_imp, realize_exOne M, realize_memAt M,
    realize_metricCauchyTailAt M, Sum.elim_inl, Sum.elim_inr]

/-- The limit belongs to the carrier and, for every supplied radius, every
sequence value at or after some internal cutoff lies within that radius of the limit. -/
def IsInternalMetricSequenceConvergent (M : MembershipModel)
    (omega carrier distance strictLess radii sequence limit : M.Carrier) : Prop :=
  IsInternalSequenceIn M omega carrier sequence ∧ M.mem limit carrier ∧
    ∀ radius : M.Carrier, M.mem radius radii →
      ∃ cutoff : M.Carrier, M.mem cutoff omega ∧
        ∀ i x : M.Carrier,
          IsInternalMetricTailValue M omega sequence cutoff i x →
            IsInternalMetricDistanceLess M distance strictLess x limit radius

private noncomputable def metricConvergentTailAt {α : Type*}
    (omega distance strictLess sequence limit cutoff radius : α) : MembershipLanguage.Formula α :=
  allOne fun i index => allOne fun j x =>
    (metricTailValueAt (j (i omega)) (j (i sequence)) (j (i cutoff)) (j index) x).imp
      (metricDistanceLessAt (j (i distance)) (j (i strictLess)) x (j (i limit)) (j (i radius)))

private theorem realize_metricConvergentTailAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega distance strictLess sequence limit cutoff radius : α) :
    (metricConvergentTailAt omega distance strictLess sequence limit cutoff radius).Realize v ↔
      ∀ i x : M.Carrier,
        IsInternalMetricTailValue M (v omega) (v sequence) (v cutoff) i x →
          IsInternalMetricDistanceLess M (v distance) (v strictLess) x (v limit) (v radius) := by
  simp only [metricConvergentTailAt, realize_allOne M, Formula.realize_imp,
    realize_metricTailValueAt M, realize_metricDistanceLessAt M, Sum.elim_inl, Sum.elim_inr]

/-- First-order syntax for convergence to the represented limit. -/
@[no_expose] noncomputable def internalMetricSequenceConvergentFormula {α : Type*}
    (omega carrier distance strictLess radii sequence limit : α) : MembershipLanguage.Formula α :=
  internalFunctionGraphIntoFormula omega carrier sequence ⊓ (memAt limit carrier ⊓
    allOne fun i radius => (memAt radius (i radii)).imp
      (exOne fun j cutoff => memAt cutoff (j (i omega)) ⊓
        metricConvergentTailAt (j (i omega)) (j (i distance)) (j (i strictLess))
          (j (i sequence)) (j (i limit)) cutoff (j radius)))

theorem internalMetricSequenceConvergentFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega carrier distance strictLess radii sequence limit : α) :
    (internalMetricSequenceConvergentFormula omega carrier distance strictLess radii sequence
      limit).Realize v ↔
      IsInternalMetricSequenceConvergent M (v omega) (v carrier) (v distance) (v strictLess)
        (v radii) (v sequence) (v limit) := by
  simp only [internalMetricSequenceConvergentFormula, IsInternalMetricSequenceConvergent,
    internalFunctionGraphIntoFormula_realizes M, IsInternalFunctionGraphInto, IsInternalSequenceIn,
    Formula.realize_inf, realize_allOne M, Formula.realize_imp, realize_exOne M, realize_memAt M,
    realize_metricConvergentTailAt M, Sum.elim_inl, Sum.elim_inr]

/-- Every represented Cauchy sequence into the carrier converges to a point of the carrier. -/
def IsInternalMetricComplete (M : MembershipModel)
    (omega carrier distance strictLess radii : M.Carrier) : Prop :=
  ∀ sequence : M.Carrier, IsInternalMetricCauchySequence M omega carrier distance strictLess radii sequence →
    ∃ limit : M.Carrier,
      IsInternalMetricSequenceConvergent M omega carrier distance strictLess radii sequence limit

/-- First-order syntax for completeness relative to represented sequence graphs. -/
@[no_expose] noncomputable def internalMetricCompleteFormula {α : Type*}
    (omega carrier distance strictLess radii : α) : MembershipLanguage.Formula α :=
  allOne fun i sequence =>
    (internalMetricCauchySequenceFormula (i omega) (i carrier) (i distance) (i strictLess)
      (i radii) sequence).imp
      (exOne fun j limit => internalMetricSequenceConvergentFormula (j (i omega))
        (j (i carrier)) (j (i distance)) (j (i strictLess)) (j (i radii)) (j sequence) limit)

theorem internalMetricCompleteFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega carrier distance strictLess radii : α) :
    (internalMetricCompleteFormula omega carrier distance strictLess radii).Realize v ↔
      IsInternalMetricComplete M (v omega) (v carrier) (v distance) (v strictLess) (v radii) := by
  simp only [internalMetricCompleteFormula, IsInternalMetricComplete, realize_allOne M,
    Formula.realize_imp, realize_exOne M, internalMetricCauchySequenceFormula_realizes M,
    internalMetricSequenceConvergentFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

end Papers.DixmierSpectra260926319v2.Certificate
