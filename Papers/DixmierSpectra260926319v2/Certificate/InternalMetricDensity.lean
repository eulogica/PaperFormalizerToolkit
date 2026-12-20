module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalEnumeratedMetricBalls

/-!
# Density for represented distance and order graphs

A represented sequence meets a ball when some value at a model natural
belongs to that ball. The formula expresses this condition directly using
the supplied distance and strict-order graphs and the supplied set of radii.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

/-- The sequence belongs to the carrier and has a value within every specified ball.
The distance is evaluated from the sequence value to the center. -/
def IsInternalMetricDenseSequence (M : MembershipModel)
    (omega carrier distance strictLess radii sequence : M.Carrier) : Prop :=
  IsInternalSequenceIn M omega carrier sequence ∧
    ∀ center : M.Carrier, M.mem center carrier →
      ∀ radius : M.Carrier, M.mem radius radii →
        ∃ i : M.Carrier, M.mem i omega ∧
          ∃ y : M.Carrier, InternalFunctionValue M sequence i y ∧
            ∃ d : M.Carrier, InternalBinaryOperationValue M distance y center d ∧
              InternalRelation M strictLess d radius

private noncomputable def metricSequenceHitAt {α : Type*}
    (omega distance strictLess sequence center radius : α) : MembershipLanguage.Formula α :=
  exOne fun i index => memAt index (i omega) ⊓
    exOne fun j value => valueAt (j (i sequence)) (j index) value ⊓
      exOne fun k d => binaryValueAt (k (j (i distance))) (k value) (k (j (i center))) d ⊓
        valueAt (k (j (i strictLess))) d (k (j (i radius)))

private theorem realize_metricSequenceHitAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega distance strictLess sequence center radius : α) :
    (metricSequenceHitAt omega distance strictLess sequence center radius).Realize v ↔
      ∃ i : M.Carrier, M.mem i (v omega) ∧
        ∃ y : M.Carrier, InternalFunctionValue M (v sequence) i y ∧
          ∃ d : M.Carrier, InternalBinaryOperationValue M (v distance) y (v center) d ∧
            InternalRelation M (v strictLess) d (v radius) := by
  simp only [metricSequenceHitAt, realize_exOne M, Formula.realize_inf, realize_memAt M,
    realize_valueAt M, realize_binaryValueAt M, Sum.elim_inl, Sum.elim_inr,
    InternalFunctionValue, InternalRelation,
    ForcingSemantics.IsKuratowskiPair, ForcingSemantics.IsSingleton, ForcingSemantics.IsUnorderedPair,
    MembershipModel.IsKuratowskiPair, MembershipModel.IsUnorderedPair]

/-- A first-order formula for density of the represented sequence. -/
@[no_expose] noncomputable def internalMetricDenseSequenceFormula {α : Type*}
    (omega carrier distance strictLess radii sequence : α) : MembershipLanguage.Formula α :=
  internalFunctionGraphIntoFormula omega carrier sequence ⊓
    (allOne fun i center => (memAt center (i carrier)).imp
      (allOne fun j radius => (memAt radius (j (i radii))).imp
        (metricSequenceHitAt (j (i omega)) (j (i distance)) (j (i strictLess))
          (j (i sequence)) (j center) radius)))

theorem internalMetricDenseSequenceFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega carrier distance strictLess radii sequence : α) :
    (internalMetricDenseSequenceFormula omega carrier distance strictLess radii sequence).Realize v ↔
      IsInternalMetricDenseSequence M (v omega) (v carrier) (v distance) (v strictLess)
        (v radii) (v sequence) := by
  simp only [internalMetricDenseSequenceFormula, IsInternalMetricDenseSequence,
    Formula.realize_inf, internalFunctionGraphIntoFormula_realizes M, IsInternalFunctionGraphInto,
    IsInternalSequenceIn, realize_allOne M, Formula.realize_imp, realize_memAt M,
    realize_metricSequenceHitAt M, Sum.elim_inl, Sum.elim_inr]

/-- Some value of the represented sequence belongs to the specified represented set. -/
def InternalSequenceHits (M : MembershipModel) (omega sequence target : M.Carrier) : Prop :=
  ∃ i y : M.Carrier, M.mem i omega ∧ InternalFunctionValue M sequence i y ∧ M.mem y target

/-- Density is equivalent to hitting each represented ball with a center in the carrier
and radius in the supplied radius set. -/
theorem zfcModel_internalMetricDenseSequence_iff_hitsBalls (Z : ZFCModel)
    {omega carrier distance strictLess radii sequence : Z.1.Carrier} :
    IsInternalMetricDenseSequence Z.1 omega carrier distance strictLess radii sequence ↔
      IsInternalSequenceIn Z.1 omega carrier sequence ∧
        ∀ center radius ball : Z.1.Carrier, Z.1.mem center carrier → Z.1.mem radius radii →
          IsInternalMetricBall Z.1 carrier distance strictLess center radius ball →
          InternalSequenceHits Z.1 omega sequence ball := by
  constructor
  · rintro ⟨hSequence, hDense⟩
    refine ⟨hSequence, ?_⟩
    intro center radius ball hc hr hBall
    obtain ⟨i, hi, y, hy, d, hDistance, hLess⟩ := hDense center hc radius hr
    exact ⟨i, y, hi, hy, (hBall y).mpr ⟨hSequence.2 i y hy, d, hDistance, hLess⟩⟩
  · rintro ⟨hSequence, hHits⟩
    refine ⟨hSequence, ?_⟩
    intro center hc radius hr
    obtain ⟨ball, hBall, _⟩ := zfcModel_internalMetricBall Z carrier distance strictLess center radius
    obtain ⟨i, y, hi, hy, hMem⟩ := hHits center radius ball hc hr hBall
    obtain ⟨_, d, hDistance, hLess⟩ := (hBall y).mp hMem
    exact ⟨i, hi, y, hy, d, hDistance, hLess⟩

/-- For the exact represented family of these balls, density is equivalent
to hitting every member of that family. -/
theorem zfcModel_internalMetricDenseSequence_iff_hitsBallFamily (Z : ZFCModel)
    {omega carrier distance strictLess radii sequence balls : Z.1.Carrier}
    (hFamily : IsInternalMetricBallFamily Z.1 carrier distance strictLess carrier radii balls) :
    IsInternalMetricDenseSequence Z.1 omega carrier distance strictLess radii sequence ↔
      IsInternalSequenceIn Z.1 omega carrier sequence ∧
        ∀ ball : Z.1.Carrier, Z.1.mem ball balls → InternalSequenceHits Z.1 omega sequence ball := by
  refine (zfcModel_internalMetricDenseSequence_iff_hitsBalls Z).trans (and_congr Iff.rfl ?_)
  constructor
  · intro hHits ball hb
    obtain ⟨center, hc, radius, hr, hBall⟩ := (hFamily ball).mp hb
    exact hHits center radius ball hc hr hBall
  · intro hHits center radius ball hc hr hBall
    exact hHits ball ((hFamily ball).mpr ⟨center, hc, radius, hr, hBall⟩)

end Papers.DixmierSpectra260926319v2.Certificate
