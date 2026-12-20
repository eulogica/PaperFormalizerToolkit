module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFBorelSequenceRange

/-! Coordinate equality is the intersection of the agreement events for all bits. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF kuratowskiPair_injective)

def IsInternalSequenceBit (M : MembershipModel)
    (second : Bool) (index bit pair : M.Carrier) : Prop :=
  ∃ f g, M.IsKuratowskiPair f g pair ∧
    ∃ value, InternalFunctionValue M (if second then g else f) index value ∧ M.mem bit value

@[no_expose] noncomputable def internalSequenceBitFormula {α : Type*}
    (second : Bool) (index bit pair : α) : MembershipLanguage.Formula α :=
  exOne fun a f => exOne fun b g =>
    pairAt (b f) g (b (a pair)) ⊓ (exOne fun c value =>
      valueAt (if second then c g else c (b f)) (c (b (a index))) value ⊓
        memAt (c (b (a bit))) value)

theorem internalSequenceBitFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (second : Bool) (index bit pair : α) :
    (internalSequenceBitFormula second index bit pair).Realize valuation ↔
      IsInternalSequenceBit M second (valuation index) (valuation bit) (valuation pair) := by
  cases second <;> simp [internalSequenceBitFormula, IsInternalSequenceBit, realize_exOne M,
    Formula.realize_inf, realize_pairAt M, realize_valueAt M, realize_memAt M]

private noncomputable def bitAgreementSetAt {α : Type*}
    (base i j bit event : α) : MembershipLanguage.Formula α :=
  allOne fun lift pair => (memAt pair (lift event)).iff
    (memAt pair (lift base) ⊓
      ((internalSequenceBitFormula false (lift i) (lift bit) pair).iff
        (internalSequenceBitFormula true (lift j) (lift bit) pair)))

private theorem realize_bitAgreementSetAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (base i j bit event : α) :
    (bitAgreementSetAt base i j bit event).Realize valuation ↔
      ∀ pair, M.mem pair (valuation event) ↔ M.mem pair (valuation base) ∧
        (IsInternalSequenceBit M false (valuation i) (valuation bit) pair ↔
          IsInternalSequenceBit M true (valuation j) (valuation bit) pair) := by
  simp only [bitAgreementSetAt, realize_allOne M, Formula.realize_iff, Formula.realize_inf,
    realize_memAt M, internalSequenceBitFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

private theorem sigmaFamily_binaryUnion (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega base family left right : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hSigma : IsInternalSigmaFamily M omega base family)
    (hLeft : M.mem left family) (hRight : M.mem right family) :
    ∃ event, M.mem event family ∧
      ∀ x, M.mem x event ↔ M.mem x base ∧ (M.mem x left ∨ M.mem x right) := by
  obtain ⟨leftCompl, hLeftCompl, hLC⟩ := hSigma.2.2.1 left hLeft
  obtain ⟨rightCompl, hRightCompl, hRC⟩ := hSigma.2.2.1 right hRight
  obtain ⟨intersection, hIntersection, hInter⟩ :=
    zfModel_internalSigmaFamily_binaryIntersection M hZF hOmega hSigma hLeftCompl hRightCompl
  obtain ⟨event, hEvent, hCompl⟩ := hSigma.2.2.1 intersection hIntersection
  refine ⟨event, hEvent, fun x => (hCompl x).trans ?_⟩
  rw [hInter x, hLC x, hRC x]
  by_cases hBase : M.mem x base <;> by_cases hL : M.mem x left <;>
    by_cases hR : M.mem x right <;> simp [hBase, hL, hR]

private theorem sequenceBit_givenPair (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega target pair f g i j x y bit : M.Carrier}
    (hPair : M.IsKuratowskiPair f g pair)
    (hf : IsInternalSequenceIn M omega target f) (hg : IsInternalSequenceIn M omega target g)
    (hF : InternalFunctionValue M f i x) (hG : InternalFunctionValue M g j y) :
    (IsInternalSequenceBit M false i bit pair ↔ M.mem bit x) ∧
      (IsInternalSequenceBit M true j bit pair ↔ M.mem bit y) := by
  constructor
  · constructor
    · rintro ⟨f', g', hPair', v, hv, hBit⟩
      obtain ⟨hF', _⟩ := kuratowskiPair_injective M hZF hPair' hPair
      subst f'
      exact (graphValue_unique M hf.1 hv hF) ▸ hBit
    · intro hBit
      exact ⟨f, g, hPair, x, hF, hBit⟩
  · constructor
    · rintro ⟨f', g', hPair', v, hv, hBit⟩
      obtain ⟨_, hG'⟩ := kuratowskiPair_injective M hZF hPair' hPair
      subst g'
      exact (graphValue_unique M hg.1 hv hG) ▸ hBit
    · intro hBit
      exact ⟨f, g, hPair, y, hG, hBit⟩

/-- A represented sigma family containing the bit cylinders contains the coordinate diagonals. -/
theorem zfModel_coordinateMatch_in_sigmaFamily (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega target space base family : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hTarget : M.IsPowerSet omega target)
    (hSpace : ∀ f, M.mem f space ↔ IsInternalSequenceIn M omega target f)
    (hSquare : IsInternalCartesianProduct M space space base)
    (hSigma : IsInternalSigmaFamily M omega base family)
    (hBits : ∀ second i, M.mem i omega → ∀ bit, M.mem bit omega →
      ∃ event, M.mem event family ∧ ∀ pair, M.mem pair event ↔
        M.mem pair base ∧ IsInternalSequenceBit M second i bit pair)
    {i j : M.Carrier} (hi : M.mem i omega) (hj : M.mem j omega) :
    ∃ event, M.mem event family ∧ ∀ pair, M.mem pair event ↔
      M.mem pair base ∧ IsInternalCoordinateMatch M i j pair := by
  classical
  let formula : MembershipLanguage.Formula (Fin 5) := bitAgreementSetAt 0 1 2 3 4
  let params : Fin 3 → M.Carrier := ![base, i, j]
  let R (bit event : M.Carrier) := ∀ pair, M.mem pair event ↔ M.mem pair base ∧
    (IsInternalSequenceBit M false i bit pair ↔ IsInternalSequenceBit M true j bit pair)
  have hAt (bit event : M.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params bit) event) ↔ R bit event :=
    realize_bitAgreementSetAt M (Fin.snoc (Fin.snoc params bit) event) 0 1 2 3 4
  have hBitsAgree (bit : M.Carrier) (hBit : M.mem bit omega) :
      ∃ event, M.mem event family ∧ R bit event := by
    obtain ⟨left, hLeft, hLeftAt⟩ := hBits false i hi bit hBit
    obtain ⟨right, hRight, hRightAt⟩ := hBits true j hj bit hBit
    obtain ⟨leftCompl, hLC, hLCAt⟩ := hSigma.2.2.1 left hLeft
    obtain ⟨rightCompl, hRC, hRCAt⟩ := hSigma.2.2.1 right hRight
    obtain ⟨bothOnes, hOnes, hOnesAt⟩ :=
      zfModel_internalSigmaFamily_binaryIntersection M hZF hOmega hSigma hLeft hRight
    obtain ⟨bothZeros, hZeros, hZerosAt⟩ :=
      zfModel_internalSigmaFamily_binaryIntersection M hZF hOmega hSigma hLC hRC
    obtain ⟨event, hEvent, hEventAt⟩ := sigmaFamily_binaryUnion M hZF hOmega hSigma hOnes hZeros
    refine ⟨event, hEvent, fun pair => (hEventAt pair).trans ?_⟩
    rw [hOnesAt pair, hZerosAt pair, hLCAt pair, hRCAt pair, hLeftAt pair, hRightAt pair]
    by_cases hp : M.mem pair base <;> by_cases hL : IsInternalSequenceBit M false i bit pair <;>
      by_cases hR : IsInternalSequenceBit M true j bit pair <;> simp [hp, hL, hR]
  obtain ⟨sequence, hSequence, hLookup⟩ := zfModel_graphOfRealizedFunction M hZF omega formula
    params R hAt (by
      intro bit hBit
      obtain ⟨event, _, hEvent⟩ := hBitsAgree bit hBit
      exact ⟨event, hEvent, fun other hOther =>
        hZF.extensionality other event fun pair ↦ (hOther pair).trans (hEvent pair).symm⟩)
  have hSequenceInto : IsInternalSequenceIn M omega family sequence := by
    refine ⟨hSequence, ?_⟩
    intro bit event hValue
    obtain ⟨hBit, hExact⟩ := (hLookup bit event).mp hValue
    obtain ⟨other, hOther, hOtherAt⟩ := hBitsAgree bit hBit
    exact (hZF.extensionality other event fun pair ↦
      (hOtherAt pair).trans (hExact pair).symm) ▸ hOther
  obtain ⟨event, hEvent, hEventAt⟩ :=
    zfModel_internalSigmaFamily_sequenceIntersection M hZF hSigma hSequenceInto
  refine ⟨event, hEvent, fun pair => ?_⟩
  have hAgreement : M.mem pair event ↔ M.mem pair base ∧
      ∀ bit, M.mem bit omega →
        (IsInternalSequenceBit M false i bit pair ↔ IsInternalSequenceBit M true j bit pair) := by
    constructor
    · intro hMem
      obtain ⟨hb, hall⟩ := (hEventAt pair).mp hMem
      refine ⟨hb, fun bit hBit => ?_⟩
      obtain ⟨cell, hCell⟩ : ∃ cell, InternalFunctionValue M sequence bit cell :=
        hSequence.2.1 bit hBit
      exact ((((hLookup bit cell).mp hCell).2 pair).mp (hall bit cell hBit hCell)).2
    · rintro ⟨hb, hall⟩
      refine (hEventAt pair).mpr ⟨hb, fun bit cell hBit hCell => ?_⟩
      exact (((hLookup bit cell).mp hCell).2 pair).mpr ⟨hb, hall bit hBit⟩
  have hMatch (hb : M.mem pair base) :
      (∀ bit, M.mem bit omega →
        (IsInternalSequenceBit M false i bit pair ↔ IsInternalSequenceBit M true j bit pair)) ↔
      IsInternalCoordinateMatch M i j pair := by
    obtain ⟨f, g, hfMem, hgMem, hPair⟩ := (hSquare pair).mp hb
    have hf := (hSpace f).mp hfMem
    have hg := (hSpace g).mp hgMem
    obtain ⟨x, hx⟩ : ∃ x, InternalFunctionValue M f i x := hf.1.2.1 i hi
    obtain ⟨y, hy⟩ : ∃ y, InternalFunctionValue M g j y := hg.1.2.1 j hj
    have hTest (bit : M.Carrier) := sequenceBit_givenPair M hZF (bit := bit) hPair hf hg hx hy
    constructor
    · intro hall
      have hEq : x = y := by
        apply hZF.extensionality
        intro bit
        constructor
        · intro hxBit
          have hBit := (hTarget x).mp (hf.2 i x hx) bit hxBit
          exact (hTest bit).2.mp ((hall bit hBit).mp ((hTest bit).1.mpr hxBit))
        · intro hyBit
          have hBit := (hTarget y).mp (hg.2 j y hy) bit hyBit
          exact (hTest bit).1.mp ((hall bit hBit).mpr ((hTest bit).2.mpr hyBit))
      exact ⟨f, g, hPair, x, hx, hEq.symm ▸ hy⟩
    · rintro ⟨f', g', hPair', z, hzF, hzG⟩ bit _
      obtain ⟨hF, hG⟩ := kuratowskiPair_injective M hZF hPair' hPair
      subst f'
      subst g'
      have hEq : x = y := (graphValue_unique M hf.1 hx hzF).trans
        (graphValue_unique M hg.1 hzG hy)
      have hMem : M.mem bit x ↔ M.mem bit y := by rw [hEq]
      exact (hTest bit).1.trans (hMem.trans (hTest bit).2.symm)
  exact hAgreement.trans ⟨fun ⟨hb, h⟩ => ⟨hb, (hMatch hb).mp h⟩,
    fun ⟨hb, h⟩ => ⟨hb, (hMatch hb).mpr h⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
