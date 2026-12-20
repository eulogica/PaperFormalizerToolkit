module

public import Papers.DixmierSpectra260926319v2.Certificate.ZFCountableRangePartition
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSigmaForallExists
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSigmaBinaryIntersection

/-!
# Borel closure of the represented equal-range relation

On the square of a represented sequence space, coordinate equality tests
are closed under the countable intersections of countable unions expressing
both inclusions of ranges.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF kuratowskiPair_injective)

def IsInternalCoordinateMatch (M : MembershipModel)
    (i j pair : M.Carrier) : Prop :=
  ∃ f g, M.IsKuratowskiPair f g pair ∧
    ∃ value, InternalFunctionValue M f i value ∧ InternalFunctionValue M g j value

private def orientedCoordinateMatch (M : MembershipModel)
    (reverse : Bool) (i j pair : M.Carrier) : Prop :=
  if reverse then IsInternalCoordinateMatch M j i pair else IsInternalCoordinateMatch M i j pair

private noncomputable def sequenceMatchAt {α : Type*}
    (i j pair : α) : MembershipLanguage.Formula α :=
  exOne fun a f => exOne fun b g =>
    pairAt (b f) g (b (a pair)) ⊓ (exOne fun c value =>
      valueAt (c (b f)) (c (b (a i))) value ⊓ valueAt (c g) (c (b (a j))) value)

private theorem realize_sequenceMatchAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (i j pair : α) :
    (sequenceMatchAt i j pair).Realize valuation ↔
      IsInternalCoordinateMatch M (valuation i) (valuation j) (valuation pair) := by
  simp only [sequenceMatchAt, IsInternalCoordinateMatch, realize_exOne M, Formula.realize_inf,
    realize_pairAt M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def orientedSequenceMatchAt {α : Type*}
    (reverse : Bool) (i j pair : α) : MembershipLanguage.Formula α :=
  if reverse then sequenceMatchAt j i pair else sequenceMatchAt i j pair

private theorem realize_orientedSequenceMatchAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (reverse : Bool) (i j pair : α) :
    (orientedSequenceMatchAt reverse i j pair).Realize valuation ↔
      orientedCoordinateMatch M reverse (valuation i) (valuation j) (valuation pair) := by
  cases reverse <;>
    simp only [orientedSequenceMatchAt, orientedCoordinateMatch, Bool.false_eq_true,
      ↓reduceIte, realize_sequenceMatchAt M]

private noncomputable def matchSetAt {α : Type*}
    (reverse : Bool) (base i j event : α) : MembershipLanguage.Formula α :=
  allOne fun a pair => (memAt pair (a event)).iff
    (memAt pair (a base) ⊓ orientedSequenceMatchAt reverse (a i) (a j) pair)

private theorem realize_matchSetAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (reverse : Bool) (base i j event : α) :
    (matchSetAt reverse base i j event).Realize valuation ↔
      ∀ pair, M.mem pair (valuation event) ↔ M.mem pair (valuation base) ∧
        orientedCoordinateMatch M reverse (valuation i) (valuation j) pair := by
  simp only [matchSetAt, realize_allOne M, Formula.realize_iff, Formula.realize_inf,
    realize_memAt M, realize_orientedSequenceMatchAt M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def matchRowAt {α : Type*}
    (reverse : Bool) (omega base i event : α) : MembershipLanguage.Formula α :=
  allOne fun a pair => (memAt pair (a event)).iff
    (memAt pair (a base) ⊓ (exOne fun b j =>
      memAt j (b (a omega)) ⊓ orientedSequenceMatchAt reverse (b (a i)) j (b pair)))

private theorem realize_matchRowAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (reverse : Bool) (omega base i event : α) :
    (matchRowAt reverse omega base i event).Realize valuation ↔
      ∀ pair, M.mem pair (valuation event) ↔ M.mem pair (valuation base) ∧
        ∃ j, M.mem j (valuation omega) ∧ orientedCoordinateMatch M reverse (valuation i) j pair := by
  simp only [matchRowAt, realize_allOne M, Formula.realize_iff, Formula.realize_inf,
    realize_exOne M, realize_memAt M, realize_orientedSequenceMatchAt M, Sum.elim_inl, Sum.elim_inr]

private theorem match_givenPair (M : MembershipModel) (hZF : SatisfiesZF M)
    {i j pair f g : M.Carrier} (hPair : M.IsKuratowskiPair f g pair) :
    IsInternalCoordinateMatch M i j pair ↔
      ∃ value, InternalFunctionValue M f i value ∧ InternalFunctionValue M g j value := by
  constructor
  · rintro ⟨f', g', hPair', value, hf, hg⟩
    obtain ⟨hF, hG⟩ := kuratowskiPair_injective M hZF hPair' hPair
    subst f'
    subst g'
    exact ⟨value, hf, hg⟩
  · rintro ⟨value, hf, hg⟩
    exact ⟨f, g, hPair, value, hf, hg⟩

private theorem sequenceValue_index_mem (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega target sequence index value : M.Carrier}
    (hSequence : IsInternalSequenceIn M omega target sequence)
    (hValue : InternalFunctionValue M sequence index value) : M.mem index omega := by
  obtain ⟨entry, hMem, hPair⟩ := hValue
  obtain ⟨i, _, hi, hPair'⟩ := hSequence.1.1 entry hMem
  exact (kuratowskiPair_injective M hZF hPair hPair').1.symm ▸ hi

/-- The equal-range relation belongs to any represented sigma family on the
sequence square containing the coordinate equality tests. -/
theorem zfModel_equalRange_in_sigmaFamily (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega target space base family : M.Carrier}
    (hOmega : IsInternalOmega M omega)
    (hSpace : ∀ f, M.mem f space ↔ IsInternalSequenceIn M omega target f)
    (hBase : IsInternalCartesianProduct M space space base)
    (hSigma : IsInternalSigmaFamily M omega base family)
    (hTests : ∀ i, M.mem i omega → ∀ j, M.mem j omega →
      ∃ event, M.mem event family ∧ ∀ pair, M.mem pair event ↔
        M.mem pair base ∧ IsInternalCoordinateMatch M i j pair) :
    ∃ event, M.mem event family ∧ ∀ f g pair, M.IsKuratowskiPair f g pair →
      (M.mem pair event ↔ M.mem f space ∧ M.mem g space ∧ IsInternalSequenceRangeEqual M f g) := by
  have hSide (reverse : Bool) :
      ∃ event, M.mem event family ∧ ∀ pair, M.mem pair event ↔
        M.mem pair base ∧ ∀ i, M.mem i omega →
          ∃ j, M.mem j omega ∧ orientedCoordinateMatch M reverse i j pair := by
    let params : Fin 2 → M.Carrier := ![omega, base]
    exact zfModel_internalSigmaFamily_forallExists M hZF hSigma
      (orientedCoordinateMatch M reverse) params (matchSetAt reverse 1 2 3 4)
      (matchRowAt reverse 0 1 2 3)
      (fun i j event ↦ realize_matchSetAt M (Fin.snoc (Fin.snoc (Fin.snoc params i) j) event)
        reverse 1 2 3 4)
      (fun i event ↦ realize_matchRowAt M (Fin.snoc (Fin.snoc params i) event) reverse 0 1 2 3)
      (fun i hi j hj ↦ by
        cases reverse
        · exact hTests i hi j hj
        · exact hTests j hj i hi)
  obtain ⟨left, hLeft, hLeftAt⟩ := hSide false
  obtain ⟨right, hRight, hRightAt⟩ := hSide true
  obtain ⟨event, hEvent, hEventAt⟩ :=
    zfModel_internalSigmaFamily_binaryIntersection M hZF hOmega hSigma hLeft hRight
  refine ⟨event, hEvent, fun f g pair hPair => ?_⟩
  constructor
  · intro hEventMem
    obtain ⟨hBaseMem, hLeftMem, hRightMem⟩ := (hEventAt pair).mp hEventMem
    obtain ⟨f', g', hf', hg', hPair'⟩ := (hBase pair).mp hBaseMem
    obtain ⟨hF, hG⟩ := kuratowskiPair_injective M hZF hPair' hPair
    subst f'
    subst g'
    have hf := (hSpace f).mp hf'
    have hg := (hSpace g).mp hg'
    refine ⟨hf', hg', fun value => ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, _, hMatch⟩ :=
        ((hLeftAt pair).mp hLeftMem).2 i (sequenceValue_index_mem M hZF hf hi)
      obtain ⟨v, hi', hj⟩ := (match_givenPair M hZF hPair).mp hMatch
      have hEq := graphValue_unique M hf.1 hi' hi
      exact ⟨j, hEq ▸ hj⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, _, hMatch⟩ :=
        ((hRightAt pair).mp hRightMem).2 j (sequenceValue_index_mem M hZF hg hj)
      obtain ⟨v, hi, hj'⟩ := (match_givenPair M hZF hPair).mp hMatch
      have hEq := graphValue_unique M hg.1 hj' hj
      exact ⟨i, hEq ▸ hi⟩
  · rintro ⟨hf', hg', hRange⟩
    have hf := (hSpace f).mp hf'
    have hg := (hSpace g).mp hg'
    have hBaseMem := (hBase pair).mpr ⟨f, g, hf', hg', hPair⟩
    refine (hEventAt pair).mpr ⟨hBaseMem, (hLeftAt pair).mpr ⟨hBaseMem, ?_⟩,
      (hRightAt pair).mpr ⟨hBaseMem, ?_⟩⟩
    · intro i hi
      obtain ⟨value, hF⟩ : ∃ value, InternalFunctionValue M f i value := hf.1.2.1 i hi
      obtain ⟨j, hG⟩ := (hRange value).mp ⟨i, hF⟩
      exact ⟨j, sequenceValue_index_mem M hZF hg hG, (match_givenPair M hZF hPair).mpr ⟨value, hF, hG⟩⟩
    · intro j hj
      obtain ⟨value, hG⟩ : ∃ value, InternalFunctionValue M g j value := hg.1.2.1 j hj
      obtain ⟨i, hF⟩ := (hRange value).mpr ⟨j, hG⟩
      exact ⟨i, sequenceValue_index_mem M hZF hf hF, (match_givenPair M hZF hPair).mpr ⟨value, hF, hG⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
