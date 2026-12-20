module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFPackedSequenceDecoding
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFOmegaOrdinal

/-!
# Model-relative addresses for bounded-depth trees

A represented injection of the omega square into omega encodes a fixed
length tuple of represented numbers by nested pairs. Use equal-length
tuples with a leading tag to distinguish the node kinds. All the tests
are first-order in the model's membership language.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF
  (SatisfiesZF kuratowskiPair_exists kuratowskiPair_unique kuratowskiPair_injective)

universe u

def InternalNumericalPairValue (M : MembershipModel)
    (pairing x y value : M.Carrier) : Prop :=
  ∃ entry, M.IsKuratowskiPair x y entry ∧ InternalFunctionValue M pairing entry value

@[no_expose] noncomputable def internalNumericalPairValueAt {α : Type*}
    (pairing x y value : α) : MembershipLanguage.Formula α :=
  exOne fun lift entry => pairAt (lift x) (lift y) entry ⊓
    valueAt (lift pairing) entry (lift value)

theorem internalNumericalPairValueAt_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (pairing x y value : α) :
    (internalNumericalPairValueAt pairing x y value).Realize valuation ↔
      InternalNumericalPairValue M (valuation pairing) (valuation x) (valuation y)
        (valuation value) := by
  simp only [internalNumericalPairValueAt, InternalNumericalPairValue, realize_exOne M,
    Formula.realize_inf, realize_pairAt M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

theorem zfModel_numericalPairValue_existsUnique (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing x y : M.Carrier}
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing)
    (hx : M.mem x omega) (hy : M.mem y omega) :
    ∃! value, M.mem value omega ∧ InternalNumericalPairValue M pairing x y value := by
  obtain ⟨entry, hEntry⟩ := kuratowskiPair_exists M hZF x y
  have hEntryMem := (hSquare entry).mpr ⟨x, y, hx, hy, hEntry⟩
  obtain ⟨value, hValue⟩ : ∃ v, InternalFunctionValue M pairing entry v :=
    hPairing.1.2.1 entry hEntryMem
  refine ⟨value, ⟨hPairing.2.1 entry value hValue, entry, hEntry, hValue⟩, ?_⟩
  rintro other ⟨_, p, hP, hOther⟩
  have hEq := kuratowskiPair_unique M hZF hP hEntry
  subst p
  exact graphValue_unique M hPairing.1 hOther hValue

theorem zfModel_numericalPairValue_injective (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing x y x' y' value : M.Carrier}
    (hPairing : IsInternalInjection M square omega pairing)
    (h : InternalNumericalPairValue M pairing x y value)
    (h' : InternalNumericalPairValue M pairing x' y' value) : x = x' ∧ y = y' := by
  obtain ⟨entry, hEntry, hValue⟩ := h
  obtain ⟨entry', hEntry', hValue'⟩ := h'
  have hEq := hPairing.2.2 entry entry' value hValue hValue'
  subst entry'
  exact kuratowskiPair_injective M hZF hEntry hEntry'

/-- Fixed-length tuples have a terminator at the represented zero. -/
def InternalNumericalTupleValue (M : MembershipModel) (pairing zero : M.Carrier) :
    {n : ℕ} → (Fin n → M.Carrier) → M.Carrier → Prop
  | 0, _, result => result = zero
  | n + 1, fields, result =>
      ∃ tail, InternalNumericalTupleValue M pairing zero
          (fun j : Fin n => fields j.succ) tail ∧
        InternalNumericalPairValue M pairing (fields 0) tail result

@[no_expose] noncomputable def internalNumericalTupleValueAt :
    (n : ℕ) → {α : Type u} → (pairing zero : α) → (Fin n → α) → α →
      MembershipLanguage.Formula α
  | 0, _, _, zero, _, result => (Term.var result).equal (Term.var zero)
  | n + 1, _, pairing, zero, fields, result =>
      exOne fun lift tail =>
        internalNumericalTupleValueAt n (lift pairing) (lift zero)
          (fun j => lift (fields j.succ)) tail ⊓
        internalNumericalPairValueAt (lift pairing) (lift (fields 0)) tail (lift result)

theorem internalNumericalTupleValueAt_realizes (M : MembershipModel)
    (n : ℕ) {α : Type u} (valuation : α → M.Carrier)
    (pairing zero : α) (fields : Fin n → α) (result : α) :
    (internalNumericalTupleValueAt n pairing zero fields result).Realize valuation ↔
      InternalNumericalTupleValue M (valuation pairing) (valuation zero)
        (valuation ∘ fields) (valuation result) := by
  induction n generalizing α with
  | zero =>
    simp only [internalNumericalTupleValueAt, InternalNumericalTupleValue,
      Formula.realize_equal, Term.realize_var]
  | succ n ih =>
    simp only [internalNumericalTupleValueAt, InternalNumericalTupleValue, realize_exOne M,
      Formula.realize_inf, internalNumericalPairValueAt_realizes M, ih, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr] <;> rfl

private theorem numericalTupleValue_mem_omega (M : MembershipModel)
    {omega square pairing zero result : M.Carrier} {n : ℕ} {fields : Fin n → M.Carrier}
    (hPairing : IsInternalInjection M square omega pairing) (hZero : M.mem zero omega)
    (h : InternalNumericalTupleValue M pairing zero fields result) : M.mem result omega := by
  cases n with
  | zero =>
    change result = zero at h
    exact h.symm ▸ hZero
  | succ n =>
    obtain ⟨_, _, entry, _, hResult⟩ := h
    exact hPairing.2.1 entry result hResult

/-- The coded tuple is a represented natural. -/
theorem zfModel_numericalTupleValue_existsUnique (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing zero : M.Carrier} {n : ℕ} (fields : Fin n → M.Carrier)
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing)
    (hZero : M.mem zero omega) (hFields : ∀ i, M.mem (fields i) omega) :
    ∃! result, M.mem result omega ∧ InternalNumericalTupleValue M pairing zero fields result := by
  induction n with
  | zero =>
    exact ⟨zero, ⟨hZero, rfl⟩, fun _ h => h.2⟩
  | succ n ih =>
    obtain ⟨tail, hTail, hTailUnique⟩ := ih (fun i => fields i.succ) (fun i => hFields i.succ)
    obtain ⟨result, hResult, hResultUnique⟩ :=
      zfModel_numericalPairValue_existsUnique M hZF hSquare hPairing (hFields 0) hTail.1
    refine ⟨result, ⟨hResult.1, tail, hTail.2, hResult.2⟩, ?_⟩
    rintro other ⟨hOther, tail', hTail', hOtherValue⟩
    have hEq := hTailUnique tail' ⟨numericalTupleValue_mem_omega M hPairing hZero hTail', hTail'⟩
    subst tail'
    exact hResultUnique other ⟨hOther, hOtherValue⟩

/-- Two equal-length addresses with the same numerical code agree in every field. -/
theorem zfModel_numericalTupleValue_injective (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing zero : M.Carrier} {n : ℕ}
    (fields fields' : Fin n → M.Carrier) (result : M.Carrier)
    (hPairing : IsInternalInjection M square omega pairing)
    (h : InternalNumericalTupleValue M pairing zero fields result)
    (h' : InternalNumericalTupleValue M pairing zero fields' result) : fields = fields' := by
  induction n generalizing result with
  | zero =>
    exact funext fun i => i.elim0
  | succ n ih =>
    obtain ⟨tail, hTail, hp⟩ := h
    obtain ⟨tail', hTail', hp'⟩ := h'
    obtain ⟨hHead, hEq⟩ := zfModel_numericalPairValue_injective M hZF hPairing hp hp'
    subst tail'
    have hTails := ih (fun i => fields i.succ) (fun i => fields' i.succ) tail hTail hTail'
    exact funext (Fin.cases hHead (fun i => congrFun hTails i))

/-- Any fixed finite supply of distinct natural tags is available in the model.
Only the displayed finitely many objects are used as formula parameters. -/
theorem zfModel_finiteOmegaTags (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega : M.Carrier} (hOmega : IsInternalOmega M omega) (n : ℕ) :
    ∃ tags : Fin n → M.Carrier, Function.Injective tags ∧ ∀ i, M.mem (tags i) omega := by
  classical
  obtain ⟨zero, _, hZero⟩ := hOmega.1.1
  let N := {x : M.Carrier // M.mem x omega}
  let next (x : N) : N :=
    ⟨Classical.choose (hOmega.1.2 x.val x.property),
      (Classical.choose_spec (hOmega.1.2 x.val x.property)).2⟩
  let number : ℕ → N := Nat.rec ⟨zero, hZero⟩ (fun _ x => next x)
  have hStep (k : ℕ) : M.mem (number k).val (number (k + 1)).val := by
    change M.mem (number k).val (next (number k)).val
    exact ((Classical.choose_spec (hOmega.1.2 (number k).val (number k).property)).1
      (number k).val).mpr (Or.inr rfl)
  have hLt {i j : ℕ} (hij : i < j) : M.mem (number i).val (number j).val := by
    induction j generalizing i with
    | zero => exact (Nat.not_lt_zero i hij).elim
    | succ k ih =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | hEq
      · have hOrdinal := (zfModel_internalOmega_member_ordinal_subset M hZF hOmega
          (number (k + 1)).property).1
        exact hOrdinal.1 (number k).val (hStep k) (number i).val (ih h)
      · rw [hEq]
        exact hStep k
  refine ⟨fun i => (number i.val).val, ?_, fun i => (number i.val).property⟩
  intro i j hEq
  change (number i.val).val = (number j.val).val at hEq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hMem := hLt h
    rw [hEq] at hMem
    exact (zfModel_internalMem_irrefl M hZF (number j.val).val hMem).elim
  · exact h
  · have hMem := hLt h
    rw [← hEq] at hMem
    exact (zfModel_internalMem_irrefl M hZF (number i.val).val hMem).elim

end Papers.DixmierSpectra260926319v2.Certificate
