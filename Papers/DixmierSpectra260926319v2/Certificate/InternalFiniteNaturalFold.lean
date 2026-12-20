module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalPairing
public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaRecursionGraph

/-!
# A fold of a represented sequence of model naturals

Starting from zero, the fold reads the source graph at the current index.
A missing lookup supplies zero. The next value is the successor of the
triangular code of the current value paired with the input value.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective
    zfcModel_kuratowskiPair_unique)

/-- Read an entry of the represented source graph, with zero as the default. -/
def IsInternalNaturalSequenceRead (M : MembershipModel)
    (source zero i a : M.Carrier) : Prop :=
  InternalFunctionValue M source i a ∨
    a = zero ∧ ¬ (∃ b : M.Carrier, InternalFunctionValue M source i b)

private noncomputable def finiteNaturalFoldReadAt {α : Type*} (source zero i a : α) :
    MembershipLanguage.Formula α :=
  valueAt source i a ⊔ ((Term.var a).equal (Term.var zero) ⊓
    (exOne fun lift b => valueAt (lift source) (lift i) b).not)

private theorem finiteNaturalFoldReadAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (source zero i a : α) :
    (finiteNaturalFoldReadAt source zero i a).Realize v ↔
      IsInternalNaturalSequenceRead M (v source) (v zero) (v i) (v a) := by
  simp only [finiteNaturalFoldReadAt, IsInternalNaturalSequenceRead, Formula.realize_sup,
    Formula.realize_inf, Formula.realize_equal, Term.realize_var, Formula.realize_not,
    realize_exOne M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

/-- Pair the current value with the input value, then take the successor of the pair code. -/
def IsInternalFiniteNaturalFoldStep (M : MembershipModel)
    (omega zero source i current next : M.Carrier) : Prop :=
  ∃ a pair code : M.Carrier,
    IsInternalNaturalSequenceRead M source zero i a ∧ M.IsKuratowskiPair current a pair ∧
      IsInternalNaturalPairCode M omega zero pair code ∧ M.IsSuccessor code next

/-- The fold step has parameters omega, zero and source, followed by index, current and next. -/
@[no_expose] noncomputable def internalFiniteNaturalFoldStepFormula :
    MembershipLanguage.Formula (Fin 3 ⊕ Fin 3) :=
  exOne fun liftRead a => exOne fun liftPair pair => exOne fun liftCode code =>
    let liftOld := liftCode ∘ liftPair ∘ liftRead
    let a' := liftCode (liftPair a)
    let pair' := liftCode pair
    finiteNaturalFoldReadAt (liftOld (Sum.inl 2)) (liftOld (Sum.inl 1)) (liftOld (Sum.inr 0)) a' ⊓
      (pairAt (liftOld (Sum.inr 1)) a' pair' ⊓
        (naturalPairCodeAt (liftOld (Sum.inl 0)) (liftOld (Sum.inl 1)) pair' code ⊓
          recursionPrefixSuccessorAt code (liftOld (Sum.inr 2))))

theorem internalFiniteNaturalFoldStepFormula_realizes (M : MembershipModel)
    (omega zero source i current next : M.Carrier) :
    internalFiniteNaturalFoldStepFormula.Realize
        (Sum.elim ![omega, zero, source] ![i, current, next]) ↔
      IsInternalFiniteNaturalFoldStep M omega zero source i current next := by
  simp only [internalFiniteNaturalFoldStepFormula, IsInternalFiniteNaturalFoldStep,
    realize_exOne M, Formula.realize_inf, finiteNaturalFoldReadAt_realizes M, realize_pairAt M,
    naturalPairCodeAt_realizes M, recursionPrefixSuccessorAt_realizes M, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr] <;> rfl

private theorem naturalFold_zero_mem (Z : ZFCModel) {omega zero : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero) : Z.1.mem zero omega := by
  obtain ⟨e, he, heOmega⟩ := hOmega.1.1
  have heq : e = zero := Z.2.extensionality e zero fun x =>
    ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
  exact heq ▸ heOmega

private theorem naturalFold_read_existsUnique (Z : ZFCModel)
    {omega zero n source : Z.1.Carrier} (hZeroOmega : Z.1.mem zero omega)
    (hSequence : IsInternalSequenceIn Z.1 n omega source) (i : Z.1.Carrier) :
    ∃! a : Z.1.Carrier, Z.1.mem a omega ∧ IsInternalNaturalSequenceRead Z.1 source zero i a := by
  classical
  by_cases hHas : ∃ a : Z.1.Carrier, InternalFunctionValue Z.1 source i a
  · obtain ⟨a, ha⟩ := hHas
    refine ⟨a, ⟨hSequence.2 i a ha, Or.inl ha⟩, ?_⟩
    rintro b ⟨_, hb | ⟨_, hMissing⟩⟩
    · exact graphValue_unique Z.1 hSequence.1 hb ha
    · exact (hMissing ⟨a, ha⟩).elim
  · refine ⟨zero, ⟨hZeroOmega, Or.inr ⟨rfl, hHas⟩⟩, ?_⟩
    rintro b ⟨_, hb | ⟨hb, _⟩⟩
    · exact (hHas ⟨b, hb⟩).elim
    · exact hb

private theorem naturalFold_pairCode (Z : ZFCModel) {omega zero a b pair : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (ha : Z.1.mem a omega) (hb : Z.1.mem b omega) (hPair : Z.1.IsKuratowskiPair a b pair) :
    ∃ code : Z.1.Carrier, Z.1.mem code omega ∧ IsInternalNaturalPairCode Z.1 omega zero pair code ∧
      ∀ c : Z.1.Carrier, IsInternalNaturalPairCode Z.1 omega zero pair c → c = code := by
  obtain ⟨s, hSum, hSumUnique⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero ha hb
  obtain ⟨t, hTri, hTriUnique⟩ :=
    zfcModel_internalNaturalTriangular_existsUnique Z hOmega hZero hSum.2.2.1
  obtain ⟨code, hCode, hCodeUnique⟩ :=
    zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hTri.2.1 ha
  refine ⟨code, hCode.2.2.1, ⟨a, b, hPair, s, hSum, t, hTri, hCode⟩, ?_⟩
  rintro c ⟨a', b', hPair', s', hSum', t', hTri', hCode'⟩
  obtain ⟨haEq, hbEq⟩ := zfcModel_kuratowskiPair_injective Z hPair' hPair
  subst a'
  subst b'
  have hsEq : s' = s := hSumUnique s' hSum'
  subst s'
  have htEq : t' = t := hTriUnique t' hTri'
  subst t'
  exact hCodeUnique c hCode'

/-- Every carrier index and current model natural determine one next model natural. -/
theorem zfcModel_internalFiniteNaturalFold_step_existsUnique (Z : ZFCModel)
    {omega zero n source : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hSequence : IsInternalSequenceIn Z.1 n omega source)
    (i current : Z.1.Carrier) (hCurrent : Z.1.mem current omega) :
    ∃! next : Z.1.Carrier, Z.1.mem next omega ∧
      IsInternalFiniteNaturalFoldStep Z.1 omega zero source i current next := by
  have hZeroOmega := naturalFold_zero_mem Z hOmega hZero
  obtain ⟨a, ⟨haOmega, hRead⟩, hReadUnique⟩ :=
    naturalFold_read_existsUnique Z hZeroOmega hSequence i
  obtain ⟨pair, hPair⟩ := zfcModel_kuratowskiPair_exists Z current a
  obtain ⟨code, hCodeOmega, hCode, hCodeUnique⟩ :=
    naturalFold_pairCode Z hOmega hZero hCurrent haOmega hPair
  obtain ⟨next, hSucc, hNextOmega⟩ := hOmega.1.2 code hCodeOmega
  refine ⟨next, ⟨hNextOmega, a, pair, code, hRead, hPair, hCode, hSucc⟩, ?_⟩
  rintro b ⟨_, a', pair', code', hRead', hPair', hCode', hSucc'⟩
  have ha'Omega : Z.1.mem a' omega := by
    rcases hRead' with hLookup | ⟨hEq, _⟩
    · exact hSequence.2 i a' hLookup
    · exact hEq.symm ▸ hZeroOmega
  have haEq : a' = a := hReadUnique a' ⟨ha'Omega, hRead'⟩
  subst a'
  have hPairEq : pair' = pair := zfcModel_kuratowskiPair_unique Z hPair' hPair
  subst pair'
  have hCodeEq : code' = code := hCodeUnique code' hCode'
  subst code'
  exact Z.2.extensionality b next fun x => (hSucc' x).trans (hSucc x).symm

/-- The model contains the full fold graph on its omega, initialized at zero. -/
theorem zfcModel_internalFiniteNaturalFold_graphExists (Z : ZFCModel)
    {omega zero n source : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hSequence : IsInternalSequenceIn Z.1 n omega source) :
    ∃ graph : Z.1.Carrier,
      IsInternalOmegaRecursionGraph Z.1 internalFiniteNaturalFoldStepFormula ![omega, zero, source]
        omega omega zero zero graph ∧
      ∀ i a : Z.1.Carrier, InternalFunctionValue Z.1 graph i a ↔ Z.1.mem i omega ∧
        IsInternalFiniteRecursionPrefixValue Z.1 internalFiniteNaturalFoldStepFormula
          ![omega, zero, source] omega zero zero i a := by
  apply zfcModel_internalOmegaRecursion_graphExists Z hOmega hZero
    (naturalFold_zero_mem Z hOmega hZero) internalFiniteNaturalFoldStepFormula ![omega, zero, source]
  intro i a _hi ha
  obtain ⟨b, ⟨hbOmega, hStep⟩, hUnique⟩ :=
    zfcModel_internalFiniteNaturalFold_step_existsUnique Z hOmega hZero hSequence i a ha
  refine ⟨b, ⟨hbOmega, (internalFiniteNaturalFoldStepFormula_realizes Z.1 omega zero source i a b).mpr
    hStep⟩, ?_⟩
  rintro c ⟨hcOmega, hc⟩
  exact hUnique c ⟨hcOmega,
    (internalFiniteNaturalFoldStepFormula_realizes Z.1 omega zero source i a c).mp hc⟩

end Papers.DixmierSpectra260926319v2.Certificate
