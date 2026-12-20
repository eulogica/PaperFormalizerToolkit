module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFEqualRangeRecordNormalization
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFEqualRangeCodeValidity
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFEqualRangeTreeEvaluation
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFCodeNumerals
import Mathlib.Tactic.FinCases

/-! The represented real decodes to the exact bounded equal-range tree. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF kuratowskiPair_injective)

private theorem numericalPairValue_arguments_mem (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing i j index : M.Carrier}
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing)
    (h : InternalNumericalPairValue M pairing i j index) : M.mem i omega ∧ M.mem j omega := by
  obtain ⟨entry, hp, graphEntry, hGraphEntry, hPair⟩ := h
  obtain ⟨entry', _, hEntry', hPair'⟩ := hPairing.1.1 graphEntry hGraphEntry
  have hEq := (kuratowskiPair_injective M hZF hPair' hPair).1
  subst entry'
  obtain ⟨i', j', hi, hj, hp'⟩ := (hSquare entry).mp hEntry'
  obtain ⟨rfl, rfl⟩ := kuratowskiPair_injective M hZF hp' hp
  exact ⟨hi, hj⟩

/-- The real formed by Separation realizes the appropriate operator, all
and only the children, and the right clopen atom at every node. -/
theorem zfModel_equalRangeTreeReal
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals square pairing zero : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.mem zero omega)
    (hEmpty : M.IsEmptySet zero) (hReals : M.IsPowerSet omega reals)
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing)
    (hPairLookup : ∀ pair index, InternalFunctionValue M pairing pair index ↔
      M.mem pair square ∧ IsInternalNaturalPairCode M omega zero pair index) :
    ∃ code, M.mem code reals ∧ ∃ codeTags : InternalBorelCodeTags M omega,
      (∀ t, IsInternalCodeNumeral M t.val (codeTags.tag t)) ∧
      ∃ tree : EqualRangeTreeAddressing M omega codeTags pairing zero code,
        tree.address EqualRangeTreeNode.root = zero := by
  obtain ⟨tags, hTags, hNumerals⟩ := zfModel_finiteOmegaCodeNumerals M hZF hOmega 5
  have hTagsMem (t : Fin 5) := (hNumerals t).1
  obtain ⟨address, hInjective, hAddressMem, hLookup⟩ :=
    zfModel_equalRangeTreeNumericalAddresses M hZF hSquare hPairing hZero hTags hTagsMem
  obtain ⟨code, hCode, hRecord⟩ :=
    zfModel_equalRangeRecordReal M hZF hReals hSquare hPairing zero tags
  let codeTags : InternalBorelCodeTags M omega :=
    { tag := fun t => tags t.castSucc
      injective := by
        intro a b hab
        exact Fin.castSucc_injective 4 (hTags hab)
      mem_omega := fun t => hTagsMem t.castSucc }
  let N := {i : M.Carrier // M.mem i omega}
  have hNormalized (node : EqualRangeTreeNode N) (payload : M.Carrier) :
      InternalBorelCodeRecord M pairing code (address node) payload ↔
        IsInternalEqualRangeNodeRecord M (omega := omega) pairing zero tags address node payload := by
    have hAt := internalEqualRangeRecord_iff_nodeRecord M address hInjective hLookup hZero node payload
    constructor
    · rintro ⟨index, hp, hi⟩
      have hMem := (numericalPairValue_arguments_mem M hZF hSquare hPairing hp).2
      exact hAt.mp ((hRecord (address node) payload (hAddressMem node) hMem).mp ⟨index, hp, hi⟩)
    · intro h
      have hPayload : M.mem payload omega := by
        rcases h with ⟨_, entry, _, hv⟩ | ⟨_, entry, _, hv⟩ |
          ⟨next, _, entry, _, hv⟩ | ⟨rev, i, j, k, _, a, b, c, _, _, _, entry, _, hv⟩
        · exact hPairing.2.1 entry payload hv
        · exact hPairing.2.1 entry payload hv
        · exact hPairing.2.1 entry payload hv
        · exact hPairing.2.1 entry payload hv
      exact (hRecord (address node) payload (hAddressMem node) hPayload).mpr (hAt.mpr h)
  have hTagMismatch {a b : Fin 5} {x y payload : M.Carrier} (hab : a ≠ b)
      (ha : InternalNumericalPairValue M pairing (tags a) x payload)
      (hb : InternalNumericalPairValue M pairing (tags b) y payload) : False :=
    hab (hTags (zfModel_numericalPairValue_injective M hZF hPairing ha hb).1)
  have hTagZero : tags 0 = zero := zfModel_internalCodeNumeral_unique M hZF (n := 0)
    (hNumerals 0).2 hEmpty
  have hRootFields :
      (EqualRangeTreeNode.root : EqualRangeTreeNode N).numericalFields M tags zero =
        (fun _ : Fin 5 => zero) := by
    funext i
    fin_cases i
    · exact hTagZero
    · rfl
    · rfl
    · rfl
    · rfl
  have hRoot : address EqualRangeTreeNode.root = zero :=
    (hLookup EqualRangeTreeNode.root zero).mp (by
      rw [hRootFields]
      exact numericalTupleValue_allZero M
        (zfModel_numericalPairValue_zero M hZF hOmega hEmpty hZero hSquare hPairLookup) 5)
  refine ⟨code, hCode, codeTags, (fun t => (hNumerals t.castSucc).2),
    ⟨address, hAddressMem, ?_, ?_, ?_, ?_, ?_⟩, hRoot⟩
  · intro node
    constructor
    · rintro ⟨payload, hMarker, hBits⟩
      change InternalNumericalPairValue M pairing (tags 0) zero payload at hMarker
      rcases (hNormalized node payload).mp hBits with ⟨hDepth, _⟩ | ⟨_, hOther⟩ |
        ⟨_, _, hOther⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hOther⟩
      · exact hDepth
      · exact (hTagMismatch (a := 0) (b := 1) (by decide) hMarker hOther).elim
      · exact (hTagMismatch (a := 0) (b := 2) (by decide) hMarker hOther).elim
      · exact (hTagMismatch (a := 0) (b := 3) (by decide) hMarker hOther).elim
    · intro hDepth
      obtain ⟨payload, hPayload, _⟩ :=
        zfModel_numericalPairValue_existsUnique M hZF hSquare hPairing (hTagsMem 0) hZero
      exact ⟨payload, hPayload.2, (hNormalized node payload).mpr (Or.inl ⟨hDepth, hPayload.2⟩)⟩
  · intro node
    constructor
    · rintro ⟨payload, hMarker, hBits⟩
      change InternalNumericalPairValue M pairing (tags 1) zero payload at hMarker
      rcases (hNormalized node payload).mp hBits with ⟨_, hOther⟩ | ⟨hDepth, _⟩ |
        ⟨_, _, hOther⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hOther⟩
      · exact (hTagMismatch (a := 1) (b := 0) (by decide) hMarker hOther).elim
      · exact hDepth
      · exact (hTagMismatch (a := 1) (b := 2) (by decide) hMarker hOther).elim
      · exact (hTagMismatch (a := 1) (b := 3) (by decide) hMarker hOther).elim
    · intro hDepth
      obtain ⟨payload, hPayload, _⟩ :=
        zfModel_numericalPairValue_existsUnique M hZF hSquare hPairing (hTagsMem 1) hZero
      exact ⟨payload, hPayload.2,
        (hNormalized node payload).mpr (Or.inr (Or.inl ⟨hDepth, hPayload.2⟩))⟩
  · intro node child
    constructor
    · rintro ⟨_, payload, hChild, hBits⟩
      change InternalNumericalPairValue M pairing (tags 2) child payload at hChild
      rcases (hNormalized node payload).mp hBits with ⟨_, hOther⟩ | ⟨_, hOther⟩ |
        ⟨next, hEdge, hOther⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hOther⟩
      · exact (hTagMismatch (a := 2) (b := 0) (by decide) hChild hOther).elim
      · exact (hTagMismatch (a := 2) (b := 1) (by decide) hChild hOther).elim
      · exact ⟨next, hEdge, (zfModel_numericalPairValue_injective M hZF hPairing hOther hChild).2⟩
      · exact (hTagMismatch (a := 2) (b := 3) (by decide) hChild hOther).elim
    · rintro ⟨next, hEdge, rfl⟩
      obtain ⟨payload, hPayload, _⟩ := zfModel_numericalPairValue_existsUnique M hZF
        hSquare hPairing (hTagsMem 2) (hAddressMem next)
      exact ⟨hAddressMem next, payload, hPayload.2,
        (hNormalized node payload).mpr (Or.inr (Or.inr (Or.inl ⟨next, hEdge, hPayload.2⟩)))⟩
  · intro node hNonzero i j
    rintro ⟨_, _, coords, payload, _, hAtom, hBits⟩
    change InternalNumericalPairValue M pairing (tags 3) coords payload at hAtom
    rcases (hNormalized node payload).mp hBits with ⟨_, hOther⟩ | ⟨_, hOther⟩ |
      ⟨_, _, hOther⟩ | ⟨rev, i', j', k, hLeaf, _⟩
    · exact hTagMismatch (a := 3) (b := 0) (by decide) hAtom hOther
    · exact hTagMismatch (a := 3) (b := 1) (by decide) hAtom hOther
    · exact hTagMismatch (a := 3) (b := 2) (by decide) hAtom hOther
    · exact hNonzero (by simp only [hLeaf, EqualRangeTreeNode.depth])
  · intro reverse i j k a b
    let node : EqualRangeTreeNode N := .bit reverse i j k
    constructor
    · rintro ⟨_, _, coords, payload, hCoords, hAtom, hBits⟩
      change InternalNumericalPairValue M pairing (tags 3) coords payload at hAtom
      rcases (hNormalized node payload).mp hBits with ⟨_, hOther⟩ | ⟨_, hOther⟩ |
        ⟨_, _, hOther⟩ | ⟨rev, i', j', k', hLeaf, a', b', coords', ha', hb', hCoords', hAtom'⟩
      · exact (hTagMismatch (a := 3) (b := 0) (by decide) hAtom hOther).elim
      · exact (hTagMismatch (a := 3) (b := 1) (by decide) hAtom hOther).elim
      · exact (hTagMismatch (a := 3) (b := 2) (by decide) hAtom hOther).elim
      · change EqualRangeTreeNode.bit reverse i j k = EqualRangeTreeNode.bit rev i' j' k' at hLeaf
        cases hLeaf
        have hc := (zfModel_numericalPairValue_injective M hZF hPairing hAtom' hAtom).2
        subst coords'
        obtain ⟨rfl, rfl⟩ := zfModel_numericalPairValue_injective M hZF hPairing hCoords' hCoords
        exact ⟨ha', hb'⟩
    · rintro ⟨ha, hb⟩
      have haMem : M.mem a omega := by
        obtain ⟨entry, _, hv⟩ := ha
        exact hPairing.2.1 entry a hv
      have hbMem : M.mem b omega := by
        obtain ⟨entry, _, hv⟩ := hb
        exact hPairing.2.1 entry b hv
      obtain ⟨coords, hCoords, _⟩ :=
        zfModel_numericalPairValue_existsUnique M hZF hSquare hPairing haMem hbMem
      obtain ⟨payload, hPayload, _⟩ :=
        zfModel_numericalPairValue_existsUnique M hZF hSquare hPairing (hTagsMem 3) hCoords.1
      refine ⟨haMem, hbMem, coords, payload, hCoords.2, hPayload.2, ?_⟩
      exact (hNormalized node payload).mpr
        (Or.inr (Or.inr (Or.inr ⟨reverse, i, j, k, rfl, a, b, coords, ha, hb, hCoords.2,
          hPayload.2⟩)))

end Papers.DixmierSpectra260926319v2.Certificate
