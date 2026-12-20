module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFEqualRangeAddresses

/-!
# Exact record meanings at the addresses of the equal-range tree

The numerical address distinguishes every node. Normalization recovers
the marker, child, or atom associated to a record at that address.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory

/-- A record gives the operator, child address, or bit positions prescribed at its node. -/
def IsInternalEqualRangeNodeRecord (M : MembershipModel) {omega : M.Carrier}
    (pairing zero : M.Carrier) (tags : Fin 5 → M.Carrier)
    (address : EqualRangeTreeNode {i : M.Carrier // M.mem i omega} → M.Carrier)
    (node : EqualRangeTreeNode {i : M.Carrier // M.mem i omega})
    (payload : M.Carrier) : Prop :=
  ((node.depth = 4 ∨ node.depth = 3 ∨ node.depth = 1) ∧
    InternalNumericalPairValue M pairing (tags 0) zero payload) ∨
  (node.depth = 2 ∧ InternalNumericalPairValue M pairing (tags 1) zero payload) ∨
  (∃ next, EqualRangeTreeChild node next ∧
    InternalNumericalPairValue M pairing (tags 2) (address next) payload) ∨
  (∃ (reverse : Bool) (i j k : {x : M.Carrier // M.mem x omega}), node = .bit reverse i j k ∧
    InternalEqualRangeAtomCoordinates M pairing (if reverse then j.val else i.val)
      (if reverse then i.val else j.val) k.val payload (tags 3))

/-- The membership-language record relation has exactly the intended records at each node. -/
theorem internalEqualRangeRecord_iff_nodeRecord (M : MembershipModel)
    {omega pairing zero : M.Carrier} {tags : Fin 5 → M.Carrier}
    (address : EqualRangeTreeNode {i : M.Carrier // M.mem i omega} → M.Carrier)
    (hInjective : Function.Injective address)
    (hLookup : ∀ node result, InternalNumericalTupleValue M pairing zero
      (node.numericalFields M tags zero) result ↔ address node = result)
    (hZero : M.mem zero omega)
    (node : EqualRangeTreeNode {i : M.Carrier // M.mem i omega}) (payload : M.Carrier) :
    InternalEqualRangeRecord M omega pairing zero tags (address node) payload ↔
      IsInternalEqualRangeNodeRecord M pairing zero tags address node payload := by
  let N := {i : M.Carrier // M.mem i omega}
  have directionTag (reverse : Bool) :
      equalRangeDirection tags reverse = tags 0 ∨ equalRangeDirection tags reverse = tags 1 := by
    cases reverse
    · exact Or.inl rfl
    · exact Or.inr rfl
  constructor
  · rintro ⟨direction, i, j, k, hDirection, hi, hj, hk, hRecord⟩
    let a : N := ⟨i, hi⟩
    let b : N := ⟨j, hj⟩
    let c : N := ⟨k, hk⟩
    obtain ⟨reverse, hReverse⟩ : ∃ reverse, direction = equalRangeDirection tags reverse := by
      rcases hDirection with hForward | hBackward
      · exact ⟨false, hForward⟩
      · exact ⟨true, hBackward⟩
    have rootAt (result : M.Carrier) :
        InternalEqualRangeAddress M pairing zero tags 0 zero zero zero zero result ↔
          address .root = result :=
      hLookup .root result
    have inclusionAt (result : M.Carrier) :
        InternalEqualRangeAddress M pairing zero tags 1 direction zero zero zero result ↔
          address (.inclusion reverse) = result := by
      rw [hReverse]
      exact hLookup (.inclusion reverse) result
    have rowAt (result : M.Carrier) :
        InternalEqualRangeAddress M pairing zero tags 2 direction i zero zero result ↔
          address (.row reverse a) = result := by
      rw [hReverse]
      exact hLookup (.row reverse a) result
    have matchAt (result : M.Carrier) :
        InternalEqualRangeAddress M pairing zero tags 3 direction i j zero result ↔
          address (.matchRow reverse a b) = result := by
      rw [hReverse]
      exact hLookup (.matchRow reverse a b) result
    have bitAt (result : M.Carrier) :
        InternalEqualRangeAddress M pairing zero tags 4 direction i j k result ↔
          address (.bit reverse a b c) = result := by
      rw [hReverse]
      exact hLookup (.bit reverse a b c) result
    have identify {other : EqualRangeTreeNode N} (h : address other = address node) :
        node = other :=
      (hInjective h).symm
    have childRecord {parent next : EqualRangeTreeNode N} {child : M.Carrier}
        (hEdge : EqualRangeTreeChild parent next) (hParent : address parent = address node)
        (hChild : address next = child)
        (hPayload : InternalNumericalPairValue M pairing (tags 2) child payload) :
        ∃ next, EqualRangeTreeChild node next ∧
          InternalNumericalPairValue M pairing (tags 2) (address next) payload :=
      ⟨next, (hInjective hParent) ▸ hEdge, hChild.symm ▸ hPayload⟩
    rcases hRecord with ⟨hOperator, hPayload⟩ | ⟨hRow, hPayload⟩ | hEdge | ⟨hBit, hAtom⟩
    · refine Or.inl ⟨?_, hPayload⟩
      rcases hOperator with hRoot | hInclusion | hMatch
      · exact Or.inl (congrArg EqualRangeTreeNode.depth (identify ((rootAt _).mp hRoot)))
      · exact Or.inr (Or.inl (congrArg EqualRangeTreeNode.depth
          (identify ((inclusionAt _).mp hInclusion))))
      · exact Or.inr (Or.inr (congrArg EqualRangeTreeNode.depth
          (identify ((matchAt _).mp hMatch))))
    · exact Or.inr (Or.inl ⟨congrArg EqualRangeTreeNode.depth
        (identify ((rowAt _).mp hRow)), hPayload⟩)
    · refine Or.inr (Or.inr (Or.inl ?_))
      obtain ⟨child, hPayload, hChildren⟩ := hEdge
      rcases hChildren with ⟨hParent, hChild⟩ | ⟨hParent, hChild⟩ |
        ⟨hParent, hChild⟩ | ⟨hParent, hChild⟩
      · exact childRecord (.inclusion reverse) ((rootAt _).mp hParent)
          ((inclusionAt _).mp hChild) hPayload
      · exact childRecord (.row reverse a) ((inclusionAt _).mp hParent)
          ((rowAt _).mp hChild) hPayload
      · exact childRecord (.matchRow reverse a b) ((rowAt _).mp hParent)
          ((matchAt _).mp hChild) hPayload
      · exact childRecord (.bit reverse a b c) ((matchAt _).mp hParent)
          ((bitAt _).mp hChild) hPayload
    · refine Or.inr (Or.inr (Or.inr ?_))
      rcases hAtom with ⟨hForward, hCoordinates⟩ | ⟨hBackward, hCoordinates⟩
      · have hAddress : address (.bit false a b c) = address node := by
          apply (hLookup (.bit false a b c) (address node)).mp
          change InternalEqualRangeAddress M pairing zero tags 4 (tags 0) i j k (address node)
          rw [← hForward]
          exact hBit
        exact ⟨false, a, b, c, identify hAddress, hCoordinates⟩
      · have hAddress : address (.bit true a b c) = address node := by
          apply (hLookup (.bit true a b c) (address node)).mp
          change InternalEqualRangeAddress M pairing zero tags 4 (tags 1) i j k (address node)
          rw [← hBackward]
          exact hBit
        exact ⟨true, a, b, c, identify hAddress, hCoordinates⟩
  · intro hRecord
    rcases hRecord with ⟨hDepth, hPayload⟩ | ⟨hDepth, hPayload⟩ |
      hEdge | ⟨reverse, i, j, k, hNode, hCoordinates⟩
    · cases node with
      | root =>
        exact ⟨tags 0, zero, zero, zero, Or.inl rfl, hZero, hZero, hZero,
          Or.inl ⟨Or.inl ((hLookup .root _).mpr rfl), hPayload⟩⟩
      | inclusion reverse =>
        exact ⟨equalRangeDirection tags reverse, zero, zero, zero,
          directionTag reverse, hZero, hZero, hZero,
          Or.inl ⟨Or.inr (Or.inl ((hLookup (.inclusion reverse) _).mpr rfl)), hPayload⟩⟩
      | row reverse i => simp [EqualRangeTreeNode.depth] at hDepth
      | matchRow reverse i j =>
        exact ⟨equalRangeDirection tags reverse, i.val, j.val, zero,
          directionTag reverse, i.property, j.property, hZero,
          Or.inl ⟨Or.inr (Or.inr ((hLookup (.matchRow reverse i j) _).mpr rfl)), hPayload⟩⟩
      | bit reverse i j k => simp [EqualRangeTreeNode.depth] at hDepth
    · cases node with
      | root => simp [EqualRangeTreeNode.depth] at hDepth
      | inclusion reverse => simp [EqualRangeTreeNode.depth] at hDepth
      | row reverse i =>
        exact ⟨equalRangeDirection tags reverse, i.val, zero, zero,
          directionTag reverse, i.property, hZero, hZero,
          Or.inr (Or.inl ⟨(hLookup (.row reverse i) _).mpr rfl, hPayload⟩)⟩
      | matchRow reverse i j => simp [EqualRangeTreeNode.depth] at hDepth
      | bit reverse i j k => simp [EqualRangeTreeNode.depth] at hDepth
    · obtain ⟨next, hNext, hPayload⟩ := hEdge
      cases hNext with
      | inclusion reverse =>
        refine ⟨equalRangeDirection tags reverse, zero, zero, zero,
          directionTag reverse, hZero, hZero, hZero, Or.inr (Or.inr (Or.inl ?_))⟩
        exact ⟨address (.inclusion reverse), hPayload,
          Or.inl ⟨(hLookup .root _).mpr rfl, (hLookup (.inclusion reverse) _).mpr rfl⟩⟩
      | row reverse i =>
        refine ⟨equalRangeDirection tags reverse, i.val, zero, zero,
          directionTag reverse, i.property, hZero, hZero, Or.inr (Or.inr (Or.inl ?_))⟩
        exact ⟨address (.row reverse i), hPayload, Or.inr (Or.inl
          ⟨(hLookup (.inclusion reverse) _).mpr rfl, (hLookup (.row reverse i) _).mpr rfl⟩)⟩
      | matchRow reverse i j =>
        refine ⟨equalRangeDirection tags reverse, i.val, j.val, zero,
          directionTag reverse, i.property, j.property, hZero, Or.inr (Or.inr (Or.inl ?_))⟩
        exact ⟨address (.matchRow reverse i j), hPayload, Or.inr (Or.inr (Or.inl
          ⟨(hLookup (.row reverse i) _).mpr rfl, (hLookup (.matchRow reverse i j) _).mpr rfl⟩))⟩
      | bit reverse i j k =>
        refine ⟨equalRangeDirection tags reverse, i.val, j.val, k.val,
          directionTag reverse, i.property, j.property, k.property, Or.inr (Or.inr (Or.inl ?_))⟩
        exact ⟨address (.bit reverse i j k), hPayload, Or.inr (Or.inr (Or.inr
          ⟨(hLookup (.matchRow reverse i j) _).mpr rfl, (hLookup (.bit reverse i j k) _).mpr rfl⟩))⟩
    · subst node
      refine ⟨equalRangeDirection tags reverse, i.val, j.val, k.val,
        directionTag reverse, i.property, j.property, k.property,
        Or.inr (Or.inr (Or.inr ⟨(hLookup (.bit reverse i j k) _).mpr rfl, ?_⟩))⟩
      cases reverse
      · exact Or.inl ⟨rfl, hCoordinates⟩
      · exact Or.inr ⟨rfl, hCoordinates⟩

end Papers.DixmierSpectra260926319v2.Certificate
