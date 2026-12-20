module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFBoundedBorelCode
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFPackedRangeTests

/-!
# The fixed tree for equality of ranges

The root intersects the two range inclusions. For each inclusion the
next three levels implement the test “for every row there is a row
agreeing at every bit”. Each leaf compares one bit on each of the
original reals. Reversing the inclusion swaps the two row indices.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

inductive EqualRangeTreeNode (N : Type*)
  | root
  | inclusion (reverse : Bool)
  | row (reverse : Bool) (i : N)
  | matchRow (reverse : Bool) (i j : N)
  | bit (reverse : Bool) (i j k : N)

def EqualRangeTreeNode.depth {N : Type*} : EqualRangeTreeNode N → ℕ
  | .root => 4
  | .inclusion _ => 3
  | .row _ _ => 2
  | .matchRow _ _ _ => 1
  | .bit _ _ _ _ => 0

inductive EqualRangeTreeChild {N : Type*} :
    EqualRangeTreeNode N → EqualRangeTreeNode N → Prop
  | inclusion (r) : EqualRangeTreeChild .root (.inclusion r)
  | row (r) (i) : EqualRangeTreeChild (.inclusion r) (.row r i)
  | matchRow (r) (i j) : EqualRangeTreeChild (.row r i) (.matchRow r i j)
  | bit (r) (i j k) : EqualRangeTreeChild (.matchRow r i j) (.bit r i j k)

theorem EqualRangeTreeChild.depth_eq {N : Type*} {parent child : EqualRangeTreeNode N}
    (h : EqualRangeTreeChild parent child) : parent.depth = child.depth + 1 := by
  cases h <;> rfl

/-- Relative to a fixed model, the abstract leaf test compares the same
bits as the membership-language test. -/
def EqualRangeTreeNode.holds (M : MembershipModel) {omega : M.Carrier}
    (pairing left right : M.Carrier) :
    EqualRangeTreeNode {i : M.Carrier // M.mem i omega} → Prop
  | .root =>
      InternalPackedRangeInclusion M omega pairing left right ∧
        InternalPackedRangeInclusion M omega pairing right left
  | .inclusion false => InternalPackedRangeInclusion M omega pairing left right
  | .inclusion true => InternalPackedRangeInclusion M omega pairing right left
  | .row false i => ∃ j, M.mem j omega ∧ ∀ k, M.mem k omega →
      (InternalPackedRead M pairing left i.val k ↔ InternalPackedRead M pairing right j k)
  | .row true i => ∃ j, M.mem j omega ∧ ∀ k, M.mem k omega →
      (InternalPackedRead M pairing right i.val k ↔ InternalPackedRead M pairing left j k)
  | .matchRow false i j => ∀ k, M.mem k omega →
      (InternalPackedRead M pairing left i.val k ↔ InternalPackedRead M pairing right j.val k)
  | .matchRow true i j => ∀ k, M.mem k omega →
      (InternalPackedRead M pairing right i.val k ↔ InternalPackedRead M pairing left j.val k)
  | .bit false i j k =>
      InternalPackedRead M pairing left i.val k.val ↔ InternalPackedRead M pairing right j.val k.val
  | .bit true i j k =>
      InternalPackedRead M pairing right i.val k.val ↔ InternalPackedRead M pairing left j.val k.val

/-- Join the real-code edge table to the abstract bounded tree without
introducing or discarding children. -/
structure EqualRangeTreeAddressing (M : MembershipModel) (omega : M.Carrier)
    (codeTags : InternalBorelCodeTags M omega) (pairing zero code : M.Carrier) where
  address : EqualRangeTreeNode {i : M.Carrier // M.mem i omega} → M.Carrier
  address_mem : ∀ node, M.mem (address node) omega
  intersection : ∀ node, InternalBorelNodeMarkers M codeTags pairing zero code 0 (address node) ↔
    node.depth = 4 ∨ node.depth = 3 ∨ node.depth = 1
  union : ∀ node, InternalBorelNodeMarkers M codeTags pairing zero code 1 (address node) ↔
    node.depth = 2
  children : ∀ node child, InternalBorelCodeChild M codeTags pairing code (address node) child ↔
    ∃ next, EqualRangeTreeChild node next ∧ address next = child
  noAtom : ∀ node, node.depth ≠ 0 → ∀ i j,
    ¬ InternalBorelCodeAtom M codeTags pairing code (address node) i j
  leafAtom : ∀ reverse i j k a b,
    InternalBorelCodeAtom M codeTags pairing code (address (.bit reverse i j k)) a b ↔
      InternalNumericalPairValue M pairing (if reverse then j.val else i.val) k.val a ∧
      InternalNumericalPairValue M pairing (if reverse then i.val else j.val) k.val b

theorem zfModel_packedRead_iff_bitAt (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing r i k index : M.Carrier}
    (hPairing : IsInternalInjection M square omega pairing)
    (hIndex : InternalNumericalPairValue M pairing i k index) :
    InternalPackedRead M pairing r i k ↔ M.mem index r := by
  obtain ⟨entry, hp, hv⟩ := hIndex
  constructor
  · rintro ⟨entry', index', hp', hv', hr⟩
    have hEntry := Toolkit.Foundations.SetTheory.ModelZF.kuratowskiPair_unique M hZF hp' hp
    subst entry'
    exact (graphValue_unique M hPairing.1 hv' hv) ▸ hr
  · intro hr
    exact ⟨entry, index, hp, hv, hr⟩

/-- A realized leaf is a clopen agreement test at the two genuine numerical
positions. The reverse case still reads the left input on its left wire. -/
theorem zfModel_equalRangeTree_leaf (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing zero code left right : M.Carrier}
    {codeTags : InternalBorelCodeTags M omega}
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing)
    (hTree : EqualRangeTreeAddressing M omega codeTags pairing zero code)
    (reverse : Bool) (i j k : {i : M.Carrier // M.mem i omega}) :
    InternalBorelCodeHoldsAt M codeTags pairing zero code left right 0
        (hTree.address (.bit reverse i j k)) ↔
      (EqualRangeTreeNode.bit reverse i j k).holds M pairing left right := by
  have hLeftMem : M.mem (if reverse then j.val else i.val) omega := by
    cases reverse
    · exact i.property
    · exact j.property
  have hRightMem : M.mem (if reverse then i.val else j.val) omega := by
    cases reverse
    · exact j.property
    · exact i.property
  obtain ⟨a, ha, _⟩ := zfModel_numericalPairValue_existsUnique M hZF hSquare hPairing
    hLeftMem k.property
  obtain ⟨b, hb, _⟩ := zfModel_numericalPairValue_existsUnique M hZF hSquare hPairing
    hRightMem k.property
  have hDecode :
      InternalBorelCodeHoldsAt M codeTags pairing zero code left right 0
          (hTree.address (.bit reverse i j k)) ↔
        (InternalPackedRead M pairing left (if reverse then j.val else i.val) k.val ↔
          InternalPackedRead M pairing right (if reverse then i.val else j.val) k.val) := by
    constructor
    · rintro ⟨a', b', hAtom, hAgree⟩
      obtain ⟨ha', hb'⟩ := (hTree.leafAtom reverse i j k a' b').mp hAtom
      exact (zfModel_packedRead_iff_bitAt M hZF hPairing ha').trans
        (hAgree.trans (zfModel_packedRead_iff_bitAt M hZF hPairing hb').symm)
    · intro hAgree
      exact ⟨a, b, (hTree.leafAtom reverse i j k a b).mpr ⟨ha.2, hb.2⟩,
        (zfModel_packedRead_iff_bitAt M hZF hPairing ha.2).symm.trans
          (hAgree.trans (zfModel_packedRead_iff_bitAt M hZF hPairing hb.2))⟩
  refine hDecode.trans ?_
  cases reverse
  · rfl
  · exact Iff.comm

end Papers.DixmierSpectra260926319v2.Certificate
