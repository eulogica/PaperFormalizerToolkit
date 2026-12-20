module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFEqualRangeTree

/-!
# Evaluating a serialized equal-range tree

Once the decoded record graph agrees with the fixed tree, the four
levels calculate exactly the two mutual range-inclusion tests.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

private theorem equalRangeTree_allChildren (M : MembershipModel)
    {omega pairing zero code : M.Carrier}
    {tags : InternalBorelCodeTags M omega}
    (tree : EqualRangeTreeAddressing M omega tags pairing zero code)
    (node : EqualRangeTreeNode {i : M.Carrier // M.mem i omega}) (P : M.Carrier → Prop) :
    (∀ child, InternalBorelCodeChild M tags pairing code (tree.address node) child → P child) ↔
      ∀ next, EqualRangeTreeChild node next → P (tree.address next) := by
  constructor
  · intro h next hNext
    exact h (tree.address next) ((tree.children node (tree.address next)).mpr ⟨next, hNext, rfl⟩)
  · intro h child hChild
    obtain ⟨next, hNext, rfl⟩ := (tree.children node child).mp hChild
    exact h next hNext

private theorem equalRangeTree_someChild (M : MembershipModel)
    {omega pairing zero code : M.Carrier}
    {tags : InternalBorelCodeTags M omega}
    (tree : EqualRangeTreeAddressing M omega tags pairing zero code)
    (node : EqualRangeTreeNode {i : M.Carrier // M.mem i omega}) (P : M.Carrier → Prop) :
    (∃ child, InternalBorelCodeChild M tags pairing code (tree.address node) child ∧ P child) ↔
      ∃ next, EqualRangeTreeChild node next ∧ P (tree.address next) := by
  constructor
  · rintro ⟨child, hChild, h⟩
    obtain ⟨next, hNext, rfl⟩ := (tree.children node child).mp hChild
    exact ⟨next, hNext, h⟩
  · rintro ⟨next, hNext, h⟩
    exact ⟨tree.address next, (tree.children node (tree.address next)).mpr ⟨next, hNext, rfl⟩, h⟩

theorem zfModel_equalRangeTree_evaluates (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing zero code left right : M.Carrier}
    {tags : InternalBorelCodeTags M omega}
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing)
    (tree : EqualRangeTreeAddressing M omega tags pairing zero code) :
    InternalBorelCodeHoldsAt M tags pairing zero code left right 4
        (tree.address EqualRangeTreeNode.root) ↔
      InternalPackedRangeInclusion M omega pairing left right ∧
        InternalPackedRangeInclusion M omega pairing right left := by
  let N := {i : M.Carrier // M.mem i omega}
  let Holds (n : ℕ) (node : M.Carrier) :=
    InternalBorelCodeHoldsAt M tags pairing zero code left right n node
  have hMatch (reverse : Bool) (i j : N) :
      Holds 1 (tree.address (.matchRow reverse i j)) ↔
        (EqualRangeTreeNode.matchRow reverse i j).holds M pairing left right := by
    let node : EqualRangeTreeNode N := .matchRow reverse i j
    have hAll := (tree.intersection node).mpr (Or.inr (Or.inr rfl))
    have hNotAny : ¬ InternalBorelNodeMarkers M tags pairing zero code 1 (tree.address node) :=
      fun h => by simpa [node, EqualRangeTreeNode.depth] using (tree.union node).mp h
    have hCode := (internalBorelCodeHoldsAt_intersection M tags (n := 0)
      (left := left) (right := right) hAll hNotAny).trans
      (equalRangeTree_allChildren M tree node (Holds 0))
    refine hCode.trans ?_
    have hLeaf (k : N) := zfModel_equalRangeTree_leaf M hZF (left := left) (right := right) hSquare hPairing tree reverse i j k
    cases reverse
    · constructor
      · intro h k hk
        exact (hLeaf ⟨k, hk⟩).mp (h _ (.bit false i j ⟨k, hk⟩))
      · intro h child hChild
        change EqualRangeTreeChild (.matchRow false i j) child at hChild
        cases hChild with
        | bit _ _ _ k => exact (hLeaf k).mpr (h k.val k.property)
    · constructor
      · intro h k hk
        exact (hLeaf ⟨k, hk⟩).mp (h _ (.bit true i j ⟨k, hk⟩))
      · intro h child hChild
        change EqualRangeTreeChild (.matchRow true i j) child at hChild
        cases hChild with
        | bit _ _ _ k => exact (hLeaf k).mpr (h k.val k.property)
  have hRow (reverse : Bool) (i : N) :
      Holds 2 (tree.address (.row reverse i)) ↔
        (EqualRangeTreeNode.row reverse i).holds M pairing left right := by
    let node : EqualRangeTreeNode N := .row reverse i
    have hAny := (tree.union node).mpr rfl
    have hNotAll : ¬ InternalBorelNodeMarkers M tags pairing zero code 0 (tree.address node) :=
      fun h => by simpa [node, EqualRangeTreeNode.depth] using (tree.intersection node).mp h
    have hCode := (internalBorelCodeHoldsAt_union M tags (n := 1)
      (left := left) (right := right) hAny hNotAll).trans
      (equalRangeTree_someChild M tree node (Holds 1))
    refine hCode.trans ?_
    cases reverse
    · constructor
      · rintro ⟨child, hChild, hHolds⟩
        change EqualRangeTreeChild (.row false i) child at hChild
        cases hChild with
        | matchRow _ _ j => exact ⟨j.val, j.property, (hMatch false i j).mp hHolds⟩
      · rintro ⟨j, hj, h⟩
        exact ⟨.matchRow false i ⟨j, hj⟩, .matchRow false i ⟨j, hj⟩,
          (hMatch false i ⟨j, hj⟩).mpr h⟩
    · constructor
      · rintro ⟨child, hChild, hHolds⟩
        change EqualRangeTreeChild (.row true i) child at hChild
        cases hChild with
        | matchRow _ _ j => exact ⟨j.val, j.property, (hMatch true i j).mp hHolds⟩
      · rintro ⟨j, hj, h⟩
        exact ⟨.matchRow true i ⟨j, hj⟩, .matchRow true i ⟨j, hj⟩,
          (hMatch true i ⟨j, hj⟩).mpr h⟩
  have hInclusion (reverse : Bool) :
      Holds 3 (tree.address (.inclusion reverse)) ↔
        (EqualRangeTreeNode.inclusion reverse : EqualRangeTreeNode N).holds M pairing left right := by
    let node : EqualRangeTreeNode N := .inclusion reverse
    have hAll := (tree.intersection node).mpr (Or.inr (Or.inl rfl))
    have hNotAny : ¬ InternalBorelNodeMarkers M tags pairing zero code 1 (tree.address node) :=
      fun h => by simpa [node, EqualRangeTreeNode.depth] using (tree.union node).mp h
    have hCode := (internalBorelCodeHoldsAt_intersection M tags (n := 2)
      (left := left) (right := right) hAll hNotAny).trans
      (equalRangeTree_allChildren M tree node (Holds 2))
    refine hCode.trans ?_
    cases reverse
    · constructor
      · intro h i hi
        let iN : N := ⟨i, hi⟩
        exact (hRow false iN).mp (h (EqualRangeTreeNode.row false iN) (EqualRangeTreeChild.row false iN))
      · intro h child hChild
        change EqualRangeTreeChild (.inclusion false) child at hChild
        cases hChild with
        | row _ i => exact (hRow false i).mpr (h i.val i.property)
    · constructor
      · intro h i hi
        let iN : N := ⟨i, hi⟩
        exact (hRow true iN).mp (h (EqualRangeTreeNode.row true iN) (EqualRangeTreeChild.row true iN))
      · intro h child hChild
        change EqualRangeTreeChild (.inclusion true) child at hChild
        cases hChild with
        | row _ i => exact (hRow true i).mpr (h i.val i.property)
  let root : EqualRangeTreeNode N := .root
  have hAll := (tree.intersection root).mpr (Or.inl rfl)
  have hNotAny : ¬ InternalBorelNodeMarkers M tags pairing zero code 1 (tree.address root) :=
    fun h => by simpa [root, EqualRangeTreeNode.depth] using (tree.union root).mp h
  refine ((internalBorelCodeHoldsAt_intersection M tags (n := 3) (left := left) (right := right)
    hAll hNotAny).trans (equalRangeTree_allChildren M tree root (Holds 3))).trans ?_
  constructor
  · intro h
    exact ⟨(hInclusion false).mp (h _ (.inclusion false)),
      (hInclusion true).mp (h _ (.inclusion true))⟩
  · rintro ⟨hLeft, hRight⟩ child hChild
    change EqualRangeTreeChild .root child at hChild
    cases hChild with
    | inclusion reverse =>
      cases reverse
      · exact (hInclusion false).mpr hLeft
      · exact (hInclusion true).mpr hRight

end Papers.DixmierSpectra260926319v2.Certificate
