module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFEqualRangeTree
import Lean.Elab.Tactic.Omega

/-! The exact record table has the finite-rank validity certificate. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF kuratowskiPair_unique)

private theorem numericalPairValue_unique (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing i j a b : M.Carrier}
    (hPairing : IsInternalInjection M square omega pairing)
    (ha : InternalNumericalPairValue M pairing i j a)
    (hb : InternalNumericalPairValue M pairing i j b) : a = b := by
  obtain ⟨p, hp, hValueA⟩ := ha
  obtain ⟨q, hq, hValueB⟩ := hb
  have h := kuratowskiPair_unique M hZF hp hq
  subst q
  exact graphValue_unique M hPairing.1 hValueA hValueB

theorem zfModel_equalRangeTree_valid (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing zero code : M.Carrier}
    {tags : InternalBorelCodeTags M omega}
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing)
    (tree : EqualRangeTreeAddressing M omega tags pairing zero code)
    (node : EqualRangeTreeNode {i : M.Carrier // M.mem i omega}) :
    InternalBorelCodeValidAt M tags pairing zero code node.depth (tree.address node) := by
  have hValid (n : ℕ) (x : EqualRangeTreeNode {i : M.Carrier // M.mem i omega})
      (hDepth : x.depth = n) :
      InternalBorelCodeValidAt M tags pairing zero code n (tree.address x) := by
    induction n generalizing x with
    | zero =>
      cases x <;> simp [EqualRangeTreeNode.depth] at hDepth
      rename_i reverse i j k
      let leaf : EqualRangeTreeNode {i : M.Carrier // M.mem i omega} := .bit reverse i j k
      let l := if reverse then j.val else i.val
      let r := if reverse then i.val else j.val
      have hl : M.mem l omega := by
        cases reverse
        · exact i.property
        · exact j.property
      have hr : M.mem r omega := by
        cases reverse
        · exact j.property
        · exact i.property
      obtain ⟨a, ha, _⟩ :=
        zfModel_numericalPairValue_existsUnique M hZF hSquare hPairing hl k.property
      obtain ⟨b, hb, _⟩ :=
        zfModel_numericalPairValue_existsUnique M hZF hSquare hPairing hr k.property
      have hAtom := (tree.leafAtom reverse i j k a b).mpr ⟨ha.2, hb.2⟩
      refine ⟨⟨(a, b), hAtom, ?_⟩, ?_, ?_, ?_⟩
      · intro pair hp
        obtain ⟨hA, hB⟩ := (tree.leafAtom reverse i j k pair.1 pair.2).mp hp
        exact Prod.ext (numericalPairValue_unique M hZF hPairing hA ha.2)
          (numericalPairValue_unique M hZF hPairing hB hb.2)
      · intro h
        have bad := (tree.intersection leaf).mp h
        simp [leaf, EqualRangeTreeNode.depth] at bad
      · intro h
        have bad := (tree.union leaf).mp h
        simp [leaf, EqualRangeTreeNode.depth] at bad
      · intro child hChild
        obtain ⟨next, hEdge, _⟩ := (tree.children leaf child).mp hChild
        change EqualRangeTreeChild (.bit reverse i j k) next at hEdge
        cases hEdge
    | succ n ih =>
      have hNonzero : x.depth ≠ 0 := by omega
      have hMarker :
          (InternalBorelNodeMarkers M tags pairing zero code 0 (tree.address x) ∧
            ¬ InternalBorelNodeMarkers M tags pairing zero code 1 (tree.address x)) ∨
          (InternalBorelNodeMarkers M tags pairing zero code 1 (tree.address x) ∧
            ¬ InternalBorelNodeMarkers M tags pairing zero code 0 (tree.address x)) := by
        by_cases hUnion : x.depth = 2
        · exact Or.inr ⟨(tree.union x).mpr hUnion, fun h => by
            have hAll := (tree.intersection x).mp h
            omega⟩
        · have hAll : x.depth = 4 ∨ x.depth = 3 ∨ x.depth = 1 := by
            cases x <;> simp [EqualRangeTreeNode.depth] at hNonzero hUnion ⊢
          exact Or.inl ⟨(tree.intersection x).mpr hAll, fun h => hUnion ((tree.union x).mp h)⟩
      refine ⟨hMarker, tree.noAtom x hNonzero, ?_⟩
      intro child hChild
      obtain ⟨next, hEdge, rfl⟩ := (tree.children x child).mp hChild
      exact ih next (Nat.succ.inj (hEdge.depth_eq.symm.trans hDepth))
  exact hValid node.depth node rfl

end Papers.DixmierSpectra260926319v2.Certificate
