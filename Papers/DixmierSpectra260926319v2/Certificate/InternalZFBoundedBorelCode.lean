module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFNumericalTuples

/-!
# Bounded-depth real Borel codes on pairs of represented reals

Nodes and child pointers are represented naturals. A single represented
real stores pairs of a node address and a record. Records give either
an intersection marker, a union marker, an outgoing child, or the two
coordinates of a clopen bit-agreement test. Countable intersections and
the clopen tests have the usual Borel meaning.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

structure InternalBorelCodeTags (M : MembershipModel) (omega : M.Carrier) where
  tag : Fin 4 → M.Carrier
  injective : Function.Injective tag
  mem_omega : ∀ i, M.mem (tag i) omega

theorem zfModel_internalBorelCodeTags_exists (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega : M.Carrier} (hOmega : IsInternalOmega M omega) :
    Nonempty (InternalBorelCodeTags M omega) := by
  obtain ⟨tag, hInjective, hMem⟩ := zfModel_finiteOmegaTags M hZF hOmega 4
  exact ⟨⟨tag, hInjective, hMem⟩⟩

/-- The record relation represented by the real under the same pair injection. -/
def InternalBorelCodeRecord (M : MembershipModel)
    (pairing real node record : M.Carrier) : Prop :=
  ∃ index, InternalNumericalPairValue M pairing node record index ∧ M.mem index real

def InternalBorelNodeMarkers (M : MembershipModel) {omega : M.Carrier}
    (tags : InternalBorelCodeTags M omega) (pairing zero real : M.Carrier)
    (kind : Fin 4) (node : M.Carrier) : Prop :=
  ∃ record, InternalNumericalPairValue M pairing (tags.tag kind) zero record ∧
    InternalBorelCodeRecord M pairing real node record

def InternalBorelCodeChild (M : MembershipModel) {omega : M.Carrier}
    (tags : InternalBorelCodeTags M omega) (pairing real parent child : M.Carrier) : Prop :=
  M.mem child omega ∧ ∃ record, InternalNumericalPairValue M pairing (tags.tag 2) child record ∧
    InternalBorelCodeRecord M pairing real parent record

def InternalBorelCodeAtom (M : MembershipModel) {omega : M.Carrier}
    (tags : InternalBorelCodeTags M omega) (pairing real node leftIndex rightIndex : M.Carrier) :
    Prop :=
  M.mem leftIndex omega ∧ M.mem rightIndex omega ∧
    ∃ coordinates record, InternalNumericalPairValue M pairing leftIndex rightIndex coordinates ∧
      InternalNumericalPairValue M pairing (tags.tag 3) coordinates record ∧
      InternalBorelCodeRecord M pairing real node record

/-- At a leaf, the designated bit of each real has the same value. -/
def InternalBorelLeafHolds (M : MembershipModel) {omega : M.Carrier}
    (tags : InternalBorelCodeTags M omega)
    (pairing real left right node : M.Carrier) : Prop :=
  ∃ i j, InternalBorelCodeAtom M tags pairing real node i j ∧ (M.mem i left ↔ M.mem j right)

/-- A rank certificate checks the allowed alternatives and decreases at every child edge. -/
def InternalBorelCodeValidAt (M : MembershipModel) {omega : M.Carrier}
    (tags : InternalBorelCodeTags M omega) (pairing zero real : M.Carrier) :
    ℕ → M.Carrier → Prop
  | 0, node =>
      (∃ ij : M.Carrier × M.Carrier, InternalBorelCodeAtom M tags pairing real node ij.1 ij.2 ∧
        ∀ kl : M.Carrier × M.Carrier, InternalBorelCodeAtom M tags pairing real node kl.1 kl.2 →
          kl = ij) ∧
      (¬ InternalBorelNodeMarkers M tags pairing zero real 0 node) ∧
      (¬ InternalBorelNodeMarkers M tags pairing zero real 1 node) ∧
      ∀ child, ¬ InternalBorelCodeChild M tags pairing real node child
  | n + 1, node =>
      ((InternalBorelNodeMarkers M tags pairing zero real 0 node ∧
        ¬ InternalBorelNodeMarkers M tags pairing zero real 1 node) ∨
        (InternalBorelNodeMarkers M tags pairing zero real 1 node ∧
        ¬ InternalBorelNodeMarkers M tags pairing zero real 0 node)) ∧
      (∀ i j, ¬ InternalBorelCodeAtom M tags pairing real node i j) ∧
      ∀ child, InternalBorelCodeChild M tags pairing real node child →
        InternalBorelCodeValidAt M tags pairing zero real n child

/-- Interpretation of the code using the finite rank of a node. -/
def InternalBorelCodeHoldsAt (M : MembershipModel) {omega : M.Carrier}
    (tags : InternalBorelCodeTags M omega) (pairing zero real left right : M.Carrier) :
    ℕ → M.Carrier → Prop
  | 0, node => InternalBorelLeafHolds M tags pairing real left right node
  | n + 1, node =>
      (InternalBorelNodeMarkers M tags pairing zero real 0 node ∧
        ∀ child, InternalBorelCodeChild M tags pairing real node child →
          InternalBorelCodeHoldsAt M tags pairing zero real left right n child) ∨
      (InternalBorelNodeMarkers M tags pairing zero real 1 node ∧
        ∃ child, InternalBorelCodeChild M tags pairing real node child ∧
          InternalBorelCodeHoldsAt M tags pairing zero real left right n child)

/-- A valid code gives a unique interpretation test independent of choices of child witnesses. -/
theorem internalBorelCodeHoldsAt_intersection (M : MembershipModel) {omega : M.Carrier}
    (tags : InternalBorelCodeTags M omega)
    {pairing zero real left right node : M.Carrier} {n : ℕ}
    (hAll : InternalBorelNodeMarkers M tags pairing zero real 0 node)
    (hNotAny : ¬ InternalBorelNodeMarkers M tags pairing zero real 1 node) :
    InternalBorelCodeHoldsAt M tags pairing zero real left right (n + 1) node ↔
      ∀ child, InternalBorelCodeChild M tags pairing real node child →
        InternalBorelCodeHoldsAt M tags pairing zero real left right n child := by
  simp only [InternalBorelCodeHoldsAt, hAll, hNotAny, true_and, false_and, or_false]

theorem internalBorelCodeHoldsAt_union (M : MembershipModel) {omega : M.Carrier}
    (tags : InternalBorelCodeTags M omega)
    {pairing zero real left right node : M.Carrier} {n : ℕ}
    (hAny : InternalBorelNodeMarkers M tags pairing zero real 1 node)
    (hNotAll : ¬ InternalBorelNodeMarkers M tags pairing zero real 0 node) :
    InternalBorelCodeHoldsAt M tags pairing zero real left right (n + 1) node ↔
      ∃ child, InternalBorelCodeChild M tags pairing real node child ∧
        InternalBorelCodeHoldsAt M tags pairing zero real left right n child := by
  simp only [InternalBorelCodeHoldsAt, hAny, hNotAll, true_and, false_and, false_or]

end Papers.DixmierSpectra260926319v2.Certificate
