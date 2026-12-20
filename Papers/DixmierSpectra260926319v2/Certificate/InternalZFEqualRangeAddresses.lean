module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFEqualRangeRecordReal
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-! The five tagged numerical fields identify a node at every depth. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

def equalRangeDirection {A : Type*} (tags : Fin 5 → A) (reverse : Bool) : A :=
  if reverse then tags 1 else tags 0

theorem equalRangeDirection_injective {A : Type*} {tags : Fin 5 → A}
    (hTags : Function.Injective tags) : Function.Injective (equalRangeDirection tags) := by
  have h01 : tags 0 ≠ tags 1 := fun h => (by decide : (0 : Fin 5) ≠ 1) (hTags h)
  intro a b h
  cases a <;> cases b <;> simp [equalRangeDirection, h01, Ne.symm h01] at h ⊢

/-- Every node has the same number of fields, including its tag and direction. -/
def EqualRangeTreeNode.numericalFields (M : MembershipModel) {omega : M.Carrier}
    (tags : Fin 5 → M.Carrier) (zero : M.Carrier) :
    EqualRangeTreeNode {i : M.Carrier // M.mem i omega} → Fin 5 → M.Carrier
  | .root => ![tags 0, zero, zero, zero, zero]
  | .inclusion reverse => ![tags 1, equalRangeDirection tags reverse, zero, zero, zero]
  | .row reverse i => ![tags 2, equalRangeDirection tags reverse, i.val, zero, zero]
  | .matchRow reverse i j => ![tags 3, equalRangeDirection tags reverse, i.val, j.val, zero]
  | .bit reverse i j k => ![tags 4, equalRangeDirection tags reverse, i.val, j.val, k.val]

theorem equalRangeTreeNode_numericalFields_injective (M : MembershipModel)
    {omega zero : M.Carrier} {tags : Fin 5 → M.Carrier}
    (hTags : Function.Injective tags) :
    Function.Injective (EqualRangeTreeNode.numericalFields (omega := omega) M tags zero) := by
  intro x y h
  have h0 := congrFun h (0 : Fin 5)
  have h1 := congrFun h (1 : Fin 5)
  have h2 := congrFun h (2 : Fin 5)
  have h3 := congrFun h (3 : Fin 5)
  have h4 := congrFun h (4 : Fin 5)
  have hDir := equalRangeDirection_injective hTags
  cases x <;> cases y
  all_goals try (have hKind := hTags h0; omega)
  all_goals first
    | rfl
    | (congr 1 <;> first
        | exact hDir h1
        | exact Subtype.ext h2
        | exact Subtype.ext h3
        | exact Subtype.ext h4)

private theorem equalRangeTreeNode_numericalFields_mem (M : MembershipModel)
    {omega zero : M.Carrier} {tags : Fin 5 → M.Carrier}
    (hTags : ∀ t, M.mem (tags t) omega) (hZero : M.mem zero omega)
    (node : EqualRangeTreeNode {i : M.Carrier // M.mem i omega}) (field : Fin 5) :
    M.mem (node.numericalFields M tags zero field) omega := by
  have hDirection (r : Bool) : M.mem (equalRangeDirection tags r) omega := by
    cases r
    · exact hTags 0
    · exact hTags 1
  cases node with
  | root => fin_cases field <;> first | exact hTags 0 | exact hZero
  | inclusion r => fin_cases field <;> first | exact hTags 1 | exact hDirection r | exact hZero
  | row r i =>
    fin_cases field <;> first | exact hTags 2 | exact hDirection r | exact i.property | exact hZero
  | matchRow r i j =>
    fin_cases field <;>
      first | exact hTags 3 | exact hDirection r | exact i.property | exact j.property | exact hZero
  | bit r i j k =>
    fin_cases field <;>
      first | exact hTags 4 | exact hDirection r | exact i.property | exact j.property | exact k.property

/-- The numerical addresses exist in omega, are injective on nodes, and
are exactly the outputs of the corresponding fixed-length packing formula. -/
theorem zfModel_equalRangeTreeNumericalAddresses
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing zero : M.Carrier} {tags : Fin 5 → M.Carrier}
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing)
    (hZero : M.mem zero omega) (hTags : Function.Injective tags)
    (hTagsMem : ∀ t, M.mem (tags t) omega) :
    ∃ address : EqualRangeTreeNode {i : M.Carrier // M.mem i omega} → M.Carrier,
      Function.Injective address ∧ (∀ node, M.mem (address node) omega) ∧
      ∀ node result, InternalNumericalTupleValue M pairing zero
        (node.numericalFields M tags zero) result ↔ address node = result := by
  classical
  have hExists (node : EqualRangeTreeNode {i : M.Carrier // M.mem i omega}) :
      ∃! value, M.mem value omega ∧ InternalNumericalTupleValue M pairing zero
        (node.numericalFields M tags zero) value :=
    zfModel_numericalTupleValue_existsUnique M hZF (node.numericalFields M tags zero)
      hSquare hPairing hZero (equalRangeTreeNode_numericalFields_mem M hTagsMem hZero node)
  let address := fun node => Classical.choose (hExists node)
  have hAddress (node : EqualRangeTreeNode {i : M.Carrier // M.mem i omega}) :=
    (Classical.choose_spec (hExists node)).1
  refine ⟨address, ?_, fun node => (hAddress node).1, ?_⟩
  · intro x y h
    apply equalRangeTreeNode_numericalFields_injective M hTags
    exact zfModel_numericalTupleValue_injective M hZF _ _ (address x)
      hPairing (hAddress x).2 (h.symm ▸ (hAddress y).2)
  · intro node result
    constructor
    · intro h
      obtain ⟨tail, hTail, entry, hp, hLookup⟩ := h
      have hMem := hPairing.2.1 entry result hLookup
      exact ((Classical.choose_spec (hExists node)).2 result
        ⟨hMem, tail, hTail, entry, hp, hLookup⟩).symm
    · intro h
      exact h ▸ (hAddress node).2

end Papers.DixmierSpectra260926319v2.Certificate
