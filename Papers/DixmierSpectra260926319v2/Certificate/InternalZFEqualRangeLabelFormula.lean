module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFEqualRangeTree
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFRealLabelGraph
import Mathlib.Tactic.FinCases

/-!
# The formula defining the numerical record graph of the equal-range tree

Node addresses have five fields: the node kind, the inclusion direction,
and up to three represented indices. Unused fields contain zero. The
record graph uses the same pair injection for operator markers, child
links, and the two numerical positions of each clopen leaf.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion

private noncomputable def rangeAddressAt {α : Type*}
    (pairing zero : α) (tags : Fin 5 → α) (kind : Fin 5)
    (direction i j k result : α) : MembershipLanguage.Formula α :=
  internalNumericalTupleValueAt 5 pairing zero ![tags kind, direction, i, j, k] result

private theorem realize_rangeAddressAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (pairing zero : α) (tags : Fin 5 → α) (kind : Fin 5)
    (direction i j k result : α) :
    (rangeAddressAt pairing zero tags kind direction i j k result).Realize valuation ↔
      InternalNumericalTupleValue M (valuation pairing) (valuation zero)
        ![valuation (tags kind), valuation direction, valuation i, valuation j, valuation k]
        (valuation result) := by
  have hFields :
      valuation ∘ (![tags kind, direction, i, j, k] : Fin 5 → α) =
        ![valuation (tags kind), valuation direction, valuation i, valuation j, valuation k] := by
    funext k
    fin_cases k <;> rfl
  unfold rangeAddressAt
  rw [internalNumericalTupleValueAt_realizes, hFields]

private noncomputable def rangeAtomCoordinatesAt {α : Type*}
    (pairing first second bit record atomTag : α) : MembershipLanguage.Formula α :=
  exOne fun a leftIndex => exOne fun b rightIndex => exOne fun c coordinates =>
    internalNumericalPairValueAt (c (b (a pairing))) (c (b (a first))) (c (b (a bit)))
      (c (b leftIndex)) ⊓
    (internalNumericalPairValueAt (c (b (a pairing))) (c (b (a second))) (c (b (a bit)))
      (c rightIndex) ⊓
    (internalNumericalPairValueAt (c (b (a pairing))) (c (b leftIndex)) (c rightIndex) coordinates ⊓
      internalNumericalPairValueAt (c (b (a pairing))) (c (b (a atomTag))) coordinates
        (c (b (a record)))))

private theorem realize_rangeAtomCoordinatesAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (pairing first second bit record atomTag : α) :
    (rangeAtomCoordinatesAt pairing first second bit record atomTag).Realize valuation ↔
      ∃ a b c, InternalNumericalPairValue M (valuation pairing) (valuation first)
          (valuation bit) a ∧
        InternalNumericalPairValue M (valuation pairing) (valuation second) (valuation bit) b ∧
        InternalNumericalPairValue M (valuation pairing) a b c ∧
        InternalNumericalPairValue M (valuation pairing) (valuation atomTag) c (valuation record) := by
  simp only [rangeAtomCoordinatesAt, realize_exOne M, Formula.realize_inf,
    internalNumericalPairValueAt_realizes M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def rangeEdgeAt {α : Type*}
    (pairing zero : α) (tags : Fin 5 → α)
    (direction i j k node record : α) : MembershipLanguage.Formula α :=
  exOne fun a child =>
    let address := rangeAddressAt (a pairing) (a zero) (a ∘ tags)
    let z := a zero
    internalNumericalPairValueAt (a pairing) (a (tags 2)) child (a record) ⊓
      ((address 0 z z z z (a node) ⊓ address 1 (a direction) z z z child) ⊔
        (address 1 (a direction) z z z (a node) ⊓ address 2 (a direction) (a i) z z child) ⊔
        (address 2 (a direction) (a i) z z (a node) ⊓
          address 3 (a direction) (a i) (a j) z child) ⊔
        (address 3 (a direction) (a i) (a j) z (a node) ⊓
          address 4 (a direction) (a i) (a j) (a k) child))

private noncomputable def rangeRecordsAt {α : Type*}
    (omega pairing zero : α) (tags : Fin 5 → α)
    (direction i j k node record : α) : MembershipLanguage.Formula α :=
  let address := rangeAddressAt pairing zero tags
  let forward := (Term.var direction).equal (Term.var (tags 0))
  let reverse := (Term.var direction).equal (Term.var (tags 1))
  (forward ⊔ reverse) ⊓ (memAt i omega ⊓ (memAt j omega ⊓ (memAt k omega ⊓
    (((address 0 zero zero zero zero node ⊔
        address 1 direction zero zero zero node ⊔ address 3 direction i j zero node) ⊓
      internalNumericalPairValueAt pairing (tags 0) zero record) ⊔
      (address 2 direction i zero zero node ⊓
        internalNumericalPairValueAt pairing (tags 1) zero record) ⊔
      rangeEdgeAt pairing zero tags direction i j k node record ⊔
      (address 4 direction i j k node ⊓
        ((forward ⊓ rangeAtomCoordinatesAt pairing i j k record (tags 3)) ⊔
          (reverse ⊓ rangeAtomCoordinatesAt pairing j i k record (tags 3))))))))

/-- There are five tag parameters, followed by omega, the pairing graph,
zero, the node address, and the record address. -/
@[no_expose] noncomputable def internalEqualRangeLabelFormula : MembershipLanguage.Formula (Fin 10) :=
  exOne fun a direction => exOne fun b i => exOne fun c j => exOne fun d k =>
    let lift := d ∘ c ∘ b ∘ a
    rangeRecordsAt (lift 5) (lift 6) (lift 7)
      (fun t => lift ⟨t.val, Nat.lt_trans t.isLt (by decide)⟩)
      (d (c (b direction))) (d (c i)) (d j) k
      (lift 8) (lift 9)

/-- The geometric interpretation of a numerical address for this tree. -/
def InternalEqualRangeAddress (M : MembershipModel) (pairing zero : M.Carrier)
    (tags : Fin 5 → M.Carrier) (kind : Fin 5)
    (direction i j k result : M.Carrier) : Prop :=
  InternalNumericalTupleValue M pairing zero ![tags kind, direction, i, j, k] result

def InternalEqualRangeAtomCoordinates (M : MembershipModel)
    (pairing first second bit record atomTag : M.Carrier) : Prop :=
  ∃ a b c, InternalNumericalPairValue M pairing first bit a ∧
    InternalNumericalPairValue M pairing second bit b ∧
    InternalNumericalPairValue M pairing a b c ∧
    InternalNumericalPairValue M pairing atomTag c record

def InternalEqualRangeEdge (M : MembershipModel)
    (pairing zero : M.Carrier) (tags : Fin 5 → M.Carrier)
    (direction i j k node record : M.Carrier) : Prop :=
  let addr := InternalEqualRangeAddress M pairing zero tags
  ∃ child, InternalNumericalPairValue M pairing (tags 2) child record ∧
    ((addr 0 zero zero zero zero node ∧ addr 1 direction zero zero zero child) ∨
      (addr 1 direction zero zero zero node ∧ addr 2 direction i zero zero child) ∨
      (addr 2 direction i zero zero node ∧ addr 3 direction i j zero child) ∨
      (addr 3 direction i j zero node ∧ addr 4 direction i j k child))

private theorem realize_rangeEdgeAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (pairing zero : α) (tags : Fin 5 → α)
    (direction i j k node record : α) :
    (rangeEdgeAt pairing zero tags direction i j k node record).Realize valuation ↔
      InternalEqualRangeEdge M (valuation pairing) (valuation zero) (valuation ∘ tags)
        (valuation direction) (valuation i) (valuation j) (valuation k) (valuation node)
        (valuation record) := by
  simp only [rangeEdgeAt, InternalEqualRangeEdge, InternalEqualRangeAddress, realize_exOne M,
    Formula.realize_inf, Formula.realize_sup, internalNumericalPairValueAt_realizes M,
    realize_rangeAddressAt M, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, or_assoc]

def InternalEqualRangeRecord (M : MembershipModel)
    (omega pairing zero : M.Carrier) (tags : Fin 5 → M.Carrier) (node record : M.Carrier) : Prop :=
  let addr := InternalEqualRangeAddress M pairing zero tags
  ∃ direction i j k, (direction = tags 0 ∨ direction = tags 1) ∧
    M.mem i omega ∧ M.mem j omega ∧ M.mem k omega ∧
    (((addr 0 zero zero zero zero node ∨ addr 1 direction zero zero zero node ∨
        addr 3 direction i j zero node) ∧
      InternalNumericalPairValue M pairing (tags 0) zero record) ∨
      (addr 2 direction i zero zero node ∧ InternalNumericalPairValue M pairing (tags 1) zero record) ∨
      InternalEqualRangeEdge M pairing zero tags direction i j k node record ∨
      (addr 4 direction i j k node ∧
        ((direction = tags 0 ∧ InternalEqualRangeAtomCoordinates M pairing i j k record (tags 3)) ∨
          (direction = tags 1 ∧ InternalEqualRangeAtomCoordinates M pairing j i k record (tags 3)))))

private theorem realize_rangeRecordsAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega pairing zero : α) (tags : Fin 5 → α)
    (direction i j k node record : α) :
    (rangeRecordsAt omega pairing zero tags direction i j k node record).Realize v ↔
      ((v direction = v (tags 0) ∨ v direction = v (tags 1)) ∧
        M.mem (v i) (v omega) ∧ M.mem (v j) (v omega) ∧ M.mem (v k) (v omega) ∧
        (((InternalEqualRangeAddress M (v pairing) (v zero) (v ∘ tags) 0
              (v zero) (v zero) (v zero) (v zero) (v node) ∨
            InternalEqualRangeAddress M (v pairing) (v zero) (v ∘ tags) 1
              (v direction) (v zero) (v zero) (v zero) (v node) ∨
            InternalEqualRangeAddress M (v pairing) (v zero) (v ∘ tags) 3
              (v direction) (v i) (v j) (v zero) (v node)) ∧
          InternalNumericalPairValue M (v pairing) (v (tags 0)) (v zero) (v record)) ∨
          (InternalEqualRangeAddress M (v pairing) (v zero) (v ∘ tags) 2
              (v direction) (v i) (v zero) (v zero) (v node) ∧
            InternalNumericalPairValue M (v pairing) (v (tags 1)) (v zero) (v record)) ∨
          InternalEqualRangeEdge M (v pairing) (v zero) (v ∘ tags)
            (v direction) (v i) (v j) (v k) (v node) (v record) ∨
          (InternalEqualRangeAddress M (v pairing) (v zero) (v ∘ tags) 4
              (v direction) (v i) (v j) (v k) (v node) ∧
            ((v direction = v (tags 0) ∧
              InternalEqualRangeAtomCoordinates M (v pairing) (v i) (v j) (v k)
                (v record) (v (tags 3))) ∨
              (v direction = v (tags 1) ∧
                InternalEqualRangeAtomCoordinates M (v pairing) (v j) (v i) (v k)
                  (v record) (v (tags 3))))))) := by
  simp only [rangeRecordsAt, InternalEqualRangeAddress, InternalEqualRangeAtomCoordinates,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_equal, Term.realize_var,
    realize_memAt M, realize_rangeAddressAt M, internalNumericalPairValueAt_realizes M,
    realize_rangeEdgeAt M, realize_rangeAtomCoordinatesAt M, Function.comp_apply, or_assoc]

/-- The first-order formula has exactly the specified finite-depth edge and
leaf records, prior to serializing the graph as a represented real. -/
theorem internalEqualRangeLabelFormula_realizes (M : MembershipModel)
    (v : Fin 10 → M.Carrier) :
    internalEqualRangeLabelFormula.Realize v ↔
      InternalEqualRangeRecord M (v 5) (v 6) (v 7)
        (fun t => v ⟨t.val, Nat.lt_trans t.isLt (by decide)⟩) (v 8) (v 9) := by
  simp only [internalEqualRangeLabelFormula, InternalEqualRangeRecord, realize_exOne M,
    realize_rangeRecordsAt M, Function.comp_def, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

end Papers.DixmierSpectra260926319v2.Certificate
