module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFBoundedBorelCode

/-!
# A membership formula for evaluating bounded-depth real Borel codes

The formulas use the internal numerical graph and the actual code real
as parameters. Each fixed bound is compiled to first-order membership
syntax. Its realization is the same recursion used to interpret the
serialized records.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion

universe u

private noncomputable def borelRecordAt {α : Type*}
    (pairing real node record : α) : MembershipLanguage.Formula α :=
  exOne fun lift i => internalNumericalPairValueAt (lift pairing) (lift node) (lift record) i ⊓
    memAt i (lift real)

private theorem realize_borelRecordAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (pairing real node record : α) :
    (borelRecordAt pairing real node record).Realize v ↔
      InternalBorelCodeRecord M (v pairing) (v real) (v node) (v record) := by
  simp only [borelRecordAt, InternalBorelCodeRecord, realize_exOne M, Formula.realize_inf,
    internalNumericalPairValueAt_realizes M, realize_memAt M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def borelMarkerAt {α : Type*}
    (pairing zero real kind node : α) : MembershipLanguage.Formula α :=
  exOne fun lift record => internalNumericalPairValueAt (lift pairing) (lift kind) (lift zero)
    record ⊓ borelRecordAt (lift pairing) (lift real) (lift node) record

private theorem realize_borelMarkerAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    {omega : M.Carrier} (tags : InternalBorelCodeTags M omega)
    (t : Fin 4 → α) (hTags : ∀ i, v (t i) = tags.tag i)
    (pairing zero real : α) (kind : Fin 4) (node : α) :
    (borelMarkerAt pairing zero real (t kind) node).Realize v ↔
      InternalBorelNodeMarkers M tags (v pairing) (v zero) (v real) kind (v node) := by
  simp only [borelMarkerAt, InternalBorelNodeMarkers, realize_exOne M, Formula.realize_inf,
    internalNumericalPairValueAt_realizes M, realize_borelRecordAt M, Sum.elim_inl, Sum.elim_inr,
    hTags]

private noncomputable def borelChildAt {α : Type*}
    (omega pairing real edgeTag parent child : α) : MembershipLanguage.Formula α :=
  memAt child omega ⊓ (exOne fun lift record =>
    internalNumericalPairValueAt (lift pairing) (lift edgeTag) (lift child) record ⊓
      borelRecordAt (lift pairing) (lift real) (lift parent) record)

private theorem realize_borelChildAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (omega : α) (tags : InternalBorelCodeTags M (v omega))
    (t : Fin 4 → α) (hTags : ∀ i, v (t i) = tags.tag i) (pairing real parent child : α) :
    (borelChildAt omega pairing real (t 2) parent child).Realize v ↔
      InternalBorelCodeChild M tags (v pairing) (v real) (v parent) (v child) := by
  simp only [borelChildAt, InternalBorelCodeChild, realize_exOne M, Formula.realize_inf,
    internalNumericalPairValueAt_realizes M, realize_borelRecordAt M, realize_memAt M,
    Sum.elim_inl, Sum.elim_inr, hTags]

private noncomputable def borelAtomAt {α : Type*}
    (omega pairing real atomTag node leftIndex rightIndex : α) : MembershipLanguage.Formula α :=
  memAt leftIndex omega ⊓ (memAt rightIndex omega ⊓
    (exOne fun a coords => exOne fun b record =>
      internalNumericalPairValueAt (b (a pairing)) (b (a leftIndex)) (b (a rightIndex))
        (b coords) ⊓
      (internalNumericalPairValueAt (b (a pairing)) (b (a atomTag)) (b coords) record ⊓
        borelRecordAt (b (a pairing)) (b (a real)) (b (a node)) record)))

private theorem realize_borelAtomAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (omega : α) (tags : InternalBorelCodeTags M (v omega))
    (t : Fin 4 → α) (hTags : ∀ i, v (t i) = tags.tag i)
    (pairing real node leftIndex rightIndex : α) :
    (borelAtomAt omega pairing real (t 3) node leftIndex rightIndex).Realize v ↔
      InternalBorelCodeAtom M tags (v pairing) (v real) (v node) (v leftIndex) (v rightIndex) := by
  simp only [borelAtomAt, InternalBorelCodeAtom, realize_exOne M, Formula.realize_inf,
    internalNumericalPairValueAt_realizes M, realize_borelRecordAt M, realize_memAt M,
    Sum.elim_inl, Sum.elim_inr, hTags]

/-- Compile one finite-rank truth test to the first-order membership language. -/
@[no_expose] noncomputable def internalBorelHoldsAtFormula :
    (n : ℕ) → {α : Type u} → (omega pairing zero real : α) → (tags : Fin 4 → α) →
      (left right node : α) → MembershipLanguage.Formula α
  | 0, _, omega, pairing, _, real, tags, left, right, node =>
      exOne fun a i => exOne fun b j =>
        borelAtomAt (b (a omega)) (b (a pairing)) (b (a real)) (b (a (tags 3)))
          (b (a node)) (b i) j ⊓ (memAt (b i) (b (a left))).iff (memAt j (b (a right)))
  | n + 1, _, omega, pairing, zero, real, tags, left, right, node =>
      (borelMarkerAt pairing zero real (tags 0) node ⊓
        (allOne fun a child =>
          (borelChildAt (a omega) (a pairing) (a real) (a (tags 2)) (a node) child).imp
            (internalBorelHoldsAtFormula n (a omega) (a pairing) (a zero) (a real)
              (a ∘ tags) (a left) (a right) child))) ⊔
      (borelMarkerAt pairing zero real (tags 1) node ⊓
        (exOne fun a child =>
          borelChildAt (a omega) (a pairing) (a real) (a (tags 2)) (a node) child ⊓
            internalBorelHoldsAtFormula n (a omega) (a pairing) (a zero) (a real)
              (a ∘ tags) (a left) (a right) child))

/-- The internal test reads the same tree that is evaluated by the semantic proof. -/
theorem internalBorelHoldsAtFormula_realizes (M : MembershipModel) (n : ℕ)
    {α : Type u} (v : α → M.Carrier) (omega pairing zero real : α)
    (tags : InternalBorelCodeTags M (v omega)) (t : Fin 4 → α)
    (hTags : ∀ i, v (t i) = tags.tag i) (left right node : α) :
    (internalBorelHoldsAtFormula n omega pairing zero real t left right node).Realize v ↔
      InternalBorelCodeHoldsAt M tags (v pairing) (v zero) (v real) (v left) (v right) n (v node) := by
  induction n generalizing α with
  | zero =>
    simp only [internalBorelHoldsAtFormula, InternalBorelCodeHoldsAt, InternalBorelLeafHolds,
      realize_exOne M, Formula.realize_inf, Formula.realize_iff, realize_memAt M,
      Sum.elim_inl, Sum.elim_inr]
    refine exists_congr fun i => exists_congr fun j => and_congr ?_ Iff.rfl
    exact realize_borelAtomAt M
      (Sum.elim (Sum.elim v (fun _ : Unit => i)) (fun _ : Unit => j))
      (Sum.inl (Sum.inl omega)) tags (fun k => Sum.inl (Sum.inl (t k))) hTags
      (Sum.inl (Sum.inl pairing)) (Sum.inl (Sum.inl real)) (Sum.inl (Sum.inl node))
      (Sum.inl (Sum.inr ())) (Sum.inr ())
  | succ n ih =>
    simp only [internalBorelHoldsAtFormula, InternalBorelCodeHoldsAt,
      Formula.realize_inf, Formula.realize_sup, Formula.realize_imp, realize_allOne M,
      realize_exOne M, realize_borelMarkerAt M v tags t hTags]
    have hChild (x : M.Carrier) :=
      realize_borelChildAt M (Sum.elim v (fun _ : Unit => x))
        (Sum.inl omega) tags (Sum.inl ∘ t) hTags
        (Sum.inl pairing) (Sum.inl real) (Sum.inl node) (Sum.inr ())
    have hHolds (x : M.Carrier) :=
      ih (Sum.elim v (fun _ : Unit => x)) (Sum.inl omega) (Sum.inl pairing) (Sum.inl zero)
        (Sum.inl real) tags (Sum.inl ∘ t) hTags (Sum.inl left) (Sum.inl right) (Sum.inr ())
    exact or_congr
      (and_congr Iff.rfl (forall_congr' fun x => imp_congr (hChild x) (hHolds x)))
      (and_congr Iff.rfl (exists_congr fun x => and_congr (hChild x) (hHolds x)))

end Papers.DixmierSpectra260926319v2.Certificate
