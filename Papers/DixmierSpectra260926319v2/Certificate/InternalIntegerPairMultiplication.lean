module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalIntegerDifference
public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalMultiplicationSemiring

/-!
# Multiplication of formal integer differences

The product has coordinates `ac + bd` and `ad + bc`. The witnessed
description uses only represented natural operations. Distributivity and
commutativity give compatibility with the formal difference relation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory

namespace InternalNatural

variable (Z : ZFCModel) {omega zero : Z.1.Carrier}
  (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)

/-- The unique represented product as an element of the natural-number subtype. -/
noncomputable def mul (a b : InternalNatural Z.1 omega) : InternalNatural Z.1 omega :=
  let hExists :=
    (zfcModel_internalNaturalMultiplication_existsUnique
      Z hOmega hZero a.property b.property).exists
  ⟨hExists.choose, hExists.choose_spec.2.2.1⟩

theorem mul_spec (a b : InternalNatural Z.1 omega) :
    IsInternalNaturalMultiplication Z.1 omega zero a.val b.val (mul Z hOmega hZero a b).val :=
  (zfcModel_internalNaturalMultiplication_existsUnique
    Z hOmega hZero a.property b.property).exists.choose_spec

theorem mul_eq_of_rep {a b s : InternalNatural Z.1 omega}
    (hs : IsInternalNaturalMultiplication Z.1 omega zero a.val b.val s.val) :
    mul Z hOmega hZero a b = s := by
  apply Subtype.ext
  obtain ⟨_, _, hUnique⟩ :=
    zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero a.property b.property
  exact (hUnique _ (mul_spec Z hOmega hZero a b)).trans (hUnique _ hs).symm

theorem mul_comm (a b : InternalNatural Z.1 omega) :
    mul Z hOmega hZero a b = mul Z hOmega hZero b a := by
  apply mul_eq_of_rep Z hOmega hZero
  exact zfcModel_internalNaturalMultiplication_comm Z hOmega hZero (mul_spec Z hOmega hZero b a)

theorem add_mul (a b c : InternalNatural Z.1 omega) :
    mul Z hOmega hZero (add Z hOmega hZero a b) c =
      add Z hOmega hZero (mul Z hOmega hZero a c) (mul Z hOmega hZero b c) := by
  apply mul_eq_of_rep Z hOmega hZero
  exact (zfcModel_internalNaturalMultiplication_add_mul_iff Z hOmega hZero
    (add_spec Z hOmega hZero a b) (mul_spec Z hOmega hZero a c)
    (mul_spec Z hOmega hZero b c)).mpr
    (add_spec Z hOmega hZero (mul Z hOmega hZero a c) (mul Z hOmega hZero b c))

end InternalNatural

/-- The represented product of two formal differences given by four product witnesses. -/
def IsInternalIntegerPairMul (M : MembershipModel)
    (omega zero a b c d u v : M.Carrier) : Prop :=
  ∃ ac bd ad bc,
    IsInternalNaturalMultiplication M omega zero a c ac ∧
    IsInternalNaturalMultiplication M omega zero b d bd ∧
    IsInternalNaturalMultiplication M omega zero a d ad ∧
    IsInternalNaturalMultiplication M omega zero b c bc ∧
    IsInternalNaturalAddition M omega zero ac bd u ∧
    IsInternalNaturalAddition M omega zero ad bc v

namespace InternalIntegerDifference

variable (Z : ZFCModel) {omega zero : Z.1.Carrier}
  (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)

/-- Multiply formal differences using `ac + bd` and `ad + bc` as the two coordinates. -/
noncomputable def pairMul (p q : InternalNatural Z.1 omega × InternalNatural Z.1 omega) :
    InternalNatural Z.1 omega × InternalNatural Z.1 omega :=
  let sum := InternalNatural.add Z hOmega hZero
  let product := InternalNatural.mul Z hOmega hZero
  (sum (product p.1 q.1) (product p.2 q.2), sum (product p.1 q.2) (product p.2 q.1))

theorem pairMul_eq_iff_witnessed (p q r : InternalNatural Z.1 omega × InternalNatural Z.1 omega) :
    pairMul Z hOmega hZero p q = r ↔
      IsInternalIntegerPairMul Z.1 omega zero p.1.val p.2.val q.1.val q.2.val r.1.val r.2.val := by
  let product := InternalNatural.mul Z hOmega hZero
  constructor
  · rintro rfl
    exact ⟨(product p.1 q.1).val, (product p.2 q.2).val,
      (product p.1 q.2).val, (product p.2 q.1).val,
      InternalNatural.mul_spec Z hOmega hZero p.1 q.1,
      InternalNatural.mul_spec Z hOmega hZero p.2 q.2,
      InternalNatural.mul_spec Z hOmega hZero p.1 q.2,
      InternalNatural.mul_spec Z hOmega hZero p.2 q.1,
      InternalNatural.add_spec Z hOmega hZero (product p.1 q.1) (product p.2 q.2),
      InternalNatural.add_spec Z hOmega hZero (product p.1 q.2) (product p.2 q.1)⟩
  · rintro ⟨ac, bd, ad, bc, hAC, hBD, hAD, hBC, hU, hV⟩
    have hAC' : (product p.1 q.1).val = ac := congrArg Subtype.val
      (InternalNatural.mul_eq_of_rep Z hOmega hZero
        (a := p.1) (b := q.1) (s := ⟨ac, hAC.2.2.1⟩) hAC)
    have hBD' : (product p.2 q.2).val = bd := congrArg Subtype.val
      (InternalNatural.mul_eq_of_rep Z hOmega hZero
        (a := p.2) (b := q.2) (s := ⟨bd, hBD.2.2.1⟩) hBD)
    have hAD' : (product p.1 q.2).val = ad := congrArg Subtype.val
      (InternalNatural.mul_eq_of_rep Z hOmega hZero
        (a := p.1) (b := q.2) (s := ⟨ad, hAD.2.2.1⟩) hAD)
    have hBC' : (product p.2 q.1).val = bc := congrArg Subtype.val
      (InternalNatural.mul_eq_of_rep Z hOmega hZero
        (a := p.2) (b := q.1) (s := ⟨bc, hBC.2.2.1⟩) hBC)
    have hFirst : IsInternalNaturalAddition Z.1 omega zero
        (product p.1 q.1).val (product p.2 q.2).val r.1.val := by
      rwa [hAC', hBD']
    have hSecond : IsInternalNaturalAddition Z.1 omega zero
        (product p.1 q.2).val (product p.2 q.1).val r.2.val := by
      rwa [hAD', hBC']
    exact Prod.ext (InternalNatural.add_eq_of_rep Z hOmega hZero hFirst)
      (InternalNatural.add_eq_of_rep Z hOmega hZero hSecond)

private theorem addOuterInterchange (a b c d : InternalNatural Z.1 omega) :
    let sum := InternalNatural.add Z hOmega hZero
    sum (sum a b) (sum c d) = sum (sum a d) (sum b c) := by
  let sum := InternalNatural.add Z hOmega hZero
  change sum (sum a b) (sum c d) = sum (sum a d) (sum b c)
  calc
    sum (sum a b) (sum c d) = sum a (sum b (sum c d)) :=
      InternalNatural.add_assoc Z hOmega hZero a b (sum c d)
    _ = sum a (sum (sum b c) d) :=
      congrArg (sum a) (InternalNatural.add_assoc Z hOmega hZero b c d).symm
    _ = sum a (sum d (sum b c)) :=
      congrArg (sum a) (InternalNatural.add_comm Z hOmega hZero (sum b c) d)
    _ = sum (sum a d) (sum b c) :=
      (InternalNatural.add_assoc Z hOmega hZero a d (sum b c)).symm

theorem pairMul_comm (p q : InternalNatural Z.1 omega × InternalNatural Z.1 omega) :
    pairMul Z hOmega hZero p q = pairMul Z hOmega hZero q p := by
  let sum := InternalNatural.add Z hOmega hZero
  let product := InternalNatural.mul Z hOmega hZero
  apply Prod.ext
  · exact congrArg₂ sum (InternalNatural.mul_comm Z hOmega hZero p.1 q.1)
      (InternalNatural.mul_comm Z hOmega hZero p.2 q.2)
  · change sum (product p.1 q.2) (product p.2 q.1) = sum (product q.1 p.2) (product q.2 p.1)
    calc
      sum (product p.1 q.2) (product p.2 q.1) = sum (product q.2 p.1) (product q.1 p.2) :=
        congrArg₂ sum (InternalNatural.mul_comm Z hOmega hZero p.1 q.2)
          (InternalNatural.mul_comm Z hOmega hZero p.2 q.1)
      _ = sum (product q.1 p.2) (product q.2 p.1) :=
        InternalNatural.add_comm Z hOmega hZero _ _

/-- Multiplying by a fixed pair respects cross-sum equality in the first argument. -/
theorem pairMul_left_congr {p p' : InternalNatural Z.1 omega × InternalNatural Z.1 omega}
    (q : InternalNatural Z.1 omega × InternalNatural Z.1 omega) (hp : Related Z hOmega hZero p p') :
    Related Z hOmega hZero (pairMul Z hOmega hZero p q) (pairMul Z hOmega hZero p' q) := by
  let sum := InternalNatural.add Z hOmega hZero
  let product := InternalNatural.mul Z hOmega hZero
  change sum p.1 p'.2 = sum p'.1 p.2 at hp
  have hp' : sum p.2 p'.1 = sum p'.2 p.1 :=
    (InternalNatural.add_comm Z hOmega hZero p.2 p'.1).trans
      (hp.symm.trans (InternalNatural.add_comm Z hOmega hZero p.1 p'.2))
  change sum (sum (product p.1 q.1) (product p.2 q.2)) (sum (product p'.1 q.2) (product p'.2 q.1)) =
    sum (sum (product p'.1 q.1) (product p'.2 q.2)) (sum (product p.1 q.2) (product p.2 q.1))
  calc
    _ = sum (sum (product p.1 q.1) (product p'.2 q.1)) (sum (product p.2 q.2) (product p'.1 q.2)) :=
      addOuterInterchange Z hOmega hZero _ _ _ _
    _ = sum (product (sum p.1 p'.2) q.1) (product (sum p.2 p'.1) q.2) :=
      congrArg₂ sum (InternalNatural.add_mul Z hOmega hZero p.1 p'.2 q.1).symm
        (InternalNatural.add_mul Z hOmega hZero p.2 p'.1 q.2).symm
    _ = sum (product (sum p'.1 p.2) q.1) (product (sum p'.2 p.1) q.2) :=
      congrArg₂ sum (congrArg (fun x ↦ product x q.1) hp)
        (congrArg (fun x ↦ product x q.2) hp')
    _ = sum (sum (product p'.1 q.1) (product p.2 q.1)) (sum (product p'.2 q.2) (product p.1 q.2)) :=
      congrArg₂ sum (InternalNatural.add_mul Z hOmega hZero p'.1 p.2 q.1)
        (InternalNatural.add_mul Z hOmega hZero p'.2 p.1 q.2)
    _ = _ := (addOuterInterchange Z hOmega hZero _ _ _ _).symm

theorem pairMul_right_congr {q q' : InternalNatural Z.1 omega × InternalNatural Z.1 omega}
    (p : InternalNatural Z.1 omega × InternalNatural Z.1 omega) (hq : Related Z hOmega hZero q q') :
    Related Z hOmega hZero (pairMul Z hOmega hZero p q) (pairMul Z hOmega hZero p q') := by
  rw [pairMul_comm Z hOmega hZero p q, pairMul_comm Z hOmega hZero p q']
  exact pairMul_left_congr Z hOmega hZero p hq

/-- The product respects the cross-sum relation in both arguments. -/
theorem pairMul_congr {p p' q q' : InternalNatural Z.1 omega × InternalNatural Z.1 omega}
    (hp : Related Z hOmega hZero p p') (hq : Related Z hOmega hZero q q') :
    Related Z hOmega hZero (pairMul Z hOmega hZero p q) (pairMul Z hOmega hZero p' q') :=
  (equivalence Z hOmega hZero).trans (pairMul_left_congr Z hOmega hZero q hp)
    (pairMul_right_congr Z hOmega hZero p' hq)

end InternalIntegerDifference

end Papers.DixmierSpectra260926319v2.Certificate
