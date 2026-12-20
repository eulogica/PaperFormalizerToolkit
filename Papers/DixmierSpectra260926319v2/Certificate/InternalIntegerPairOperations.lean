module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalIntegerDifference

/-!
# Addition and negation of formal integer differences

Addition uses the represented natural sum in each coordinate. Negation
swaps the coordinates. Both operations respect the formal difference
relation, so they can be used to construct operations on the classes.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory

/-- Componentwise represented addition of two formal differences. -/
def IsInternalIntegerPairSum (M : MembershipModel)
    (omega zero a b c d u v : M.Carrier) : Prop :=
  IsInternalNaturalAddition M omega zero a c u ∧
    IsInternalNaturalAddition M omega zero b d v

/-- The represented negative exchanges the two natural coordinates. -/
def IsInternalIntegerPairNeg (M : MembershipModel)
    (omega a b u v : M.Carrier) : Prop :=
  M.mem a omega ∧ M.mem b omega ∧ u = b ∧ v = a

namespace InternalIntegerDifference

/-- Negation of a formal difference interchanges its coordinates. -/
def pairNeg {M : MembershipModel} {omega : M.Carrier}
    (p : InternalNatural M omega × InternalNatural M omega) :
    InternalNatural M omega × InternalNatural M omega :=
  (p.2, p.1)

theorem pairNeg_pairNeg {M : MembershipModel} {omega : M.Carrier}
    (p : InternalNatural M omega × InternalNatural M omega) : pairNeg (pairNeg p) = p := by
  cases p
  rfl

theorem pairNeg_eq_iff_witnessed {M : MembershipModel} {omega : M.Carrier}
    (p r : InternalNatural M omega × InternalNatural M omega) :
    pairNeg p = r ↔ IsInternalIntegerPairNeg M omega p.1.val p.2.val r.1.val r.2.val := by
  constructor
  · rintro rfl
    exact ⟨p.1.property, p.2.property, rfl, rfl⟩
  · rintro ⟨_, _, hFirst, hSecond⟩
    exact Prod.ext (Subtype.ext hFirst.symm) (Subtype.ext hSecond.symm)

variable (Z : ZFCModel) {omega zero : Z.1.Carrier}
  (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)

/-- Addition of formal differences adds the two coordinates separately. -/
noncomputable def pairAdd (p q : InternalNatural Z.1 omega × InternalNatural Z.1 omega) :
    InternalNatural Z.1 omega × InternalNatural Z.1 omega :=
  (InternalNatural.add Z hOmega hZero p.1 q.1, InternalNatural.add Z hOmega hZero p.2 q.2)

theorem pairAdd_eq_iff_witnessed (p q r : InternalNatural Z.1 omega × InternalNatural Z.1 omega) :
    pairAdd Z hOmega hZero p q = r ↔
      IsInternalIntegerPairSum Z.1 omega zero p.1.val p.2.val q.1.val q.2.val r.1.val r.2.val := by
  constructor
  · rintro rfl
    exact ⟨InternalNatural.add_spec Z hOmega hZero p.1 q.1,
      InternalNatural.add_spec Z hOmega hZero p.2 q.2⟩
  · rintro ⟨hFirst, hSecond⟩
    exact Prod.ext (InternalNatural.add_eq_of_rep Z hOmega hZero hFirst)
      (InternalNatural.add_eq_of_rep Z hOmega hZero hSecond)

private theorem addInterchange (a b c d : InternalNatural Z.1 omega) :
    let sum := InternalNatural.add Z hOmega hZero
    sum (sum a b) (sum c d) = sum (sum a c) (sum b d) := by
  let sum := InternalNatural.add Z hOmega hZero
  change sum (sum a b) (sum c d) = sum (sum a c) (sum b d)
  calc
    sum (sum a b) (sum c d) = sum a (sum b (sum c d)) :=
      InternalNatural.add_assoc Z hOmega hZero a b (sum c d)
    _ = sum a (sum (sum b c) d) :=
      congrArg (sum a) (InternalNatural.add_assoc Z hOmega hZero b c d).symm
    _ = sum a (sum (sum c b) d) :=
      congrArg (fun x => sum a (sum x d)) (InternalNatural.add_comm Z hOmega hZero b c)
    _ = sum a (sum c (sum b d)) :=
      congrArg (sum a) (InternalNatural.add_assoc Z hOmega hZero c b d)
    _ = sum (sum a c) (sum b d) :=
      (InternalNatural.add_assoc Z hOmega hZero a c (sum b d)).symm

/-- Componentwise addition respects the cross-sum relation in both arguments. -/
theorem pairAdd_congr {p p' q q' : InternalNatural Z.1 omega × InternalNatural Z.1 omega}
    (hp : Related Z hOmega hZero p p') (hq : Related Z hOmega hZero q q') :
    Related Z hOmega hZero (pairAdd Z hOmega hZero p q) (pairAdd Z hOmega hZero p' q') := by
  let sum := InternalNatural.add Z hOmega hZero
  change sum p.1 p'.2 = sum p'.1 p.2 at hp
  change sum q.1 q'.2 = sum q'.1 q.2 at hq
  change sum (sum p.1 q.1) (sum p'.2 q'.2) = sum (sum p'.1 q'.1) (sum p.2 q.2)
  calc
    sum (sum p.1 q.1) (sum p'.2 q'.2) = sum (sum p.1 p'.2) (sum q.1 q'.2) :=
      addInterchange Z hOmega hZero p.1 q.1 p'.2 q'.2
    _ = sum (sum p'.1 p.2) (sum q'.1 q.2) := congrArg₂ sum hp hq
    _ = sum (sum p'.1 q'.1) (sum p.2 q.2) :=
      (addInterchange Z hOmega hZero p'.1 q'.1 p.2 q.2).symm

/-- Swapping coordinates respects the cross-sum relation. -/
theorem pairNeg_congr {p q : InternalNatural Z.1 omega × InternalNatural Z.1 omega}
    (h : Related Z hOmega hZero p q) :
    Related Z hOmega hZero (pairNeg p) (pairNeg q) := by
  let sum := InternalNatural.add Z hOmega hZero
  change sum p.1 q.2 = sum q.1 p.2 at h
  change sum p.2 q.1 = sum q.2 p.1
  calc
    sum p.2 q.1 = sum q.1 p.2 := InternalNatural.add_comm Z hOmega hZero p.2 q.1
    _ = sum p.1 q.2 := h.symm
    _ = sum q.2 p.1 := InternalNatural.add_comm Z hOmega hZero p.1 q.2

/-- Adding the swapped pair gives the same difference as any diagonal pair. -/
theorem pairAdd_pairNeg_related_diagonal (p : InternalNatural Z.1 omega × InternalNatural Z.1 omega)
    (z : InternalNatural Z.1 omega) :
    Related Z hOmega hZero (pairAdd Z hOmega hZero p (pairNeg p)) (z, z) := by
  let sum := InternalNatural.add Z hOmega hZero
  change sum (sum p.1 p.2) z = sum z (sum p.2 p.1)
  calc
    sum (sum p.1 p.2) z = sum (sum p.2 p.1) z :=
      congrArg (fun x => sum x z) (InternalNatural.add_comm Z hOmega hZero p.1 p.2)
    _ = sum z (sum p.2 p.1) := InternalNatural.add_comm Z hOmega hZero (sum p.2 p.1) z

end InternalIntegerDifference

end Papers.DixmierSpectra260926319v2.Certificate
