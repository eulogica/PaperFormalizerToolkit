module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalAdditionLeftLaws
public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalAdditionOrder

/-!
# Formal integer differences of model naturals

The represented addition gives an operation on the membership subtype by
unique choice. Its arithmetic laws make equality of cross sums an equivalence
relation on pairs. The witnessed version expresses the same relation using
only the represented addition predicate.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory

/-- The subtype of elements of the model's represented natural-number set. -/
abbrev InternalNatural (M : MembershipModel) (omega : M.Carrier) :=
  {x : M.Carrier // M.mem x omega}

namespace InternalNatural

variable (Z : ZFCModel) {omega zero : Z.1.Carrier}
  (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)

/-- Addition on the natural-number subtype, read from the unique represented value. -/
noncomputable def add (a b : InternalNatural Z.1 omega) : InternalNatural Z.1 omega :=
  let hExists :=
    (zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero a.property b.property).exists
  ⟨hExists.choose, hExists.choose_spec.2.2.1⟩

theorem add_spec (a b : InternalNatural Z.1 omega) :
    IsInternalNaturalAddition Z.1 omega zero a.val b.val (add Z hOmega hZero a b).val :=
  (zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero a.property b.property).exists.choose_spec

theorem add_eq_of_rep {a b s : InternalNatural Z.1 omega}
    (hs : IsInternalNaturalAddition Z.1 omega zero a.val b.val s.val) :
    add Z hOmega hZero a b = s := by
  apply Subtype.ext
  obtain ⟨_, _, hUnique⟩ :=
    zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero a.property b.property
  exact (hUnique _ (add_spec Z hOmega hZero a b)).trans (hUnique _ hs).symm

theorem add_comm (a b : InternalNatural Z.1 omega) :
    add Z hOmega hZero a b = add Z hOmega hZero b a := by
  apply add_eq_of_rep Z hOmega hZero
  exact zfcModel_internalNaturalAddition_comm Z hOmega hZero (add_spec Z hOmega hZero b a)

theorem add_assoc (a b c : InternalNatural Z.1 omega) :
    add Z hOmega hZero (add Z hOmega hZero a b) c =
      add Z hOmega hZero a (add Z hOmega hZero b c) := by
  symm
  apply add_eq_of_rep Z hOmega hZero
  exact zfcModel_internalNaturalAddition_assoc Z hOmega hZero
    (add_spec Z hOmega hZero a b) (add_spec Z hOmega hZero b c)
    (add_spec Z hOmega hZero (add Z hOmega hZero a b) c)

theorem add_left_cancel {a b c : InternalNatural Z.1 omega}
    (h : add Z hOmega hZero a b = add Z hOmega hZero a c) : b = c := by
  have hc : IsInternalNaturalAddition Z.1 omega zero a.val c.val (add Z hOmega hZero a b).val :=
    h.symm ▸ add_spec Z hOmega hZero a c
  exact Subtype.ext
    (zfcModel_internalNaturalAddition_right_injective Z hOmega hZero
      (add_spec Z hOmega hZero a b) hc)

theorem add_right_cancel {a b c : InternalNatural Z.1 omega}
    (h : add Z hOmega hZero a c = add Z hOmega hZero b c) : a = b :=
  add_left_cancel Z hOmega hZero
    ((add_comm Z hOmega hZero c a).trans (h.trans (add_comm Z hOmega hZero b c)))

end InternalNatural

/-- The two differences have one common represented cross sum. -/
def IsInternalIntegerDifferenceRelated (M : MembershipModel)
    (omega zero a b c d : M.Carrier) : Prop :=
  ∃ sum, IsInternalNaturalAddition M omega zero a d sum ∧
    IsInternalNaturalAddition M omega zero c b sum

namespace InternalIntegerDifference

open InternalNatural

variable (Z : ZFCModel) {omega zero : Z.1.Carrier}
  (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)

/-- Equality of formal differences on ordered pairs of model naturals. -/
def Related (p q : InternalNatural Z.1 omega × InternalNatural Z.1 omega) : Prop :=
  InternalNatural.add Z hOmega hZero p.1 q.2 =
    InternalNatural.add Z hOmega hZero q.1 p.2

theorem related_iff_witnessed (p q : InternalNatural Z.1 omega × InternalNatural Z.1 omega) :
    Related Z hOmega hZero p q ↔
      IsInternalIntegerDifferenceRelated Z.1 omega zero p.1.val p.2.val q.1.val q.2.val := by
  constructor
  · intro h
    have hSum : InternalNatural.add Z hOmega hZero p.1 q.2 =
        InternalNatural.add Z hOmega hZero q.1 p.2 := h
    exact ⟨_, add_spec Z hOmega hZero p.1 q.2, hSum.symm ▸ add_spec Z hOmega hZero q.1 p.2⟩
  · rintro ⟨sum, hPQ, hQP⟩
    let s : InternalNatural Z.1 omega := ⟨sum, hPQ.2.2.1⟩
    exact (add_eq_of_rep Z hOmega hZero (s := s) hPQ).trans
      (add_eq_of_rep Z hOmega hZero (s := s) hQP).symm

private theorem cross_add_swap (a b c : InternalNatural Z.1 omega) :
    InternalNatural.add Z hOmega hZero (InternalNatural.add Z hOmega hZero a b) c =
      InternalNatural.add Z hOmega hZero (InternalNatural.add Z hOmega hZero a c) b := by
  let sum := InternalNatural.add Z hOmega hZero
  change sum (sum a b) c = sum (sum a c) b
  calc
    sum (sum a b) c = sum a (sum b c) := InternalNatural.add_assoc Z hOmega hZero a b c
    _ = sum a (sum c b) := congrArg (sum a) (InternalNatural.add_comm Z hOmega hZero b c)
    _ = sum (sum a c) b := (InternalNatural.add_assoc Z hOmega hZero a c b).symm

/-- Cross-sum equality is an equivalence relation by cancellation of a common summand. -/
theorem equivalence : Equivalence (Related Z hOmega hZero) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rfl
  · intro p q h
    exact Eq.symm h
  · intro p q r hpq hqr
    let sum := InternalNatural.add Z hOmega hZero
    change sum p.1 q.2 = sum q.1 p.2 at hpq
    change sum q.1 r.2 = sum r.1 q.2 at hqr
    change sum p.1 r.2 = sum r.1 p.2
    apply InternalNatural.add_right_cancel Z hOmega hZero (c := q.2)
    calc
      sum (sum p.1 r.2) q.2 = sum (sum p.1 q.2) r.2 := cross_add_swap Z hOmega hZero _ _ _
      _ = sum (sum q.1 p.2) r.2 := congrArg (fun x => sum x r.2) hpq
      _ = sum (sum q.1 r.2) p.2 := cross_add_swap Z hOmega hZero _ _ _
      _ = sum (sum r.1 q.2) p.2 := congrArg (fun x => sum x p.2) hqr
      _ = sum (sum r.1 p.2) q.2 := cross_add_swap Z hOmega hZero _ _ _

/-- The setoid of formal differences of pairs of model naturals. -/
def setoid : Setoid (InternalNatural Z.1 omega × InternalNatural Z.1 omega) where
  r := Related Z hOmega hZero
  iseqv := equivalence Z hOmega hZero

end InternalIntegerDifference

end Papers.DixmierSpectra260926319v2.Certificate
