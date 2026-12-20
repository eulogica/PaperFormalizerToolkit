module

public import Papers.PedersenFellMooreRanks.Helpers.CyclicQuotientDimensions
public import Papers.PedersenFellMooreRanks.Helpers.ProductTrivial

/-!
# Every divisor occurs as an irreducible dimension of Gamma_k

A periodic sign character of the normal elementary abelian subgroup is fixed exactly by the
kernel of cyclic reduction modulo d. Its stabilizer therefore has index d. Inducing the
trivial stabilizer representation gives a genuine unitary irreducible of dimension d.
Together with the cyclic-quotient divisor bound, this proves the exact dimension spectrum,
including k=1. The parameter range k>=1 excludes the degenerate group at k=0.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks

/-- The [unit-circle sign character](goal) sends zero modulo two to one and one to minus one. -/
noncomputable def gammaCircleSign : AddChar (ZMod 2) Circle :=
  AddChar.zmodChar 2 (ζ := -1) (by simp)

/-- [The unit-circle sign character takes the value one at zero](goal). -/
@[simp] lemma gammaCircleSign_zero : gammaCircleSign 0 = 1 := AddChar.map_zero_eq_one _
/-- [The unit-circle sign character takes the value minus one at one modulo two](goal). -/
@[simp] lemma gammaCircleSign_one : gammaCircleSign (1 : ZMod 2) = (-1 : Circle) := by
  rw [gammaCircleSign, AddChar.zmodChar_apply, ZMod.val_one_eq_one_mod]
  norm_num

/-- For [a nonzero cycle length k](hyp:k) and [a nonzero period d](hyp:d)
with [d dividing k](hyp:hd), the [periodic sign character](goal) multiplies the coordinate
signs at precisely those positions that reduce to zero modulo d. -/
noncomputable def gammaPeriodCharacter (k d : ℕ) [NeZero k] [NeZero d] (hd : d ∣ k) :
    PontryaginDual (Multiplicative (ZMod k → ZMod 2)) where
  toFun n := ∏ i : ZMod k,
    if (ZMod.castHom hd (ZMod d)) i = 0 then gammaCircleSign (n.toAdd i) else 1
  map_one' := by
    change (∏ i : ZMod k, if (ZMod.castHom hd (ZMod d)) i = 0 then gammaCircleSign 0 else 1) = 1
    simp
  map_mul' n m := by
    change (∏ i : ZMod k, if (ZMod.castHom hd (ZMod d)) i = 0 then
      gammaCircleSign (n.toAdd i + m.toAdd i) else 1) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : (ZMod.castHom hd (ZMod d)) i = 0
    · simp only [if_pos hi, AddChar.map_add_eq_mul]
    · simp only [if_neg hi, one_mul]
  continuous_toFun := continuous_of_discreteTopology

/-- For [a nonzero cycle length k](hyp:k), [a nonzero period d](hyp:d) with
[d dividing k](hyp:hd), [a cyclic shift s](hyp:s) that [reduces to zero modulo d](hyp:hs),
and [a binary coordinate vector n](hyp:n), [shifting n by s leaves its periodic sign
character unchanged](goal). -/
lemma gammaPeriodCharacter_invariant (k d : ℕ) [NeZero k] [NeZero d] (hd : d ∣ k)
    (s : Multiplicative (ZMod k)) (hs : (ZMod.castHom hd (ZMod d)) s.toAdd = 0)
    (n : Multiplicative (ZMod k → ZMod 2)) :
    gammaPeriodCharacter k d hd (gammaAction k s n) = gammaPeriodCharacter k d hd n := by
  change (∏ i : ZMod k, if (ZMod.castHom hd (ZMod d)) i = 0 then
    gammaCircleSign ((gammaAction k s n).toAdd i) else 1) = _
  simp_rw [gammaAction_apply]
  apply Fintype.prod_equiv (Equiv.addRight s.toAdd)
  intro i
  change (if (ZMod.castHom hd (ZMod d)) i = 0 then
    gammaCircleSign (n.toAdd (i + s.toAdd)) else 1) =
    (if (ZMod.castHom hd (ZMod d)) (i + s.toAdd) = 0 then
      gammaCircleSign (n.toAdd (i + s.toAdd)) else 1)
  rw [map_add, hs, add_zero]

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- For [a cycle length k](hyp:k) and [a position j modulo k](hyp:j), the
[single-coordinate binary vector](goal) is one at j and zero at every other position. -/
noncomputable def gammaNormalCoordinate (k : ℕ) (j : ZMod k) :
    Multiplicative (ZMod k → ZMod 2) :=
  Multiplicative.ofAdd (Pi.single j 1)

/-- For [a cycle length k](hyp:k), [a cyclic shift s](hyp:s), and [a position j](hyp:j),
[shifting the binary vector supported at j produces the vector supported at j minus s](goal). -/
lemma gammaAction_coordinate (k : ℕ) (s : Multiplicative (ZMod k)) (j : ZMod k) :
    gammaAction k s (gammaNormalCoordinate k j) = gammaNormalCoordinate k (j - s.toAdd) := by
  classical
  ext i
  rw [gammaAction_apply]
  change (Pi.single j (1 : ZMod 2) : ZMod k → ZMod 2) (i + s.toAdd) =
    (Pi.single (j - s.toAdd) (1 : ZMod 2) : ZMod k → ZMod 2) i
  by_cases hi : i = j - s.toAdd
  · subst i
    simp
  · have hi' : i + s.toAdd ≠ j := fun he ↦ hi (eq_sub_iff_add_eq.mpr he)
    simp [hi, hi']

/-- For [a nonzero cycle length k](hyp:k), [a nonzero period d](hyp:d) with
[d dividing k](hyp:hd), and [a position j](hyp:j), [the periodic sign character on the
binary vector supported at j is minus one if j reduces to zero modulo d, and one otherwise](goal). -/
lemma gammaPeriodCharacter_coordinate (k d : ℕ) [NeZero k] [NeZero d] (hd : d ∣ k)
    (j : ZMod k) :
    gammaPeriodCharacter k d hd (gammaNormalCoordinate k j) =
      if (ZMod.castHom hd (ZMod d)) j = 0 then -1 else 1 := by
  classical
  change (∏ i : ZMod k, if (ZMod.castHom hd (ZMod d)) i = 0 then
    gammaCircleSign ((Pi.single j (1 : ZMod 2) : ZMod k → ZMod 2) i) else 1) = _
  rw [Finset.prod_eq_single j]
  · rw [Pi.single_eq_same, gammaCircleSign_one]
  · intro i _ hij
    have hi : (Pi.single j (1 : ZMod 2) : ZMod k → ZMod 2) i = 0 := by simp [hij]
    rw [hi, gammaCircleSign_zero, ite_self]
  · simp

/-- For [a nonzero cycle length k](hyp:k), [a nonzero period d](hyp:d) with
[d dividing k](hyp:hd), and [a cyclic shift s](hyp:s), [the periodic sign character is
unchanged by s on every binary coordinate vector if and only if s reduces to zero modulo d](goal). -/
lemma gammaPeriodCharacter_invariant_iff (k d : ℕ) [NeZero k] [NeZero d] (hd : d ∣ k)
    (s : Multiplicative (ZMod k)) :
    (∀ n : Multiplicative (ZMod k → ZMod 2),
      gammaPeriodCharacter k d hd (gammaAction k s n) = gammaPeriodCharacter k d hd n) ↔
        (ZMod.castHom hd (ZMod d)) s.toAdd = 0 := by
  constructor
  · intro h
    have he := h (gammaNormalCoordinate k 0)
    rw [gammaAction_coordinate, gammaPeriodCharacter_coordinate,
      gammaPeriodCharacter_coordinate] at he
    have hsign : (-1 : Circle) ≠ 1 := by
      intro hc
      have hz := congrArg (fun z : Circle ↦ (z : ℂ)) hc
      norm_num at hz
    by_contra hs
    have hneg : (ZMod.castHom hd (ZMod d)) (-s.toAdd) ≠ 0 := by
      rw [map_neg, neg_ne_zero]
      exact hs
    simp only [zero_sub, if_neg hneg, map_zero] at he
    exact hsign he.symm
  · intro hs
    exact gammaPeriodCharacter_invariant k d hd s hs

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- For [a nonzero cycle length k](hyp:k), the [continuous cyclic action on binary
coordinate vectors](goal) shifts the coordinates by the acting cyclic group element. -/
noncomputable def gammaSemidirectAction (k : ℕ) [NeZero k] :
    ContinuousFiniteAction (Multiplicative (ZMod k → ZMod 2)) (Multiplicative (ZMod k)) :=
  ⟨gammaAction k, fun _ ↦ continuous_of_discreteTopology⟩

/-- For [a cycle length k](hyp:k) and [a modulus d](hyp:d) with [d dividing k](hyp:hd),
the [cyclic reduction homomorphism](goal) sends a residue modulo k to its residue modulo d. -/
def gammaCyclicReduction (k d : ℕ) (hd : d ∣ k) :
    Multiplicative (ZMod k) →* Multiplicative (ZMod d) where
  toFun s := Multiplicative.ofAdd ((ZMod.castHom hd (ZMod d)) s.toAdd)
  map_one' := by change Multiplicative.ofAdd ((ZMod.castHom hd (ZMod d)) 0) = 1; rw [map_zero]; rfl
  map_mul' s t := by
    change Multiplicative.ofAdd ((ZMod.castHom hd (ZMod d)) (s.toAdd + t.toAdd)) = _
    rw [map_add]
    rfl

/-- For [a cycle length k](hyp:k) and [a modulus d](hyp:d) with [d dividing k](hyp:hd),
[every residue modulo d is the reduction of a residue modulo k](goal). -/
lemma gammaCyclicReduction_surjective (k d : ℕ) (hd : d ∣ k) :
    Function.Surjective (gammaCyclicReduction k d hd) := by
  intro y
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective y.toAdd
  refine ⟨Multiplicative.ofAdd (n : ZMod k), ?_⟩
  change (ZMod.castHom hd (ZMod d)) (n : ZMod k) = y.toAdd
  rw [map_intCast, hn]

/-- For [a nonzero cycle length k](hyp:k) and [a nonzero period d](hyp:d) with
[d dividing k](hyp:hd), [the stabilizer of the periodic sign character under the dual
cyclic action is exactly the kernel of reduction modulo d](goal). -/
lemma gammaPeriodCharacter_stabilizer (k d : ℕ) [NeZero k] [NeZero d] (hd : d ∣ k) :
    semidirectStabilizer (Multiplicative (ZMod k → ZMod 2)) (Multiplicative (ZMod k))
      (gammaSemidirectAction k) (gammaPeriodCharacter k d hd) =
        (gammaCyclicReduction k d hd).ker := by
  apply Subgroup.ext
  intro s
  change (dualAction (Multiplicative (ZMod k → ZMod 2)) (Multiplicative (ZMod k))
      (gammaSemidirectAction k) s (gammaPeriodCharacter k d hd)) =
    gammaPeriodCharacter k d hd ↔ (gammaCyclicReduction k d hd) s = 1
  have hact (n : Multiplicative (ZMod k → ZMod 2)) :
      (dualAction (Multiplicative (ZMod k → ZMod 2)) (Multiplicative (ZMod k))
        (gammaSemidirectAction k) s (gammaPeriodCharacter k d hd)) n =
      gammaPeriodCharacter k d hd (gammaAction k s⁻¹ n) :=
    Classical.choose_spec (dualAction_exists (Multiplicative (ZMod k → ZMod 2))
      (Multiplicative (ZMod k)) (gammaSemidirectAction k)) s (gammaPeriodCharacter k d hd) n
  constructor
  · intro he
    have hinv : ∀ n : Multiplicative (ZMod k → ZMod 2),
        gammaPeriodCharacter k d hd (gammaAction k s⁻¹ n) = gammaPeriodCharacter k d hd n := by
      intro n
      exact (hact n).symm.trans (congrArg (fun χ : PontryaginDual
        (Multiplicative (ZMod k → ZMod 2)) ↦ χ n) he)
    have hz := (gammaPeriodCharacter_invariant_iff k d hd s⁻¹).mp hinv
    change (ZMod.castHom hd (ZMod d)) (-s.toAdd) = 0 at hz
    rw [map_neg, neg_eq_zero] at hz
    change (ZMod.castHom hd (ZMod d)) s.toAdd = 0
    exact hz
  · intro he
    change (ZMod.castHom hd (ZMod d)) s.toAdd = 0 at he
    apply PontryaginDual.ext
    intro n
    rw [hact]
    apply gammaPeriodCharacter_invariant
    change (ZMod.castHom hd (ZMod d)) (-s.toAdd) = 0
    rw [map_neg, he, neg_zero]

/-- For [a nonzero cycle length k](hyp:k) and [a nonzero period d](hyp:d) with
[d dividing k](hyp:hd), [the stabilizer of the periodic sign character has index d
in the cyclic group of order k](goal). -/
lemma gammaPeriodCharacter_stabilizer_index (k d : ℕ) [NeZero k] [NeZero d] (hd : d ∣ k) :
    (semidirectStabilizer (Multiplicative (ZMod k → ZMod 2)) (Multiplicative (ZMod k))
      (gammaSemidirectAction k) (gammaPeriodCharacter k d hd)).index = d := by
  rw [gammaPeriodCharacter_stabilizer, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (gammaCyclicReduction_surjective k d hd)]
  simp [Nat.card_eq_fintype_card, ZMod.card]

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), and [a dimension d](hyp:d)
that is [positive](hyp:hdpos) and [divides k](hyp:hd), the [irreducible unitary representation
of the signed cyclic group associated with d](goal) is constructed using [the normal group
of binary coordinate vectors](step:1), [the cyclic quotient of order k](step:2), [its
coordinate-shift action](step:3), [the periodic sign character of period d](step:4), [the
stabilizer of that character](step:5), [the trivial irreducible representation of this
stabilizer](step:6), and [the resulting little-group induced representation](step:7). -/
noncomputable def gammaDivisorIrreducible
    (k : ℕ) (hk : 1 ≤ k) (d : ℕ) (hdpos : 0 < d) (hd : d ∣ k) :
    GroupIrreducibleRepresentation (gammaGroup k hk) := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero d := ⟨Nat.ne_of_gt hdpos⟩
  let B := Multiplicative (ZMod k → ZMod 2)
  let F := Multiplicative (ZMod k)
  let φ := gammaSemidirectAction k
  let x := gammaPeriodCharacter k d hd
  let H := semidirectStabilizer B F φ x
  let σ := productTrivialIrreducible H
  let R := littleGroupInduction B F φ x H σ.1 le_rfl
  have hi : R.IsIrreducible := littleGroupInduction_irreducible B F φ x σ
  exact ⟨{
    H := R.H
    op := R.op
    map_one := R.map_one
    map_mul := R.map_mul
    isUnitary := R.isUnitary
    stronglyContinuous := fun _ ↦ continuous_of_discreteTopology }, hi⟩

set_option backward.isDefEq.respectTransparency false in
/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), and [a dimension d](hyp:d)
that is [positive](hyp:hdpos) and [divides k](hyp:hd), [the irreducible representation
constructed from the periodic sign character of period d has complex dimension d](goal). -/
lemma gammaDivisorIrreducible_finrank
    (k : ℕ) (hk : 1 ≤ k) (d : ℕ) (hdpos : 0 < d) (hd : d ∣ k) :
    Module.finrank ℂ (gammaDivisorIrreducible k hk d hdpos hd).1.H = d := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero d := ⟨Nat.ne_of_gt hdpos⟩
  have : FiniteDimensional ℂ (productTrivialRepresentation
      (semidirectStabilizer (Multiplicative (ZMod k → ZMod 2)) (Multiplicative (ZMod k))
        (gammaSemidirectAction k) (gammaPeriodCharacter k d hd))).H := by
    change FiniteDimensional ℂ ProductTrivialHilbert
    infer_instance
  change Module.finrank ℂ
    (inducedCovariantSpace (Multiplicative (ZMod k))
      (semidirectStabilizer (Multiplicative (ZMod k → ZMod 2)) (Multiplicative (ZMod k))
        (gammaSemidirectAction k) (gammaPeriodCharacter k d hd))
      (productTrivialRepresentation _)) = d
  rw [inducedCovariantSpace_finrank, gammaPeriodCharacter_stabilizer_index]
  change d * Module.finrank ℂ ProductTrivialHilbert = d
  rw [productTrivialHilbert_finrank, mul_one]

-- keep: Preserve gamma_irreducible_dimension_iff as an independent law or endpoint of the draft's concrete GammaDimensions model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk) and [a natural number d](hyp:d),
[the signed cyclic group has an irreducible unitary representation of complex dimension d
if and only if d divides k](goal). -/
theorem gamma_irreducible_dimension_iff (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    (∃ π : GroupIrreducibleRepresentation (gammaGroup k hk),
      Module.finrank ℂ π.1.H = d) ↔ d ∣ k := by
  constructor
  · rintro ⟨π, rfl⟩
    exact gamma_irreducible_finrank_dvd k hk π
  · intro hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    exact ⟨gammaDivisorIrreducible k hk d hdpos hd,
      gammaDivisorIrreducible_finrank k hk d hdpos hd⟩
end Papers.PedersenFellMooreRanks
