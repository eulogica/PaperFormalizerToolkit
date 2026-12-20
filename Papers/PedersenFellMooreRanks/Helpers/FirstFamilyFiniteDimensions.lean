module
public import Papers.PedersenFellMooreRanks.Helpers.AbelianFiniteIndexDimensions
public import Papers.PedersenFellMooreRanks.Helpers.RealizationRepresentations
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryRepresentationTools
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupExhaustion
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupDimensions

/-! # Exact finite-family dimension bounds

The explicit reduction F to C_k has an abelian kernel of index k, giving dimension at most k.
The finite-dimensional little-group classification gives the stronger divisibility by k;
for prime k the dimensions are therefore 1 and k. The distinguished actual model has dimension k.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "N" => FirstFamilyVectorGroup m k h p hp hpk r hr
local notation "ca" => firstFamilyCyclicAction m k h p hp hpk r hr
local notation "R" => firstFamilyRoot m k h p hp hpk r hr

/-- For [dimensions m](hyp:m) and [k](hyp:k) satisfying [0 < m < k](hyp:h), a
[modulus p](hyp:p) that [is prime](hyp:hp) and [is 1 modulo k](hyp:hpk), and a
[unit r modulo p](hyp:r) [of order k](hyp:hr), the [finite-family quotient map](goal)
takes the cyclic component of a group element and reduces it modulo k. -/
noncomputable def firstFamilyFiniteQuotient : FF →* Multiplicative (ZMod k) :=
  ((ZMod.castHom (show k ∣ k^2 from ⟨k, by ring⟩) (ZMod k)).toAddMonoidHom.toMultiplicative).comp
    SemidirectProduct.rightHom

/-- [The finite-family quotient map reaches every element
of the cyclic group of order k](goal). -/
lemma firstFamilyFiniteQuotient_surjective :
    Function.Surjective (firstFamilyFiniteQuotient m k h p hp hpk r hr) := by
  have hk : 0 < k := Nat.lt_trans h.1 h.2
  let : NeZero k := ⟨hk.ne'⟩
  intro z
  refine ⟨SemidirectProduct.inr (Multiplicative.ofAdd (z.toAdd.val : ZMod (k^2))), ?_⟩
  apply Multiplicative.toAdd.injective
  change (ZMod.castHom (show k ∣ k^2 from ⟨k, by ring⟩) (ZMod k))
    (z.toAdd.val : ZMod (k^2)) = z.toAdd
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- [The kernel of the finite-family quotient map has index k](goal). -/
lemma firstFamilyFiniteQuotient_ker_index :
    (firstFamilyFiniteQuotient m k h p hp hpk r hr).ker.index = k := by
  let q := firstFamilyFiniteQuotient m k h p hp hpk r hr
  have hs := firstFamilyFiniteQuotient_surjective m k h p hp hpk r hr
  have hb : Function.Bijective q.range.subtype :=
    ⟨Subtype.val_injective, fun z ↦ ⟨⟨z, hs z⟩, rfl⟩⟩
  rw [Subgroup.index_ker]
  calc
    Nat.card q.range = Nat.card (Multiplicative (ZMod k)) :=
      Nat.card_congr (Equiv.ofBijective q.range.subtype hb)
    _ = k := by
      rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod k) ≃ ZMod k)]
      exact Nat.card_zmod k

/-- For [a finite-family group element g](hyp:g) and [a vector n](hyp:n), if
[g maps to the identity in the finite-family quotient](hyp:hg), then
[the cyclic component of g leaves n unchanged](goal). -/
lemma firstFamilyFiniteQuotient_ker_action (g : FF)
    (hg : firstFamilyFiniteQuotient m k h p hp hpk r hr g = 1)
    (n : Multiplicative N) : ca g.right n = n := by
  have hk : 0 < k := Nat.lt_trans h.1 h.2
  let : NeZero (k^2) := ⟨(pow_pos hk 2).ne'⟩
  have hz : (g.right.toAdd.val : ZMod k) = 0 := by
    have hz := congrArg Multiplicative.toAdd hg
    change (ZMod.castHom (show k ∣ k^2 from ⟨k, by ring⟩) (ZMod k)) g.right.toAdd = 0 at hz
    rw [← ZMod.natCast_zmod_val g.right.toAdd, map_natCast] at hz
    exact hz
  have hd : k ∣ g.right.toAdd.val := (ZMod.natCast_eq_zero_iff _ _).mp hz
  apply Multiplicative.toAdd.injective
  funext i
  have hspec := Classical.choose_spec (firstFamilyCyclicAction_exists m k h p hp hpk r hr)
    g.right n i
  have hpow : R ^ ((i.1+1)*g.right.toAdd.val) = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    change orderOf r ∣ (i.1+1)*g.right.toAdd.val
    rw [hr]
    exact dvd_mul_of_dvd_right hd _
  have hpow' := congrArg (fun z : (ZMod (firstFamilyPrime m k h p hp hpk r hr))ˣ ↦
    (z : ZMod (firstFamilyPrime m k h p hp hpk r hr))) hpow
  change (ca g.right n).toAdd i = n.toAdd i
  change (ca g.right n).toAdd i = _ at hspec
  rw [hspec]
  rw [Units.val_pow_eq_pow_val] at hpow'
  simp only [hpow', Units.val_one, one_mul]

/-- [Any two elements in the kernel of the finite-family
quotient map commute](goal). -/
lemma firstFamilyFiniteQuotient_ker_commutative :
    ∀ a b : (firstFamilyFiniteQuotient m k h p hp hpk r hr).ker, a*b=b*a := by
  intro a b
  apply Subtype.ext
  apply SemidirectProduct.ext
  · change a.1.left * ca a.1.right b.1.left = b.1.left * ca b.1.right a.1.left
    rw [firstFamilyFiniteQuotient_ker_action m k h p hp hpk r hr a.1 a.2,
      firstFamilyFiniteQuotient_ker_action m k h p hp hpk r hr b.1 b.2]
    exact mul_comm _ _
  · exact mul_comm _ _

/-- For [an irreducible unitary representation π of the finite first-family group](hyp:π),
[its complex dimension is at most k](goal). -/
lemma firstFamilyFinite_irreducible_finrank_le
    (π : GroupIrreducibleRepresentation FF) : Module.finrank ℂ π.1.H ≤ k := by
  let : FiniteDimensional ℂ π.1.H := finiteGroupUnitary_finiteDimensional π.1 π.2
  have hi := toAlgebraicRepresentation_isIrreducible π.1 π.2
  have hd := abelianFiniteIndex_finrank_le
    (firstFamilyFiniteQuotient m k h p hp hpk r hr).ker
    (firstFamilyFiniteQuotient_ker_commutative m k h p hp hpk r hr)
    π.1.toAlgebraicRepresentation hi
  rw [firstFamilyFiniteQuotient_ker_index m k h p hp hpk r hr] at hd
  exact hd




/-- For [an irreducible unitary representation π of the finite first-family group](hyp:π),
[its complex dimension divides k](goal). -/
lemma firstFamilyFinite_irreducible_finrank_dvd
    (π : GroupIrreducibleRepresentation FF) : Module.finrank ℂ π.1.H ∣ k := by
  classical
  have hk : 0 < k := Nat.lt_trans h.1 h.2
  let : NeZero (k^2) := ⟨(pow_pos hk 2).ne'⟩
  let : NeZero k := ⟨hk.ne'⟩
  let B := Multiplicative N
  let C := Multiplicative (ZMod (k^2))
  let c : C →* Multiplicative (ZMod k) :=
    (ZMod.castHom (show k ∣ k^2 from ⟨k, by ring⟩) (ZMod k)).toAddMonoidHom.toMultiplicative
  let J := c.ker
  have hcSur : Function.Surjective c := by
    intro z
    refine ⟨Multiplicative.ofAdd (z.toAdd.val : ZMod (k^2)), ?_⟩
    apply Multiplicative.toAdd.injective
    change (ZMod.castHom (show k ∣ k^2 from ⟨k, by ring⟩) (ZMod k))
      (z.toAdd.val : ZMod (k^2)) = z.toAdd
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hJi : J.index = k := by
    change c.ker.index = k
    rw [Subgroup.index_ker]
    have hb : Function.Bijective c.range.subtype :=
      ⟨Subtype.val_injective, fun z ↦ ⟨⟨z, hcSur z⟩, rfl⟩⟩
    calc
      Nat.card c.range = Nat.card (Multiplicative (ZMod k)) :=
        Nat.card_congr (Equiv.ofBijective c.range.subtype hb)
      _ = k := by
        rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod k) ≃ ZMod k)]
        exact Nat.card_zmod k
  let φ : ContinuousFiniteAction B C := ⟨ca, fun _ ↦ continuous_of_discreteTopology⟩
  let : Finite (SemidirectGroup B C φ) :=
    Finite.of_equiv (B × C) SemidirectProduct.equivProd.symm
  let πG : GroupUnitaryRepresentation (SemidirectGroup B C φ) := {
    H := π.1.H
    op := π.1.op
    map_one := π.1.map_one
    map_mul := π.1.map_mul
    isUnitary := π.1.isUnitary
    stronglyContinuous := fun _ ↦ continuous_of_discreteTopology }
  have hπG : πG.IsIrreducible := π.2
  let : FiniteDimensional ℂ πG.H := finiteGroupUnitary_finiteDimensional π.1 π.2
  obtain ⟨x, ρ, U, hU⟩ := littleGroup_exhaustion_of_finiteDimensional B C φ ⟨πG, hπG⟩
  let K := semidirectStabilizer B C φ x
  have hJK : J ≤ K := by
    intro j hj
    change dualAction B C φ j x = x
    apply PontryaginDual.ext
    intro b
    have hact : ca j⁻¹ b = b := by
      apply firstFamilyFiniteQuotient_ker_action m k h p hp hpk r hr
        (SemidirectProduct.inr j⁻¹)
      change c j⁻¹ = 1
      rw [map_inv, show c j = 1 from hj, inv_one]
    exact (Classical.choose_spec (dualAction_exists B C φ) j x b).trans (congrArg x hact)
  let : FiniteDimensional ℂ ρ.1.H := finiteGroupUnitary_finiteDimensional ρ.1 ρ.2
  have hρdim : Module.finrank ℂ ρ.1.H = 1 := abelian_irreducible_finrank_eq_one ρ
  have hdim := U.toLinearEquiv.finrank_eq
  change Module.finrank ℂ (inducedCovariantSpace C K ρ.1) = Module.finrank ℂ π.1.H at hdim
  rw [inducedCovariantSpace_finrank, hρdim, mul_one] at hdim
  obtain ⟨d, hd⟩ := Subgroup.index_dvd_of_le hJK
  refine ⟨d, ?_⟩
  exact hJi.symm.trans (hd.trans (congrArg (fun n : ℕ ↦ n*d) hdim))


/-- If [k is prime](hyp:hk), then for
[an irreducible unitary representation π of the finite first-family group](hyp:π),
[its complex dimension is either 1 or k](goal). -/
lemma firstFamilyFinite_irreducible_finrank_of_prime (hk : k.Prime)
    (π : GroupIrreducibleRepresentation FF) :
    Module.finrank ℂ π.1.H = 1 ∨ Module.finrank ℂ π.1.H = k :=
  (Nat.dvd_prime hk).mp (firstFamilyFinite_irreducible_finrank_dvd m k h p hp hpk r hr π)

/-- [The distinguished first-family representation has
complex dimension k](goal). -/
lemma distinguishedRepresentation_finrank :
    Module.finrank ℂ (distinguishedRepresentation m k h p hp hpk r hr).H = k := by
  change Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) = k
  simp

end Papers.PedersenFellMooreRanks

