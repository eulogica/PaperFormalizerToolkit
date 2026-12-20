module
public import Papers.PedersenFellMooreRanks.Helpers.TrivialCharacterRestriction
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyFiniteDimensions

/-! # Exact zero-character first-family dimension bounds

The actual character coordinate zero is the trivial character. Representations above
it restrict irreducibly to the finite quotient, giving dimension at most k and, in
the prime case, dimension 1 or k, using only the locally proved finite-group results.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
/-- For [a natural dimension k](hyp:k), [the character associated with the zero vector is the
trivial character, which takes the value one everywhere](goal). -/
lemma complexCharacterIdentification_zero (k : ℕ) :
    complexCharacterIdentification k (0 : Fin k → ℂ) =
      (1 : PontryaginDual (Multiplicative (Fin k → ℂ))) := by
  apply PontryaginDual.ext
  intro b
  apply Circle.coe_injective
  exact (Classical.choose_spec (complexCharacters_exists k) 0 b.toAdd).trans (by simp)

variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "ga" => firstFamilyGroupAction m k h p hp hpk r hr

/-- Consider [an irreducible unitary representation of the first-family
group](hyp:π). If [it lies over the character associated with the zero vector](hyp:hx),
[its restriction to the finite subgroup is irreducible](goal). -/
lemma firstFamily_zero_character_irreducible_restriction
    (π : GroupIrreducibleRepresentation (firstFamilyGroup m k h p hp hpk r hr))
    (hx : liesOver (Multiplicative (Fin k → ℂ)) FF ga π (complexCharacterIdentification k 0)) :
    (restrictUnitary π.1 SemidirectProduct.inr continuous_of_discreteTopology).IsIrreducible := by
  have hx1 : liesOver (Multiplicative (Fin k → ℂ)) FF ga π
      (1 : PontryaginDual (Multiplicative (Fin k → ℂ))) := by
    rw [← complexCharacterIdentification_zero k]
    exact hx
  exact (trivialCharacter_factor_representation (Multiplicative (Fin k → ℂ)) FF ga π hx1).2

-- keep: Preserve the verified public firstFamily_zero_character_finiteDimensional interface in FirstFamilyZeroOrbit from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- Consider [an irreducible unitary representation of the first-family
group](hyp:π). If [it lies over the character associated with the zero vector](hyp:hx),
[its Hilbert space is finite-dimensional over the complex numbers](goal). -/
lemma firstFamily_zero_character_finiteDimensional
    (π : GroupIrreducibleRepresentation (firstFamilyGroup m k h p hp hpk r hr))
    (hx : liesOver (Multiplicative (Fin k → ℂ)) FF ga π (complexCharacterIdentification k 0)) :
    FiniteDimensional ℂ π.1.H :=
  finiteGroupUnitary_finiteDimensional
    (restrictUnitary π.1 SemidirectProduct.inr continuous_of_discreteTopology)
    (firstFamily_zero_character_irreducible_restriction m k h p hp hpk r hr π hx)

/-- Consider [an irreducible unitary representation of the first-family
group](hyp:π). If [it lies over the character associated with the zero vector](hyp:hx),
[its complex dimension is at most k](goal). -/
lemma firstFamily_zero_character_finrank_le
    (π : GroupIrreducibleRepresentation (firstFamilyGroup m k h p hp hpk r hr))
    (hx : liesOver (Multiplicative (Fin k → ℂ)) FF ga π (complexCharacterIdentification k 0)) :
    Module.finrank ℂ π.1.H ≤ k :=
  firstFamilyFinite_irreducible_finrank_le m k h p hp hpk r hr
    ⟨restrictUnitary π.1 SemidirectProduct.inr continuous_of_discreteTopology,
      firstFamily_zero_character_irreducible_restriction m k h p hp hpk r hr π hx⟩

-- keep: Preserve the verified public firstFamily_zero_character_finrank_of_prime interface in FirstFamilyZeroOrbit from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- If [k is prime](hyp:hk) and [an irreducible unitary representation of the
first-family group](hyp:π) [lies over the character associated with the zero vector](hyp:hx),
[its complex dimension is either one or k](goal). -/
lemma firstFamily_zero_character_finrank_of_prime (hk : k.Prime)
    (π : GroupIrreducibleRepresentation (firstFamilyGroup m k h p hp hpk r hr))
    (hx : liesOver (Multiplicative (Fin k → ℂ)) FF ga π (complexCharacterIdentification k 0)) :
    Module.finrank ℂ π.1.H = 1 ∨ Module.finrank ℂ π.1.H = k :=
  firstFamilyFinite_irreducible_finrank_of_prime m k h p hp hpk r hr hk
    ⟨restrictUnitary π.1 SemidirectProduct.inr continuous_of_discreteTopology,
      firstFamily_zero_character_irreducible_restriction m k h p hp hpk r hr π hx⟩

end Papers.PedersenFellMooreRanks

