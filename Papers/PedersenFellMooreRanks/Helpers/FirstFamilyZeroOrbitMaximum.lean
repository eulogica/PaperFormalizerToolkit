module
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectInflation
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyZeroOrbit
public import Papers.PedersenFellMooreRanks.Helpers.TrivialCharacterFiber
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryCompactRanks

/-! # A zero-character representation of maximum dimension

Paper-owned proof helpers for the first-family Pedersen rank. No literature axiom is introduced.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "GA" => firstFamilyGroupAction m k h p hp hpk r hr
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr

/-- For the first-family group, [there is a unitary-equivalence class of irreducible representations of
the first-family group lying over the trivial character whose natural dimension weight is
exactly k](goal). -/
lemma firstFamily_zeroFiber_maximum_attained :
    ∃ q : UnitaryDual GG,
      q ∈ trivialCharacterDualFiber (Multiplicative (Fin k → ℂ)) FF GA ∧ groupNaturalWeight GG q = k := by
  let τ : GroupIrreducibleRepresentation FF :=
    ⟨distinguishedRepresentation m k h p hp hpk r hr,
      distinguishedRepresentation_irreducible m k h p hp hpk r hr⟩
  let π := semidirectInflateIrreducible (Multiplicative (Fin k → ℂ)) FF GA τ
  let q : UnitaryDual GG := Quotient.mk (irreducibleGroupRepresentationSetoid GG) π
  refine ⟨q, ?_, ?_⟩
  · apply (classLiesOver_mk_iff (Multiplicative (Fin k → ℂ)) FF GA π
      (1 : PontryaginDual (Multiplicative (Fin k → ℂ)))).mpr
    exact semidirectInflateIrreducible_liesOver (Multiplicative (Fin k → ℂ)) FF GA τ
  · let : FiniteDimensional ℂ π.1.H := by
      change FiniteDimensional ℂ (EuclideanSpace ℂ (Fin k))
      infer_instance
    exact (groupNaturalWeight_mk GG π).trans
      (distinguishedRepresentation_finrank m k h p hp hpk r hr)

end Papers.PedersenFellMooreRanks
