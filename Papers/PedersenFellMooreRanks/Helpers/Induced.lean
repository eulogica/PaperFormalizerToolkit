module
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupMultiplicity

/-!
# Public finite-index induction and little-group multiplicity interface

The original construction declarations are re-exported from InducedCore. The original
bookkeeping-pin signature is retained as a compatibility wrapper around the proved formula.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set
universe u
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F) (x : SemidirectCharacters B F φ) (H : Subgroup F)
  (σ : GroupUnitaryRepresentation H)


-- @node: lem:decomposition
/-- Suppose [the subgroup lies in the character's stabilizer and its unitary representation
is irreducible](hyp:hobjects), [the finite acting group is discrete, its action maps are
continuous, and the semidirect product has the product topology](hyp:hpin18), and
[membership in the character stabilizer is equivalent to fixing the character](hyp:hpin19).
Then [the multiplicity of a representation induced from an irreducible representation of
the full stabilizer in the representation induced from the subgroup equals the multiplicity
of the subgroup representation in the restriction of that stabilizer representation](goal). -/
lemma littleGroup_multiplicity (hobjects : Assumptions.decomposition_objects B F φ x H σ)
    (hpin18 : Assumptions.pin_18 B F φ) (hpin19 : Assumptions.pin_19 B F φ)
    (ρ : GroupIrreducibleRepresentation (semidirectStabilizer B F φ x)) :
    -- @realizes \rho(irreducible representation of the full stabilizer)
    unitaryMultiplicity
      (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) ρ.1 le_rfl)
      (littleGroupInduction B F φ x H σ hobjects.1) =
    unitaryMultiplicity σ
      (restrictUnitary ρ.1 (Subgroup.inclusion hobjects.1)
        (continuous_subtype_val.subtype_mk _)) := by
  exact littleGroupMultiplicity B F φ x H σ hobjects ρ


end Papers.PedersenFellMooreRanks

