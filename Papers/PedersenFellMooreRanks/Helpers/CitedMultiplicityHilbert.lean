module
public import Papers.PedersenFellMooreRanks.Helpers.ArchboldKaniuth
public import Papers.PedersenFellMooreRanks.Helpers.CitedClaims

/-! # Hilbert-model Archbold–Kaniuth statement

The Archbold–Kaniuth formula, proved in `Helpers/ArchboldKaniuth.lean`, in terms of the
Hilbert-space model of induction.
-/
@[expose] public section

namespace Papers.PedersenFellMooreRanks
universe u
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]
omit [LocallyCompactSpace G] in
-- @node: helper:fcInducedMultiplicity-eq-hilbertMultiplicity
/-- If [the FC⁻ subgroup is open](hyp:hOpen) and has finite index, and π and σ are
finite-dimensional unitary representations of the group and subgroup, respectively,
[the coinduction intertwiner dimension equals the multiplicity of π in the Hilbert-space
induction of σ](goal). -/
lemma fcInducedMultiplicity_eq_hilbertMultiplicity
    (hOpen : IsOpen (fcSubgroup G : Set G)) [(fcSubgroup G).FiniteIndex]
    (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation (fcSubgroup G))
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ σ.H] :
    fcInducedMultiplicity G π σ =
      unitaryMultiplicity π (openFiniteIndexHilbertInduction (fcSubgroup G) hOpen σ) := by
  exact openFiniteIndexHilbertMultiplicity_adjoint (fcSubgroup G) hOpen σ π

-- @node: helper:archboldKaniuthMultiplicity-hilbert
/-- If [G is a Moore group](hyp:hMoore), [its FC⁻ subgroup is open](hyp:hOpen) and
[has finite index](hyp:hindex), and [the irreducible σ embeds in the restriction of the
irreducible π](hyp:hcontains), [the upper multiplicity of π equals its multiplicity in
the Hilbert-space induction of σ](goal). -/
theorem archboldKaniuthMultiplicity_hilbert
    (hMoore : IsMooreGroup G) (hOpen : IsOpen (fcSubgroup G : Set G))
    (hindex : (fcSubgroup G).FiniteIndex)
    (π : GroupIrreducibleRepresentation G)
    (σ : GroupIrreducibleRepresentation (fcSubgroup G))
    (hcontains : ContainsSubrepresentation G π.1 σ.1) :
    letI : FiniteDimensional ℂ π.1.H := hMoore π
    letI : FiniteDimensional ℂ σ.1.H :=
      FiniteDimensional.of_injective (Classical.choose hcontains).toLinearMap
        (Classical.choose hcontains).injective
    letI : (fcSubgroup G).FiniteIndex := hindex
    groupUpperMultiplicity G π =
      unitaryMultiplicity π.1 (openFiniteIndexHilbertInduction (fcSubgroup G) hOpen σ.1) := by
  let : FiniteDimensional ℂ π.1.H := hMoore π
  let : FiniteDimensional ℂ σ.1.H :=
    FiniteDimensional.of_injective (Classical.choose hcontains).toLinearMap
      (Classical.choose hcontains).injective
  let : (fcSubgroup G).FiniteIndex := hindex
  exact (archboldKaniuthMultiplicityStatement G hMoore hOpen hindex π σ hcontains).trans
    (fcInducedMultiplicity_eq_hilbertMultiplicity G hOpen π.1 σ.1)

end Papers.PedersenFellMooreRanks
namespace Papers.PedersenFellMooreRanks
universe u
-- @node: helper:archboldKaniuthMultiplicityStatement-hilbert
/-- [For every group satisfying the paper's Fell-rank constraints and every irreducible
representative π of a unitary-dual point, the upper multiplicity of π equals its multiplicity
in the Hilbert-space induction of any irreducible FC⁻ subgroup representation occurring in
its restriction](goal). -/
theorem archboldKaniuthMultiplicityStatement_hilbert :
    CitedClaims.archboldKaniuthMultiplicityStatement.{u} := by
  intro G _ _ _ _ _ M hG t π hchoice σ hcontains
  let hFC := fcSubgroup_open_finiteIndex_of_isMoore G hG.2.1
  exact archboldKaniuthMultiplicity_hilbert G hG.2.1 hFC.1 hFC.2 π σ hcontains
end Papers.PedersenFellMooreRanks
