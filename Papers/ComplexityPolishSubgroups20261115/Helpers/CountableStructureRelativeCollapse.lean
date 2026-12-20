module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRelativeCollapseAction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRelativeCollapseIndex
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureSigmaCollapse

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Set BorelHierarchy CountableStructures PotentialOrbitComplexity

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Theorem 7.7, relative collapse in the intrinsic topology on the intermediate group.
The boundedness, polishing, and potential collapse theorems are the three explicit
published source propositions. The group and subgroup use the original coset relation. -/
theorem isSigma_two_of_isSigma_three_of_countableStructuresClassifiability
    (friedman : FriedmanBoundednessStatement.{u}) (polishAction : Literature.Gao446Statement.{0, 0})
    (collapse : Literature.Gao1257SigmaCollapseStatement.{0})
    {N K : PolishSubgroup G} (hNK : N.subgroup ≤ K.subgroup)
    (hAmbient : @CountableStructuresClassifiability G (borel G)
      (fun x y ↦ (x, y) ∈ relation N.subgroup))
    (hN : @IsSigma K.subgroup K.topology 3 ((PolishSubgroup.inclusion hNK).range : Set K.subgroup)) :
    @IsSigma K.subgroup K.topology 2 ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) := by
  obtain ⟨Y, tY, action, hPolish, hContinuous, f, g, hf, hg, hForward, hBackward⟩ :=
    exists_polishPermOrbit_bireduction_intrinsicCoset friedman polishAction hNK hAmbient
  let _ : TopologicalSpace K.subgroup := K.topology
  let _ : PolishSpace K.subgroup := K.polish
  let _ : IsTopologicalGroup K.subgroup := K.topologicalGroup
  let _ : TopologicalSpace Y := tY
  let _ : MulAction (Equiv.Perm ℕ) Y := action
  let _ : PolishSpace Y := hPolish
  let _ : ContinuousSMul (Equiv.Perm ℕ) Y := hContinuous
  let S := (PolishSubgroup.inclusion hNK).range
  have hF (x y : K.subgroup) : (x, y) ∈ relation S ↔
      (f x, f y) ∈ orbitRelation (G := Equiv.Perm ℕ) :=
    (hForward x y).trans MulAction.mem_orbit_iff.symm
  have hG (x y : Y) : (x, y) ∈ orbitRelation (G := Equiv.Perm ℕ) ↔ (g x, g y) ∈ relation S :=
    MulAction.mem_orbit_iff.trans (hBackward x y)
  exact isSigma_two_of_sigma_three_and_bireduction_to_permOrbit collapse S f g hf hg hF hG hN

/-- The same relative collapse expressed in the manuscript's fractional Borel index. -/
theorem intrinsicCosetBorelIndex_le_half_of_isSigma_three_of_countableStructuresClassifiability
    (friedman : FriedmanBoundednessStatement.{u}) (polishAction : Literature.Gao446Statement.{0, 0})
    (collapse : Literature.Gao1257SigmaCollapseStatement.{0})
    {N K : PolishSubgroup G} (hNK : N.subgroup ≤ K.subgroup)
    (hAmbient : @CountableStructuresClassifiability G (borel G)
      (fun x y ↦ (x, y) ∈ relation N.subgroup))
    (hN : @IsSigma K.subgroup K.topology 3 ((PolishSubgroup.inclusion hNK).range : Set K.subgroup)) :
    intrinsicCosetBorelIndex hNK ≤ FractionalOrdinal.half CountableOrdinal.zero :=
  (intrinsicCosetBorelIndex_le_half_iff hNK).mpr
    (isSigma_two_of_isSigma_three_of_countableStructuresClassifiability
      friedman polishAction collapse hNK hAmbient hN)

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity
