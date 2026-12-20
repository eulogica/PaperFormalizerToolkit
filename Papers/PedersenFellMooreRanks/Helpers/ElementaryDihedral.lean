module
public import Papers.PedersenFellMooreRanks.Helpers.GroupRanks
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Topology.Instances.Discrete

/-!
# The discrete infinite dihedral factor
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


-- @node: def:dihedral
/-- The [infinite dihedral group](goal) consists of integer translations and reflections of a line. -/
def infiniteDihedralGroup := DihedralGroup 0 -- @realizes D_\infty(infinite dihedral carrier)
/-- The [group structure on the infinite dihedral group](goal) uses composition of translations
and reflections. -/
instance infiniteDihedralGroupGroup : Group infiniteDihedralGroup := inferInstanceAs (Group
  (DihedralGroup 0))
/-- The [topology on the infinite dihedral group](goal) is the discrete topology, in which every
subset is open. -/
instance infiniteDihedralTopology : TopologicalSpace infiniteDihedralGroup := ⊥
/-- [Every subset of the infinite dihedral group is open](goal). -/
lemma infiniteDihedral_discrete : DiscreteTopology infiniteDihedralGroup :=
  discreteTopology_bot infiniteDihedralGroup
/-- The [discrete topology structure on the infinite dihedral group](goal) records that every
subset is open. -/
instance infiniteDihedralDiscrete : DiscreteTopology infiniteDihedralGroup :=
  infiniteDihedral_discrete
/-- The [topological group structure on the infinite dihedral group](goal) records that
multiplication and inversion are continuous. -/
instance infiniteDihedralIsTopological : IsTopologicalGroup infiniteDihedralGroup := inferInstance
/-- The [Hausdorff structure on the infinite dihedral group](goal) ensures that distinct elements
have disjoint open neighborhoods. -/
instance infiniteDihedralHausdorff : T2Space infiniteDihedralGroup := inferInstance
/-- The [local compactness structure on the infinite dihedral group](goal) ensures that each
element has a compact neighborhood. -/
instance infiniteDihedralLocallyCompact : LocallyCompactSpace infiniteDihedralGroup := inferInstance
/-- [The topology of the infinite dihedral group has a countable base of open sets](goal). -/
lemma infiniteDihedral_secondCountable : SecondCountableTopology infiniteDihedralGroup := by
  have : Countable (ZMod 0) := ZMod.intCast_surjective.countable
  have : Countable infiniteDihedralGroup :=
    Countable.of_equiv _ (DihedralGroup.equivSum.symm)
  exact DiscreteTopology.secondCountableTopology_of_countable
/-- The [second countability structure on the infinite dihedral group](goal) records the existence
of a countable base of open sets. -/
instance infiniteDihedralSecondCountable : SecondCountableTopology infiniteDihedralGroup :=
  infiniteDihedral_secondCountable

/-- The [distinguished translation](goal) moves one unit along the line. -/
def dihedralTranslation : infiniteDihedralGroup := DihedralGroup.r 1 -- @realizes t(scope)
/-- The [distinguished reflection](goal) is the reflection about the origin. -/
def dihedralReflection : infiniteDihedralGroup := DihedralGroup.sr 0 -- @realizes r(scope)
namespace Assumptions
-- @node: helper:legacy-pin-22
/-- The [discreteness assumption](goal) says that every subset of the infinite dihedral group
is open. -/
def pin_22 : Prop := DiscreteTopology infiniteDihedralGroup
end Assumptions


end Papers.PedersenFellMooreRanks
