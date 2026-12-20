module
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedral
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryFiniteGroups
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Logic.Small.Set
public import Mathlib.Data.Countable.Small

/-!
# Rank pairs and the concrete realization class
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set Ordinal

namespace Assumptions
-- @node: ass:classification-ordinals
/-- For [an ordinal α](hyp:α) and [an ordinal β](hyp:β), the
[classification-ordinal condition](goal) requires that [α belongs to the set of all
ordinals](step:1) and [β belongs to the set of all ordinals](step:2). -/
def classification_ordinals (α β : Ordinal.{1}) : Prop :=
  α ∈ (univ : Set Ordinal.{1}) ∧ β ∈ (univ : Set Ordinal.{1})
end Assumptions

/-- The [special unitary group in dimension two](goal) is the group of complex two-by-two
unitary matrices with determinant one. -/
abbrev SpecialUnitaryTwo := Matrix.specialUnitaryGroup (Fin 2) ℂ -- @realizes SU(2)(scope)

/-- For [a topological group G](hyp:G), the [realization-factor condition](goal) says that G
is finite and discrete, is isomorphic as a topological group to the special unitary group in
dimension two or to the infinite dihedral group, or is isomorphic as a topological group to
a semidirect product of a finite-dimensional complex additive group by a finite discrete
group acting continuously. -/
def IsRealizationFactor (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  (Finite G ∧ DiscreteTopology G) ∨ Nonempty (G ≃ₜ* SpecialUnitaryTwo) ∨
    Nonempty (G ≃ₜ* infiniteDihedralGroup) ∨
    ∃ (d : ℕ) (F : Type) (_ : Group F) (_ : TopologicalSpace F) -- @realizes d(scope)
      (_ : DiscreteTopology F) (_ : Finite F)
      (φ : ContinuousFiniteAction (Multiplicative (Fin d → ℂ)) F),
      Nonempty (G ≃ₜ* SemidirectGroup (Multiplicative (Fin d → ℂ)) F φ)

/-- For [a topological group G](hyp:G), the [finite realization-product condition](goal)
says that there is a finite family of topological groups such that
[each member is a realization factor](step:1) and
[G is isomorphic as a topological group to their direct product](step:2). -/
def IsFiniteRealizationProduct (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (n : ℕ) (A : Fin n → Type) (g : ∀ i, Group (A i)) (t : ∀ i, TopologicalSpace (A i)),
    letI : ∀ i, Group (A i) := g
    letI : ∀ i, TopologicalSpace (A i) := t
    (∀ i, IsRealizationFactor (A i)) ∧ Nonempty (G ≃ₜ* ((i : Fin n) → A i))

/-- For [a proposed Fell rank α](hyp:α) and [a proposed Pedersen rank β](hyp:β),
[realizability of the rank pair](goal) means that there is a second countable, locally compact
Hausdorff Moore group satisfying the group-algebra assumption used to define the Fell rank,
with [Fell rank α](step:1) and [Pedersen rank β](step:2). -/
def RankPairRealizable (α β : Ordinal.{1}) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
    (_ : IsMooreGroup G) (hA : Assumptions.pin_26 (GroupAlgebra G)),
      groupFellRank G hA = (α : WithTop Ordinal.{1}) ∧ groupPedersenRank G = β

/-- For [a proposed Fell rank α](hyp:α) and [a proposed Pedersen rank β](hyp:β),
[realizability by products](goal) means that there is a second countable, locally compact
Hausdorff Moore group satisfying the group-algebra assumption used to define the Fell rank,
with [Fell rank α](step:1), [Pedersen rank β](step:2), and
[the form of a finite product of realization factors, up to topological group
isomorphism](step:3). -/
def RankPairRealizableByProducts (α β : Ordinal.{1}) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
    (_ : IsMooreGroup G) (hA : Assumptions.pin_26 (GroupAlgebra G)),
      groupFellRank G hA = (α : WithTop Ordinal.{1}) ∧ groupPedersenRank G = β ∧
        IsFiniteRealizationProduct G

/-- For [an ordinal α](hyp:α) and [an ordinal β](hyp:β), the
[admissible rank-pair condition](goal) says that some nonnegative integer m satisfies
[α = ω · m + 1](step:1), [ω · m + (m + 1) ≤ β](step:2), and [β < ω²](step:3). -/
def AdmissibleRankPair (α β : Ordinal.{1}) : Prop :=
  ∃ m : ℕ, α = omega0 * m + 1 ∧ omega0 * m + (m + 1 : ℕ) ≤ β ∧ β < omega0 ^ 2
  -- @realizes m(nonnegative integer in the rank pattern)

-- keep: Preserve the verified public secondCountableGroup_small interface in Basic from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For [a second countable, locally compact Hausdorff topological group G](hyp:G),
[the underlying set is in bijection with a set in the smallest type universe](goal). -/
lemma secondCountableGroup_small (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] :
    Small.{0} G := by
  classical
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis G
  have hBsmall : Small.{0} B := hBc.toSmall
  have hSetBsmall : Small.{0} (Set B) :=
    small_map (Equiv.arrowCongr (equivShrink B) (Equiv.refl Prop))
  let f : G → Set B := fun x => {b | x ∈ (b : Set G)}
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hxy' : x ≠ y := fun heq => hne heq
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy'
    obtain ⟨b, hbB, hxb, hbU⟩ := hB.exists_subset_of_mem_open hxU hU
    have hxbf : (⟨b, hbB⟩ : B) ∈ f x := by
      change x ∈ b
      exact hxb
    have hybf : (⟨b, hbB⟩ : B) ∉ f y := by
      change y ∉ b
      intro hyb
      exact (Set.disjoint_left.mp hUV) (hbU hyb) hyV
    exact hybf (hxy ▸ hxbf)
  exact @small_of_injective.{0, u, u} G (Set B) hSetBsmall f hf


end Papers.PedersenFellMooreRanks
