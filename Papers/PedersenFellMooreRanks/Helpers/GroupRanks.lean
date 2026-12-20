module
public import Papers.PedersenFellMooreRanks.Helpers.CitedGroupAlgebras
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Pedersen and Fell ranks of groups
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal Set
-- @env: S3
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- For [a locally compact Hausdorff group G](hyp:G) and [a unitary-dual point t](hyp:t),
the [natural dimension weight](goal) is the dimension of t converted to a natural number,
with infinite dimension assigned zero. -/
noncomputable def groupNaturalWeight (t : UnitaryDual G) : ℕ := (groupDimension G t).toNat

-- @node: def:group-pedersen
/-- For [a locally compact Hausdorff group G](hyp:G), assuming [G is second countable and
every irreducible unitary representation is finite dimensional](hyp:_hG), the
[Pedersen order and rank data](goal) consist of the point orders, point ranks, space order,
and space rank of the unitary dual weighted by natural representation dimension. -/
noncomputable def groupPedersenData (_hG : SecondCountableTopology G ∧ IsMooreGroup G) :=
  orderRankData (groupNaturalWeight G)
/-- For [a locally compact Hausdorff group G](hyp:G), its [Pedersen rank](goal) is the
supremum of point ranks on its unitary dual weighted by natural representation dimension. -/
noncomputable def groupPedersenRank := spaceRank (groupNaturalWeight G)
  -- @realizes \Prank(space rank of the dimension-weighted group dual)
/-- For [a locally compact Hausdorff group G](hyp:G), its [Pedersen length](goal) is the
infimum of ordinal stages at which the dimension-weighted derivative of its unitary dual
is empty. -/
noncomputable def groupPedersenLength := spaceOrder (groupNaturalWeight G)
  -- @realizes \Plen(space order of the dimension-weighted group dual)
/-- For [a locally compact Hausdorff group G](hyp:G), the [Pedersen point-order function](goal)
assigns each unitary-dual point the infimum of the ordinal strata containing it in the
derivative process weighted by natural representation dimension. -/
noncomputable def groupPedersenPointOrder := pointOrder (groupNaturalWeight G)

/-- For [a locally compact Hausdorff group G](hyp:G), given [separability and the type I
property of its full group C*-algebra](hyp:hA) and [a unitary-dual point t](hyp:t), the
[pointwise group Fell rank](goal) is obtained by [integrating a chosen representative
of t](step:1) and [taking its algebraic pointwise Fell rank if the integrated representation
is irreducible, or infinity otherwise](step:2). -/
noncomputable def pointGroupFellRank (hA : Assumptions.pin_26 (GroupAlgebra G))
    (t : UnitaryDual G) : WithTop Ordinal.{u + 1} := by
  classical
  let π := groupIntegratedRepresentation G (Quotient.out t).1
  exact if hπ : π.IsIrreducible then pointFellRank (GroupAlgebra G) hA (Quotient.mk _ ⟨π, hπ⟩)
    else ⊤

set_option linter.style.haveILetI false in
/-- If [G is second countable](hyp:hG), then [its full group C*-algebra is separable](goal). -/
lemma groupAlgebra_separable (hG : SecondCountableTopology G) :
    TopologicalSpace.SeparableSpace (GroupAlgebra G) := by
  letI : SecondCountableTopology G := hG
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : Fact (1 ≤ (1 : ENNReal)) := ⟨by norm_num⟩
  letI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have hL1 : TopologicalSpace.SeparableSpace (HaarL1 G) := by infer_instance
  letI : TopologicalSpace.SeparableSpace (HaarL1 G) := hL1
  let N := (fullGroupCStarConstruction G).completion.nullSubmodule
  let F : HaarL1 G →ₗ[ℂ] GroupAlgebra G :=
    (fullGroupCStarCompletionMap G).comp (Submodule.mkQ N)
  have hsem (f : HaarL1 G) : fullGroupCStarSeminorm G f ≤ ‖f‖₊ := by
    change (fullGroupCStarConstruction G).completion.fullCStarSeminorm f ≤ ‖f‖₊
    rw [(fullGroupCStarConstruction G).completion.seminorm_eq_universal]
    change sSup (Set.range fun π : StronglyContinuousUnitaryRepresentation.{u, u} G =>
      ‖integratedL1Form G π f‖₊) ≤ ‖f‖₊
    apply csSup_le'
    rintro y ⟨π, rfl⟩
    exact (Classical.choice (blackadar_integrated_l1_form_exists.{u, u} G
      (fullGroupCStarConstruction G).l1 π)).norm_le f
  have hFnn (f : HaarL1 G) : ‖F f‖₊ ≤ ‖f‖₊ := by
    change ‖fullGroupCStarCompletionMap G (Submodule.mkQ N f)‖₊ ≤ ‖f‖₊
    rw [fullGroupCStarCompletionMap_norm]
    exact hsem f
  have hFbound (f : HaarL1 G) : ‖F f‖ ≤ ‖f‖ := by exact_mod_cast hFnn f
  let Fcont : HaarL1 G →L[ℂ] GroupAlgebra G :=
    F.mkContinuous 1 (by intro f; simpa using hFbound f)
  have hrange : Set.range F = Set.range (fullGroupCStarCompletionMap G) := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨Submodule.mkQ N f, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective N q
      exact ⟨f, rfl⟩
  have hFdense : DenseRange F := by
    change Dense (Set.range F)
    rw [hrange]
    exact (fullGroupCStarConstruction G).completion.dense_range
  exact hFdense.separableSpace Fcont.continuous

set_option linter.style.haveILetI false in
/-- If [every irreducible unitary representation of G is finite dimensional](hyp:hMoore),
then [every irreducible representation of its full group C*-algebra is finite dimensional](goal). -/
lemma groupAlgebra_preliminary (hMoore : IsMooreGroup G) :
    IsPreliminaryAlgebra (GroupAlgebra G) := by
  intro π
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  have hgate := blackadarFullGroupCStarRepresentationStatement.{u} G
  rcases hgate with ⟨hRep, hIrr⟩
  obtain ⟨op, hSpec⟩ := (hRep π.1).exists
  obtain ⟨mapOne, mapMul, unitary, stronglyContinuous, hInt⟩ := hSpec
  let σ : StronglyContinuousUnitaryRepresentation G :=
    { H := π.1.H, op := op, map_one := mapOne, map_mul := mapMul,
      isUnitary := unitary, stronglyContinuous := stronglyContinuous }
  have hIntegratedIrred :
      (integratedHilbertRepresentation G σ).IsIrreducible := by
    rcases π.2 with ⟨hnontriv, hirr⟩
    refine ⟨hnontriv, ?_⟩
    intro V hclosed hV
    apply hirr V hclosed
    intro a x hx
    have hh := hV a x hx
    change integratedForm G σ a x ∈ V at hh
    rw [hInt] at hh
    exact hh
  have hσIrred : σ.IsIrreducible := (hIrr σ).2 hIntegratedIrred
  have hfd : FiniteDimensional ℂ σ.H := hMoore ⟨σ, hσIrred⟩
  simpa [σ] using hfd

/-- If [every irreducible unitary representation of G is finite dimensional](hyp:hMoore),
then [G is a type I group](goal). -/
lemma mooreGroup_typeI (hMoore : IsMooreGroup G) : IsTypeIGroup G :=
  blackadar_finiteIrreducibles_are_liminal (groupAlgebra_preliminary G hMoore)

/-- If [G is second countable](hyp:hCount) and [every irreducible unitary representation
of G is finite dimensional](hyp:hMoore), then [its full group C*-algebra is separable
and of type I](goal). -/
lemma groupPin26_of_moore (hCount : SecondCountableTopology G) (hMoore : IsMooreGroup G) :
    Assumptions.pin_26 (GroupAlgebra G) :=
  ⟨groupAlgebra_separable G hCount, mooreGroup_typeI G hMoore⟩

-- @node: def:group-fell
/-- For [a locally compact Hausdorff group G](hyp:G), assuming [G is second countable
and of type I](hyp:hG), the [group Fell rank data](goal) are formed by [establishing
separability and the type I property of its full group C*-algebra](step:1) and
[pairing the pointwise group Fell rank function with the algebra's Fell rank](step:2). -/
noncomputable def groupFellRankData (hG : SecondCountableTopology G ∧ IsTypeIGroup G) :=
  let hA : Assumptions.pin_26 (GroupAlgebra G) := ⟨groupAlgebra_separable G hG.1, hG.2⟩
  (pointGroupFellRank G hA, algebraFellRank (GroupAlgebra G) hA)

/-- For [a locally compact Hausdorff group G](hyp:G), given [separability and the type I
property of its full group C*-algebra](hyp:hA), the [group Fell rank](goal) is the Fell rank
of that algebra, allowing infinity. -/
noncomputable def groupFellRank (hA : Assumptions.pin_26 (GroupAlgebra G)) :=
  algebraFellRank (GroupAlgebra G) hA

namespace Assumptions
-- @node: ass:pedersen-rank-bound-group
/-- For [a locally compact Hausdorff group G](hyp:G), the [Pedersen rank bound
assumptions](goal) require [second countability](step:1) and [finite dimensionality of
every irreducible unitary representation](step:2). -/
def pedersen_rank_bound_group : Prop := SecondCountableTopology G ∧ IsMooreGroup G
-- @node: ass:pedersen-length-bound-group
/-- For [a locally compact Hausdorff group G](hyp:G), the [Pedersen length bound
assumptions](goal) require [second countability](step:1) and [finite dimensionality of
every irreducible unitary representation](step:2). -/
def pedersen_length_bound_group : Prop := SecondCountableTopology G ∧ IsMooreGroup G
-- @node: ass:robertson-group
/-- For [a group G with a topology](hyp:G), the [Robertson group assumptions](goal) require
[local compactness](step:1), [the Hausdorff separation property](step:2), and
[continuity of multiplication and inversion](step:3). -/
def robertson_group : Prop := LocallyCompactSpace G ∧ T2Space G ∧ IsTopologicalGroup G
-- @node: ass:pahor-group
/-- For [a locally compact Hausdorff group G](hyp:G) and [a normal subgroup K](hyp:K), the
[Pahor group assumptions](goal) require [G to be second countable](step:1), [G to be of
type I](step:2), [K to be compact](step:3), and [every commutator of elements of G to
belong to K](step:4). -/
def pahor_group (K : Subgroup G) [K.Normal] : Prop :=
  SecondCountableTopology G ∧ IsTypeIGroup G ∧ IsCompact (K : Set G) ∧
    ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ K
-- @node: ass:restriction-continuous-groups
/-- For [a locally compact Hausdorff group G](hyp:G) and [a subgroup H](hyp:H), the
[restriction continuity assumption](goal) says that H is closed in G. -/
def restriction_continuous_groups (H : Subgroup G) : Prop := IsClosed (H : Set G)
-- @node: ass:fell-constraint-group
/-- For [a locally compact Hausdorff group G](hyp:G) and [a nonnegative integer M](hyp:M),
the [group Fell constraint](goal) requires [G to be second countable](step:1), [every
irreducible unitary representation of G to be finite dimensional](step:2), and [there
to be separability and type I data for its full group C*-algebra under which the group
Fell rank equals ω times M plus one](step:3). -/
def fell_constraint_group (M : ℕ) : Prop := -- @realizes M(nonnegative integer rank parameter)
  SecondCountableTopology G ∧ IsMooreGroup G ∧
    ∃ hA : Assumptions.pin_26 (GroupAlgebra G),
      groupFellRank G hA = ((omega0 * M + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1})
-- @node: ass:product-f-rank-one
/-- For [a locally compact Hausdorff group G](hyp:G), given [separability and the type I
property of its full group C*-algebra](hyp:hA), the [rank-one Fell condition](goal) says
that the group Fell rank equals one. -/
def product_f_rank_one (hA : Assumptions.pin_26 (GroupAlgebra G)) : Prop :=
  groupFellRank G hA = 1
-- @node: helper:legacy-pin-23
/-- For [a locally compact Hausdorff group G](hyp:G), [a subgroup H](hyp:H), [a compact
Hausdorff topological group K](hyp:K), and [a continuous group homomorphism f from H to
K](hyp:f), the [compact-target injectivity condition](goal) requires f to be injective. -/
def pin_23 (H : Subgroup G) (K : Type u) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (f : H →ₜ* K) : Prop :=
  Function.Injective f

/-- For [a locally compact Hausdorff group G](hyp:G), [a subgroup H](hyp:H), [a compact
Hausdorff topological group K](hyp:K), and [a continuous group homomorphism f from H to
K](hyp:f), the [compact-target monomorphism condition](goal) requires f to be injective. -/
-- @node: ass:pin-29
def pin_29 (H : Subgroup G) (K : Type u) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (f : H →ₜ* K) : Prop :=
  pin_23 G H K f

/-- For [a locally compact Hausdorff group G](hyp:G) and [a subgroup H](hyp:H), the
[Robertson subgroup selection condition](goal) requires [H to be invariant under every
topological automorphism of G](step:1), [H to have finite index](step:2), [H to admit an
injective continuous homomorphism into a compact Hausdorff topological group](step:3),
and [the closure of its commutator subgroup in H to be compact](step:4). -/
-- @node: ass:pedersen-length-bound-subgroup-choice
def pedersen_length_bound_subgroup_choice (H : Subgroup G) : Prop := -- @realizes H(selected subgroup)
  IsTopologicallyCharacteristic G H ∧ H.FiniteIndex ∧
    (∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (f : H →ₜ* K), pin_29 G H K f) ∧
    IsCompact (closure (commutator H : Set H))

/-- For [a locally compact Hausdorff group G](hyp:G) and [a subgroup H](hyp:H), the
[closed subgroup condition](goal) requires [H to be closed in G](step:1) and [the closure
of its commutator subgroup in H to be compact](step:2). -/
-- @node: ass:pedersen-length-bound-subgroup-closed
def pedersen_length_bound_subgroup_closed (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧ IsCompact (closure (commutator H : Set H))

/-- For [a locally compact Hausdorff group G](hyp:G), [a unitary-dual point t](hyp:t), and
[an irreducible unitary representation π](hyp:π), the [representative selection
condition](goal) says that t is the unitary-equivalence class of π. -/
-- @node: ass:fell-constraint-representation-choice
def fell_constraint_representation_choice (t : UnitaryDual G) -- @realizes t(arbitrary dual point)
    (π : GroupIrreducibleRepresentation G) : Prop := -- @realizes \pi(actual irreducible representative)
  t = Quotient.mk _ π -- @realizes [\pi](the specified point is this unitary-equivalence class)
end Assumptions

variable (L : Type u) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] -- @realizes L(second locally compact group)
namespace Assumptions
-- @node: ass:product-f-groups
/-- For [locally compact Hausdorff groups G](hyp:G) and [L](hyp:L), the [Fell product
assumptions](goal) require [G to be second countable and have only finite-dimensional
irreducible unitary representations](step:1) and [L to have these same two properties](step:2). -/
def product_f_groups : Prop :=
  (SecondCountableTopology G ∧ IsMooreGroup G) ∧ (SecondCountableTopology L ∧ IsMooreGroup L)
-- @node: ass:product-p-groups
/-- For [locally compact Hausdorff groups G](hyp:G) and [L](hyp:L), the [Pedersen product
assumptions](goal) require [G to be second countable and have only finite-dimensional
irreducible unitary representations](step:1) and [L to have these same two properties](step:2). -/
def product_p_groups : Prop :=
  (SecondCountableTopology G ∧ IsMooreGroup G) ∧ (SecondCountableTopology L ∧ IsMooreGroup L)
end Assumptions


end Papers.PedersenFellMooreRanks

