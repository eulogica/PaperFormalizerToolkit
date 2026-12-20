module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Notation.Support
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Aleph

/-! # Weighted Fell spaces and the standing topological assumptions -/

@[expose] public section

universe u
namespace Papers.LiminaryCharacterization20261113
open Set Filter
open scoped Topology ENNReal

-- @env: S1
variable (X : Type u) [TopologicalSpace X] -- @realizes X(topological carrier)

-- @node: def:local-compactness-convention
/-- For [a topological space X](hyp:X), [local compactness](goal) means that every point
has a neighborhood basis of compact sets. -/
abbrev LocallyCompactSpace := _root_.LocallyCompactSpace X

-- @node: ass:fell-second-countable
/-- For [a topological space X](hyp:X), [the Fell second-countability condition](goal)
requires a countable basis for its topology. -/
def FellSecondCountable : Prop := SecondCountableTopology X
-- @node: ass:fell-locally-compact
/-- For [a topological space X](hyp:X), [the Fell local-compactness condition](goal)
requires every point to have a neighborhood basis of compact sets. -/
def FellLocallyCompact : Prop := _root_.LocallyCompactSpace X
-- @node: ass:fell-hereditarily-baire
/-- For [a topological space X](hyp:X), [the Fell hereditary Baire condition](goal)
requires every closed subspace to be Baire: every countable intersection of open dense
sets in that subspace is dense. -/
def FellHereditarilyBaire : Prop := ∀ C : Set X, IsClosed C → BaireSpace C
-- @node: ass:fell-t-zero
/-- For [a topological space X](hyp:X), [the Fell separation condition](goal) requires
any two distinct points to be distinguished by an open set containing just one of them. -/
def FellTZero : Prop := T0Space X
-- @node: ass:pin-1
/-- For [a topological space X](hyp:X), [the compact-neighborhood basis condition](goal)
requires the compact neighborhoods of each point to form a basis of its neighborhoods. -/
def PinCompactNeighborhoodBasis : Prop :=
  ∀ x : X, (𝓝 x).HasBasis (fun K : Set X => K ∈ 𝓝 x ∧ IsCompact K) id
-- @node: ass:pin-2
/-- For [a topological space X](hyp:X), [the closed-subspace Baire condition](goal)
requires every closed subspace to have dense intersections of countably many open dense sets. -/
def PinClosedSubspacesBaire : Prop := ∀ C : Set X, IsClosed C → BaireSpace C

-- @node: def:fell-space
/-- For [a topological space X](hyp:X), [the Fell space property](goal) requires
[a countable topological basis](step:1), [compact neighborhood bases](step:2),
[the Baire property for every closed subspace](step:3), and
[an open set distinguishing each pair of distinct points](step:4). -/
structure FellSpace : Prop where
  secondCountable : FellSecondCountable X -- @realizes X(second countable)
  locallyCompact : FellLocallyCompact X -- @realizes X(compact neighborhood basis)
  hereditarilyBaire : FellHereditarilyBaire X -- @realizes X(closed subspaces Baire)
  t0 : FellTZero X -- @realizes X(T0 separation)

/-- For [an ordinal α](hyp:α), [its left product by ω](goal) is ω times α in ordinal
arithmetic, where ω is the first infinite ordinal. -/
def omegaMul (α : Ordinal.{u}) : Ordinal.{u} := Ordinal.omega0 * α
  -- @realizes \omega(first infinite ordinal, multiplication on the left)
  -- @realizes \alpha(ordinal argument)

/-- The [natural-value number system](goal) consists of the nonnegative integers,
including zero. -/
abbrev NaturalValue := ℕ -- @realizes \N(naturals including zero)
/-- The [rank-value number system](goal) consists of the nonnegative integers together
with an additional largest value, infinity. -/
abbrev RankValue := ℕ∞ -- @realizes \infty(top of extended naturals)

/-- The [number system for operator ranks](goal) consists of the nonnegative integers
and infinity, with zero allowed. -/
abbrev OperatorRankValue := RankValue

/-- The [number system for representation dimensions](goal) consists of the nonnegative
integers and infinity, with zero allowed. -/
abbrev RepresentationDimensionValue := RankValue

/-- For [a nonnegative integer n](hyp:n), [its finite rank value](goal) is the same
integer regarded as an extended natural number. -/
def finiteRankValue (n : NaturalValue) : RankValue := n
  -- @realizes \N(all finite rank and dimension values, including zero)

/-- The [infinite rank or dimension value](goal) is the largest extended natural number. -/
def infiniteRankValue : RankValue := ⊤
  -- @realizes \infty(infinite operator rank or representation dimension)

/-- The rank-value carriers and left ordinal multiplication used throughout the paper. -/
structure OrdinalConventions : Type where
  natural_eq : NaturalValue = ℕ
  zero_natural : (0 : NaturalValue) = (0 : ℕ)
  rank_eq : RankValue = ℕ∞
  operatorRank_eq : OperatorRankValue = RankValue
  representationDimension_eq : RepresentationDimensionValue = RankValue
  finite_embed : ∀ n : NaturalValue, finiteRankValue n = (n : ℕ∞)
  finite_injective : Function.Injective finiteRankValue
  infinite_eq_top : infiniteRankValue = ⊤
  finite_ne_infinite : ∀ n : NaturalValue, finiteRankValue n ≠ infiniteRankValue
  omegaMul_eq : ∀ α : Ordinal.{u}, omegaMul α = Ordinal.omega0 * α

-- @node: def:ordinal-conventions
/-- The [canonical ordinal conventions](goal) identify [natural values with nonnegative
integers](step:1), [their zeros](step:2), [rank values with extended natural numbers](step:3),
[operator-rank values with rank values](step:4), and [dimension values with rank values](step:5);
they certify [the usual embedding of finite values](step:6), [its injectivity](step:7),
[infinity as the largest value](step:8), [the distinction between finite values and
infinity](step:9), and [left multiplication by ω as ordinal multiplication](step:10). -/
def canonicalOrdinalConventions : OrdinalConventions.{u} where
  natural_eq := rfl
  zero_natural := rfl
  rank_eq := rfl
  operatorRank_eq := rfl
  representationDimension_eq := rfl
  finite_embed := fun _ ↦ rfl
  finite_injective := Nat.cast_injective
  infinite_eq_top := rfl
  finite_ne_infinite := ENat.natCast_ne_top
  omegaMul_eq := fun _ ↦ rfl

/-- The [first uncountable ordinal](goal) is the least ordinal whose cardinality is
the first uncountable cardinal. -/
noncomputable def omegaOne : Ordinal.{u} := (Cardinal.aleph 1).ord
  -- @realizes \omega_1(first uncountable ordinal)

variable {X}

/-- In [a topological space X](hyp:X), for [a sequence of points](hyp:z),
[its set of limits](goal) consists of all points
to which the entire sequence converges. -/
def sequenceLimits (z : ℕ → X) : Set X := -- @realizes (x_i)(sequence in X)
  {x | Tendsto z atTop (𝓝 x)} -- @realizes L(limits of the entire sequence)
  -- @realizes x(point in X)

/-- On [a set X](hyp:X), for [an extended-natural-valued weight](hyp:w) and
[a set of points L](hyp:L),
[the finite-subsum total](goal) is the supremum of the sums of the weights over all
finite subsets of L. -/
noncomputable def finiteSubsum (w : X → ℕ∞) (L : Set X) : ℕ∞ :=
  ⨆ F : Finset L, ∑ x ∈ F, w x.1

-- @node: ass:weight-domain
/-- On [a set X](hyp:X), for [a function w taking nonnegative extended-real values](hyp:w),
[the weight-domain condition](goal) requires every value to be a nonnegative integer
or infinity. -/
def WeightDomain (w : X → ℝ≥0∞) : Prop :=
  ∀ x, w x ∈ Set.range ENat.toENNReal
  -- @realizes w(values in extended naturals)

-- @node: ass:weight-inequality
/-- On [a topological space X](hyp:X), for [an extended-natural-valued weight w](hyp:w),
[the weight inequality](goal)
requires, for every sequence, that the supremum of finite sums of weights over its
limits be no greater than the lower limit of the weights along the sequence. -/
def WeightInequality (w : X → ℕ∞) : Prop :=
  ∀ z : ℕ → X, finiteSubsum w (sequenceLimits z) ≤ liminf (w ∘ z) atTop
  -- @realizes w(sum over all limits bounded by liminf)
-- @node: ass:finite-weight
/-- On [a set X](hyp:X), for [an extended-natural-valued weight w](hyp:w),
[finiteness](goal) means that
the weight is finite at every point. -/
def FiniteWeight (w : X → ℕ∞) : Prop := ∀ x, w x ≠ ⊤
-- @node: ass:fully-supported-weight
/-- On [a set X](hyp:X), for [an extended-natural-valued weight w](hyp:w),
[full support](goal) means that
the weight is strictly positive at every point. -/
def FullySupportedWeight (w : X → ℕ∞) : Prop := ∀ x, 0 < w x

-- @node: def:weight
/-- On [a topological space X](hyp:X), for [an extended-natural-valued function w](hyp:w),
[being a weight](goal) requires [a countable topological basis](step:1),
[values in the extended natural numbers](step:2), and [the bound on sums of weights
over sequence limits by the lower limit along each sequence](step:3). -/
structure IsWeight (w : X → ℕ∞) : Prop
    extends SecondCountableTopology X where -- @realizes X(second countable weight domain)
  domain : WeightDomain (fun x => (w x).toENNReal)
  inequality : WeightInequality w
-- @node: def:finite-weight
/-- On [a topological space X](hyp:X), for [an extended-natural-valued function w](hyp:w),
[being a finite weight](goal) requires [a countable topological basis](step:1),
[values in the extended natural numbers](step:2), [the sequence-limit sum
inequality](step:3), and [finiteness of the weight at every point](step:4). -/
structure IsFiniteWeight (w : X → ℕ∞) : Prop
    extends SecondCountableTopology X where -- @realizes X(second countable weight domain)
  domain : WeightDomain (fun x => (w x).toENNReal)
  inequality : WeightInequality w
  finite : FiniteWeight w
-- @node: def:fully-supported-weight
/-- On [a topological space X](hyp:X), for [an extended-natural-valued function w](hyp:w),
[being a fully supported weight](goal) requires [a countable topological basis](step:1),
[values in the extended natural numbers](step:2), [the sequence-limit sum
inequality](step:3), and [strict positivity at every point](step:4). -/
structure IsFullySupportedWeight (w : X → ℕ∞) : Prop
    extends SecondCountableTopology X where -- @realizes X(second countable weight domain)
  domain : WeightDomain (fun x => (w x).toENNReal)
  inequality : WeightInequality w
  positive : FullySupportedWeight w
-- @node: def:preliminary-space
/-- For [a topological space X](hyp:X) and [an extended-natural-valued function w](hyp:w),
[the preliminary-space property](goal) requires [a countable topological basis](step:1),
[compact neighborhood bases](step:2), [the Baire property for closed subspaces](step:3),
[open sets distinguishing distinct points](step:4), [extended-natural weight values](step:5),
[the sequence-limit sum inequality](step:6), [finite weights everywhere](step:7), and
[strictly positive weights everywhere](step:8). -/
structure PreliminarySpace (X : Type u) [TopologicalSpace X] (w : X → ℕ∞) : Prop where
  secondCountable : FellSecondCountable X
  locallyCompact : FellLocallyCompact X
  hereditarilyBaire : FellHereditarilyBaire X
  t0 : FellTZero X
  domain : WeightDomain (fun x => (w x).toENNReal)
  inequality : WeightInequality w
  finite : FiniteWeight w
  positive : FullySupportedWeight w

-- @node: def:weight-support
/-- On [a set X](hyp:X), for [an extended-natural-valued weight w](hyp:w),
[its support](goal) is the set
of points where its value is nonzero. -/
abbrev weightSupport (w : X → ℕ∞) : Set X := Function.support w
  -- @realizes X_w(points of positive weight)

/-- If [w is a weight, satisfying the sequence-limit sum inequality on a space with
a countable topological basis](hyp:hw), then [the set where w is nonzero is open](goal). -/
lemma isOpen_support_of_isWeight [SecondCountableTopology X] (w : X → ℕ∞)
    (hw : IsWeight w) : IsOpen (Function.support w) := by
  classical
  have hclosed : IsClosed {x : X | w x = 0} := by
    apply closure_subset_iff_isClosed.mp
    intro x hx
    obtain ⟨z, hz, hzx⟩ := mem_closure_iff_seq_limit.mp hx
    change ∀ n, w (z n) = 0 at hz
    have hxmem : x ∈ sequenceLimits z := hzx
    have hsub : w x ≤ finiteSubsum w (sequenceLimits z) := by
      unfold finiteSubsum
      exact le_iSup_of_le ({⟨x, hxmem⟩} : Finset (sequenceLimits z)) (by simp)
    have hlim : liminf (w ∘ z) atTop = 0 := by
      simp [Function.comp_def, hz]
    have hineq := hw.inequality z
    have hxzero : w x = 0 := le_antisymm (hsub.trans (hlim ▸ hineq)) bot_le
    exact hxzero
  have hcompl : (Function.support w)ᶜ = {x : X | w x = 0} := by
    ext x
    simp [Function.support]
  exact isClosed_compl_iff.mp (hcompl ▸ hclosed)

end Papers.LiminaryCharacterization20261113

