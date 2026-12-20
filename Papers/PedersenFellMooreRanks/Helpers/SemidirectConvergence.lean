module
public import Papers.PedersenFellMooreRanks.Helpers.Induced
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectLiftConvergence
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectOrbitConvergence
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Sequences

/-!
# Convergence and the lies-over relation
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Filter
open scoped Topology
-- @env: S4
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F),
[a continuous action of F on B](hyp:φ), [a sequence z of characters of B](hyp:z), and
[a character x of B](hyp:x), [x is a subsequence limit of z](goal) means there is a sequence
of indices that [is strictly increasing](step:1) and [selects a subsequence of z converging to x](step:2). -/
def SubsequenceLimit (z : ℕ → SemidirectCharacters B F φ)
    (x : SemidirectCharacters B F φ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (z ∘ f) atTop (𝓝 x)

namespace Assumptions
-- @node: ass:1-convergence
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F),
[a continuous action of F on B](hyp:φ), [a sequence q of irreducible unitary representation
classes of their semidirect product](hyp:q), [a limiting representation class π](hyp:π), and
[a sequence z of characters of B](hyp:z), the [first convergence assumption](goal)
requires that [q converges to π in the unitary dual](step:1) and [each term of q lies over
the corresponding term of z](step:2). -/
def a1_convergence (q : ℕ → UnitaryDual (SemidirectGroup B F φ)) -- @realizes \pi_i(scope)
    (π : UnitaryDual (SemidirectGroup B F φ)) (z : ℕ → SemidirectCharacters B F φ) : Prop :=
  Tendsto q atTop (𝓝 π) ∧ -- @realizes \pi_i(convergence in the group dual)
    ∀ i, classLiesOver B F φ (q i) (z i) -- @realizes x_i(character coordinate below each class)
-- @node: ass:2-convergence
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F),
[a continuous action of F on B](hyp:φ), [an irreducible unitary representation class π
of their semidirect product](hyp:π), [a sequence z of characters of B](hyp:z), and
[a character x of B](hyp:x), the [second convergence assumption](goal) requires that
[π lies over x](step:1) and [z converges to x](step:2). -/
def a2_convergence (π : UnitaryDual (SemidirectGroup B F φ))
    (z : ℕ → SemidirectCharacters B F φ) (x : SemidirectCharacters B F φ) : Prop :=
  classLiesOver B F φ π x ∧ Tendsto z atTop (𝓝 x)
-- @node: helper:legacy-pin-15
/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F), and
[a continuous action of F on B](hyp:φ), the [sequential characterization of character
cluster points](goal) says that a character is a cluster point of any character sequence
exactly when some subsequence converges to it. -/
def pin_15 : Prop := ∀ (z : ℕ → SemidirectCharacters B F φ) (x : SemidirectCharacters B F φ),
  MapClusterPt x atTop z ↔ SubsequenceLimit B F φ z x
end Assumptions

-- @node: lem:1
/-- If [the representation classes q converge to π and each term lies over the corresponding
character in z](hyp:hconv), [F is discrete, its action is continuous, and the semidirect
product has the product topology](hyp:hpin18), [character stabilizers are exactly the
elements fixing the character](hyp:hpin19), and [character cluster points are exactly
subsequence limits](hyp:hpin15), then [z has a subsequence limit and π lies over every
subsequence limit of z](goal). -/
lemma liesOver_clusterPoints (q : ℕ → UnitaryDual (SemidirectGroup B F φ))
    (π : UnitaryDual (SemidirectGroup B F φ)) (z : ℕ → SemidirectCharacters B F φ)
    (hconv : Assumptions.a1_convergence B F φ q π z)
    (hpin18 : Assumptions.pin_18 B F φ) (hpin19 : Assumptions.pin_19 B F φ)
    (hpin15 : Assumptions.pin_15 B F φ) :
    (∃ x, SubsequenceLimit B F φ z x) ∧
      ∀ x, SubsequenceLimit B F φ z x → classLiesOver B F φ π x := by
  obtain ⟨hex, hall⟩ := semidirect_liesOver_clusterPoints_map B F φ q π z hconv.1 hconv.2
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hex
    exact ⟨x, (hpin15 z x).mp hx⟩
  · intro x hx
    exact hall x ((hpin15 z x).mpr hx)

-- @node: lem:2
/-- If [π lies over x and the character sequence z converges to x](hyp:hconv),
[F is discrete, its action is continuous, and the semidirect product has the product
topology](hyp:hpin18), and [character stabilizers are exactly the elements fixing the
character](hyp:hpin19), then [there is a sequence of irreducible unitary representation
classes converging to π whose terms lie over the corresponding terms of z](goal). -/
lemma exists_convergent_liesOver_lifts (π : UnitaryDual (SemidirectGroup B F φ))
    (z : ℕ → SemidirectCharacters B F φ) (x : SemidirectCharacters B F φ)
    (hconv : Assumptions.a2_convergence B F φ π z x)
    (hpin18 : Assumptions.pin_18 B F φ) (hpin19 : Assumptions.pin_19 B F φ) :
    ∃ q : ℕ → UnitaryDual (SemidirectGroup B F φ),
      (∀ i, classLiesOver B F φ (q i) (z i)) ∧ Tendsto q atTop (𝓝 π) := by
  clear hpin18 hpin19
  exact semidirect_exists_convergent_liesOver_lifts B F φ π z x hconv.1 hconv.2


end Papers.PedersenFellMooreRanks
