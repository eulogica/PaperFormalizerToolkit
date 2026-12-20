module

public import Papers.NiemiecUniversalGroups260925151v1.Basic
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Implications
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Urysohn

/-! Frozen reading conventions; these are definitions, never independent conclusion premises. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open TopologicalSpace
open scoped NNReal ENNReal

variable {G H : Type u} [AddCommGroup G] [AddCommGroup H]

/-- For [abelian groups G and H](hyp:G,H), [a norm p on G](hyp:p),
[a finite subgroup K of H](hyp:K), [an additive map ψ from H to G](hyp:ψ), and
[an additive map φ from K to G](hyp:φ), the [uniform error on K](goal) is the supremum
over K of the norm of the difference between ψ and φ. -/
noncomputable def finiteUniformError (p : AddGroupNorm G) (K : AddSubgroup H) [Finite K]
    (ψ : H →+ G) (φ : K →+ G) : ℝ := sSup (Set.range (fun k : K ↦ p (ψ k - φ k)))

-- @node: ass:pin-1
/-- For [abelian groups G and H](hyp:G,H), [a norm p on G](hyp:p),
[a finite subgroup K of H](hyp:K), [an additive map ψ from H to G](hyp:ψ), and
[an additive map φ from K to G](hyp:φ), the [first pinned convention](goal) says that
their uniform error on K equals the maximum of the norms of their differences on K. -/
def PinnedReading1 (p : AddGroupNorm G) (K : AddSubgroup H) [Fintype K]
    (ψ : H →+ G) (φ : K →+ G) : Prop :=
  finiteUniformError p K ψ φ =
    (Finset.univ.image (fun k : K ↦ p (ψ k - φ k))).max'
      (Finset.image_nonempty.mpr Finset.univ_nonempty)

-- @node: ass:pin-2
/-- For [an abelian group G](hyp:G), [a norm p on G](hyp:p), and
[a set Q of nonnegative real numbers](hyp:Q), the [second pinned convention](goal)
says that the group being Q-valued is equivalent to every value of p belonging to Q. -/
def PinnedReading2 (p : AddGroupNorm G) (Q : Set ℝ≥0) : Prop :=
  QValued G p Q ↔ Set.range (fun x : G ↦ (⟨p x, apply_nonneg p x⟩ : ℝ≥0)) ⊆ Q

-- @node: ass:pin-5
/-- For [abelian groups G and H](hyp:G,H), [a norm p on G](hyp:p),
[a finite subgroup K of H](hyp:K), [an additive map ψ from H to G](hyp:ψ), and
[an additive map φ from K to G](hyp:φ), the [fifth pinned convention](goal) says that
their uniform error on K equals the maximum of the norms of their differences on K. -/
def PinnedReading5 (p : AddGroupNorm G) (K : AddSubgroup H) [Fintype K]
    (ψ : H →+ G) (φ : K →+ G) : Prop :=
  finiteUniformError p K ψ φ =
    (Finset.univ.image (fun k : K ↦ p (ψ k - φ k))).max'
      (Finset.image_nonempty.mpr Finset.univ_nonempty)

-- @node: ass:pin-6
/-- For [an abelian group G](hyp:G), the [sixth pinned convention](goal) requires both
[that bounded exponent is equivalent to the existence of a group exponent](step:1) and
[that failure of bounded exponent is equivalent to nonexistence of a group exponent](step:2). -/
def PinnedReading6 : Prop :=
  (BoundedExponent G ↔ AddMonoid.ExponentExists G) ∧
    ((¬BoundedExponent G) ↔ ¬AddMonoid.ExponentExists G)

-- @node: ass:pin-7
/-- For [an abelian group G](hyp:G), the [seventh pinned convention](goal) is the
following exponent alternative: either every positive integer fails to annihilate some
element, or a positive integer annihilates every element and every positive prime-power
layer with positive Prüfer multiplicity has a layer at least as high with infinite multiplicity. -/
def PinnedReading7 : Prop := BoundedCompletionExponentAlternative G

-- @node: ass:pin-8
/-- For [an abelian group G](hyp:G), the [eighth pinned convention](goal) says that
bounded exponent is equivalent to the existence of an integer n at least one such that
adding any element to itself n times gives zero. -/
def PinnedReading8 : Prop :=
  BoundedExponent G ↔ ∃ n : ℕ, 1 ≤ n ∧ ∀ x : G, n • x = 0

-- @node: ass:pin-9
/-- For [an abelian group G](hyp:G), the [ninth pinned convention](goal) says that for
every prime p and positive integer n with positive Prüfer multiplicity at the nth p-layer,
some p-layer of index at least n has infinite Prüfer multiplicity. -/
def PinnedReading9 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ, 1 ≤ n → 0 < pruferMultiplicity G p n →
    ∃ k : ℕ, n ≤ k ∧ pruferMultiplicity G p k = ⊤

-- @node: ass:pin-10
/-- In [a metric space](hyp:X), for [a subset A](hyp:A) and [a real radius ε](hyp:ε),
the [tenth pinned convention](goal) says that whenever ε is positive, the open
ε-neighborhood of A is exactly the set of points at distance less than ε from some point of A. -/
def PinnedReading10 {X : Type u} [MetricSpace X] (A : Set X) (ε : ℝ) : Prop :=
  0 < ε → openNeighborhood A ε = {x | ∃ a ∈ A, dist x a < ε}

-- @node: ass:pin-11
/-- For [a group G equipped with a metric](hyp:G), the [eleventh pinned convention](goal)
requires [a separable topology admitting a compatible complete metric](step:1),
[continuity of addition and negation](step:2), and
[preservation of the given distance by every left translation](step:3). -/
def PinnedReading11 (G : Type u) [AddGroup G] [MetricSpace G] : Prop :=
  PolishSpace G ∧ IsTopologicalAddGroup G ∧
    ∀ a x y : G, dist (a + x) (a + y) = dist x y

-- @node: ass:pin-12
/-- For [a family U of metric spaces indexed by extended nonnegative radii](hyp:U),
the [twelfth pinned convention](goal) says that its radius-one space is nonempty,
complete, separable, has diameter exactly one, contains an isometric copy of every
separable metric space with distances at most one, and extends every isometry between
finite subsets to an isometry of the whole space onto itself. -/
def PinnedReading12 (U : ℝ≥0∞ → Type u) [∀ r, MetricSpace (U r)] : Prop :=
  UrysohnSpecification U 1

end Papers.NiemiecUniversalGroups260925151v1
