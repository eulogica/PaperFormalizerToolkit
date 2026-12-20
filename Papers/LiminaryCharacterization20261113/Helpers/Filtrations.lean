module

public import Papers.LiminaryCharacterization20261113.Helpers.Spectra
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! # Closed ideal filtrations and their actual successive quotient algebras -/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- For [a possibly nonunital complex C-star algebra A](hyp:A), a [closed ideal](goal)
is a two-sided ideal of A that is closed in the norm topology. -/
def ClosedIdeal := {I : TwoSidedIdeal A // IsClosed (I : Set A)}

/-- The [C-star algebra carried by a closed ideal](goal) [I](hyp:I) consists of the
elements of I with the algebra operations and norm inherited from the ambient algebra. -/
noncomputable abbrev closedIdealAlgebra {A : Type u} [NonUnitalCStarAlgebra A]
    (I : ClosedIdeal A) := idealSubalgebra I.1 I.2

/-- For [a possibly nonunital complex C-star algebra A](hyp:A), [having a homogeneous
decomposition](goal) means that there is a family of C-star algebras such that
[the index set is countable](step:1), [A is isomorphic as a complex star algebra to
their direct sum of families vanishing at infinity](step:2), and [each summand has
all its irreducible representations of one fixed positive finite dimension, which
may depend on the summand](step:3). -/
def HasHomogeneousDecomposition : Prop :=
  ∃ ι : Type u, Countable ι ∧ ∃ D : ι → BundledCStar.{u},
    Nonempty (A ≃⋆ₐ[ℂ] c0Sum (fun i ↦ (D i).1)) ∧
      ∀ i, ∃ n : ℕ, 1 ≤ n ∧ IsHomogeneous (D i).1 n

variable {A}

/-- For [a closed ideal I](hyp:I) and [a closed ideal J](hyp:J), the [relative ideal](goal)
is the ideal inside the C-star algebra carried by J consisting of the elements that
also belong to I. -/
noncomputable def relativeIdeal (I J : ClosedIdeal A) :
    TwoSidedIdeal (closedIdealAlgebra J) :=
  TwoSidedIdeal.comap (NonUnitalStarSubalgebraClass.subtype (closedIdealAlgebra J)) I.1

/-- [The elements common to the closed ideals I and J form a closed subset of the
C-star algebra carried by J](goal). -/
lemma relativeIdeal_isClosed (I J : ClosedIdeal A) :
    IsClosed (relativeIdeal I J : Set (closedIdealAlgebra J)) := by
  change IsClosed (Subtype.val ⁻¹' (I.1 : Set A))
  exact I.2.preimage continuous_subtype_val

/-- For [an ordinal-indexed family I of closed ideals](hyp:I) and [an ordinal
stage α](hyp:α), the [successive quotient algebra](goal) is the algebra carried by
the ideal at stage α + 1, modulo its intersection with the ideal at stage α. -/
noncomputable abbrev successiveQuotient (I : Ordinal.{u + 1} → ClosedIdeal A)
    (α : Ordinal.{u + 1}) :=
  ClosedIdealQuotient (relativeIdeal (I α) (I (α + 1)))
    (relativeIdeal_isClosed (I α) (I (α + 1)))

/-- For [an ordinal length δ](hyp:δ) and [an ordinal-indexed family I of closed
ideals](hyp:I), the [homogeneous filtration condition](goal) requires that [the ideals
increase up to δ](step:1), [the initial ideal is zero](step:2), [the ideal at δ is the
whole algebra](step:3), [at every nonzero limit stage up to δ the ideal is the closure
of the union of the earlier ideals](step:4), and [each successive quotient before δ
has a countable direct-sum decomposition into homogeneous C-star algebras of positive
finite representation dimension](step:5). -/
def IsHomogeneousFiltration (δ : Ordinal.{u + 1})
    (I : Ordinal.{u + 1} → ClosedIdeal A) : Prop :=
  (∀ α β, α ≤ β → β ≤ δ → (I α).1 ≤ (I β).1) ∧
    (I 0).1 = ⊥ ∧ (I δ).1 = ⊤ ∧
    (∀ lam ≤ δ, Order.IsSuccLimit lam →
      ((I lam).1 : Set A) = closure (⋃ α < lam, ((I α).1 : Set A))) ∧
    (∀ α < δ, HasHomogeneousDecomposition (successiveQuotient I α))
    -- @realizes I_\alpha(continuous increasing closed ideal chain with the given endpoints)
    -- @realizes \delta(ordinal length of the filtration)
    -- @realizes \lambda(limit stage at which the closed union is taken)

-- This helper specifies the indices of the successive quotient assertions.
/-- For [an ordinal filtration length δ](hyp:δ) and [an ordinal stage α](hyp:α), the
[successive-quotient index condition](goal) means that α is strictly less than δ. -/
def PinSuccessiveQuotients (δ α : Ordinal.{u + 1}) : Prop :=
  α < δ

/-- For [a possibly nonunital complex C-star algebra A](hyp:A) and [an ordinal
stage α](hyp:α), the [canonical Pedersen filtration ideal](goal) is the closed ideal
associated with the complement of the α-th local-constancy derivative of the
representation-dimension weight on the spectrum of A. -/
noncomputable def canonicalPedersenIdeal (α : Ordinal.{u + 1}) : ClosedIdeal A :=
  ⟨idealOfSet (weightDerivative (dimensionWeight A) α)ᶜ, idealOfSet_isClosed _⟩

end Papers.LiminaryCharacterization20261113
