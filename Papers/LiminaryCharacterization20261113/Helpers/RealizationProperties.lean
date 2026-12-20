module

public import Papers.LiminaryCharacterization20261113.Helpers.Realization

/-! # Properties and ordinal ranges used in realization statements -/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

/-- For [a complex C*-algebra A, possibly without a unit](hyp:A), the [good realization
property](goal) requires A to be [nontrivial](step:1), [separable](step:2), [of type I
with every irreducible representation finite-dimensional](step:3), and [approximately
finite-dimensional](step:4), with a [countable](step:5) and [Hausdorff](step:6) spectrum. -/
def GoodRealization (A : Type) [NonUnitalCStarAlgebra A] : Prop :=
  Nontrivial A ∧ Separability A ∧ IsPreliminary A ∧ IsAF A ∧
    Countable (Spectrum A) ∧ T2Space (Spectrum A)

/-- For [a bundled unital complex C*-algebra B](hyp:B), the [good unital realization
property](goal) requires [the good realization property](step:1) and [compactness of
its spectrum](step:2). -/
def GoodUnitalRealization (B : BundledUnitalCStar) : Prop :=
  GoodRealization B.1 ∧ CompactSpace (Spectrum B.1)

/-- The [set of nonzero countable successor ordinals](goal) consists of ordinals that
are [positive](step:1), [less than the first uncountable ordinal](step:2), and [equal
to some ordinal plus one](step:3). -/
def nonzeroCountableSuccessors : Set Ordinal.{1} :=
  {η | 0 < η ∧ η < omegaOne ∧ ∃ α, η = α + 1}
  -- @realizes \eta(nonzero countable successor ordinal)

/-- The [set of successor Fell values](goal) consists of ordinals for which there is
[a countable ordinal α](step:1) such that [the ordinal equals ω times α plus one](step:2),
using ordinal multiplication and addition. -/
def successorFellValues : Set Ordinal.{1} := {η | ∃ α < omegaOne, η = omegaMul α + 1}

end Papers.LiminaryCharacterization20261113
