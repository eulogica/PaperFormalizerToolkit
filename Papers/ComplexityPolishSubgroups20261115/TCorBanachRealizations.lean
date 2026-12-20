module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachCompactRealizationInitial
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SaintRaymondPublishedRealizationInput

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open FractionalOrdinal BanachRealizations

/-- Every index in the Banach list has a compact injective realization
between separable real Banach spaces with a proper range. -/
-- @node: thm:cor-banach-realizations
theorem cor_banach_realizations (ξ : FractionalOrdinal) (hξ : IsBanachIndex ξ) :
    Nonempty (CompactRealization ξ) :=
  nonempty_compactRealization_of_positiveMultiplicativeFactors
    (fun b _ ↦ saintRaymond_multiplicative_realizations b) ξ hξ

end Papers.ComplexityPolishSubgroups20261115
