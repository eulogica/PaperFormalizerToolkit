module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.KechrisWadgeCompletenessProof

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

/-- Kechris, *Classical Descriptive Set Theory* (1995), Theorem 22.10, p. 169:
[in zero-dimensional Polish spaces, a Borel set is hard for an additive class exactly when it is
not in the multiplicative class of the same level, and vice versa](goal).
Both Polish spaces of each continuous reduction have a clopen basis. -/
theorem Literature.kechrisWadgeCompleteness : KechrisWadgeCompleteness :=
  kechrisWadgeCompleteness_proof

/-- The exact published Wadge hardness equivalences used in the product proof. -/
-- @node: lem:zero-dimensional-borel-completeness
lemma kechris_wadge_completeness : KechrisWadgeCompleteness :=
  Literature.kechrisWadgeCompleteness

end Papers.ComplexityPolishSubgroups20261115
