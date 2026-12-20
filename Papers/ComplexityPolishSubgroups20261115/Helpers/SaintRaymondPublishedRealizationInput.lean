module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SaintRaymondRecursiveCompactness

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

/-- J. Saint Raymond (1976), Theorems 21 and 23 and Corollary 24,
pp. 221–227, as a single recursive family with explicit coordinate formulas.
Compactness is established separately by finite-rank and finite-block
truncations, and exclusion of the additive dual uses a checked compact test. -/
axiom Literature.saintRaymondPublishedMultiplicativeSystem :
  Nonempty SaintRaymondRealizations.PublishedRecursiveSystem

/-- The exact compact multiplicative factor used in the Banach list. -/
-- @node: lem:saint-raymond-multiplicative-realizations
theorem saintRaymond_multiplicative_realizations (a : CountableOrdinal) :
    Nonempty (BanachRealizations.ExactMultiplicativeCompactFactor a.succ) := by
  obtain ⟨S⟩ := Literature.saintRaymondPublishedMultiplicativeSystem
  exact S.nonempty_compactFactor a

end Papers.ComplexityPolishSubgroups20261115
