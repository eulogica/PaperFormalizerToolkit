module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.HjorthUnboundedProof

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.Literature

universe u

/-- Hjorth, *Subgroups of abelian Polish groups*, 2006, Sections 1–2, Lemma 3.3 and Corollary 3.5:
[in every uncountable Abelian Polish group the multiplicative Borel classes do not bound the
complexity of the Polish subgroups](goal). -/
theorem hjorth2006CofinalNotPi : Hjorth2006.PublishedStatement.{u} := Hjorth2006.publishedStatement

/-- The manuscript's formulation of the cited theorem, with the unboundedness
assertion expressed in terms of both additive and multiplicative Borel classes. -/
-- @node: thm:hjorth-2006-unbounded-borel-ranks
theorem hjorth_2006_unbounded_borel_ranks (G : Type u)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hUncountable : ¬ Countable G) : Hjorth2006.UnboundedBorelRanks G :=
  Hjorth2006.unboundedBorelRanks_of_publishedStatement hjorth2006CofinalNotPi G hUncountable

end Papers.ComplexityPolishSubgroups20261115.Literature
