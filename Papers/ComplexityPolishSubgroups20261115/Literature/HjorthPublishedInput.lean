module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.HjorthUnboundedSubgroupStatement

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.Literature

universe u

/-- Hjorth, *Subgroups of Abelian Polish Groups*, Birkhäuser, 2006.
Sections 1–2, Lemma 3.3 and Corollary 3.5 give cofinal failure of the
multiplicative Borel bounds in every uncountable abelian Polish group. -/
axiom hjorth2006CofinalNotPi : Hjorth2006.PublishedStatement.{u}

/-- The manuscript's formulation of the cited theorem, with the unboundedness
assertion expressed in terms of both additive and multiplicative Borel classes. -/
-- @node: thm:hjorth-2006-unbounded-borel-ranks
theorem hjorth_2006_unbounded_borel_ranks (G : Type u)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hUncountable : ¬ Countable G) : Hjorth2006.UnboundedBorelRanks G :=
  Hjorth2006.unboundedBorelRanks_of_publishedStatement hjorth2006CofinalNotPi G hUncountable

end Papers.ComplexityPolishSubgroups20261115.Literature
