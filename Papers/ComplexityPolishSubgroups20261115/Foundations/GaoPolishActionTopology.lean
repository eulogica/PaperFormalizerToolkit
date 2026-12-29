module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.GaoPolishActionTopologyStatement
public import Toolkit.Foundations.Topology.BeckerKechris

/-!
# The theorem of Becker and Kechris on Borel actions

Gao, *Invariant Descriptive Set Theory* (2009), Theorem 4.4.6: a Borel action of a Polish group on a
standard Borel space is continuous for some Polish topology with the given Borel sets. The proof is
in `Toolkit.Foundations.Topology.BeckerKechris`.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.Literature

universe u v

/-- [A Borel action of a Polish group on a standard Borel space is continuous for a Polish topology
with the given Borel sets](goal). -/
theorem gao446 : Gao446Statement.{u, v} := by
  intro G Y _ _ _ _ _ _ _ _ _ hact
  obtain ⟨τ, h1, h2, h3, -⟩ := Toolkit.Foundations.Topology.exists_polish_topology_of_borel_action
    hact (C := ∅) Set.countable_empty fun A hA ↦ hA.elim
  exact ⟨τ, h1, h2, h3⟩

end Papers.ComplexityPolishSubgroups20261115.Literature
