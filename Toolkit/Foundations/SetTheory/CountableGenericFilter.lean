module

public import Mathlib.Order.Basic

/-!
# Countable generic filters

A source gate for the countable generic-filter theorem used in forcing over countable models.
The set-theoretic forcing construction is not reproved in this toolkit.
-/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.CountableGenericFilter

/-- A subset of a partial order is a filter when it is upward closed toward weaker conditions
and every two of its members have a common stronger member in the subset. -/
def IsForcingFilter {P : Type*} [PartialOrder P] (G : Set P) : Prop :=
  (∀ ⦃p q⦄, p ∈ G → p ≤ q → q ∈ G) ∧
  (∀ ⦃p q⦄, p ∈ G → q ∈ G → ∃ r, r ∈ G ∧ r ≤ p ∧ r ≤ q)

/-- A subset of a partial order is dense when every condition has a stronger member in it. -/
def IsDenseSet {P : Type*} [PartialOrder P] (D : Set P) : Prop :=
  ∀ p, ∃ q, q ∈ D ∧ q ≤ p

/-- **Source axiom: Rasiowa–Sikorski generic-filter theorem.**

Thomas Jech, *Set Theory: The Third Millennium Edition, revised and expanded* (Springer,
2003), Chapter 14, Lemma 14.4, p. 203, states that for a partially ordered set and a countable
collection of dense subsets, there is a generic filter through any prescribed condition. We use
its sequence form for countably many dense sets. The publisher record is
https://doi.org/10.1007/3-540-44761-X, and the chapter text is
https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/14-forcing.pdf. The source statement
is imported as an axiom; the diagonal construction is intentionally not reproduced here. -/

axiom jech_ch14_lemma14_4_countable_dense_sets
    {P : Type*} [PartialOrder P] (D : ℕ → Set P)
    (hD : ∀ n, IsDenseSet (D n)) (p : P) :
    ∃ G : Set P, p ∈ G ∧ IsForcingFilter G ∧
      ∀ n, ∃ q, q ∈ G ∧ q ∈ D n

end Toolkit.Foundations.SetTheory.CountableGenericFilter

end

