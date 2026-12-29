module

public import Mathlib.Order.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Countable generic filters

The Rasiowa–Sikorski lemma: countably many dense sets of a partial order meet a common filter
through any given condition. It is used in forcing over countable models. -/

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

/-- **Rasiowa–Sikorski lemma**: for [countably many dense sets](hyp:D,hD) and [a condition
p](hyp:p), [some filter contains p and meets all the dense sets](goal).

Thomas Jech, *Set Theory: The Third Millennium Edition, revised and expanded* (Springer, 2003),
Chapter 14, Lemma 14.4, p. 203. Choose a decreasing sequence of conditions that starts with p and
whose term n + 1 lies in the n-th dense set. The conditions above some term of the sequence form the
filter. -/
theorem jech_ch14_lemma14_4_countable_dense_sets
    {P : Type*} [PartialOrder P] (D : ℕ → Set P)
    (hD : ∀ n, IsDenseSet (D n)) (p : P) :
    ∃ G : Set P, p ∈ G ∧ IsForcingFilter G ∧
      ∀ n, ∃ q, q ∈ G ∧ q ∈ D n := by
  choose next hnext hle using hD
  let c : ℕ → P := fun n ↦ Nat.rec p (fun k r ↦ next k r) n
  have hc : Antitone c := antitone_nat_of_succ_le fun n ↦ hle n (c n)
  refine ⟨{q | ∃ n, c n ≤ q}, ⟨0, le_rfl⟩, ⟨fun q r ⟨n, hn⟩ h ↦ ⟨n, hn.trans h⟩, ?_⟩,
    fun n ↦ ⟨c (n + 1), ⟨n + 1, le_rfl⟩, hnext n (c n)⟩⟩
  rintro q r ⟨n, hn⟩ ⟨m, hm⟩
  exact ⟨c (max n m), ⟨_, le_rfl⟩, (hc (le_max_left n m)).trans hn,
    (hc (le_max_right n m)).trans hm⟩

end Toolkit.Foundations.SetTheory.CountableGenericFilter

end

