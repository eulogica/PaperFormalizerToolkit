module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactBorelProductConditional
public import Papers.ComplexityPolishSubgroups20261115.Literature.KechrisWadgePublishedInput

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy

/-- Lemma 5.6. Infinitely many failures at every smaller multiplicative level
give the exact multiplicative class of the product of the subgroups. -/
-- @node: lem:lemma-product
lemma lemma_product {G : ℕ → Type*} [∀ k, Group (G k)] [∀ k, TopologicalSpace (G k)]
    [∀ k, IsTopologicalGroup (G k)] [∀ k, PolishSpace (G k)]
    (H : ∀ k, Subgroup (G k)) (a : CountableOrdinal) (ha : 2 ≤ a.val)
    (hH : ∀ k, IsPi (G k) a.val (H k : Set (G k)))
    (hLower : ∀ b : CountableOrdinal, b.val < a.val →
      {k | ¬ IsPi (G k) b.val (H k : Set (G k))}.Infinite) :
    IsPi (∀ k, G k) a.val (Subgroup.pi univ H : Set (∀ k, G k)) ∧
      ¬ IsSigma (∀ k, G k) a.val (Subgroup.pi univ H : Set (∀ k, G k)) :=
  product_exact_pi_of_wadge kechris_wadge_completeness H a ha hH hLower

end Papers.ComplexityPolishSubgroups20261115
