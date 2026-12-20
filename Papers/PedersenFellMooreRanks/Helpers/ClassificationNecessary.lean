module
public import Papers.PedersenFellMooreRanks.Helpers.FinitePedersenFellBound
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryCompactRanks
public import Papers.PedersenFellMooreRanks.Helpers.ProductSectionRanks
public import Papers.PedersenFellMooreRanks.T3
public import Papers.PedersenFellMooreRanks.Basic

/-! # Necessary ordinal constraints from actual pointwise and global ranks
-/

@[expose] public section
noncomputable section

universe u

namespace Papers.PedersenFellMooreRanks
open Ordinal Set

/-- If [a complex C-star algebra A is separable and Type I](hyp:hA), [its irreducible dual
is nonempty](hyp:hne), and [each pointwise Fell rank has the form ω · n + 1 for some
nonnegative integer n at most N](hyp:hpoint), [the global Fell rank also has the form
ω · n + 1 for some nonnegative integer n at most N](goal). -/
lemma algebraFellRank_finite_form_of_pointwise
    {A : Type u} [NonUnitalCStarAlgebra A] (hA : Assumptions.pin_26 A)
    (hne : Nonempty (AlgebraDual.{u, u} A)) (N : ℕ)
    (hpoint : ∀ t : AlgebraDual.{u, u} A, ∃ n : ℕ, n ≤ N ∧
      pointFellRank A hA t = ((omega0 * (n : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) :
        WithTop Ordinal.{u + 1})) :
    ∃ n : ℕ, n ≤ N ∧
      algebraFellRank A hA = ((omega0 * (n : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) :
        WithTop Ordinal.{u + 1}) := by
  classical
  have upper (M : ℕ) (hp : ∀ t : AlgebraDual.{u, u} A, ∃ n : ℕ, n ≤ M ∧
      pointFellRank A hA t = ((omega0 * (n : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) :
        WithTop Ordinal.{u + 1})) :
      algebraFellRank A hA ≤ ((omega0 * (M : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) :
        WithTop Ordinal.{u + 1}) := by
    apply product_globalFellRank_le A hA
    intro t
    obtain ⟨n, hn, hnt⟩ := hp t
    rw [hnt]
    exact WithTop.coe_le_coe.mpr (add_le_add (mul_le_mul_right (by exact_mod_cast hn) _) le_rfl)
  induction N with
  | zero =>
      refine ⟨0, le_rfl, le_antisymm (upper 0 hpoint) ?_⟩
      obtain ⟨t⟩ := hne
      obtain ⟨n, hn, hnt⟩ := hpoint t
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      have hi := product_pointFellRank_le_global A hA t
      simpa only [hn0, hnt] using hi
  | succ N ih =>
      by_cases htop : ∃ t : AlgebraDual.{u, u} A,
          pointFellRank A hA t = ((omega0 * ((N + 1 : ℕ) : Ordinal.{u + 1}) + 1 :
            Ordinal.{u + 1}) : WithTop Ordinal.{u + 1})
      · obtain ⟨t, ht⟩ := htop
        exact ⟨N + 1, le_rfl, le_antisymm (upper (N + 1) hpoint)
          (ht ▸ product_pointFellRank_le_global A hA t)⟩
      · have hsmaller : ∀ t : AlgebraDual.{u, u} A, ∃ n : ℕ, n ≤ N ∧
            pointFellRank A hA t = ((omega0 * (n : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) :
              WithTop Ordinal.{u + 1}) := by
          intro t
          obtain ⟨n, hn, ht⟩ := hpoint t
          refine ⟨n, ?_, ht⟩
          by_contra hnN
          have hneq : n = N + 1 := by omega
          exact htop ⟨t, by simpa only [hneq] using ht⟩
        obtain ⟨n, hn, ht⟩ := ih hsmaller
        exact ⟨n, hn.trans (Nat.le_succ N), ht⟩

/-- For a second countable locally compact Hausdorff group G, if [G is a Moore
group](hyp:hMoore) and [its group C-star algebra is separable and Type I](hyp:hA),
[its Fell rank is ω · n + 1 for some nonnegative integer n](goal). -/
lemma groupFellRank_finite_form
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (hMoore : IsMooreGroup G) (hA : Assumptions.pin_26 (GroupAlgebra G)) :
    ∃ n : ℕ, groupFellRank G hA =
      ((omega0 * (n : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
  classical
  have hP := pedersenRank_lt_omega_sq G ⟨inferInstance, hMoore⟩
  have hdiv : groupPedersenRank G / omega0 < omega0 :=
    (lt_mul_iff_div_lt omega0_ne_zero).mp (by simpa only [pow_two] using hP)
  obtain ⟨N, hN⟩ := lt_omega0.mp hdiv
  have hPfinite : groupPedersenRank G < omega0 * ((N + 1 : ℕ) : Ordinal.{u + 1}) := by
    apply (lt_mul_iff_div_lt omega0_ne_zero).mpr
    rw [hN]
    exact_mod_cast Nat.lt_succ_self N
  have hglobal := groupFellRank_le_of_pedersenRank_lt_finite_limit G hMoore hA N hPfinite
  have hpoint (t : AlgebraDual (GroupAlgebra G)) : ∃ n : ℕ, n ≤ N ∧
      pointFellRank (GroupAlgebra G) hA t =
        ((omega0 * (n : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
    have ht : pointFellRank (GroupAlgebra G) hA t ≤
        ((omega0 * (N : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) :=
      (product_pointFellRank_le_global (GroupAlgebra G) hA t).trans hglobal
    have hs : Nonempty (PositiveLocalSection (GroupAlgebra G) t) := by
      by_contra hnone
      rw [pointFellRank, ordinalInfimum, if_neg hnone] at ht
      exact (not_le_of_gt (WithTop.coe_lt_top _)) ht
    obtain ⟨δ, hδ⟩ := fellRank_eq_omega_mul_add_one (GroupAlgebra G) hA t hs hA
    have hδle : δ ≤ (N : Ordinal.{u + 1}) := by
      apply (mul_le_mul_iff_right₀ omega0_pos).mp
      apply (Ordinal.add_le_add_iff_right 1).mp
      simpa only [Nat.cast_one] using WithTop.coe_le_coe.mp (hδ.symm.le.trans ht)
    obtain ⟨n, hn⟩ := lt_omega0.mp (hδle.trans_lt (natCast_lt_omega0 N))
    refine ⟨n, ?_, ?_⟩
    · exact_mod_cast (hn ▸ hδle)
    · simpa only [hn] using hδ
  obtain ⟨e, _⟩ := groupAlgebraDualEquivalence_exists G
  obtain ⟨q⟩ := unitaryDual_nonempty G
  obtain ⟨n, _, hn⟩ := algebraFellRank_finite_form_of_pointwise hA ⟨e q⟩ N hpoint
  exact ⟨n, hn⟩

/-- If [the ordinal pair (α, β) occurs as the Fell and Pedersen ranks of a second countable
locally compact Hausdorff Moore group](hyp:h), [there is a nonnegative integer n such that
α = ω · n + 1, ω · n + (n + 1) ≤ β, and β < ω²](goal). -/
lemma rankPairRealizable_admissible (α β : Ordinal.{1})
    (h : RankPairRealizable α β) : AdmissibleRankPair α β := by
  rcases h with ⟨G, gG, tG, topG, lcG, t2G, scG, hMoore, hA, hF, hP⟩
  let := gG
  let := tG
  let := topG
  let := lcG
  let := t2G
  let := scG
  obtain ⟨n, hn⟩ := groupFellRank_finite_form G hMoore hA
  refine ⟨n, WithTop.coe_injective (hF.symm.trans hn), ?_, ?_⟩
  · rw [← hP]
    exact pedersenRank_lower_bound_of_fellRank G n ⟨inferInstance, hMoore, hA, hn⟩
  · rw [← hP]
    exact pedersenRank_lt_omega_sq G ⟨inferInstance, hMoore⟩

end Papers.PedersenFellMooreRanks
