module
public import Papers.PedersenFellMooreRanks.Helpers.GroupProductRankTails
public import Papers.PedersenFellMooreRanks.Helpers.FiniteRealizationProducts
public import Papers.PedersenFellMooreRanks.Helpers.ProductFellRank
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryCompactRanks
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryGammaRanks
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralRanks
public import Papers.PedersenFellMooreRanks.Basic

/-! # Rank realizations retaining their actual finite-product witnesses
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open Ordinal Set

/-- [For the special unitary group of degree two, every point of the unitary dual has
weighted point order zero, and the natural weights at these points are unbounded](goal). -/
lemma su2_unboundedNaturalRankProfile :
    UnboundedNaturalRankProfile (groupNaturalWeight SpecialUnitaryTwo) 0 := by
  have : DiscreteTopology (UnitaryDual SpecialUnitaryTwo) := compactDual_discrete _
  refine ⟨?_, ?_⟩
  · intro x
    simp only [discrete_pointOrder_eq_zero, Nat.cast_zero, le_refl]
  · intro N
    obtain ⟨x, hx⟩ := su2_groupNaturalWeight_unbounded N
    exact ⟨x, by simp only [discrete_pointOrder_eq_zero, Nat.cast_zero], hx.le⟩

/-- If [the Fell–Pedersen rank pair (α, β) is realized by a finite product of realization
factors](hyp:h), then [it is realized by a second countable, locally compact Hausdorff
Moore group](goal). -/
lemma rankPairRealizableByProducts_forget {α β : Ordinal.{1}}
    (h : RankPairRealizableByProducts α β) : RankPairRealizable α β := by
  rcases h with ⟨G, g, t, top, lc, t2, sc, moore, hA, hF, hP, _⟩
  exact ⟨G, g, t, top, lc, t2, sc, moore, hA, hF, hP⟩

/-- Suppose [k is positive](hyp:hk), [l is positive](hyp:hl),
[a finite product realizes Fell rank α and Pedersen rank ω · n + k](hyp:hG), and
[another realizes Fell rank one and Pedersen rank ω · a + l](hyp:hL).
Then [a finite product realizes Fell rank α and Pedersen rank ω · (n + a) + k · l](goal). -/
lemma rankPairRealizableByProducts_prod_finite {α : Ordinal.{1}}
    (n k a l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hG : RankPairRealizableByProducts α (omega0 * (n : Ordinal.{1}) + (k : Ordinal.{1})))
    (hL : RankPairRealizableByProducts 1 (omega0 * (a : Ordinal.{1}) + (l : Ordinal.{1}))) :
    RankPairRealizableByProducts α
      (omega0 * ((n + a : ℕ) : Ordinal.{1}) + ((k * l : ℕ) : Ordinal.{1})) := by
  rcases hG with ⟨G, gG, tG, topG, lcG, t2G, scG, mooreG, hAG, hFG, hPG, formG⟩
  rcases hL with ⟨L, gL, tL, topL, lcL, t2L, scL, mooreL, hAL, hFL, hPL, formL⟩
  let := gG
  let := tG
  let := topG
  let := lcG
  let := t2G
  let := scG
  let := gL
  let := tL
  let := topL
  let := lcL
  let := t2L
  let := scL
  have hGL : Assumptions.product_f_groups G L := ⟨⟨scG, mooreG⟩, ⟨scL, mooreL⟩⟩
  have hmoore : IsMooreGroup (G × L) := productMoore_of_groupHypotheses G L hGL
  let hA := groupPin26_of_moore (G × L) inferInstance hmoore
  refine ⟨G × L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hmoore, hA, ?_, ?_, formG.prod formL⟩
  · exact ((fellRank_product G L hGL).2
      (by simpa only [Assumptions.product_f_rank_one, WithTop.coe_one] using hFL)).trans hFG
  · exact groupPedersenRank_product_finite_tails G L hGL n a k l hk hl hPG hPL

/-- If [k is positive](hyp:hk) and [a finite product realizes Fell rank α and Pedersen
rank ω · n + k](hyp:hG), then [a finite product realizes Fell rank α and Pedersen
rank ω · (n + 1)](goal). -/
lemma rankPairRealizableByProducts_su2 {α : Ordinal.{1}}
    (n k : ℕ) (hk : 0 < k)
    (hG : RankPairRealizableByProducts α (omega0 * (n : Ordinal.{1}) + (k : Ordinal.{1}))) :
    RankPairRealizableByProducts α (omega0 * ((n + 1 : ℕ) : Ordinal.{1})) := by
  rcases hG with ⟨G, gG, tG, topG, lcG, t2G, scG, mooreG, hAG, hFG, hPG, formG⟩
  let := gG
  let := tG
  let := topG
  let := lcG
  let := t2G
  let := scG
  have mooreL : IsMooreGroup SpecialUnitaryTwo := compactGroup_isMoore _
  have hGL : Assumptions.product_f_groups G SpecialUnitaryTwo :=
    ⟨⟨scG, mooreG⟩,⟨inferInstance, mooreL⟩⟩
  have hmoore : IsMooreGroup (G × SpecialUnitaryTwo) :=
    productMoore_of_groupHypotheses G SpecialUnitaryTwo hGL
  let hA := groupPin26_of_moore (G × SpecialUnitaryTwo) inferInstance hmoore
  refine ⟨G × SpecialUnitaryTwo, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hmoore, hA, ?_, ?_,
    formG.prod specialUnitaryTwo_isFiniteRealizationProduct⟩
  · exact ((fellRank_product G SpecialUnitaryTwo hGL).2 su2_fellRank).trans hFG
  · simpa only [Nat.add_zero] using
      groupPedersenRank_product_unbounded_tail G SpecialUnitaryTwo hGL n 0 k hk hPG
        su2_unboundedNaturalRankProfile

/-- For [positive k](hyp:hk), [a finite product of realization factors has Fell rank one
and Pedersen rank k](goal). -/
lemma gamma_rankPairRealizableByProducts (k : ℕ) (hk : 0 < k) :
    RankPairRealizableByProducts 1 (k : Ordinal.{1}) := by
  let G := gammaGroup k hk
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, finiteGroup_isMoore, gamma_rankDomain k hk, (gamma_rankPair k hk).1,
    (gamma_rankPair k hk).2, gammaGroup_isFiniteRealizationProduct k hk⟩

/-- [The rank pair with Fell rank one and Pedersen rank ω + 1 is realized by a finite
product of realization factors](goal). -/
lemma dihedral_rankPairRealizableByProducts :
    RankPairRealizableByProducts 1 (omega0 + 1 : Ordinal.{1}) :=
  ⟨infiniteDihedralGroup, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, infiniteDihedral_isMoore, dihedral_rankDomain,
    dihedral_rankPair.1, dihedral_rankPair.2, infiniteDihedral_isFiniteRealizationProduct⟩

/-- If [k is positive](hyp:hk) and [a finite product realizes Fell rank α and Pedersen
rank ω · n + k](hyp:h), then [a finite product realizes Fell rank α and Pedersen
rank ω · (n + 1) + k](goal). -/
lemma rankPairRealizableByProducts_dihedral {α : Ordinal.{1}} (n k : ℕ) (hk : 0 < k)
    (h : RankPairRealizableByProducts α (omega0 * (n : Ordinal.{1}) + (k : Ordinal.{1}))) :
    RankPairRealizableByProducts α
      (omega0 * ((n + 1 : ℕ) : Ordinal.{1}) + (k : Ordinal.{1})) := by
  simpa only [Nat.mul_one] using
    rankPairRealizableByProducts_prod_finite n k 1 1 hk Nat.one_pos h
      (by simpa only [Nat.cast_one, mul_one] using dihedral_rankPairRealizableByProducts)

/-- If [k is positive](hyp:hk) and [a finite product realizes Fell rank α and Pedersen
rank ω · n + k](hyp:h), then, for any nonnegative integer a,
[a finite product realizes Fell rank α and Pedersen rank ω · (n + a) + k](goal). -/
lemma rankPairRealizableByProducts_dihedral_iter {α : Ordinal.{1}} (n k : ℕ)
    (hk : 0 < k)
    (h : RankPairRealizableByProducts α (omega0 * (n : Ordinal.{1}) + (k : Ordinal.{1})))
    (a : ℕ) : RankPairRealizableByProducts α
      (omega0 * ((n + a : ℕ) : Ordinal.{1}) + (k : Ordinal.{1})) := by
  induction a with
  | zero => simpa only [Nat.add_zero] using h
  | succ a ih =>
    simpa only [Nat.add_succ] using rankPairRealizableByProducts_dihedral (n + a) k hk ih

end Papers.PedersenFellMooreRanks
