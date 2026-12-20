module
public import Papers.PedersenFellMooreRanks.Helpers.FiniteNaturalRankProfiles
public import Papers.PedersenFellMooreRanks.Helpers.ProductDimensions
public import Papers.PedersenFellMooreRanks.T6

/-! # Exact finite and limit Pedersen tails of actual group products
-/

@[expose] public section
noncomputable section

universe u

namespace Papers.PedersenFellMooreRanks
open Ordinal Set
variable (G L : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L]

/-- If [G and L are second countable locally compact Hausdorff groups whose irreducible
unitary representations are all finite dimensional](hyp:hGL), [k is positive](hyp:hk),
[l is positive](hyp:hl), [the Pedersen rank of G is ω times m plus k](hyp:hG), and
[the Pedersen rank of L is ω times n plus l](hyp:hL), then [the Pedersen rank of their
product is ω times (m + n) plus k times l](goal). -/
lemma groupPedersenRank_product_finite_tails
    (hGL : Assumptions.product_p_groups G L) (m n k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hG : groupPedersenRank G = omega0 * (m : Ordinal.{u + 1}) + (k : Ordinal.{u + 1}))
    (hL : groupPedersenRank L = omega0 * (n : Ordinal.{u + 1}) + (l : Ordinal.{u + 1})) :
    groupPedersenRank (G × L) =
      omega0 * ((m + n : ℕ) : Ordinal.{u + 1}) + ((k * l : ℕ) : Ordinal.{u + 1}) := by
  let e := productDualHomeomorphism G L (Or.inl (mooreGroup_typeI G hGL.1.2))
  have hweights : groupNaturalWeight (G × L) ∘ e.symm =
      (fun p : UnitaryDual G × UnitaryDual L ↦
        groupNaturalWeight G p.1 * groupNaturalWeight L p.2) := by
    funext p
    exact productNaturalWeight G L hGL.1.2 hGL.2.2 p.1 p.2
  change spaceRank (groupNaturalWeight (G × L)) = _
  rw [← spaceRank_homeomorph e.symm (groupNaturalWeight (G × L)), hweights]
  apply finiteNaturalRankProfile_spaceRank
  exact finiteNaturalRankProfile_product _ _ (groupDual_preliminary G hGL.1)
    (groupDual_preliminary L hGL.2) m n k l
    (finiteNaturalRankProfile_of_spaceRank _ m k hk hG)
    (finiteNaturalRankProfile_of_spaceRank _ n l hl hL)

/-- If [G and L are second countable locally compact Hausdorff groups whose irreducible
unitary representations are all finite dimensional](hyp:hGL), [k is positive](hyp:hk),
[the Pedersen rank of G is ω times m plus k](hyp:hG), and [all point orders in the
dimension-weighted unitary dual of L are at most n, with dimension weights unbounded
among points of order n](hyp:hL), then [the Pedersen rank of the product is ω times
(m + n + 1)](goal). -/
lemma groupPedersenRank_product_unbounded_tail
    (hGL : Assumptions.product_p_groups G L) (m n k : ℕ) (hk : 0 < k)
    (hG : groupPedersenRank G = omega0 * (m : Ordinal.{u + 1}) + (k : Ordinal.{u + 1}))
    (hL : UnboundedNaturalRankProfile (groupNaturalWeight L) n) :
    groupPedersenRank (G × L) = omega0 * ((m + n + 1 : ℕ) : Ordinal.{u + 1}) := by
  let e := productDualHomeomorphism G L (Or.inl (mooreGroup_typeI G hGL.1.2))
  have hweights : groupNaturalWeight (G × L) ∘ e.symm =
      (fun p : UnitaryDual G × UnitaryDual L ↦
        groupNaturalWeight G p.1 * groupNaturalWeight L p.2) := by
    funext p
    exact productNaturalWeight G L hGL.1.2 hGL.2.2 p.1 p.2
  change spaceRank (groupNaturalWeight (G × L)) = _
  rw [← spaceRank_homeomorph e.symm (groupNaturalWeight (G × L)), hweights]
  apply unboundedNaturalRankProfile_spaceRank
  exact finite_unbounded_naturalRankProfile_product _ _ (groupDual_preliminary G hGL.1)
    (groupDual_preliminary L hGL.2) m n k hk
    (finiteNaturalRankProfile_of_spaceRank _ m k hk hG) hL

end Papers.PedersenFellMooreRanks
