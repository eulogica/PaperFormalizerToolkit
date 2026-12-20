module
public import Papers.PedersenFellMooreRanks.Helpers.ProductDimensions
public import Papers.PedersenFellMooreRanks.Helpers.WeightedProducts
public import Papers.PedersenFellMooreRanks.T6

/-!
# Finite point orders of group products
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks

open Ordinal


-- @env: S3
variable (G L : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L]
-- @node: lem:product-p
/-- If [both groups are second countable and have only finite-dimensional irreducible
unitary representations](hyp:hGL), then [for every pair of dual points, the Pedersen point
order of the corresponding product representation is the ordinal sum of the two point
orders](goal). -/
lemma pedersenPointOrder_product (hGL : Assumptions.product_p_groups G L) :
    ∀ (x : UnitaryDual G) (y : UnitaryDual L),
      groupPedersenPointOrder (G × L)
        ((productDualHomeomorphism G L (Or.inl (mooreGroup_typeI G hGL.1.2
         ))).symm (x,y)) =
      groupPedersenPointOrder G x + groupPedersenPointOrder L y := by
  intro x y
  have hX := groupDual_preliminary G hGL.1
  have hY := groupDual_preliminary L hGL.2
  have hfinX (x : UnitaryDual G) :
      pointOrder (groupNaturalWeight G) x < (omega0 : Ordinal.{u + 1}) := by
    have hle : pointOrder (groupNaturalWeight G) x + (1 : Ordinal.{u + 1}) ≤
        spaceOrder (groupNaturalWeight G) := by
      rw [preliminary_spaceOrder_eq_sup _ hX]
      exact Ordinal.le_iSup (fun z : UnitaryDual G ↦
        pointOrder (groupNaturalWeight G) z + (1 : Ordinal.{u + 1})) x
    exact (lt_of_lt_of_le (lt_add_one _) hle).trans (pedersenLength_lt_omega G hGL.1)
  have hfinY (y : UnitaryDual L) :
      pointOrder (groupNaturalWeight L) y < (omega0 : Ordinal.{u + 1}) := by
    have hle : pointOrder (groupNaturalWeight L) y + (1 : Ordinal.{u + 1}) ≤
        spaceOrder (groupNaturalWeight L) := by
      rw [preliminary_spaceOrder_eq_sup _ hY]
      exact Ordinal.le_iSup (fun z : UnitaryDual L ↦
        pointOrder (groupNaturalWeight L) z + (1 : Ordinal.{u + 1})) y
    exact (lt_of_lt_of_le (lt_add_one _) hle).trans (pedersenLength_lt_omega L hGL.2)
  let e := productDualHomeomorphism G L (Or.inl (mooreGroup_typeI G hGL.1.2))
  have hweights : groupNaturalWeight (G × L) ∘ e.symm =
      (fun p : UnitaryDual G × UnitaryDual L ↦
        groupNaturalWeight G p.1 * groupNaturalWeight L p.2) := by
    funext p
    exact productNaturalWeight G L hGL.1.2 hGL.2.2 p.1 p.2
  change pointOrder (groupNaturalWeight (G × L)) (e.symm (x,y)) = _
  rw [← pointOrder_homeomorph e.symm (groupNaturalWeight (G × L)) (x,y), hweights]
  exact pointOrder_product_finite (groupNaturalWeight G) (groupNaturalWeight L)
    hX hY hfinX hfinY (x,y)


end Papers.PedersenFellMooreRanks
