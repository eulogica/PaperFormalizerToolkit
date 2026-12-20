module

public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarAlgebra
public import Mathlib.MeasureTheory.Group.Integral

/-! Private Haar-L1 translation bridge. Uses only the existing integrated-form input. -/

@[expose] public section

universe u v

open MeasureTheory

namespace Papers.PedersenFellMooreRanks

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

noncomputable def haarL1LeftTranslate (g : G) (f : HaarL1 G) : HaarL1 G :=
  Lp.compMeasurePreserving (fun x : G ↦ g⁻¹ * x)
    (measurePreserving_mul_left (Measure.haar (G := G)) g⁻¹) f

noncomputable def haarL1CanonicalRepresentative (f : HaarL1 G) : HaarL1Representative G f where
  toFun := f
  ae_eq := Filter.EventuallyEq.rfl
  aestronglyMeasurable := Lp.aestronglyMeasurable f

noncomputable def haarL1LeftTranslateRepresentative (g : G) (f : HaarL1 G) :
    HaarL1Representative G (haarL1LeftTranslate G g f) where
  toFun := fun x ↦ f (g⁻¹ * x)
  ae_eq := (Lp.coeFn_compMeasurePreserving f
    (measurePreserving_mul_left (Measure.haar (G := G)) g⁻¹)).symm
  aestronglyMeasurable := (Lp.aestronglyMeasurable f).comp_measurePreserving
    (measurePreserving_mul_left (Measure.haar (G := G)) g⁻¹)

theorem integratedL1Form_coefficient
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
    (f : HaarL1 G) (hf : HaarL1Representative G f) (ξ η : π.H) :
    inner ℂ η (integratedL1Form G π f ξ) =
      ∫ g, hf.toFun g * inner ℂ η (π.op g ξ) ∂Measure.haar (G := G) :=
  (Classical.choice (blackadar_integrated_l1_form_exists G
    (fullGroupCStarConstruction G).l1 π)).coefficient_formula f hf ξ η

theorem integratedL1Form_leftTranslate
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G) (g : G) (f : HaarL1 G) :
    integratedL1Form G π (haarL1LeftTranslate G g f) =
      π.op g * integratedL1Form G π f := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_left ℂ
  intro η
  change inner ℂ η (integratedL1Form G π (haarL1LeftTranslate G g f) ξ) =
    inner ℂ η (π.op g (integratedL1Form G π f ξ))
  calc
    _ = ∫ x, f (g⁻¹ * x) * inner ℂ η (π.op x ξ) ∂Measure.haar (G := G) :=
      integratedL1Form_coefficient G π _ (haarL1LeftTranslateRepresentative G g f) ξ η
    _ = ∫ x, f x * inner ℂ η (π.op (g * x) ξ) ∂Measure.haar (G := G) := by
      rw [← integral_mul_left_eq_self
        (fun x ↦ f (g⁻¹ * x) * inner ℂ η (π.op x ξ)) g]
      simp only [inv_mul_cancel_left]
    _ = ∫ x, f x * inner ℂ ((π.op g).adjoint η) (π.op x ξ)
        ∂Measure.haar (G := G) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [π.map_mul, mul_apply_eq_comp, (π.op g).adjoint_inner_left]
    _ = inner ℂ ((π.op g).adjoint η) (integratedL1Form G π f ξ) :=
      (integratedL1Form_coefficient G π f (haarL1CanonicalRepresentative G f)
        ξ ((π.op g).adjoint η)).symm
    _ = _ := (π.op g).adjoint_inner_left _ _


end Papers.PedersenFellMooreRanks
