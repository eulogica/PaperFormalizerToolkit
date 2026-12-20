module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralModels
public import Mathlib.LinearAlgebra.Trace

/-!
# Equivalence parameters of the interior dihedral models

The translation trace is z+z^-1. Equality of these traces forces two circle parameters
to agree up to inversion. Positive angles strictly below pi therefore give inequivalent
irreducibles, as asserted in the manuscript.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
/-- For [a unit-circle parameter z](hyp:z), [the trace of the basic translation in the
two-coordinate dihedral representation is z plus its reciprocal](goal). -/
lemma dihedralModel_trace_translation (z : Circle) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (dihedralModelRepresentation z (DihedralGroup.r 1)) =
      (z : ℂ) + ((z⁻¹ : Circle) : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2))]
  simp [Matrix.trace, Fin.sum_univ_two, dihedralModelRepresentation, dihedralModelAction]

/-- For [a unit-circle parameter z](hyp:z), [the trace of the basic translation in the
dihedral Hilbert-space model is z plus its reciprocal](goal). -/
lemma dihedralHilbertModel_trace_translation (z : Circle) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
      (dihedralHilbertModel z dihedralTranslation).toLinearMap =
      (z : ℂ) + ((z⁻¹ : Circle) : ℂ) := by
  change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
    ((finiteBasisHilbertEquiv (Pi.basisFun ℂ (Fin 2))).conj
      (dihedralModelRepresentation z (DihedralGroup.r 1))) = _
  rw [LinearMap.trace_conj', dihedralModel_trace_translation]

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- For [unit-circle parameters z](hyp:z) and [w](hyp:w), [their sums with their respective
reciprocals are equal exactly when z equals w or the reciprocal of w](goal). -/
lemma circle_sum_inv_eq_iff (z w : Circle) :
    (z : ℂ) + ((z⁻¹ : Circle) : ℂ) = (w : ℂ) + ((w⁻¹ : Circle) : ℂ) ↔
      z = w ∨ z = w⁻¹ := by
  constructor
  · intro h
    change (z : ℂ) + (z : ℂ)⁻¹ = (w : ℂ) + (w : ℂ)⁻¹ at h
    have hp : ((z : ℂ) - (w : ℂ)) * ((z : ℂ) - (w : ℂ)⁻¹) = 0 := by
      calc
        _ = (z : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹ -
            ((w : ℂ) + (w : ℂ)⁻¹)) := by
          field_simp
          ring
        _ = 0 := by rw [h, sub_self, mul_zero]
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (Circle.coe_injective (sub_eq_zero.mp h))
    · exact Or.inr (Circle.coe_injective (sub_eq_zero.mp h))
  · rintro (rfl | rfl)
    · rfl
    · simp only [inv_inv, add_comm]

set_option backward.isDefEq.respectTransparency false in
/-- For [unit-circle parameters z](hyp:z) and [w](hyp:w), suppose [z differs from its
reciprocal](hyp:hz), [w differs from its reciprocal](hyp:hw), and [their irreducible dihedral
representations are unitarily equivalent](hyp:h). Then [z equals w or its reciprocal](goal). -/
theorem dihedralIrreducible_equivalent_parameter
    (z w : Circle) (hz : z ≠ z⁻¹) (hw : w ≠ w⁻¹)
    (h : GroupRepresentationUnitaryEquivalent infiniteDihedralGroup
      (dihedralIrreducibleRepresentation z hz).1 (dihedralIrreducibleRepresentation w hw).1) :
    z = w ∨ z = w⁻¹ := by
  obtain ⟨U, hU⟩ := h
  have he : U.toLinearEquiv.conj
      ((dihedralHilbertModel z dihedralTranslation).toLinearMap) =
        (dihedralHilbertModel w dihedralTranslation).toLinearMap := by
    apply LinearMap.ext
    intro v
    change U ((dihedralIrreducibleRepresentation z hz).1.op dihedralTranslation (U.symm v)) =
      (dihedralIrreducibleRepresentation w hw).1.op dihedralTranslation v
    rw [hU, U.apply_symm_apply]
  have ht := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    LinearMap.trace ℂ _ T) he
  have hc := LinearMap.trace_conj' (dihedralHilbertModel z dihedralTranslation).toLinearMap
    (show EuclideanSpace ℂ (Fin 2) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) from U.toLinearEquiv)
  have ht' := hc.symm.trans ht
  rw [dihedralHilbertModel_trace_translation,
    dihedralHilbertModel_trace_translation] at ht'
  exact (circle_sum_inv_eq_iff z w).mp ht'

/-- For [real angles u](hyp:u) and [v](hyp:v) with [u positive](hyp:hu), [u less than
π](hyp:huπ), [v positive](hyp:hv), and [v less than π](hyp:hvπ), [the corresponding irreducible
dihedral representations are unitarily equivalent exactly when the angles are equal](goal). -/
theorem dihedralInteriorIrreducible_equivalent_iff
    (u v : ℝ) (hu : 0 < u) (huπ : u < Real.pi) (hv : 0 < v) (hvπ : v < Real.pi) :
    GroupRepresentationUnitaryEquivalent infiniteDihedralGroup
      (dihedralInteriorIrreducible u hu huπ).1 (dihedralInteriorIrreducible v hv hvπ).1 ↔
        u = v := by
  constructor
  · intro h
    rcases dihedralIrreducible_equivalent_parameter (Circle.exp u) (Circle.exp v)
        (dihedralAngle_parameter_ne_inv u hu huπ) (dihedralAngle_parameter_ne_inv v hv hvπ) h
      with he | he
    · have ha := congrArg (fun z : Circle ↦ Complex.arg (z : ℂ)) he
      rw [Circle.arg_exp (by linarith) (le_of_lt huπ),
        Circle.arg_exp (by linarith) (le_of_lt hvπ)] at ha
      exact ha
    · have ha := congrArg (fun z : Circle ↦ Complex.arg (z : ℂ)) he
      rw [← Circle.exp_neg, Circle.arg_exp (by linarith) (le_of_lt huπ),
        Circle.arg_exp (by linarith) (by linarith [Real.pi_pos])] at ha
      linarith
  · rintro rfl
    exact groupRepresentationUnitaryEquivalent_refl _ _

end Papers.PedersenFellMooreRanks
