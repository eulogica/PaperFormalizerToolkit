module
public import Papers.PedersenFellMooreRanks.Helpers.HaarConvolutionFormula
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The involution on L¹ of a locally compact group

With m the modular character of a locally compact group, the involution on L¹(G) sends f to
x ↦ m(x) times the conjugate of f(x⁻¹). It is isometric, conjugate linear, reverses convolution
products, and is carried to the adjoint by the integrated form of a unitary representation.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks.HaarConvolution

open MeasureTheory MeasureTheory.Measure Filter Set Topology HaarInversion
open scoped NNReal ENNReal Pointwise InnerProductSpace ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] [μ.Regular]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [BorelSpace G] [IsHaarMeasure μ] [μ.Regular] in
/-- [The conjugate of an integrable function](hyp:hf) [is integrable](goal). -/
lemma integrable_star {f : G → ℂ} (hf : Integrable f μ) : Integrable (fun x ↦ star (f x)) μ :=
  hf.norm.mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun _ ↦ (norm_star _).le)

/-- For [an integrable function f](hyp:hf), [the function x ↦ m(x) conj f(x⁻¹) is
integrable](goal). -/
lemma integrable_involution {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (fun x ↦ (modularCharacter x : ℂ) * star (f x⁻¹)) μ := by
  have h1 : Integrable (fun x ↦ star (f x)) μ := integrable_star hf
  refine (integrable_modularCharacter_smul_inv h1).congr (.of_forall fun x ↦ ?_)
  exact Complex.real_smul

variable (μ) in
/-- The [involution on L¹(G)](goal) sends the class of f to the class of x ↦ m(x) conj f(x⁻¹). -/
noncomputable def involution (f : Lp ℂ 1 μ) : Lp ℂ 1 μ :=
  (integrable_involution (L1.integrable_coeFn f)).toL1 _

/-- For [a representative f' of f](hyp:hf), [the involution of f is x ↦ m(x) conj f'(x⁻¹) almost
everywhere](goal). -/
lemma involution_ae {f : Lp ℂ 1 μ} {f' : G → ℂ} (hf : f =ᵐ[μ] f') :
    involution μ f =ᵐ[μ] fun x ↦ (modularCharacter x : ℂ) * star (f' x⁻¹) := by
  have h1 := (integrable_involution (L1.integrable_coeFn f)).coeFn_toL1
  filter_upwards [h1, (quasiMeasurePreserving_inv μ).ae hf] with x hx hx'
  rw [← hx']
  exact hx

/-- [The involution is involutive](goal). -/
lemma involution_involution (f : Lp ℂ 1 μ) : involution μ (involution μ f) = f := by
  refine Lp.ext ?_
  filter_upwards [involution_ae (involution_ae (ae_eq_refl f))] with x hx
  rw [hx, star_mul', star_star, inv_inv, ← mul_assoc, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one,
    Complex.ofReal_one, one_mul]

/-- [The involution is isometric](goal). -/
lemma norm_involution (f : Lp ℂ 1 μ) : ‖involution μ f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm]
  congr 1
  have h1 : Integrable (fun x ↦ star (f x)) μ :=
    integrable_star (L1.integrable_coeFn f)
  have h2 := lintegral_enorm_modularCharacter_smul_inv h1
  have h3 : ∫⁻ x, ‖star (f x)‖ₑ ∂μ = ∫⁻ x, ‖f x‖ₑ ∂μ :=
    lintegral_congr fun x ↦ by rw [← ofReal_norm, ← ofReal_norm, norm_star]
  rw [← h3, ← h2]
  refine lintegral_congr_ae ?_
  filter_upwards [involution_ae (ae_eq_refl f)] with x hx
  rw [hx]
  exact congrArg _ Complex.real_smul.symm

/-- [The involution is additive](goal). -/
lemma involution_add (f g : Lp ℂ 1 μ) :
    involution μ (f + g) = involution μ f + involution μ g := by
  refine Lp.ext ?_
  filter_upwards [involution_ae (Lp.coeFn_add f g), involution_ae (ae_eq_refl f),
    involution_ae (ae_eq_refl g), Lp.coeFn_add (involution μ f) (involution μ g)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, Pi.add_apply, h2, h3, star_add, mul_add]

/-- [The involution is conjugate linear](goal). -/
lemma involution_smul (c : ℂ) (f : Lp ℂ 1 μ) :
    involution μ (c • f) = star c • involution μ f := by
  refine Lp.ext ?_
  filter_upwards [involution_ae (Lp.coeFn_smul c f), involution_ae (ae_eq_refl f),
    Lp.coeFn_smul (star c) (involution μ f)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul, star_mul']
  ring

/-- [The involution reverses convolution products](goal). -/
theorem involution_convolution (f g : Lp ℂ 1 μ) :
    involution μ (convolution μ f g) =
      convolution μ (involution μ g) (involution μ f) := by
  refine Lp.ext ?_
  filter_upwards [involution_ae (convolution_ae (ae_eq_refl f) (ae_eq_refl g)),
    convolution_ae (involution_ae (ae_eq_refl g)) (involution_ae (ae_eq_refl f))] with x h1 h2
  have h3 := integral_mul_left_eq_self (μ := μ) (fun y ↦ (modularCharacter y : ℂ) * star (g y⁻¹) *
    ((modularCharacter (y⁻¹ * x) : ℂ) * star (f (y⁻¹ * x)⁻¹))) x
  rw [h1, h2, ← h3, Complex.star_def, ← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have h4 : (modularCharacter (x * y) : ℂ) * (modularCharacter ((x * y)⁻¹ * x) : ℂ) =
      (modularCharacter x : ℂ) := by
    rw [← Complex.ofReal_mul, ← NNReal.coe_mul, ← map_mul, mul_inv_cancel_left]
  have h5 : ((x * y)⁻¹ * x)⁻¹ = y := by group
  have h6 : (x * y)⁻¹ = y⁻¹ * x⁻¹ := mul_inv_rev _ _
  change (modularCharacter x : ℂ) * conj (f y * g (y⁻¹ * x⁻¹)) =
    (modularCharacter (x * y) : ℂ) * star (g (x * y)⁻¹) *
      ((modularCharacter ((x * y)⁻¹ * x) : ℂ) * star (f ((x * y)⁻¹ * x)⁻¹))
  rw [← h4, h5, h6, map_mul conj (f y), Complex.star_def]
  ring

/-- For [a strongly continuous representation π by contractions](hyp:hπ) [with
π(y)* = π(y⁻¹)](hyp:hs), [the integrated form carries the involution to the adjoint](goal). -/
theorem IsContractiveRepresentation.integratedForm_involution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : G → H →L[ℂ] H}
    (hπ : IsContractiveRepresentation π) (hs : ∀ y, star (π y) = π y⁻¹) (f : Lp ℂ 1 μ) :
    hπ.integratedForm μ (involution μ f) = star (hπ.integratedForm μ f) := by
  ext ξ
  refine ext_inner_left ℂ fun η ↦ ?_
  have hfi := L1.integrable_coeFn f
  have h1 : Integrable (fun y ↦ star (f y) • π y⁻¹ ξ) μ :=
    integrable_smul_of_bounded (integrable_star hfi) ((hπ.continuous ξ).comp continuous_inv)
      fun y ↦ hπ.norm_le _ ξ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    hπ.integratedForm_apply, hπ.integratedForm_apply,
    ← integral_inner (hπ.integrable_smul (L1.integrable_coeFn _) ξ),
    ← inner_conj_symm, ← integral_inner (hπ.integrable_smul hfi η), ← integral_conj]
  have h2 := integral_modularCharacter_mul_inv_complex (h1.const_inner η)
  calc ∫ y, ⟪η, involution μ f y • π y ξ⟫_ℂ ∂μ
      = ∫ y, (modularCharacter y : ℂ) * ⟪η, star (f y⁻¹) • π y⁻¹⁻¹ ξ⟫_ℂ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [involution_ae (ae_eq_refl f)] with y hy
        rw [hy, inner_smul_right, inner_smul_right, inv_inv, mul_assoc]
    _ = ∫ y, ⟪η, star (f y) • π y⁻¹ ξ⟫_ℂ ∂μ := h2
    _ = _ := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        change ⟪η, star (f y) • π y⁻¹ ξ⟫_ℂ = conj ⟪ξ, f y • π y η⟫_ℂ
        rw [inner_conj_symm, inner_smul_right, inner_smul_left, ← hs y,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        rfl

end Papers.PedersenFellMooreRanks.HaarConvolution
