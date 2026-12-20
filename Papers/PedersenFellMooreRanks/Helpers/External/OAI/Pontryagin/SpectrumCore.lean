module
/-
Released under Apache-2.0; see LICENSE in this directory.
Ported from openai/math commit 4eaee87548250b2682affda7d05d947c05554bae.
Original namespaces and mathematical statements are retained.
-/
public import Papers.PedersenFellMooreRanks.Helpers.External.OAI.Pontryagin.Algebra
public import Papers.PedersenFellMooreRanks.Helpers.External.OAI.Pontryagin.FourierTransform
public import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! # Spectrum -/

namespace OAI.Topology.Pontryagin

noncomputable section

open _root_.MeasureTheory

/-!
# The Gelfand spectrum of the convolution algebra `L¹(G)`

For a locally compact Hausdorff abelian group `G` with regular Haar measure `μ`, this file
identifies the characters of the commutative Banach algebra `L1G μ` (convolution on `L¹`)
with the points of the Pontryagin dual, via the Fourier transform.

## Main definitions

* `L1G.fourier μ F`: the Fourier transform of an `L¹` class, a function on the dual group;
* `L1G.fourierC0 μ F`: the same, bundled in `C₀(PontryaginDual G, ℂ)` (continuity plus the
 Riemann–Lebesgue lemma);
* `L1G.fourierHom μ: L1G μ →⋆ₙₐ[ℂ] C₀(PontryaginDual G, ℂ)`: the Fourier transform as a
 homomorphism of non-unital star algebras;
* `L1G.translate μ a F`: left translation on `L1G μ`;
* `pairCLM μ h`: testing an `L¹` class against a continuous compactly supported function,
 as a continuous linear functional.

## Main results

* `L1G.fourier_mul`, `L1G.fourier_star`, `L1G.norm_fourier_apply_le`,
 `L1G.norm_fourierC0_le`: the algebraic and metric properties of the transform, obtained
 from the `C_c` identities of `Pontryagin.FourierTransform` by density;
* `toLpCc_mconv_eq_integral`: the Bochner-integral form of convolution,
 `class (f ⋆ g) = ∫ a, f a • Lₐ (class g) ∂μ`;
* `fourierTransform_separates`: distinct characters are separated by the Fourier transforms
 of `C_c` functions;
* `exists_fourierTransform_eq_one`: the Fourier transform does not vanish identically at any
 character (a normalized bump times the character transforms to `1`);
* `L1G.characterSpace_exists_char`: **every character of `L¹(G)` is given by a unique
 point of the Pontryagin dual**, `φ F = 𝓕F(χ)` — the translation-ratio argument.
-/

open Filter Function Set _root_.Topology WeakDual WeakDual.CharacterSpace _root_.PontryaginDual
open OAI.Topology.Pontryagin.Translation.MeasureTheory
open scoped ComplexConjugate ENNReal ZeroAtInfty

-- The sections below deliberately use one coarse hypothesis block (locally compact Hausdorff
-- abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

-- `show` is used pervasively to cross the definitional equality between the type synonym
-- `L1G μ` and `Lp ℂ 1 μ`, and to beta-reduce integrands.

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-! ### The Fourier transform on `L¹` classes -/

section FourierLp

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- If a complex-valued function [is continuous](hyp:hfc) and [has compact support](hyp:hfs),
[the Fourier transform of its integrable equivalence class equals the Fourier transform of
the original function](goal). -/
theorem Spectrum.MeasureTheory.fourierTransform_coeFn_toLpCc (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    FourierTransform.PontryaginDual.fourierTransform μ ⇑(Pontryagin.Algebra.MeasureTheory.toLpCc μ f hfc hfs) = FourierTransform.PontryaginDual.fourierTransform μ f :=
  FourierTransform.PontryaginDual.fourierTransform_congr_ae (Pontryagin.Algebra.MeasureTheory.coeFn_toLpCc μ f hfc hfs)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure] [μ.Regular] in
/-- At any fixed character, [the absolute difference between the Fourier transforms of two
integrable equivalence classes is at most the integral norm of their difference](goal). -/
theorem Spectrum.MeasureTheory.norm_fourierTransform_coeFn_sub_le (F K : Lp ℂ 1 μ) (χ : PontryaginDual G) :
    ‖FourierTransform.PontryaginDual.fourierTransform μ ⇑F χ - FourierTransform.PontryaginDual.fourierTransform μ ⇑K χ‖ ≤ ‖F - K‖ :=
  (FourierTransform.PontryaginDual.norm_fourierTransform_sub_le μ (L1.integrable_coeFn F) (L1.integrable_coeFn K) χ).trans
    (le_of_eq (Pontryagin.Algebra.MeasureTheory.norm_sub_eq_integral μ F K).symm)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure] [μ.Regular] in
/-- At any fixed character, [the Fourier transform depends continuously on the integrable
equivalence class in the integral norm](goal). -/
theorem Spectrum.MeasureTheory.continuous_fourierTransform_coeFn (χ : PontryaginDual G) :
    Continuous fun F : Lp ℂ 1 μ => FourierTransform.PontryaginDual.fourierTransform μ ⇑F χ :=
  (LipschitzWith.of_dist_le_mul fun F K => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact Spectrum.MeasureTheory.norm_fourierTransform_coeFn_sub_le μ F K χ).continuous

/-- For [a measure on the group](hyp:μ) and [an integrable equivalence class](hyp:F),
the [Fourier transform](goal) assigns to each character the integral of a representative
times the complex conjugate of that character. -/
def Algebra.MeasureTheory.L1G.fourier (F : Pontryagin.Algebra.MeasureTheory.L1G μ) : PontryaginDual G → ℂ :=
  FourierTransform.PontryaginDual.fourierTransform μ ⇑(Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [The Fourier transform of an integrable equivalence class at a character equals the
integral of its representative times the complex conjugate of that character](goal). -/
theorem Algebra.MeasureTheory.L1G.fourier_def (F : Pontryagin.Algebra.MeasureTheory.L1G μ) (χ : PontryaginDual G) :
    Pontryagin.Algebra.MeasureTheory.L1G.fourier μ F χ = ∫ x, (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F : Lp ℂ 1 μ) x * conj (χ x : ℂ) ∂μ := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- If a complex-valued function [is continuous](hyp:hfc) and [has compact support](hyp:hfs),
[its equivalence class in the convolution algebra has the same Fourier transform as the
original function](goal). -/
theorem Algebra.MeasureTheory.L1G.fourier_ofLp_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Pontryagin.Algebra.MeasureTheory.L1G.fourier μ (Pontryagin.Algebra.MeasureTheory.L1G.ofLp μ (Pontryagin.Algebra.MeasureTheory.toLpCc μ f hfc hfs)) = FourierTransform.PontryaginDual.fourierTransform μ f :=
  Spectrum.MeasureTheory.fourierTransform_coeFn_toLpCc μ f hfc hfs

/-- At every character, [the absolute value of the Fourier transform of an integrable
equivalence class is at most its integral norm](goal). -/
theorem Algebra.MeasureTheory.L1G.norm_fourier_apply_le (F : Pontryagin.Algebra.MeasureTheory.L1G μ) (χ : PontryaginDual G) :
    ‖Pontryagin.Algebra.MeasureTheory.L1G.fourier μ F χ‖ ≤ ‖F‖ :=
  (FourierTransform.PontryaginDual.norm_fourierTransform_le μ _ χ).trans
    (le_of_eq ((L1.norm_eq_integral_norm (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F)).symm.trans (Pontryagin.Algebra.MeasureTheory.L1G.norm_toLp μ F)))

/-- At every character, [the Fourier transform of the sum of two integrable equivalence
classes equals the sum of their Fourier transforms](goal). -/
theorem Algebra.MeasureTheory.L1G.fourier_add (F K : Pontryagin.Algebra.MeasureTheory.L1G μ) (χ : PontryaginDual G) :
    Pontryagin.Algebra.MeasureTheory.L1G.fourier μ (F + K) χ = Pontryagin.Algebra.MeasureTheory.L1G.fourier μ F χ + Pontryagin.Algebra.MeasureTheory.L1G.fourier μ K χ := by
  show FourierTransform.PontryaginDual.fourierTransform μ ⇑(Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F + Pontryagin.Algebra.MeasureTheory.L1G.toLp μ K) χ = _
  rw [FourierTransform.PontryaginDual.fourierTransform_congr_ae (Lp.coeFn_add (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F) (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ K)),
    FourierTransform.PontryaginDual.fourierTransform_add μ (L1.integrable_coeFn _) (L1.integrable_coeFn _)]
  rfl

/-- At every character, [multiplying an integrable equivalence class by a complex scalar
multiplies its Fourier transform by the same scalar](goal). -/
theorem Algebra.MeasureTheory.L1G.fourier_smul (c : ℂ) (F : Pontryagin.Algebra.MeasureTheory.L1G μ) (χ : PontryaginDual G) :
    Pontryagin.Algebra.MeasureTheory.L1G.fourier μ (c • F) χ = c * Pontryagin.Algebra.MeasureTheory.L1G.fourier μ F χ := by
  show FourierTransform.PontryaginDual.fourierTransform μ ⇑(c • Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F) χ = _
  rw [FourierTransform.PontryaginDual.fourierTransform_congr_ae (Lp.coeFn_smul c (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F)), FourierTransform.PontryaginDual.fourierTransform_smul μ c]
  rfl

/-- At every character, [the Fourier transform of the zero integrable equivalence class
is zero](goal). -/
theorem Algebra.MeasureTheory.L1G.fourier_zero (χ : PontryaginDual G) : Pontryagin.Algebra.MeasureTheory.L1G.fourier μ (0 : Pontryagin.Algebra.MeasureTheory.L1G μ) χ = 0 := by
  show FourierTransform.PontryaginDual.fourierTransform μ ⇑(0 : Lp ℂ 1 μ) χ = 0
  rw [FourierTransform.PontryaginDual.fourierTransform_congr_ae (Lp.coeFn_zero ℂ 1 μ), FourierTransform.PontryaginDual.fourierTransform_apply]
  simp

/-- At every character, [the Fourier transform of the convolution of two integrable
equivalence classes equals the product of their Fourier transforms](goal). -/
theorem Algebra.MeasureTheory.L1G.fourier_mul (F K : Pontryagin.Algebra.MeasureTheory.L1G μ) (χ : PontryaginDual G) :
    Pontryagin.Algebra.MeasureTheory.L1G.fourier μ (F * K) χ = Pontryagin.Algebra.MeasureTheory.L1G.fourier μ F χ * Pontryagin.Algebra.MeasureTheory.L1G.fourier μ K χ := by
  have key : ∀ Fp Kp : Lp ℂ 1 μ,
      FourierTransform.PontryaginDual.fourierTransform μ ⇑(Pontryagin.Algebra.MeasureTheory.mulCLM μ Fp Kp) χ
        = FourierTransform.PontryaginDual.fourierTransform μ ⇑Fp χ * FourierTransform.PontryaginDual.fourierTransform μ ⇑Kp χ := by
    have step1 : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
        (Fp : Lp ℂ 1 μ),
        FourierTransform.PontryaginDual.fourierTransform μ ⇑(Pontryagin.Algebra.MeasureTheory.mulCLM μ Fp (Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs)) χ
          = FourierTransform.PontryaginDual.fourierTransform μ ⇑Fp χ * FourierTransform.PontryaginDual.fourierTransform μ ⇑(Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs) χ := by
      intro g hgc hgs
      refine Pontryagin.Algebra.MeasureTheory.funext_of_dense μ
        (fun Fp => FourierTransform.PontryaginDual.fourierTransform μ ⇑(Pontryagin.Algebra.MeasureTheory.mulCLM μ Fp (Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs)) χ)
        (fun Fp => FourierTransform.PontryaginDual.fourierTransform μ ⇑Fp χ * FourierTransform.PontryaginDual.fourierTransform μ ⇑(Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs) χ)
        ((Spectrum.MeasureTheory.continuous_fourierTransform_coeFn μ χ).comp
          ((Pontryagin.Algebra.MeasureTheory.mulCLM μ).flip (Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs)).continuous)
        ((Spectrum.MeasureTheory.continuous_fourierTransform_coeFn μ χ).mul continuous_const) ?_
      intro f hfc hfs
      rw [Pontryagin.Algebra.MeasureTheory.mulCLM_toLpCc μ f g hfc hfs hgc hgs,
        Spectrum.MeasureTheory.fourierTransform_coeFn_toLpCc μ (Convolution.MeasureTheory.mconv μ f g) _ _,
        Spectrum.MeasureTheory.fourierTransform_coeFn_toLpCc μ f hfc hfs,
        Spectrum.MeasureTheory.fourierTransform_coeFn_toLpCc μ g hgc hgs,
        FourierTransform.PontryaginDual.fourierTransform_mconv μ hfc hfs hgc hgs χ]
    intro Fp Kp
    refine Pontryagin.Algebra.MeasureTheory.funext_of_dense μ
      (fun Kp => FourierTransform.PontryaginDual.fourierTransform μ ⇑(Pontryagin.Algebra.MeasureTheory.mulCLM μ Fp Kp) χ)
      (fun Kp => FourierTransform.PontryaginDual.fourierTransform μ ⇑Fp χ * FourierTransform.PontryaginDual.fourierTransform μ ⇑Kp χ)
      ((Spectrum.MeasureTheory.continuous_fourierTransform_coeFn μ χ).comp (Pontryagin.Algebra.MeasureTheory.mulCLM μ Fp).continuous)
      (continuous_const.mul (Spectrum.MeasureTheory.continuous_fourierTransform_coeFn μ χ)) ?_ Kp
    intro g hgc hgs
    exact step1 g hgc hgs Fp
  exact key (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F) (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ K)

/-- At every character, [the Fourier transform of the involution of an integrable equivalence
class equals the complex conjugate of its Fourier transform](goal). -/
theorem Algebra.MeasureTheory.L1G.fourier_star (F : Pontryagin.Algebra.MeasureTheory.L1G μ) (χ : PontryaginDual G) :
    Pontryagin.Algebra.MeasureTheory.L1G.fourier μ (star F) χ = conj (Pontryagin.Algebra.MeasureTheory.L1G.fourier μ F χ) := by
  show FourierTransform.PontryaginDual.fourierTransform μ ⇑(Pontryagin.Algebra.MeasureTheory.L1star μ (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F)) χ = _
  rw [FourierTransform.PontryaginDual.fourierTransform_congr_ae (Pontryagin.Algebra.MeasureTheory.coeFn_L1star μ (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F)),
    FourierTransform.PontryaginDual.fourierTransform_mstar μ ⇑(Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F) χ]
  rfl

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
/-- [The Fourier transform of an integrable equivalence class is a continuous function
of the character](goal). -/
theorem Algebra.MeasureTheory.L1G.fourier_continuous (F : Pontryagin.Algebra.MeasureTheory.L1G μ) : Continuous (Pontryagin.Algebra.MeasureTheory.L1G.fourier μ F) :=
  FourierTransform.PontryaginDual.continuous_fourierTransform μ (L1.integrable_coeFn (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F))

omit [T2Space G] in
/-- [The Fourier transform of an integrable equivalence class tends to zero as the character
leaves every compact subset of the dual group](goal). -/
theorem Algebra.MeasureTheory.L1G.fourier_zeroAtInfty (F : Pontryagin.Algebra.MeasureTheory.L1G μ) :
    Tendsto (Pontryagin.Algebra.MeasureTheory.L1G.fourier μ F) (cocompact (PontryaginDual G)) (nhds 0) :=
  FourierTransform.PontryaginDual.tendsto_fourierTransform_cocompact μ (L1.integrable_coeFn (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F))

/-- For [a Haar measure on the group](hyp:μ) and [an integrable equivalence class](hyp:F),
the [Fourier transform viewed as a continuous function vanishing at infinity](goal) is its
usual Fourier transform on the dual group. -/
def Algebra.MeasureTheory.L1G.fourierC0 (F : Pontryagin.Algebra.MeasureTheory.L1G μ) : C₀(PontryaginDual G, ℂ) where
  toFun := Pontryagin.Algebra.MeasureTheory.L1G.fourier μ F
  continuous_toFun := Pontryagin.Algebra.MeasureTheory.L1G.fourier_continuous μ F
  zero_at_infty' := Pontryagin.Algebra.MeasureTheory.L1G.fourier_zeroAtInfty μ F

/-- [The underlying function of the Fourier transform viewed as a continuous function
vanishing at infinity equals the ordinary Fourier transform](goal). -/
@[simp]
theorem Algebra.MeasureTheory.L1G.coe_fourierC0 (F : Pontryagin.Algebra.MeasureTheory.L1G μ) : ⇑(Pontryagin.Algebra.MeasureTheory.L1G.fourierC0 μ F) = Pontryagin.Algebra.MeasureTheory.L1G.fourier μ F := rfl

/-- [The supremum norm of the Fourier transform of an integrable equivalence class is
at most the integral norm of that class](goal). -/
theorem Algebra.MeasureTheory.L1G.norm_fourierC0_le (F : Pontryagin.Algebra.MeasureTheory.L1G μ) : ‖Pontryagin.Algebra.MeasureTheory.L1G.fourierC0 μ F‖ ≤ ‖F‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr
    fun χ => Pontryagin.Algebra.MeasureTheory.L1G.norm_fourier_apply_le μ F χ

/-- For [a Haar measure on the group](hyp:μ), the [Fourier transform homomorphism](goal)
maps integrable equivalence classes to continuous functions vanishing at infinity on the
dual group, preserving addition, complex scaling, convolution products and involution. -/
def Algebra.MeasureTheory.L1G.fourierHom : Pontryagin.Algebra.MeasureTheory.L1G μ →⋆ₙₐ[ℂ] C₀(PontryaginDual G, ℂ) where
  toFun := Pontryagin.Algebra.MeasureTheory.L1G.fourierC0 μ
  map_smul' c F := by
    ext χ
    rw [ZeroAtInftyContinuousMap.smul_apply]
    exact Pontryagin.Algebra.MeasureTheory.L1G.fourier_smul μ c F χ
  map_zero' := by
    ext χ
    rw [ZeroAtInftyContinuousMap.zero_apply]
    exact Pontryagin.Algebra.MeasureTheory.L1G.fourier_zero μ χ
  map_add' F K := by
    ext χ
    rw [ZeroAtInftyContinuousMap.add_apply]
    exact Pontryagin.Algebra.MeasureTheory.L1G.fourier_add μ F K χ
  map_mul' F K := by
    ext χ
    rw [ZeroAtInftyContinuousMap.mul_apply]
    exact Pontryagin.Algebra.MeasureTheory.L1G.fourier_mul μ F K χ
  map_star' F := by
    ext χ
    rw [ZeroAtInftyContinuousMap.star_apply]
    exact Pontryagin.Algebra.MeasureTheory.L1G.fourier_star μ F χ

/-- [Applying the Fourier transform homomorphism to an integrable equivalence class gives
its Fourier transform viewed as a continuous function vanishing at infinity](goal). -/
@[simp]
theorem Algebra.MeasureTheory.L1G.fourierHom_apply (F : Pontryagin.Algebra.MeasureTheory.L1G μ) : Pontryagin.Algebra.MeasureTheory.L1G.fourierHom μ F = Pontryagin.Algebra.MeasureTheory.L1G.fourierC0 μ F := rfl

end FourierLp

/-! ### Translation on `L1G` -/

section TranslateL1

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- If a complex-valued function [is continuous](hyp:hfc) and [has compact support](hyp:hfs),
[left translation of its integrable equivalence class equals the equivalence class of its
left-translated representative](goal). -/
theorem Spectrum.MeasureTheory.translateLp_toLpCc (a : G) (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    Translation.MeasureTheory.translateLp μ 1 a (Pontryagin.Algebra.MeasureTheory.toLpCc μ f hfc hfs)
      = Pontryagin.Algebra.MeasureTheory.toLpCc μ (mtranslate a f) ((Translation.Continuous.mtranslate hfc) a) ((Translation.HasCompactSupport.mtranslate hfs) a) := by
  refine Lp.ext ?_
  have h2 : mtranslate a ⇑(Pontryagin.Algebra.MeasureTheory.toLpCc μ f hfc hfs) =ᵐ[μ] mtranslate a f :=
    (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
      (Pontryagin.Algebra.MeasureTheory.coeFn_toLpCc μ f hfc hfs)
  exact ((Translation.MeasureTheory.coeFn_translateLp μ 1 a _).trans h2).trans (Pontryagin.Algebra.MeasureTheory.coeFn_toLpCc μ _ _ _).symm

/-- [Left translation of the convolution of two integrable equivalence classes equals the
convolution of the left-translated first class with the second class](goal). -/
theorem Spectrum.MeasureTheory.translateLp_mulCLM (a : G) (F K : Lp ℂ 1 μ) :
    Translation.MeasureTheory.translateLp μ 1 a (Pontryagin.Algebra.MeasureTheory.mulCLM μ F K) = Pontryagin.Algebra.MeasureTheory.mulCLM μ (Translation.MeasureTheory.translateLp μ 1 a F) K := by
  have step1 : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (F : Lp ℂ 1 μ),
      Translation.MeasureTheory.translateLp μ 1 a (Pontryagin.Algebra.MeasureTheory.mulCLM μ F (Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs))
        = Pontryagin.Algebra.MeasureTheory.mulCLM μ (Translation.MeasureTheory.translateLp μ 1 a F) (Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs) := by
    intro g hgc hgs
    refine Pontryagin.Algebra.MeasureTheory.funext_of_dense μ
      (fun F => Translation.MeasureTheory.translateLp μ 1 a (Pontryagin.Algebra.MeasureTheory.mulCLM μ F (Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs)))
      (fun F => Pontryagin.Algebra.MeasureTheory.mulCLM μ (Translation.MeasureTheory.translateLp μ 1 a F) (Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs))
      ((Translation.MeasureTheory.translateLp μ 1 a).continuous.comp
        ((Pontryagin.Algebra.MeasureTheory.mulCLM μ).flip (Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs)).continuous)
      (((Pontryagin.Algebra.MeasureTheory.mulCLM μ).flip (Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs)).continuous.comp
        (Translation.MeasureTheory.translateLp μ 1 a).continuous) ?_
    intro f hfc hfs
    rw [Pontryagin.Algebra.MeasureTheory.mulCLM_toLpCc μ f g hfc hfs hgc hgs,
      Spectrum.MeasureTheory.translateLp_toLpCc μ a (Convolution.MeasureTheory.mconv μ f g) _ _, Spectrum.MeasureTheory.translateLp_toLpCc μ a f hfc hfs,
      Pontryagin.Algebra.MeasureTheory.mulCLM_toLpCc μ (mtranslate a f) g _ _ hgc hgs]
    exact Pontryagin.Algebra.MeasureTheory.toLpCc_congr μ _ _ _ _ (Convolution.MeasureTheory.mtranslate_mconv μ a f g)
  refine Pontryagin.Algebra.MeasureTheory.funext_of_dense μ
    (fun K => Translation.MeasureTheory.translateLp μ 1 a (Pontryagin.Algebra.MeasureTheory.mulCLM μ F K))
    (fun K => Pontryagin.Algebra.MeasureTheory.mulCLM μ (Translation.MeasureTheory.translateLp μ 1 a F) K)
    ((Translation.MeasureTheory.translateLp μ 1 a).continuous.comp (Pontryagin.Algebra.MeasureTheory.mulCLM μ F).continuous)
    ((Pontryagin.Algebra.MeasureTheory.mulCLM μ (Translation.MeasureTheory.translateLp μ 1 a F)).continuous) ?_ K
  intro g hgc hgs
  exact step1 g hgc hgs F

/-- For [a Haar measure on the group](hyp:μ), [a group element specifying the shift](hyp:a)
and [an integrable equivalence class](hyp:F), the [left-translated class](goal) is obtained
by evaluating a representative at the inverse of the shift times its argument. -/
def Algebra.MeasureTheory.L1G.translate (a : G) (F : Pontryagin.Algebra.MeasureTheory.L1G μ) : Pontryagin.Algebra.MeasureTheory.L1G μ :=
  Pontryagin.Algebra.MeasureTheory.L1G.ofLp μ (Translation.MeasureTheory.translateLp μ 1 a (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F))

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- [The integrable equivalence class underlying a left translation in the convolution
algebra is the left translation of the underlying integrable equivalence class](goal). -/
@[simp]
theorem Algebra.MeasureTheory.L1G.toLp_translate (a : G) (F : Pontryagin.Algebra.MeasureTheory.L1G μ) :
    Pontryagin.Algebra.MeasureTheory.L1G.toLp μ (Pontryagin.Algebra.MeasureTheory.L1G.translate μ a F) = Translation.MeasureTheory.translateLp μ 1 a (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F) := rfl

/-- [Left translation preserves the integral norm of an element of the convolution
algebra](goal). -/
@[simp]
theorem Algebra.MeasureTheory.L1G.norm_translate (a : G) (F : Pontryagin.Algebra.MeasureTheory.L1G μ) : ‖Pontryagin.Algebra.MeasureTheory.L1G.translate μ a F‖ = ‖F‖ :=
  Translation.MeasureTheory.norm_translateLp μ 1 a (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F)

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- [Left translation by the identity element leaves every integrable equivalence class
unchanged](goal). -/
@[simp]
theorem Algebra.MeasureTheory.L1G.translate_one (F : Pontryagin.Algebra.MeasureTheory.L1G μ) : Pontryagin.Algebra.MeasureTheory.L1G.translate μ 1 F = F :=
  congrArg (Pontryagin.Algebra.MeasureTheory.L1G.ofLp μ) (Translation.MeasureTheory.translateLp_one μ 1 (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F))

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- [Left translation first by one group element and then by another equals left translation
by their product, with the second shift as the first factor](goal). -/
theorem Algebra.MeasureTheory.L1G.translate_translate (a b : G) (F : Pontryagin.Algebra.MeasureTheory.L1G μ) :
    Pontryagin.Algebra.MeasureTheory.L1G.translate μ a (Pontryagin.Algebra.MeasureTheory.L1G.translate μ b F) = Pontryagin.Algebra.MeasureTheory.L1G.translate μ (a * b) F :=
  (congrArg (Pontryagin.Algebra.MeasureTheory.L1G.ofLp μ) (Translation.MeasureTheory.translateLp_mul μ 1 a b (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F))).symm

/-- For a fixed integrable equivalence class, [its left translation depends continuously
on the group element specifying the shift, in the integral norm](goal). -/
theorem Algebra.MeasureTheory.L1G.continuous_translate (F : Pontryagin.Algebra.MeasureTheory.L1G μ) : Continuous fun a : G => Pontryagin.Algebra.MeasureTheory.L1G.translate μ a F :=
  Translation.MeasureTheory.continuous_translateLp μ 1 ENNReal.one_ne_top (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F)

/-- [Left translation of a product in the convolution algebra equals the product of the
left-translated first factor with the unchanged second factor](goal). -/
theorem Algebra.MeasureTheory.L1G.translate_mul (a : G) (F K : Pontryagin.Algebra.MeasureTheory.L1G μ) :
    Pontryagin.Algebra.MeasureTheory.L1G.translate μ a (F * K) = Pontryagin.Algebra.MeasureTheory.L1G.translate μ a F * K :=
  congrArg (Pontryagin.Algebra.MeasureTheory.L1G.ofLp μ) (Spectrum.MeasureTheory.translateLp_mulCLM μ a (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ F) (Pontryagin.Algebra.MeasureTheory.L1G.toLp μ K))

end TranslateL1

end
end OAI.Topology.Pontryagin
