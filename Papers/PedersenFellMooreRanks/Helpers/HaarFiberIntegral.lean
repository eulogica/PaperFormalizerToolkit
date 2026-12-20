module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun

/-!
# Product L1 fiber integrals and tensor sections

The maps use actual L1 classes, with all changes of representatives proved almost everywhere.
Measure-preserving measurable coordinates transport them to a group or other measured space.
The coefficient formulas are scalar Fubini identities; no convolution formula is assumed.
-/

@[expose] public section

noncomputable section
namespace Papers.PedersenFellMooreRanks
open MeasureTheory Measure Filter
open scoped Topology ENNReal
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]

/-- If [two complex-valued functions agree almost everywhere for the product measure](hyp:h),
[for almost every second coordinate they agree at almost every first coordinate](goal). -/
lemma ae_swap_fiber {f g : A × B → ℂ} (h : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, f (a, b) = g (a, b) :=
  ae_ae_of_ae_prod ((measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae_eq h)

/-- For [a measure on the first space](hyp:μ) and [a measure on the second space](hyp:ν),
the [linear fiber integration map](goal) sends an integrable complex-valued function on the
product to the function obtained by integrating over the first coordinate, with functions
identified when they agree almost everywhere. -/
noncomputable def productL1FiberIntegral : Lp ℂ 1 (μ.prod ν) →ₗ[ℂ] Lp ℂ 1 ν where
  toFun f := (L1.integrable_coeFn f).integral_prod_right.toL1
    (fun b ↦ ∫ a, f (a, b) ∂μ)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [Integrable.coeFn_toL1 (L1.integrable_coeFn (f+g)).integral_prod_right,
      Integrable.coeFn_toL1 (L1.integrable_coeFn f).integral_prod_right,
      Integrable.coeFn_toL1 (L1.integrable_coeFn g).integral_prod_right,
      Lp.coeFn_add
        ((L1.integrable_coeFn f).integral_prod_right.toL1 (fun b ↦ ∫ a, f (a, b) ∂μ))
        ((L1.integrable_coeFn g).integral_prod_right.toL1 (fun b ↦ ∫ a, g (a, b) ∂μ)),
      ae_swap_fiber μ ν (Lp.coeFn_add f g),
      (L1.integrable_coeFn f).prod_left_ae, (L1.integrable_coeFn g).prod_left_ae]
      with b hfg hf hg hadd hae hfi hgi
    simp only [Pi.add_apply] at hadd
    rw [hfg, hadd, hf, hg]
    exact (integral_congr_ae hae).trans (integral_add hfi hgi)
  map_smul' c f := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [Integrable.coeFn_toL1 (L1.integrable_coeFn (c • f)).integral_prod_right,
      Integrable.coeFn_toL1 (L1.integrable_coeFn f).integral_prod_right,
      Lp.coeFn_smul c ((L1.integrable_coeFn f).integral_prod_right.toL1
        (fun b ↦ ∫ a, f (a, b) ∂μ)), ae_swap_fiber μ ν (Lp.coeFn_smul c f)]
      with b hcf hf hsmul hae
    simp only [Pi.smul_apply] at hsmul
    rw [hcf, hsmul, hf]
    exact (integral_congr_ae hae).trans (integral_smul c _)

/-- For [an integrable complex-valued function on the product](hyp:f),
[its fiber integration map agrees almost everywhere with integration over the first
coordinate](goal). -/
lemma productL1FiberIntegral_ae (f : Lp ℂ 1 (μ.prod ν)) :
    productL1FiberIntegral μ ν f =ᵐ[ν] (fun b ↦ ∫ a, f (a, b) ∂μ) :=
  Integrable.coeFn_toL1 ((L1.integrable_coeFn f).integral_prod_right)

/-- For [a first-coordinate measure](hyp:μ), [a second-coordinate measure](hyp:ν), and
[an integrable complex-valued function on the first space](hyp:ψ), the
[linear tensor map](goal) sends an integrable function on the second space to the product
of the two functions on the product space, modulo almost-everywhere equality. -/
noncomputable def productL1Tensor (ψ : Lp ℂ 1 μ) : Lp ℂ 1 ν →ₗ[ℂ] Lp ℂ 1 (μ.prod ν) where
  toFun f := ((L1.integrable_coeFn ψ).mul_prod (L1.integrable_coeFn f)).toL1
    (fun x ↦ ψ x.1 * f x.2)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [Integrable.coeFn_toL1
      ((L1.integrable_coeFn ψ).mul_prod (L1.integrable_coeFn (f+g))),
      Integrable.coeFn_toL1 ((L1.integrable_coeFn ψ).mul_prod (L1.integrable_coeFn f)),
      Integrable.coeFn_toL1 ((L1.integrable_coeFn ψ).mul_prod (L1.integrable_coeFn g)),
      Lp.coeFn_add
        (((L1.integrable_coeFn ψ).mul_prod (L1.integrable_coeFn f)).toL1 _)
        (((L1.integrable_coeFn ψ).mul_prod (L1.integrable_coeFn g)).toL1 _),
      (quasiMeasurePreserving_snd (μ := μ)).ae_eq (Lp.coeFn_add f g)]
      with x hfg hf hg hadd hae
    simp only [Function.comp_def, Pi.add_apply] at hadd hae
    rw [hfg, hadd, hf, hg, hae, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [Integrable.coeFn_toL1
      ((L1.integrable_coeFn ψ).mul_prod (L1.integrable_coeFn (c • f))),
      Integrable.coeFn_toL1 ((L1.integrable_coeFn ψ).mul_prod (L1.integrable_coeFn f)),
      Lp.coeFn_smul c (((L1.integrable_coeFn ψ).mul_prod (L1.integrable_coeFn f)).toL1 _),
      (quasiMeasurePreserving_snd (μ := μ)).ae_eq (Lp.coeFn_smul c f)]
      with x hcf hf hsmul hae
    simp only [Function.comp_def, Pi.smul_apply] at hsmul hae
    rw [hcf, hsmul, hf, hae]
    change ψ x.1 * (c * f x.2) = c * (ψ x.1 * f x.2)
    ring

omit [SFinite μ] [SFinite ν] in
/-- For [an integrable function on the first space](hyp:ψ) and
[an integrable function on the second space](hyp:f), [their tensor agrees almost everywhere
with the product of their values at the respective coordinates](goal). -/
lemma productL1Tensor_ae (ψ : Lp ℂ 1 μ) (f : Lp ℂ 1 ν) :
    productL1Tensor μ ν ψ f =ᵐ[μ.prod ν] (fun x ↦ ψ x.1 * f x.2) :=
  Integrable.coeFn_toL1 ((L1.integrable_coeFn ψ).mul_prod (L1.integrable_coeFn f))

/-- For [an integrable first-coordinate function](hyp:ψ) [whose integral is one](hyp:hψ)
and [an integrable second-coordinate function](hyp:f), [integrating their tensor over the
first coordinate recovers the second function as an integrable function class](goal). -/
lemma productL1FiberIntegral_tensor (ψ : Lp ℂ 1 μ) (hψ : ∫ a, ψ a ∂μ = 1)
    (f : Lp ℂ 1 ν) : productL1FiberIntegral μ ν (productL1Tensor μ ν ψ f) = f := by
  apply Lp.ext
  filter_upwards [productL1FiberIntegral_ae μ ν (productL1Tensor μ ν ψ f),
    ae_swap_fiber μ ν (productL1Tensor_ae μ ν ψ f)] with b hb hae
  rw [hb]
  exact (integral_congr_ae hae).trans (by rw [integral_mul_const, hψ, one_mul])

/-- For [an integrable function on the product](hyp:f) and
[a complex-valued weight on the second space](hyp:χ) that is
[measurable up to a null set](hyp:hχ), with [a real bound](hyp:C)
[on its absolute value everywhere](hyp:hC), [integrating the fiber integral times the weight
equals integrating the original function times that weight over the product](goal). -/
lemma productL1FiberIntegral_coefficient (f : Lp ℂ 1 (μ.prod ν))
    (χ : B → ℂ) (hχ : AEStronglyMeasurable χ ν) (C : ℝ) (hC : ∀ b, ‖χ b‖ ≤ C) :
    (∫ b, productL1FiberIntegral μ ν f b * χ b ∂ν) =
      ∫ x, f x * χ x.2 ∂μ.prod ν := by
  have hi : Integrable (fun x : A × B ↦ f x * χ x.2) (μ.prod ν) :=
    (L1.integrable_coeFn f).mul_bdd hχ.comp_snd (Eventually.of_forall (fun x ↦ hC x.2))
  calc
    _ = ∫ b, (∫ a, f (a, b) ∂μ) * χ b ∂ν := by
      apply integral_congr_ae
      filter_upwards [productL1FiberIntegral_ae μ ν f] with b hb
      rw [hb]
    _ = ∫ b, ∫ a, f (a, b) * χ b ∂μ ∂ν := by
      congr 1
      funext b
      exact (integral_mul_const _ _).symm
    _ = _ := (integral_prod_symm _ hi).symm

/-- Given [a measure on the source](hyp:μ), [a measure on the target](hyp:ν), and
[a measurable bijection with measurable inverse](hyp:e) that
[preserves these measures](hyp:he), the [linear, norm-preserving equivalence of integrable
function classes](goal) pulls functions back along the bijection; its inverse pulls them
back along the inverse bijection. -/
noncomputable def measuredL1Equiv (e : A ≃ᵐ B) (he : MeasurePreserving e μ ν) :
    Lp ℂ 1 ν ≃ₗᵢ[ℂ] Lp ℂ 1 μ where
  toFun := Lp.compMeasurePreserving e he
  invFun := Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e he)
  left_inv f := by
    rw [← Lp.compMeasurePreserving_comp_apply]
    simpa only [MeasurableEquiv.self_comp_symm] using
      (Lp.compMeasurePreserving_id_apply (μb := ν) f)
  right_inv f := by
    rw [← Lp.compMeasurePreserving_comp_apply]
    simpa only [MeasurableEquiv.symm_comp_self] using
      (Lp.compMeasurePreserving_id_apply (μb := μ) f)
  map_add' := map_add (Lp.compMeasurePreservingₗ ℂ e he)
  map_smul' := map_smul (Lp.compMeasurePreservingₗ ℂ e he)
  norm_map' f := Lp.norm_compMeasurePreserving f he

variable {Z : Type*} [MeasurableSpace Z] (μZ : Measure Z)

/-- For [a first-coordinate measure](hyp:μ), [a second-coordinate measure](hyp:ν),
[a measure on the destination space](hyp:μZ), and
[a measurable coordinate bijection with measurable inverse](hyp:e) that
[carries the product measure to the destination measure](hyp:he), the
[linear fiber integration map in these coordinates](goal) pulls an integrable function back
to the product and integrates out the first coordinate. -/
noncomputable def coordinateL1FiberIntegral (e : A × B ≃ᵐ Z)
    (he : MeasurePreserving e (μ.prod ν) μZ) : Lp ℂ 1 μZ →ₗ[ℂ] Lp ℂ 1 ν :=
  (productL1FiberIntegral μ ν).comp (measuredL1Equiv (μ.prod ν) μZ e he).toLinearMap

/-- For [a first-coordinate measure](hyp:μ), [a second-coordinate measure](hyp:ν),
[a measure on the destination space](hyp:μZ),
[a measurable coordinate bijection with measurable inverse](hyp:e) that
[carries the product measure to the destination measure](hyp:he), and
[an integrable first-coordinate function](hyp:ψ), the [linear coordinate tensor map](goal)
multiplies this function by an integrable second-coordinate function and transports the
result to the destination space. -/
noncomputable def coordinateL1Tensor (e : A × B ≃ᵐ Z)
    (he : MeasurePreserving e (μ.prod ν) μZ) (ψ : Lp ℂ 1 μ) :
    Lp ℂ 1 ν →ₗ[ℂ] Lp ℂ 1 μZ :=
  (measuredL1Equiv (μ.prod ν) μZ e he).symm.toLinearMap.comp (productL1Tensor μ ν ψ)

/-- Given [a measurable coordinate bijection with measurable inverse](hyp:e) that
[preserves the product measure](hyp:he), [an integrable first-coordinate function](hyp:ψ)
[with integral one](hyp:hψ), and [an integrable second-coordinate function](hyp:f),
[coordinate fiber integration of their coordinate tensor recovers the second function
as an integrable function class](goal). -/
lemma coordinateL1FiberIntegral_tensor (e : A × B ≃ᵐ Z)
    (he : MeasurePreserving e (μ.prod ν) μZ) (ψ : Lp ℂ 1 μ) (hψ : ∫ a, ψ a ∂μ = 1)
    (f : Lp ℂ 1 ν) :
    coordinateL1FiberIntegral μ ν μZ e he (coordinateL1Tensor μ ν μZ e he ψ f) = f := by
  change productL1FiberIntegral μ ν
    ((measuredL1Equiv (μ.prod ν) μZ e he)
      ((measuredL1Equiv (μ.prod ν) μZ e he).symm (productL1Tensor μ ν ψ f))) = f
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact productL1FiberIntegral_tensor μ ν ψ hψ f

/-- Given [a measurable coordinate bijection with measurable inverse](hyp:e) that
[preserves the product measure](hyp:he), and [a map to the second space](hyp:q) that
[recovers the second coordinate of every coordinate pair](hyp:hq), take
[an integrable function on the destination space](hyp:f) and
[a complex-valued weight on the second space](hyp:χ) that is
[measurable up to a null set](hyp:hχ), with [a real bound](hyp:C)
[on its absolute value everywhere](hyp:hC). Then [integrating the coordinate fiber integral
times the weight equals integrating the original function times the weight evaluated at
the recovered second coordinate](goal). -/
lemma coordinateL1FiberIntegral_coefficient (e : A × B ≃ᵐ Z)
    (he : MeasurePreserving e (μ.prod ν) μZ) (q : Z → B) (hq : ∀ a b, q (e (a, b)) = b)
    (f : Lp ℂ 1 μZ) (χ : B → ℂ) (hχ : AEStronglyMeasurable χ ν)
    (C : ℝ) (hC : ∀ b, ‖χ b‖ ≤ C) :
    (∫ b, coordinateL1FiberIntegral μ ν μZ e he f b * χ b ∂ν) =
      ∫ g, f g * χ (q g) ∂μZ := by
  change (∫ b, productL1FiberIntegral μ ν (measuredL1Equiv (μ.prod ν) μZ e he f) b * χ b ∂ν) = _
  rw [productL1FiberIntegral_coefficient μ ν _ χ hχ C hC]
  calc
    _ = ∫ x : A × B, f (e x) * χ (q (e x)) ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving f he] with x hx
      change (measuredL1Equiv (μ.prod ν) μZ e he f) x = f (e x) at hx
      rw [hx, hq x.1 x.2]
    _ = _ := he.integral_comp e.measurableEmbedding (fun g ↦ f g * χ (q g))

omit [SFinite μ] [SFinite ν] in
/-- Given [a measurable coordinate bijection with measurable inverse](hyp:e) that
[preserves the product measure](hyp:he), [an integrable first-coordinate function](hyp:ψ),
and [an integrable second-coordinate function](hyp:f), [pulling their coordinate tensor
back to the product gives the product of their respective values almost everywhere](goal). -/
lemma coordinateL1Tensor_pullback_ae (e : A × B ≃ᵐ Z)
    (he : MeasurePreserving e (μ.prod ν) μZ) (ψ : Lp ℂ 1 μ) (f : Lp ℂ 1 ν) :
    (fun x ↦ coordinateL1Tensor μ ν μZ e he ψ f (e x)) =ᵐ[μ.prod ν]
      (fun x ↦ ψ x.1 * f x.2) := by
  have h := Lp.coeFn_compMeasurePreserving (coordinateL1Tensor μ ν μZ e he ψ f) he
  have hi : measuredL1Equiv (μ.prod ν) μZ e he
      (coordinateL1Tensor μ ν μZ e he ψ f) = productL1Tensor μ ν ψ f :=
    (measuredL1Equiv (μ.prod ν) μZ e he).apply_symm_apply _
  apply h.symm.trans
  change measuredL1Equiv (μ.prod ν) μZ e he
      (coordinateL1Tensor μ ν μZ e he ψ f) =ᵐ[μ.prod ν] _
  rw [hi]
  exact productL1Tensor_ae μ ν ψ f

/-- Given [a measurable coordinate bijection with measurable inverse](hyp:e) that
[preserves the product measure](hyp:he), [an integrable first-coordinate function](hyp:ψ),
[an integrable second-coordinate function](hyp:f), and
[a complex-valued weight on the destination space](hyp:χ) that is
[measurable up to a null set](hyp:hχ), with [a real bound](hyp:C)
[on its absolute value everywhere](hyp:hC), [the integral of the coordinate tensor times
the weight equals the second-coordinate integral of the second function multiplied by
the first-coordinate integral of the first function times the weight in coordinates](goal). -/
lemma coordinateL1Tensor_coefficient (e : A × B ≃ᵐ Z)
    (he : MeasurePreserving e (μ.prod ν) μZ) (ψ : Lp ℂ 1 μ) (f : Lp ℂ 1 ν)
    (χ : Z → ℂ) (hχ : AEStronglyMeasurable χ μZ)
    (C : ℝ) (hC : ∀ g, ‖χ g‖ ≤ C) :
    (∫ g, coordinateL1Tensor μ ν μZ e he ψ f g * χ g ∂μZ) =
      ∫ b, f b * (∫ a, ψ a * χ (e (a, b)) ∂μ) ∂ν := by
  have hi : Integrable (fun x : A × B ↦ (ψ x.1*f x.2) * χ (e x)) (μ.prod ν) :=
    ((L1.integrable_coeFn ψ).mul_prod (L1.integrable_coeFn f)).mul_bdd
      (hχ.comp_quasiMeasurePreserving he.quasiMeasurePreserving)
      (Eventually.of_forall (fun x ↦ hC (e x)))
  calc
    _ = ∫ x : A × B, coordinateL1Tensor μ ν μZ e he ψ f (e x) * χ (e x) ∂μ.prod ν :=
      (he.integral_comp e.measurableEmbedding _).symm
    _ = ∫ x : A × B, (ψ x.1*f x.2) * χ (e x) ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [coordinateL1Tensor_pullback_ae μ ν μZ e he ψ f] with x hx
      rw [hx]
    _ = ∫ b, ∫ a, (ψ a*f b) * χ (e (a, b)) ∂μ ∂ν := integral_prod_symm _ hi
    _ = _ := by
      congr 1
      funext b
      rw [← integral_const_mul]
      congr 1
      funext a
      ring

end Papers.PedersenFellMooreRanks
