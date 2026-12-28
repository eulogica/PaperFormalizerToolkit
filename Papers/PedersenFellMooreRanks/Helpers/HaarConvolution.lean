module
public import Papers.PedersenFellMooreRanks.Helpers.HaarInversion
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrated forms and convolution on L¹ of a locally compact group

For a strongly continuous representation ρ of a locally compact group G by contractions of a
Banach space, the integrated form of ρ sends an integrable function f to the operator
ξ ↦ ∫ f(y) ρ(y)ξ dy. Convolution on L¹(G) is the integrated form of left translation, and
integrated forms are multiplicative for it. No countability assumption is made on the group.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks.HaarConvolution

open MeasureTheory MeasureTheory.Measure Filter Set Topology HaarInversion
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] [μ.Regular]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [Group G] [IsTopologicalGroup G] [IsHaarMeasure μ] in
/-- [The product of an integrable function f with a bounded continuous vector-valued
function F](hyp:hf,hF,hC) [is integrable](goal). -/
lemma integrable_smul_of_bounded {f : G → ℂ} (hf : Integrable f μ)
    {F : G → E} (hF : Continuous F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    Integrable (fun x ↦ f x • F x) μ := by
  obtain ⟨φ, hφ, hφc, -, h2⟩ := exists_seq_compactSupport hf
  refine (hf.norm.mul_const C).mono' ?_ (.of_forall fun x ↦ ?_)
  · refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n x ↦ φ n x • F x) (fun n ↦ ?_) ?_
    · exact (((hφ n).smul hF).integrable_of_hasCompactSupport
        (hφc n).smul_right).aestronglyMeasurable
    · filter_upwards [h2] with x hx
      exact hx.smul_const _
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-- A [strongly continuous representation by contractions](goal) of a group on a normed space
consists of operators that [are the identity at the unit](step:1), [multiply like the
group](step:2), [have norm at most one](step:3) and [have continuous orbits](step:4). -/
structure IsContractiveRepresentation (ρ : G → E →L[ℂ] E) : Prop where
  map_one : ρ 1 = 1
  map_mul : ∀ x y, ρ (x * y) = ρ x * ρ y
  norm_le : ∀ x ξ, ‖ρ x ξ‖ ≤ ‖ξ‖
  continuous : ∀ ξ, Continuous fun x ↦ ρ x ξ

namespace IsContractiveRepresentation

variable {ρ : G → E →L[ℂ] E} (hρ : IsContractiveRepresentation ρ)
include hρ

omit [IsTopologicalGroup G] [IsHaarMeasure μ] in
/-- For [an integrable function f](hyp:hf) and [a vector](hyp:ξ), [the function y ↦ f(y) ρ(y)ξ is
integrable](goal). -/
lemma integrable_smul {f : G → ℂ} (hf : Integrable f μ) (ξ : E) :
    Integrable (fun y ↦ f y • ρ y ξ) μ :=
  integrable_smul_of_bounded hf (hρ.continuous ξ) fun y ↦ hρ.norm_le y ξ

variable (μ) in
omit [IsTopologicalGroup G] [IsHaarMeasure μ] in
/-- For [a contractive representation ρ](hyp:hρ), the [integrated form](goal) sends the class of an
integrable function f to the operator ξ ↦ ∫ f(y) ρ(y)ξ dy. -/
noncomputable def integratedForm :
    Lp ℂ 1 μ →L[ℂ] E →L[ℂ] E :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun ξ ↦ ∫ y, f y • ρ y ξ ∂μ
          map_add' := fun ξ η ↦ by
            simp only [map_add, smul_add]
            exact integral_add (hρ.integrable_smul (L1.integrable_coeFn f) ξ)
              (hρ.integrable_smul (L1.integrable_coeFn f) η)
          map_smul' := fun c ξ ↦ by
            simp only [map_smul, RingHom.id_apply, ← integral_smul]
            exact integral_congr_ae (.of_forall fun y ↦ smul_comm _ _ _) }
      map_add' := fun f g ↦ by
        ext ξ
        change ∫ y, (f + g) y • ρ y ξ ∂μ = (∫ y, f y • ρ y ξ ∂μ) + ∫ y, g y • ρ y ξ ∂μ
        rw [← integral_add (hρ.integrable_smul (L1.integrable_coeFn f) ξ)
          (hρ.integrable_smul (L1.integrable_coeFn g) ξ)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, add_smul]
      map_smul' := fun c f ↦ by
        ext ξ
        change ∫ y, (c • f) y • ρ y ξ ∂μ = c • ∫ y, f y • ρ y ξ ∂μ
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_smul] } 1 fun f ξ ↦ by
    change ‖∫ y, f y • ρ y ξ ∂μ‖ ≤ 1 * ‖f‖ * ‖ξ‖
    rw [one_mul, L1.norm_eq_integral_norm, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.mul_const _)
      (.of_forall fun y ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hρ.norm_le y ξ) (norm_nonneg _)

omit [IsTopologicalGroup G] [IsHaarMeasure μ] in
/-- [The integrated form at f applied to ξ is the integral of f(y) ρ(y)ξ](goal). -/
lemma integratedForm_apply (f : Lp ℂ 1 μ) (ξ : E) :
    hρ.integratedForm μ f ξ = ∫ y, f y • ρ y ξ ∂μ := rfl

omit [IsTopologicalGroup G] [IsHaarMeasure μ] in
/-- [The integrated form does not increase norms](goal). -/
lemma norm_integratedForm_le (f : Lp ℂ 1 μ) :
    ‖hρ.integratedForm μ f‖ ≤ ‖f‖ := by
  have h1 := (hρ.integratedForm μ).le_opNorm f
  refine h1.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end IsContractiveRepresentation

/-! ### Left translation on L¹ -/

variable (μ) in
omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- For [a group element y](hyp:y), [left translation by y on L¹(G)](goal), the operator sending f
to x ↦ f(y⁻¹x). -/
noncomputable def leftTranslation (y : G) : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (y⁻¹ * ·) (measurePreserving_mul_left μ y⁻¹)).toContinuousLinearMap

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- [The translate of f by y is x ↦ f(y⁻¹x) almost everywhere](goal). -/
lemma leftTranslation_ae (y : G) (f : Lp ℂ 1 μ) :
    leftTranslation μ y f =ᵐ[μ] fun x ↦ f (y⁻¹ * x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ y⁻¹)

omit [T2Space G] in
/-- [Left translation is a strongly continuous representation of G by contractions of
L¹(G)](goal). -/
lemma isContractiveRepresentation_leftTranslation :
    IsContractiveRepresentation (leftTranslation (G := G) μ) where
  map_one := by
    ext1 f
    refine Lp.ext ((leftTranslation_ae 1 f).trans (.of_forall fun x ↦ ?_))
    simp
  map_mul x y := by
    ext1 f
    refine Lp.ext ?_
    have h1 := (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae_eq_comp
      (leftTranslation_ae y f)
    filter_upwards [leftTranslation_ae (x * y) f, leftTranslation_ae x (leftTranslation μ y f), h1]
      with z h2 h3 h4
    rw [h2]
    refine Eq.trans ?_ h3.symm
    refine Eq.trans ?_ h4.symm
    simp [mul_assoc]
  norm_le x f := (LinearIsometry.norm_map _ f).le
  continuous f := by
    have h1 : Continuous fun y : G ↦ (⟨fun x ↦ y⁻¹ * x, by fun_prop⟩ : C(G, G)) :=
      ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous fun p : G × G ↦ p.1⁻¹ * p.2
        fun_prop)
    exact (continuous_const (y := f)).compMeasurePreservingLp h1
      (fun y ↦ measurePreserving_mul_left μ y⁻¹) ENNReal.one_ne_top

variable [CompleteSpace E]

section Covariance

variable {ρ : G → E →L[ℂ] E} (hρ : IsContractiveRepresentation ρ)
include hρ

/-- [The integrated form carries left translation to the representation](goal). -/
lemma IsContractiveRepresentation.integratedForm_leftTranslation (y : G) (g : Lp ℂ 1 μ) (ξ : E) :
    hρ.integratedForm μ (leftTranslation μ y g) ξ = ρ y (hρ.integratedForm μ g ξ) := by
  rw [hρ.integratedForm_apply, hρ.integratedForm_apply,
    ← (ρ y).integral_comp_comm (hρ.integrable_smul (L1.integrable_coeFn g) ξ),
    ← integral_mul_left_eq_self _ y]
  refine integral_congr_ae ?_
  have h1 := (measurePreserving_mul_left μ y).quasiMeasurePreserving.ae_eq_comp
    (leftTranslation_ae y g)
  filter_upwards [h1] with x hx
  change leftTranslation μ y g (y * x) = g (y⁻¹ * (y * x)) at hx
  rw [hx, inv_mul_cancel_left, map_smul, hρ.map_mul]
  rfl

end Covariance

variable (μ) in
/-- The [convolution product on L¹(G)](goal) is the integrated form of left translation. -/
noncomputable def convolution : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  isContractiveRepresentation_leftTranslation.integratedForm μ

/-- [The convolution of f and g is the integral of f(y) times the translate of g by y](goal). -/
lemma convolution_apply (f g : Lp ℂ 1 μ) :
    convolution μ f g = ∫ y, f y • leftTranslation μ y g ∂μ := rfl

/-- [Convolution satisfies ‖f ∗ g‖ ≤ ‖f‖ ‖g‖](goal). -/
lemma norm_convolution_le (f g : Lp ℂ 1 μ) : ‖convolution μ f g‖ ≤ ‖f‖ * ‖g‖ :=
  ((convolution μ f).le_opNorm g).trans (mul_le_mul_of_nonneg_right
    (isContractiveRepresentation_leftTranslation.norm_integratedForm_le f) (norm_nonneg _))

/-- [The integrated form of a contractive representation](hyp:hρ) [carries convolution to
composition of operators](goal). -/
theorem IsContractiveRepresentation.integratedForm_convolution {ρ : G → E →L[ℂ] E}
    (hρ : IsContractiveRepresentation ρ) (f g : Lp ℂ 1 μ) :
    hρ.integratedForm μ (convolution μ f g) =
      hρ.integratedForm μ f * hρ.integratedForm μ g := by
  ext ξ
  let T : Lp ℂ 1 μ →L[ℂ] E := (hρ.integratedForm μ).flip ξ
  have h1 : T (convolution μ f g) = ∫ y, T (f y • leftTranslation μ y g) ∂μ := by
    rw [convolution_apply]
    exact (T.integral_comp_comm (isContractiveRepresentation_leftTranslation.integrable_smul
      (L1.integrable_coeFn f) g)).symm
  change T (convolution μ f g) = hρ.integratedForm μ f (hρ.integratedForm μ g ξ)
  rw [h1, hρ.integratedForm_apply f]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  change T (f y • leftTranslation μ y g) = _
  rw [map_smul]
  exact congrArg _ (hρ.integratedForm_leftTranslation y g ξ)

/-- [Convolution is associative](goal). -/
theorem convolution_assoc (f g h : Lp ℂ 1 μ) :
    convolution μ (convolution μ f g) h = convolution μ f (convolution μ g h) :=
  congrArg (fun T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ ↦ T h)
    (isContractiveRepresentation_leftTranslation.integratedForm_convolution f g)

end Papers.PedersenFellMooreRanks.HaarConvolution
