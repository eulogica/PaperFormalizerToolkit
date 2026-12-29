module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Operators given by bounded measurable fields

Let (X, μ) be a finite measure space, and let H and K be Hilbert spaces, with H separable. A bounded
field of operators T(x) from H to K for which all functions x ↦ T(x)v are measurable defines a
bounded operator f ↦ (x ↦ T(x)f(x)) from L²(X, H) to L²(X, K).
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.MeasurableFields

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal InnerProductSpace

universe u v w w'

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {H : Type v} {K : Type w} {L : Type w'}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- [A field of operators T](hyp:T) is bounded and measurable if [all functions x ↦ T(x)v are
strongly measurable, and the norms of T(x) are bounded by one number for almost every x](goal). -/
structure IsBoundedField (μ : Measure X) (T : X → H →L[ℂ] K) : Prop where
  measurable : ∀ v, StronglyMeasurable fun x ↦ T x v
  bounded : ∃ C, ∀ᵐ x ∂μ, ‖T x‖ ≤ C

/-- [A constant field](goal) is bounded and measurable. -/
theorem isBoundedField_const (A : H →L[ℂ] K) : IsBoundedField μ fun _ ↦ A :=
  ⟨fun _ ↦ stronglyMeasurable_const, ‖A‖, .of_forall fun _ ↦ le_rfl⟩

/-- [A field that is measurable in the strong sense](hyp:hT), applied to [a measurable family of
vectors](hyp:hf), [is measurable](goal). -/
theorem stronglyMeasurable_apply [SeparableSpace H] {Y : Type*} [MeasurableSpace Y]
    {T : Y → H →L[ℂ] K} (hT : ∀ v, StronglyMeasurable fun y ↦ T y v) {f : Y → H}
    (hf : StronglyMeasurable f) : StronglyMeasurable fun y ↦ T y (f y) := by
  borelize H
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have h1 : StronglyMeasurable (Function.uncurry fun (v : H) (y : Y) ↦ T y v) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun y ↦ (T y).continuous) hT
  exact h1.comp_measurable (hf.measurable.prodMk measurable_id)

/-- [The composition of two bounded measurable fields](hyp:hS,hT) [is bounded and
measurable](goal). -/
theorem IsBoundedField.comp [SeparableSpace K] {S : X → K →L[ℂ] L} {T : X → H →L[ℂ] K}
    (hS : IsBoundedField μ S) (hT : IsBoundedField μ T) :
    IsBoundedField μ fun x ↦ (S x).comp (T x) := by
  refine ⟨fun v ↦ stronglyMeasurable_apply hS.measurable (hT.measurable v), ?_⟩
  obtain ⟨C, hC⟩ := hS.bounded
  obtain ⟨D, hD⟩ := hT.bounded
  refine ⟨C * D, ?_⟩
  filter_upwards [hC, hD] with x h1 h2
  exact ((S x).opNorm_comp_le (T x)).trans
    (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))

variable [SeparableSpace H]

theorem IsBoundedField.memLp {T : X → H →L[ℂ] K} (hT : IsBoundedField μ T) (f : Lp H 2 μ) :
    MemLp (fun x ↦ T x (f x)) 2 μ := by
  obtain ⟨C, hC⟩ := hT.bounded
  refine (Lp.memLp f).of_le_mul (c := C)
    (stronglyMeasurable_apply hT.measurable (Lp.stronglyMeasurable f)).aestronglyMeasurable ?_
  filter_upwards [hC] with x hx
  exact (T x).le_of_opNorm_le hx _

/-- [The operator f ↦ (x ↦ T(x)f(x)) from L²(X, H) to L²(X, K)](goal), for [a bounded measurable
field T](hyp:hT). -/
noncomputable def fieldOperator {T : X → H →L[ℂ] K} (hT : IsBoundedField μ T) :
    Lp H 2 μ →L[ℂ] Lp K 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hT.memLp f).toLp
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [(hT.memLp (f + g)).coeFn_toLp, (hT.memLp f).coeFn_toLp,
          (hT.memLp g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add (hT.memLp f).toLp (hT.memLp g).toLp] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [(hT.memLp (c • f)).coeFn_toLp, (hT.memLp f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (hT.memLp f).toLp] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, map_smul] }
    hT.bounded.choose fun f ↦ by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(hT.memLp f).coeFn_toLp, hT.bounded.choose_spec] with x h1 h2
      exact (congrArg norm h1).trans_le ((T x).le_of_opNorm_le h2 _)

theorem coeFn_fieldOperator {T : X → H →L[ℂ] K} (hT : IsBoundedField μ T) (f : Lp H 2 μ) :
    fieldOperator hT f =ᵐ[μ] fun x ↦ T x (f x) :=
  (hT.memLp f).coeFn_toLp

/-- [The operators of two fields that agree almost everywhere](hyp:h) [are equal](goal). -/
theorem fieldOperator_congr {S T : X → H →L[ℂ] K} (hS : IsBoundedField μ S)
    (hT : IsBoundedField μ T) (h : ∀ᵐ x ∂μ, S x = T x) : fieldOperator hS = fieldOperator hT := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldOperator hS f, coeFn_fieldOperator hT f, h] with x h1 h2 h3
  rw [h1, h2, h3]

/-- [Composition of fields corresponds to composition of operators](goal). -/
theorem fieldOperator_comp_apply [SeparableSpace K] {S : X → K →L[ℂ] L} {T : X → H →L[ℂ] K}
    (hS : IsBoundedField μ S) (hT : IsBoundedField μ T) (f : Lp H 2 μ) :
    fieldOperator (hS.comp hT) f = fieldOperator hS (fieldOperator hT f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldOperator (hS.comp hT) f, coeFn_fieldOperator hT f,
    coeFn_fieldOperator hS (fieldOperator hT f)] with x h1 h2 h3
  rw [h1, h3, h2]
  rfl

/-- [The norm of the values](goal) of the operator of [a field of isometries](hyp:h). -/
theorem norm_fieldOperator_of_isometry {T : X → H →L[ℂ] K} (hT : IsBoundedField μ T)
    (h : ∀ᵐ x ∂μ, ∀ v, ‖T x v‖ = ‖v‖) (f : Lp H 2 μ) : ‖fieldOperator hT f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [coeFn_fieldOperator hT f, h] with x h1 h2
  rw [h1, h2]

/-! ### Constant functions and restrictions -/

/-- [The square of the norm of an element of L²(X, H) is an integral](goal). -/
theorem norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : (‖f‖ ^ 2 : ℂ) = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    have h2 := L2.inner_def (𝕜 := ℂ) f f
    rw [inner_self_eq_norm_sq_to_K] at h2
    refine h2.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
    change ⟪f x, f x⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

omit [SeparableSpace H] in
/-- The field that is the identity on [a set A](hyp:A) and zero elsewhere [is bounded and
measurable](goal). -/
theorem isBoundedField_indicator {A : Set X} (hA : MeasurableSet A) :
    IsBoundedField μ (A.indicator fun _ ↦ ContinuousLinearMap.id ℂ H) := by
  refine ⟨fun v ↦ ?_, 1, .of_forall fun x ↦ ?_⟩
  · have h1 : (fun x ↦ A.indicator (fun _ ↦ ContinuousLinearMap.id ℂ H) x v) =
        A.indicator fun _ ↦ v := by
      ext x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ContinuousLinearMap.id_apply]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_apply]
    rw [h1]
    exact stronglyMeasurable_const.indicator hA
  · by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact ContinuousLinearMap.norm_id_le
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact zero_le_one

/-- [The operator of restriction to a measurable set](goal) on L²(X, H). -/
noncomputable def restriction (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SeparableSpace H] (μ : Measure X) {A : Set X} (hA : MeasurableSet A) :
    Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  fieldOperator (isBoundedField_indicator hA)

theorem coeFn_restriction {A : Set X} (hA : MeasurableSet A) (f : Lp H 2 μ) :
    restriction H μ hA f =ᵐ[μ] A.indicator f := by
  filter_upwards [coeFn_fieldOperator (isBoundedField_indicator hA) f] with x hx
  refine hx.trans ?_
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ContinuousLinearMap.id_apply]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_apply]

/-- [The norm of a restriction](goal). -/
theorem norm_restriction_sq {A : Set X} (hA : MeasurableSet A) (f : Lp H 2 μ) :
    ‖restriction H μ hA f‖ ^ 2 = ∫ x in A, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_integral, ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restriction hA f] with x hx
  rw [hx]
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero, sq, zero_mul]

variable [IsFiniteMeasure μ]

/-- [The restriction of a constant function](goal). -/
theorem restriction_const {A : Set X} (hA : MeasurableSet A) (v : H) :
    restriction H μ hA (Lp.constL 2 μ ℂ v) = indicatorConstLp 2 hA (measure_ne_top μ A) v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restriction hA (Lp.constL 2 μ ℂ v), Lp.coeFn_const (p := 2) (μ := μ) v,
    indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top μ A) (c := v)] with x h1 h2 h3
  rw [h1, h3]
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    exact h2
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

/-- [Two operators that agree on the restrictions of the constant functions](hyp:h) [are
equal](goal). -/
theorem ext_restriction_const {S T : Lp H 2 μ →L[ℂ] Lp K 2 μ}
    (h : ∀ (A : Set X) (hA : MeasurableSet A) (v : H),
      S (restriction H μ hA (Lp.constL 2 μ ℂ v)) = T (restriction H μ hA (Lp.constL 2 μ ℂ v))) :
    S = T := by
  ext1 f
  refine Lp.induction (p := 2) (by norm_num) (motive := fun f ↦ S f = T f) (fun v A hA hμ ↦ ?_)
    (fun f g hf hg _ h1 h2 ↦ ?_) (isClosed_eq S.continuous T.continuous) f
  · have h1 := h A hA v
    rw [restriction_const] at h1
    exact h1
  · rw [map_add, map_add, h1, h2]

/-- [Two fields with the same operator](hyp:h) [agree almost everywhere](goal). -/
theorem ae_eq_of_fieldOperator_eq {S T : X → H →L[ℂ] K} (hS : IsBoundedField μ S)
    (hT : IsBoundedField μ T) (h : fieldOperator hS = fieldOperator hT) : ∀ᵐ x ∂μ, S x = T x := by
  obtain ⟨d, hd⟩ := exists_dense_seq H
  have h1 (n : ℕ) : ∀ᵐ x ∂μ, S x (d n) = T x (d n) := by
    filter_upwards [coeFn_fieldOperator hS (Lp.constL 2 μ ℂ (d n)),
      coeFn_fieldOperator hT (Lp.constL 2 μ ℂ (d n)),
      Lp.coeFn_const (p := 2) (μ := μ) (d n)] with x h2 h3 h4
    have h5 : (Lp.constL 2 μ ℂ (d n) : Lp H 2 μ) x = d n := h4
    rw [h, h3, h5] at h2
    exact h2.symm
  filter_upwards [ae_all_iff.mpr h1] with x hx
  exact ContinuousLinearMap.coeFn_injective
    (hd.equalizer (S x).continuous (T x).continuous (funext hx))

end Toolkit.Foundations.Operator.MeasurableFields
