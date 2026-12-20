module

public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularShifts
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The Hilbert space for amplified regular representations

The scalar Hilbert sum tensored with a Hilbert space identifies with the
Hilbert sum of copies of that space. This is the completion of the actual
algebraic tensor product with Mathlib's tensor inner product.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter
open UniformSpace
open scoped BigOperators ENNReal TensorProduct Topology

variable {Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "L2" => CrossedPointL2 Γ
local notation "L2H" => lp (fun _ : Γ => H) 2
local notation "AlgTensor" => L2 ⊗[ℂ] H

/-- A scalar square-summable vector times a fixed Hilbert vector is square-summable. -/
theorem regularTensor_memℓp (f : L2) (v : H) :
    Memℓp (fun g : Γ => f g • v) 2 := by
  let p := (2 : ℝ≥0∞).toReal
  have hf : Summable (fun g : Γ => ‖f g‖ ^ p) :=
    (lp.memℓp f).summable regularPointL2_two_pos
  have hScaled : Summable (fun g : Γ => ‖f g‖ ^ p * ‖v‖ ^ p) := hf.mul_right _
  apply memℓp_gen
  refine hScaled.congr (fun g => ?_)
  change ‖f g‖ ^ p * ‖v‖ ^ p = ‖f g • v‖ ^ p
  rw [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

/-- The bilinear map given by multiplying a fixed vector by each scalar coordinate. -/
noncomputable def regularTensorBilinear : L2 →ₗ[ℂ] H →ₗ[ℂ] L2H where
  toFun f :=
    { toFun := fun v => ⟨fun g => f g • v, regularTensor_memℓp f v⟩
      map_add' := by
        intro v w
        apply lp.ext
        funext g
        change f g • (v + w) = f g • v + f g • w
        exact smul_add _ _ _
      map_smul' := by
        intro c v
        apply lp.ext
        funext g
        change f g • (c • v) = c • (f g • v)
        exact smul_comm _ _ _ }
  map_add' := by
    intro f h
    apply LinearMap.ext
    intro v
    apply lp.ext
    funext g
    change (f g + h g) • v = f g • v + h g • v
    exact add_smul _ _ _
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro v
    apply lp.ext
    funext g
    change (c * f g) • v = c • (f g • v)
    exact mul_smul _ _ _

/-- Coefficientwise scalar multiplication on the Hilbert sum, lifted to
the algebraic Hilbert tensor product. -/
noncomputable def regularHilbertTensorLinear : AlgTensor →ₗ[ℂ] L2H :=
  TensorProduct.lift regularTensorBilinear

@[simp] theorem regularHilbertTensorLinear_tmul_apply (f : L2) (v : H) (g : Γ) :
    regularHilbertTensorLinear (f ⊗ₜ[ℂ] v) g = f g • v := by
  rw [regularHilbertTensorLinear, TensorProduct.lift.tmul] <;> rfl

private theorem regularHilbertTensorLinear_inner_tmul (f h : L2) (v w : H) :
    inner ℂ (regularHilbertTensorLinear (f ⊗ₜ[ℂ] v))
      (regularHilbertTensorLinear (h ⊗ₜ[ℂ] w)) =
        inner ℂ (f ⊗ₜ[ℂ] v) (h ⊗ₜ[ℂ] w) := by
  simp only [TensorProduct.inner_tmul, lp.inner_eq_tsum]
  rw [← tsum_mul_right]
  apply tsum_congr
  intro g
  simp only [regularHilbertTensorLinear_tmul_apply, inner_smul_left, inner_smul_right,
    RCLike.inner_apply', mul_assoc]
  exact mul_left_comm _ _ _

theorem regularHilbertTensorLinear_inner (z w : AlgTensor) :
    inner ℂ (regularHilbertTensorLinear z) (regularHilbertTensorLinear w) = inner ℂ z w := by
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp
  · intro f v
    refine TensorProduct.induction_on w ?_ ?_ ?_
    · simp
    · intro h u
      exact regularHilbertTensorLinear_inner_tmul f h v u
    · intro a b ha hb
      simp only [map_add, inner_add_right, ha, hb]
  · intro a b ha hb
    simp only [map_add, inner_add_left, ha, hb]

/-- The algebraic tensor is embedded isometrically into the Hilbert sum. -/
noncomputable def regularHilbertTensorIsometry : AlgTensor →ₗᵢ[ℂ] L2H :=
  regularHilbertTensorLinear.isometryOfInner regularHilbertTensorLinear_inner

@[simp] theorem regularHilbertTensorIsometry_tmul_apply (f : L2) (v : H) (g : Γ) :
    regularHilbertTensorIsometry (f ⊗ₜ[ℂ] v) g = f g • v :=
  regularHilbertTensorLinear_tmul_apply f v g

@[simp] theorem regularHilbertTensorIsometry_single_tmul [DecidableEq Γ] (g : Γ) (v : H) :
    regularHilbertTensorIsometry ((lp.single 2 g (1 : ℂ) : L2) ⊗ₜ[ℂ] v) =
      (lp.single 2 g v : L2H) := by
  apply lp.ext
  funext t
  rw [regularHilbertTensorIsometry_tmul_apply]
  by_cases ht : t = g
  · subst t
    rw [lp.single_apply_self, lp.single_apply_self, one_smul]
  · rw [lp.single_apply_ne _ _ _ ht, lp.single_apply_ne _ _ _ ht, zero_smul]

theorem regularHilbertTensorIsometry_denseRange :
    DenseRange (regularHilbertTensorIsometry : AlgTensor → L2H) := by
  classical
  intro v
  change v ∈ closure (Set.range (regularHilbertTensorIsometry : AlgTensor → L2H))
  apply mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by simp) v)
  refine Filter.Eventually.of_forall (fun s => ?_)
  refine ⟨∑ g ∈ s, (lp.single 2 g (1 : ℂ) : L2) ⊗ₜ[ℂ] (v g), ?_⟩
  simp only [map_sum, regularHilbertTensorIsometry_single_tmul]

variable [CompleteSpace H]

/-- Extension to the completion of the algebraic tensor product. -/
noncomputable def regularHilbertTensorCompletionIsometry :
    Completion AlgTensor →ₗᵢ[ℂ] L2H := by
  let f : AlgTensor →ₗᵢ[ℂ] L2H := regularHilbertTensorIsometry
  let F : Completion AlgTensor → L2H := Completion.extension f
  have hF : Continuous F := Completion.continuous_extension
  have hCoe (a : AlgTensor) : F (a : Completion AlgTensor) = f a :=
    Completion.extension_coe f.isometry.uniformContinuous a
  refine { toFun := F, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro a b
    change F (a + b) = F a + F b
    refine Completion.induction_on₂ a b
      (isClosed_eq (hF.comp (continuous_fst.add continuous_snd))
        ((hF.comp continuous_fst).add (hF.comp continuous_snd))) ?_
    intro x y
    simp only [← Completion.coe_add, hCoe, map_add]
  · intro c a
    change F (c • a) = c • F a
    refine Completion.induction_on a
      (isClosed_eq (hF.comp (continuous_id.const_smul c)) (hF.const_smul c)) ?_
    intro x
    simp only [← Completion.coe_smul, hCoe, map_smul]
  · intro a
    change ‖F a‖ = ‖a‖
    refine Completion.induction_on a
      (isClosed_eq (continuous_norm.comp hF) continuous_norm) ?_
    intro x
    rw [hCoe, f.norm_map, Completion.norm_coe]

@[simp] theorem regularHilbertTensorCompletionIsometry_coe (a : AlgTensor) :
    regularHilbertTensorCompletionIsometry (a : Completion AlgTensor) =
      (regularHilbertTensorIsometry : AlgTensor → L2H) a := by
  change Completion.extension (regularHilbertTensorIsometry : AlgTensor → L2H)
    (a : Completion AlgTensor) = regularHilbertTensorIsometry a
  exact Completion.extension_coe
    (regularHilbertTensorIsometry (Γ := Γ) (H := H)).isometry.uniformContinuous a

/-- The regular Hilbert amplification after completion. -/
noncomputable def regularHilbertTensorEquiv : Completion AlgTensor ≃ₗᵢ[ℂ] L2H := by
  let F : Completion AlgTensor →ₗᵢ[ℂ] L2H := regularHilbertTensorCompletionIsometry
  refine LinearIsometryEquiv.ofSurjective F ?_
  have hSub : Set.range (regularHilbertTensorIsometry : AlgTensor → L2H) ⊆ Set.range F := by
    rintro _ ⟨a, rfl⟩
    exact ⟨(a : Completion AlgTensor), regularHilbertTensorCompletionIsometry_coe a⟩
  have hDense : DenseRange F := fun v => closure_mono hSub
    ((regularHilbertTensorIsometry_denseRange (Γ := Γ) (H := H)) v)
  have hClosed : IsClosed (Set.range F) := F.isometry.isClosedEmbedding.isClosed_range
  exact Set.range_eq_univ.mp (hClosed.closure_eq.symm.trans hDense.closure_range)

@[simp] theorem regularHilbertTensorEquiv_coe (a : AlgTensor) :
    regularHilbertTensorEquiv (a : Completion AlgTensor) =
      (regularHilbertTensorIsometry : AlgTensor → L2H) a := by
  simpa only [regularHilbertTensorEquiv, LinearIsometryEquiv.coe_ofSurjective] using
    regularHilbertTensorCompletionIsometry_coe a

@[simp] theorem regularHilbertTensorEquiv_tmul_apply (f : L2) (v : H) (g : Γ) :
    regularHilbertTensorEquiv ((f ⊗ₜ[ℂ] v : AlgTensor) : Completion AlgTensor) g =
      f g • v := by
  rw [regularHilbertTensorEquiv_coe, regularHilbertTensorIsometry_tmul_apply]

@[simp] theorem regularHilbertTensorEquiv_single_tmul [DecidableEq Γ] (g : Γ) (v : H) :
    regularHilbertTensorEquiv
      ((((lp.single 2 g (1 : ℂ) : L2) ⊗ₜ[ℂ] v) : AlgTensor) : Completion AlgTensor) =
        (lp.single 2 g v : L2H) := by
  rw [regularHilbertTensorEquiv_coe, regularHilbertTensorIsometry_single_tmul]

end Papers.DixmierSpectra260926319v2.Certificate
