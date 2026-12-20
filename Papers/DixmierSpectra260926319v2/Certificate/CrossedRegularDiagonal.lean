module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Regular diagonal operators on the actual complex ℓ² space

A bounded family of complex scalars acts by coordinatewise multiplication.
For orbit coordinates `t • x`, the supremum norm of the continuous function
supplies a uniform bound on that family.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- The complex `ℓ²` space indexed by the acting group. -/
noncomputable abbrev CrossedPointL2 (ι : Type*) := lp (fun _ : ι ↦ ℂ) 2

theorem coordinate_norm_le_scaled {ι : Type*} (a : ι → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) (v : CrossedPointL2 ι) (i : ι) :
    ‖a i * v i‖ ≤ ‖((M : ℂ) • v) i‖ := by
  change ‖a i * v i‖ ≤ ‖(M : ℂ) * v i‖
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg (v i))

def boundedComplexDiagonalLinearMap {ι : Type*} (a : ι → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) :
    CrossedPointL2 ι →ₗ[ℂ] CrossedPointL2 ι where
  toFun v :=
    ⟨fun i ↦ a i * v i, (lp.memℓp ((M : ℂ) • v)).mono' (coordinate_norm_le_scaled a hM ha v)⟩
  map_add' v w := by
    apply lp.ext
    funext i
    change a i * (v i + w i) = a i * v i + a i * w i
    exact mul_add _ _ _
  map_smul' c v := by
    apply lp.ext
    funext i
    change a i * (c * v i) = c * (a i * v i)
    exact mul_left_comm _ _ _

theorem boundedComplexDiagonalLinearMap_norm_le {ι : Type*}
    (a : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) (v : CrossedPointL2 ι) :
    ‖boundedComplexDiagonalLinearMap a M hM ha v‖ ≤ M * ‖v‖ := calc
  ‖boundedComplexDiagonalLinearMap a M hM ha v‖ ≤ ‖(M : ℂ) • v‖ :=
    lp.norm_mono (p := 2) (by simp) (coordinate_norm_le_scaled a hM ha v)
  _ ≤ M * ‖v‖ := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg hM] using
      (lp.norm_const_smul_le (p := 2) (by simp) (M : ℂ) v)

/-- The bounded operator given by a uniformly bounded scalar diagonal. -/
noncomputable def boundedComplexDiagonal {ι : Type*} (a : ι → ℂ)
    (M : ℝ) (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) :
    CrossedPointL2 ι →L[ℂ] CrossedPointL2 ι :=
  (boundedComplexDiagonalLinearMap a M hM ha).mkContinuous M
    (boundedComplexDiagonalLinearMap_norm_le a M hM ha)

@[simp]
theorem boundedComplexDiagonal_apply {ι : Type*} (a : ι → ℂ)
    (M : ℝ) (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) (v : CrossedPointL2 ι) (i : ι) :
    boundedComplexDiagonal a M hM ha v i = a i * v i :=
  rfl

theorem norm_boundedComplexDiagonal_le {ι : Type*} (a : ι → ℂ)
    (M : ℝ) (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) :
    ‖boundedComplexDiagonal a M hM ha‖ ≤ M :=
  (boundedComplexDiagonalLinearMap a M hM ha).mkContinuous_norm_le hM
    (boundedComplexDiagonalLinearMap_norm_le a M hM ha)

variable {Γ X : Type*} [SMul Γ X] [TopologicalSpace X] [CompactSpace X]

/-- The regular point diagonal associated to a continuous function and a point of the action. -/
noncomputable def regularPointDiagonal (x : X) (f : C(X, ℂ)) :
    CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ :=
  boundedComplexDiagonal (fun t : Γ ↦ f (t • x)) ‖f‖ (norm_nonneg f)
    (fun t ↦ f.norm_coe_le_norm (t • x))

@[simp]
theorem regularPointDiagonal_apply (x : X) (f : C(X, ℂ)) (v : CrossedPointL2 Γ) (t : Γ) :
    regularPointDiagonal x f v t = f (t • x) * v t :=
  rfl

theorem norm_regularPointDiagonal_le (x : X) (f : C(X, ℂ)) :
    ‖regularPointDiagonal (Γ := Γ) x f‖ ≤ ‖f‖ :=
  norm_boundedComplexDiagonal_le (fun t : Γ ↦ f (t • x)) ‖f‖ (norm_nonneg f)
    (fun t ↦ f.norm_coe_le_norm (t • x))

/-- The operator acts on the basis vector at `t` by the scalar `f (t • x)`. -/
theorem regularPointDiagonal_apply_single [DecidableEq Γ] (x : X) (f : C(X, ℂ)) (t : Γ) :
    regularPointDiagonal x f (lp.single 2 t (1 : ℂ)) =
      f (t • x) • lp.single 2 t (1 : ℂ) := by
  apply lp.ext
  funext i
  change regularPointDiagonal x f (lp.single 2 t (1 : ℂ)) i =
    (f (t • x) • (lp.single 2 t (1 : ℂ) : CrossedPointL2 Γ)) i
  rw [regularPointDiagonal_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = t
  · subst i
    rfl
  · simp only [lp.single_apply_ne (E := fun _ : Γ => ℂ) 2 t (1 : ℂ) hi, mul_zero]

end Papers.DixmierSpectra260926319v2.Certificate
