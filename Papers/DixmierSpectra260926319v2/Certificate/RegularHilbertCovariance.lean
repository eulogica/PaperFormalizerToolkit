module

public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularShifts
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra

/-!
# The regular operators for an action on a C*-algebra

For a representation of the coefficient algebra on a Hilbert space, the
regular coefficient acts diagonally on its Hilbert sum over the group.
The left regular shifts and the diagonal operators satisfy the covariance
identity. Finite crossed-product sums act by the resulting finite operator
sums.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped CStarAlgebra ENNReal

/-- The Hilbert sum over the group with a Hilbert-space fiber. -/
abbrev RegularHilbertL2 (Γ H : Type*) [NormedAddCommGroup H] := lp (fun _ : Γ => H) 2

variable {Γ H : Type*} [NormedAddCommGroup H]

local notation "L2H" => RegularHilbertL2 Γ H
local notation "OpH" => H →L[ℂ] H
local notation "OpL2" => L2H →L[ℂ] L2H

section HilbertSumOperators

variable [NormedSpace ℂ H]

theorem regularOperatorDiagonal_coordinate_bound (D : Γ → OpH) {M : ℝ}
    (hM : 0 ≤ M) (hD : ∀ t, ‖D t‖ ≤ M) (v : L2H) (t : Γ) :
    ‖D t (v t)‖ ≤ ‖((M : ℂ) • v) t‖ := by
  change ‖D t (v t)‖ ≤ ‖(M : ℂ) • v t‖
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM]
  exact (ContinuousLinearMap.le_opNorm (D t) (v t)).trans
    (mul_le_mul_of_nonneg_right (hD t) (norm_nonneg (v t)))

/-- A uniformly bounded operator diagonal on the algebraic module of square-summable vectors. -/
def regularOperatorDiagonalLinear (D : Γ → OpH) (M : ℝ)
    (hM : 0 ≤ M) (hD : ∀ t, ‖D t‖ ≤ M) : L2H →ₗ[ℂ] L2H where
  toFun v := ⟨fun t => D t (v t), (lp.memℓp ((M : ℂ) • v)).mono'
    (regularOperatorDiagonal_coordinate_bound D hM hD v)⟩
  map_add' v w := by
    apply lp.ext
    funext t
    exact map_add (D t) (v t) (w t)
  map_smul' c v := by
    apply lp.ext
    funext t
    exact map_smul (D t) c (v t)

/-- A uniformly bounded family acts by coordinatewise operators on the Hilbert sum. -/
def regularOperatorDiagonal (D : Γ → OpH) (M : ℝ)
    (hM : 0 ≤ M) (hD : ∀ t, ‖D t‖ ≤ M) : OpL2 :=
  (regularOperatorDiagonalLinear D M hM hD).mkContinuous M fun v => calc
    ‖regularOperatorDiagonalLinear D M hM hD v‖ ≤ ‖(M : ℂ) • v‖ :=
      lp.norm_mono (p := 2) (by simp) (regularOperatorDiagonal_coordinate_bound D hM hD v)
    _ ≤ M * ‖v‖ := by
      simpa only [Complex.norm_real, Real.norm_of_nonneg hM] using
        (lp.norm_const_smul_le (p := 2) (by simp) (M : ℂ) v)

@[simp]
theorem regularOperatorDiagonal_apply (D : Γ → OpH) (M : ℝ)
    (hM : 0 ≤ M) (hD : ∀ t, ‖D t‖ ≤ M) (v : L2H) (t : Γ) :
    regularOperatorDiagonal D M hM hD v t = D t (v t) :=
  rfl

theorem norm_regularOperatorDiagonal_le (D : Γ → OpH) (M : ℝ)
    (hM : 0 ≤ M) (hD : ∀ t, ‖D t‖ ≤ M) :
    ‖regularOperatorDiagonal D M hM hD‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  calc
    ‖regularOperatorDiagonal D M hM hD v‖ ≤ ‖(M : ℂ) • v‖ := by
      apply lp.norm_mono (p := 2) (by simp)
      intro t
      rw [regularOperatorDiagonal_apply]
      exact regularOperatorDiagonal_coordinate_bound D hM hD v t
    _ ≤ M * ‖v‖ := by
      simpa only [Complex.norm_real, Real.norm_of_nonneg hM] using
        (lp.norm_const_smul_le (p := 2) (by simp) (M : ℂ) v)

/-- Permute the coordinates of a vector in the Hilbert sum. -/
def regularHilbertL2Reindex (e : Γ ≃ Γ) (v : L2H) : L2H :=
  ⟨fun t => v (e t), memℓp_gen <|
    (e.summable_iff (f := fun t => ‖v t‖ ^ (2 : ℝ≥0∞).toReal)).mpr
      ((lp.memℓp v).summable regularPointL2_two_pos)⟩

@[simp]
theorem regularHilbertL2Reindex_apply (e : Γ ≃ Γ) (v : L2H) (t : Γ) :
    regularHilbertL2Reindex e v t = v (e t) :=
  rfl

/-- Coordinate reindexing is a linear isometric equivalence. -/
def regularHilbertL2ReindexIso (e : Γ ≃ Γ) : L2H ≃ₗᵢ[ℂ] L2H where
  toFun := regularHilbertL2Reindex e
  invFun := regularHilbertL2Reindex e.symm
  left_inv v := by
    apply lp.ext
    funext t
    simp only [regularHilbertL2Reindex_apply, e.apply_symm_apply]
  right_inv v := by
    apply lp.ext
    funext t
    simp only [regularHilbertL2Reindex_apply, e.symm_apply_apply]
  map_add' v w := by
    apply lp.ext
    funext t
    rfl
  map_smul' c v := by
    apply lp.ext
    funext t
    rfl
  norm_map' v := by
    change ‖regularHilbertL2Reindex e v‖ = ‖v‖
    simp only [lp.norm_eq_tsum_rpow regularPointL2_two_pos, regularHilbertL2Reindex_apply]
    rw [e.tsum_eq (fun t => ‖v t‖ ^ (2 : ℝ≥0∞).toReal)]

variable [Group Γ]

/-- The left regular shift on the Hilbert sum. -/
def regularHilbertShift (g : Γ) : OpL2 :=
  ((regularHilbertL2ReindexIso (H := H) (Equiv.mulLeft g⁻¹) :
    L2H ≃ₗᵢ[ℂ] L2H) : OpL2)

@[simp]
theorem regularHilbertShift_apply (g t : Γ) (v : L2H) :
    regularHilbertShift g v t = v (g⁻¹ * t) :=
  rfl

theorem regularHilbertShift_mul (g h : Γ) :
    regularHilbertShift (H := H) (g * h) =
      regularHilbertShift g * regularHilbertShift h := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext t
  change v ((g * h)⁻¹ * t) = v (h⁻¹ * (g⁻¹ * t))
  rw [mul_inv_rev, mul_assoc]

end HilbertSumOperators

section Coefficients

variable [Group Γ] {A : Type*} [NonUnitalCStarAlgebra A]
  [InnerProductSpace ℂ H] [CompleteSpace H]

theorem regularHilbertShift_star (g : Γ) :
    star (regularHilbertShift (H := H) g) = regularHilbertShift g⁻¹ := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  simp only [lp.inner_eq_tsum, regularHilbertShift_apply, inv_inv]
  have h := (Equiv.mulLeft g).tsum_eq
    (fun t : Γ => inner ℂ (v t) (w (g⁻¹ * t)))
  change (∑' t : Γ, inner ℂ (v (g * t)) (w (g⁻¹ * (g * t)))) =
    ∑' t : Γ, inner ℂ (v t) (w (g⁻¹ * t)) at h
  simpa only [inv_mul_cancel_left] using h

/-- The regular coefficient representation uses inverse translates at
the corresponding coordinate of the Hilbert sum. -/
def regularHilbertCoefficient (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) (a : A) : OpL2 :=
  regularOperatorDiagonal (fun t : Γ => π (α t⁻¹ a)) ‖a‖ (norm_nonneg a) fun t =>
    (NonUnitalStarAlgHom.norm_apply_le π (α t⁻¹ a)).trans
      (NonUnitalStarAlgHom.norm_apply_le (α t⁻¹) a)

@[simp]
theorem regularHilbertCoefficient_apply (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) (a : A) (v : L2H) (t : Γ) :
    regularHilbertCoefficient α π a v t = π (α t⁻¹ a) (v t) :=
  rfl

theorem regularHilbertCoefficient_mul (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) (a b : A) :
    regularHilbertCoefficient α π (a * b) =
      regularHilbertCoefficient α π a * regularHilbertCoefficient α π b := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext t
  change π (α t⁻¹ (a * b)) (v t) = π (α t⁻¹ a) (π (α t⁻¹ b) (v t))
  rw [map_mul, map_mul]
  rfl

theorem regularHilbertCoefficient_star (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) (a : A) :
    regularHilbertCoefficient α π (star a) = star (regularHilbertCoefficient α π a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  simp only [lp.inner_eq_tsum]
  apply tsum_congr
  intro t
  simp only [regularHilbertCoefficient_apply, map_star, ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint_inner_left (π (α t⁻¹ a)) (w t) (v t)

/-- Algebraic covariance for the regular representation of an action. -/
theorem regularHilbertShift_mul_coefficient (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) (g : Γ) (a : A) :
    regularHilbertShift g * regularHilbertCoefficient α π a =
      regularHilbertCoefficient α π (α g a) * regularHilbertShift g := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext t
  change π (α (g⁻¹ * t)⁻¹ a) (v (g⁻¹ * t)) = π (α t⁻¹ (α g a)) (v (g⁻¹ * t))
  have h : α (g⁻¹ * t)⁻¹ = α t⁻¹ * α g := by
    rw [mul_inv_rev, inv_inv, map_mul]
  rw [h]
  rfl

/-- The coefficient part of the regular representation as a complex linear map. -/
def regularHilbertCoefficientLinear (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) : A →ₗ[ℂ] OpL2 where
  toFun := regularHilbertCoefficient α π
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext t
    change π (α t⁻¹ (a + b)) (v t) = π (α t⁻¹ a) (v t) + π (α t⁻¹ b) (v t)
    simp only [map_add, ContinuousLinearMap.add_apply]
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext t
    change π (α t⁻¹ (c • a)) (v t) = c • π (α t⁻¹ a) (v t)
    simp only [map_smul, ContinuousLinearMap.smul_apply]

/-- The regular operator attached to a finitely supported coefficient function. -/
def regularHilbertFiniteOperator (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) : (Γ →₀ A) →ₗ[ℂ] OpL2 :=
  Finsupp.lsum ℂ fun g =>
    (LinearMap.mulRight ℂ (regularHilbertShift g)).comp (regularHilbertCoefficientLinear α π)

@[simp]
theorem regularHilbertFiniteOperator_single [DecidableEq Γ]
    (α : Γ →* (A →⋆ₙₐ[ℂ] A)) (π : A →⋆ₙₐ[ℂ] OpH) (g : Γ) (a : A) :
    regularHilbertFiniteOperator α π (Finsupp.single g a) =
      regularHilbertCoefficient α π a * regularHilbertShift g := by
  rw [regularHilbertFiniteOperator, Finsupp.lsum_single]
  rfl

theorem regularHilbertFiniteOperator_apply_sum (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) (a : Γ →₀ A) :
    regularHilbertFiniteOperator α π a =
      a.sum (fun g b => regularHilbertCoefficient α π b * regularHilbertShift g) := by
  rw [regularHilbertFiniteOperator, Finsupp.lsum_apply]
  rfl

/-- Multiplication on two regular monomials implements the crossed-product rule. -/
theorem regularHilbertMonomial_mul (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) (g h : Γ) (a b : A) :
    (regularHilbertCoefficient α π a * regularHilbertShift g) *
      (regularHilbertCoefficient α π b * regularHilbertShift h) =
    regularHilbertCoefficient α π (a * α g b) * regularHilbertShift (g * h) := by
  calc
    _ = regularHilbertCoefficient α π a *
        ((regularHilbertShift g * regularHilbertCoefficient α π b) * regularHilbertShift h) := by
      simp only [mul_assoc]
    _ = (regularHilbertCoefficient α π a * regularHilbertCoefficient α π (α g b)) *
        (regularHilbertShift g * regularHilbertShift h) := by
      rw [regularHilbertShift_mul_coefficient]
      simp only [mul_assoc]
    _ = _ := by rw [regularHilbertCoefficient_mul, regularHilbertShift_mul]

/-- The twisted convolution of two finite coefficient functions. -/
def regularFiniteConvolution [DecidableEq Γ] (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (a b : Γ →₀ A) : Γ →₀ A :=
  a.sum fun g a₀ => b.sum fun h b₀ => Finsupp.single (g * h) (a₀ * α g b₀)

/-- The regular operator map takes twisted convolution to operator multiplication. -/
theorem regularHilbertFiniteOperator_convolution [DecidableEq Γ]
    (α : Γ →* (A →⋆ₙₐ[ℂ] A)) (π : A →⋆ₙₐ[ℂ] OpH) (a b : Γ →₀ A) :
    regularHilbertFiniteOperator α π (regularFiniteConvolution α a b) =
      regularHilbertFiniteOperator α π a * regularHilbertFiniteOperator α π b := by
  rw [regularHilbertFiniteOperator_apply_sum α π a, regularHilbertFiniteOperator_apply_sum α π b]
  simp only [regularFiniteConvolution, Finsupp.sum, map_sum, regularHilbertFiniteOperator_single,
    Finset.sum_mul, Finset.mul_sum, regularHilbertMonomial_mul]
  exact Finset.sum_comm

/-- The finitely supported crossed-product involution. -/
def regularFiniteInvolution [DecidableEq Γ] (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (a : Γ →₀ A) : Γ →₀ A :=
  a.sum fun g a₀ => Finsupp.single g⁻¹ (α g⁻¹ (star a₀))

theorem regularHilbertMonomial_star (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) (g : Γ) (a : A) :
    star (regularHilbertCoefficient α π a * regularHilbertShift g) =
      regularHilbertCoefficient α π (α g⁻¹ (star a)) * regularHilbertShift g⁻¹ := by
  rw [star_mul, regularHilbertShift_star, ← regularHilbertCoefficient_star,
    regularHilbertShift_mul_coefficient]

theorem regularHilbertFiniteOperator_involution [DecidableEq Γ]
    (α : Γ →* (A →⋆ₙₐ[ℂ] A)) (π : A →⋆ₙₐ[ℂ] OpH) (a : Γ →₀ A) :
    regularHilbertFiniteOperator α π (regularFiniteInvolution α a) =
      star (regularHilbertFiniteOperator α π a) := by
  rw [regularHilbertFiniteOperator_apply_sum α π a]
  simp only [regularFiniteInvolution, Finsupp.sum, map_sum, star_sum,
    regularHilbertFiniteOperator_single, regularHilbertMonomial_star]

/-- The algebra of finite regular operator sums in the given representation. -/
def regularHilbertFiniteRange [DecidableEq Γ] (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) : NonUnitalStarSubalgebra ℂ OpL2 where
  carrier := Set.range (regularHilbertFiniteOperator α π)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ a b⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨c • a, map_smul _ c a⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨regularFiniteConvolution α a b, regularHilbertFiniteOperator_convolution α π a b⟩
  star_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨regularFiniteInvolution α a, regularHilbertFiniteOperator_involution α π a⟩

/-- The norm-closed regular operator algebra in this representation. -/
def regularHilbertOperatorClosure [DecidableEq Γ] (α : Γ →* (A →⋆ₙₐ[ℂ] A))
    (π : A →⋆ₙₐ[ℂ] OpH) : NonUnitalStarSubalgebra ℂ OpL2 :=
  (regularHilbertFiniteRange α π).topologicalClosure

instance regularHilbertOperatorClosure_isClosed [DecidableEq Γ]
    (α : Γ →* (A →⋆ₙₐ[ℂ] A)) (π : A →⋆ₙₐ[ℂ] OpH) :
    IsClosed (regularHilbertOperatorClosure α π : Set OpL2) :=
  (regularHilbertFiniteRange α π).isClosed_topologicalClosure

instance regularHilbertOperatorClosure_nonUnitalCStarAlgebra [DecidableEq Γ]
    (α : Γ →* (A →⋆ₙₐ[ℂ] A)) (π : A →⋆ₙₐ[ℂ] OpH) :
    NonUnitalCStarAlgebra (regularHilbertOperatorClosure α π) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _

end Coefficients

#print axioms regularHilbertShift_mul_coefficient
#print axioms regularHilbertFiniteOperator_single
#print axioms regularHilbertFiniteOperator_convolution

end Papers.DixmierSpectra260926319v2.Certificate
