module

public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularCovariance
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedProduct

/-!
# The finite-sum norm model

The regular monomials form a multiplicative set stable under adjoint.
Their linear span is the algebraic core of the concrete reduced product,
and its norm is the supremum of the norms of the point representations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped CStarAlgebra ENNReal Pointwise

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]

local notation "A" => ReducedPointCrossedAmbient Γ X
local notation "C₀" => reducedPointCrossedCoefficients Γ X
local notation "U" => fun g : Γ => Subtype.val (reducedPointCrossedShift Γ X g)

/-- The family of regular representations computes the norm of every element. -/
theorem reducedPointCrossed_norm_eq_iSup (b : ReducedPointCrossedProduct Γ X) :
    ‖b‖ = ⨆ x : X, ‖reducedPointCrossedRepresentation Γ X x b‖ :=
  lp.norm_eq_ciSup b.val

theorem reducedPointCrossedShift_one : (U (1 : Γ) : A) = 1 := by
  apply lp.ext
  funext x
  apply crossedPointL2_operator_ext
  intro v t
  change regularPointLeftShift Γ (1 : Γ) v t = v t
  simp only [regularPointLeftShift_apply, inv_one, one_mul]

theorem reducedPointCrossedShift_mul (g h : Γ) : (U (g * h) : A) = U g * U h := by
  apply lp.ext
  funext x
  apply crossedPointL2_operator_ext
  intro v t
  change regularPointLeftShift Γ (g * h) v t =
    regularPointLeftShift Γ g (regularPointLeftShift Γ h v) t
  simp only [regularPointLeftShift_apply, mul_inv_rev, mul_assoc]

theorem reducedPointCrossedShift_star (g : Γ) : star (U g : A) = U g⁻¹ := by
  have hu : star (U g : A) * U g = 1 :=
    Unitary.coe_star_mul_self (reducedPointCrossedShift Γ X g)
  calc
    star (U g : A) = star (U g) * 1 := (mul_one _).symm
    _ = star (U g) * U (g * g⁻¹) := by rw [mul_inv_cancel, reducedPointCrossedShift_one]
    _ = (star (U g) * U g) * U g⁻¹ := by rw [reducedPointCrossedShift_mul, mul_assoc]
    _ = U g⁻¹ := by rw [hu, one_mul]

variable [ContinuousConstSMul Γ X]

/-- Covariance in the bounded product of the regular representations. -/
theorem reducedPointCrossedShift_covariant (g : Γ) (f : C(X, ℂ)) :
    (U g : A) * C₀ f = C₀ (crossedPointCoefficientTranslate g f) * U g := by
  apply lp.ext
  funext x
  apply ContinuousLinearMap.ext
  intro v
  change regularPointLeftShift Γ g (regularPointDiagonal x f v) =
    regularPointDiagonal x (crossedPointCoefficientTranslate g f)
      (regularPointLeftShift Γ g v)
  exact regularPointLeftShift_covariant x g f v

/-- A coefficient followed by its regular shift. -/
noncomputable def reducedPointCrossedMonomial (f : C(X, ℂ)) (g : Γ) : A :=
  C₀ f * U g

theorem reducedPointCrossedMonomial_mul (f h : C(X, ℂ)) (g k : Γ) :
    reducedPointCrossedMonomial f g * reducedPointCrossedMonomial h k =
      reducedPointCrossedMonomial (f * crossedPointCoefficientTranslate g h) (g * k) := by
  unfold reducedPointCrossedMonomial
  calc
    (C₀ f * U g) * (C₀ h * U k) = C₀ f * ((U g * C₀ h) * U k) := by
      simp only [mul_assoc]
    _ = (C₀ f * C₀ (crossedPointCoefficientTranslate g h)) * (U g * U k) := by
      rw [reducedPointCrossedShift_covariant]
      simp only [mul_assoc]
    _ = _ := by rw [map_mul C₀ f (crossedPointCoefficientTranslate g h), reducedPointCrossedShift_mul]

theorem reducedPointCrossedMonomial_star (f : C(X, ℂ)) (g : Γ) :
    star (reducedPointCrossedMonomial f g) =
      reducedPointCrossedMonomial (crossedPointCoefficientTranslate g⁻¹ (star f)) g⁻¹ := by
  unfold reducedPointCrossedMonomial
  rw [star_mul, ← map_star C₀ f, reducedPointCrossedShift_star,
    reducedPointCrossedShift_covariant]

/-- The monoid of regular monomials in the ambient bounded product. -/
noncomputable def reducedPointCrossedMonomialSubmonoid : Submonoid A where
  carrier := {a | ∃ (f : C(X, ℂ)) (g : Γ), reducedPointCrossedMonomial f g = a}
  one_mem' := ⟨1, 1, by simp only [reducedPointCrossedMonomial, map_one,
    reducedPointCrossedShift_one, mul_one]⟩
  mul_mem' := by
    rintro a b ⟨f, g, rfl⟩ ⟨h, k, rfl⟩
    exact ⟨f * crossedPointCoefficientTranslate g h, g * k,
      (reducedPointCrossedMonomial_mul f h g k).symm⟩

/-- Each element of the concrete reduced product is a norm limit of
finite linear combinations of the regular monomials. -/
theorem reducedPointCrossed_mem_closure_span_monomials (b : ReducedPointCrossedProduct Γ X) :
    b.val ∈ closure (Submodule.span ℂ
      ((reducedPointCrossedMonomialSubmonoid (Γ := Γ) (X := X) : Submonoid A) : Set A) :
        Set A) := by
  let generators : Set A := Set.range C₀ ∪ Set.range U
  let M : Submonoid A := reducedPointCrossedMonomialSubmonoid (Γ := Γ) (X := X)
  have hg : generators ⊆ M := by
    rintro a (⟨f, rfl⟩ | ⟨g, rfl⟩)
    · exact ⟨f, 1, by simp only [reducedPointCrossedMonomial,
        reducedPointCrossedShift_one, mul_one]⟩
    · exact ⟨1, g, by simp only [reducedPointCrossedMonomial, map_one, one_mul]⟩
  have hstar : ∀ a ∈ M, star a ∈ M := by
    rintro _ ⟨f, g, rfl⟩
    exact ⟨crossedPointCoefficientTranslate g⁻¹ (star f), g⁻¹,
      (reducedPointCrossedMonomial_star f g).symm⟩
  have hclosure : Submonoid.closure (generators ∪ star generators) ≤ M := by
    apply Submonoid.closure_le.mpr
    rintro a (ha | ha)
    · exact hg ha
    · have ha' : star a ∈ generators := ha
      simpa only [SetLike.mem_coe, star_star] using hstar (star a) (hg ha')
  have hspan : (StarAlgebra.adjoin ℂ generators).toSubalgebra.toSubmodule ≤
      Submodule.span ℂ (M : Set A) := by
    rw [StarAlgebra.adjoin_eq_span]
    exact Submodule.span_mono hclosure
  have hb : b.val ∈ closure ((StarAlgebra.adjoin ℂ generators).toSubalgebra.toSubmodule :
      Set A) := b.property
  exact closure_mono hspan hb

end Papers.DixmierSpectra260926319v2.Certificate
