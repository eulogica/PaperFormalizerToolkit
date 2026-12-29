module

public import Toolkit.Foundations.Operator.FiniteSections
public import Papers.DixmierSpectra260926319v2.Certificate.RegularHilbertCovariance
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The norm of the regular operators through finite matrices

Let Γ act on a C*-algebra A by α. For a finitely supported function a from Γ to A and a finite set
K, form the matrix over A with the entries α(s)⁻¹(a(s t⁻¹)) for s, t in K. For each faithful
representation of A, the norm of the regular operator of a is the supremum of the norms of these
matrices. So it does not depend on the faithful representation, and an equivariant *-homomorphism
does not increase it. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open scoped CStarAlgebra ENNReal

variable {Γ : Type*} [Group Γ] {A : Type*} [NonUnitalCStarAlgebra A]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Evaluation of a square-summable function at a point. -/
def regularEval (t : Γ) : RegularHilbertL2 Γ H →ₗ[ℂ] H where
  toFun F := F t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Group Γ] [CompleteSpace H] in
lemma hasSum_norm_regularEval (F : RegularHilbertL2 Γ H) :
    HasSum (fun t ↦ ‖regularEval t F‖ ^ 2) (‖F‖ ^ 2) := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) F
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1
  exact h1

omit [Group Γ] [CompleteSpace H] in
lemma exists_regularEval_eq (K : Finset Γ) (x : Γ → H) (hx : ∀ t ∉ K, x t = 0) :
    ∃ F : RegularHilbertL2 Γ H, ∀ t, regularEval t F = x t := by
  classical
  refine ⟨∑ t ∈ K, lp.single 2 t (x t), fun t ↦ ?_⟩
  rw [map_sum]
  change ∑ s ∈ K, (lp.single 2 s (x s) : RegularHilbertL2 Γ H) t = x t
  by_cases ht : t ∈ K
  · rw [Finset.sum_eq_single_of_mem t ht fun s _ hs ↦ lp.single_apply_ne _ _ _ hs.symm,
      lp.single_apply_self]
  · rw [hx t ht]
    exact Finset.sum_eq_zero fun s hs ↦ lp.single_apply_ne _ _ _ fun h ↦ ht (h ▸ hs)

/-- The operator of a finitely supported function, evaluated at a point. -/
lemma regularHilbertFiniteOperator_eval (α : Γ →* (A →⋆ₙₐ[ℂ] A)) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (a : Γ →₀ A) (F : RegularHilbertL2 Γ H) (s : Γ) :
    regularEval s (regularHilbertFiniteOperator α π a F) =
      ∑ g ∈ a.support, π (α s⁻¹ (a g)) (regularEval (g⁻¹ * s) F) := by
  rw [regularHilbertFiniteOperator_apply_sum, Finsupp.sum, sum_apply, map_sum]
  rfl

/-- The entries of the regular operator of a finitely supported function. -/
noncomputable def regularEntry (α : Γ →* (A →⋆ₙₐ[ℂ] A)) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : Γ →₀ A)
    (s g : Γ) : H →L[ℂ] H := π (α s⁻¹ (a g))

lemma regularEntry_eq_zero (α : Γ →* (A →⋆ₙₐ[ℂ] A)) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : Γ →₀ A)
    (s g : Γ) (hg : g ∉ a.support) : regularEntry α π a s g = 0 := by
  rw [regularEntry, Finsupp.notMem_support_iff.mp hg, map_zero, map_zero]

/-- The matrix over A with the entries α(s)⁻¹(a(s t⁻¹)), for s and t in a finite set. -/
def coefficientSection (α : Γ →* (A →⋆ₙₐ[ℂ] A)) (a : Γ →₀ A) (K : Finset Γ) : CStarMatrix K K A :=
  sectionMatrix (fun s g ↦ α s⁻¹ (a g)) K

lemma mapNA_injective {n A B : Type*} [Fintype n] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {f : A →⋆ₙₐ[ℂ] B} (hf : Function.Injective f) :
    Function.Injective (CStarMatrix.mapₙₐ (n := n) f) := fun _ _ h ↦
  CStarMatrix.ext fun i j ↦ hf (congrFun (congrFun h i) j)

lemma norm_matrixOperatorFun_map [PartialOrder A] [StarOrderedRing A] {n : Type*}
    [Fintype n] {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hπ : Function.Injective π) (M : CStarMatrix n n A) : ‖matrixOperatorFun (M.map π)‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map ((matrixOperator H n).comp (CStarMatrix.mapₙₐ π))
    (matrixOperator_injective.comp (mapNA_injective hπ)) M

lemma norm_matrixOperatorFun_regularEntry [PartialOrder A] [StarOrderedRing A]
    (α : Γ →* (A →⋆ₙₐ[ℂ] A)) {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (a : Γ →₀ A) (K : Finset Γ) :
    ‖matrixOperatorFun (sectionMatrix (regularEntry α π a) K)‖ = ‖coefficientSection α a K‖ :=
  norm_matrixOperatorFun_map hπ (coefficientSection α a K)

variable (α : Γ →* (A →⋆ₙₐ[ℂ] A)) {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)

section Order

variable [PartialOrder A] [StarOrderedRing A]

include hπ

/-- The regular operator has norm at most c if the finite matrices have norm at most c. -/
theorem norm_regularHilbertFiniteOperator_le (a : Γ →₀ A) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ K : Finset Γ, ‖coefficientSection α a K‖ ≤ c) :
    ‖regularHilbertFiniteOperator α π a‖ ≤ c := by
  have h1 := regularHilbertFiniteOperator_eval α π a
  generalize regularHilbertFiniteOperator α π a = T at h1 ⊢
  have h2 := norm_le_of_sectionMatrix (V := RegularHilbertL2 Γ H) (val := regularEval) (T := T)
    (S := a.support) (b := regularEntry α π a) hasSum_norm_regularEval
    (regularEntry_eq_zero α π a) h1 hc
  refine h2 fun K ↦ ?_
  rw [norm_matrixOperatorFun_regularEntry α hπ]
  exact h K

/-- The norms of the finite matrices are at most the norm of the regular operator. -/
theorem norm_coefficientSection_le (a : Γ →₀ A) (K : Finset Γ) :
    ‖coefficientSection α a K‖ ≤ ‖regularHilbertFiniteOperator α π a‖ := by
  rw [← norm_matrixOperatorFun_regularEntry α hπ]
  have h1 := regularHilbertFiniteOperator_eval α π a
  generalize regularHilbertFiniteOperator α π a = T at h1 ⊢
  exact norm_sectionMatrix_le (V := RegularHilbertL2 Γ H) (val := regularEval) (T := T)
    (S := a.support) (b := regularEntry α π a) hasSum_norm_regularEval
    (regularEntry_eq_zero α π a) h1 exists_regularEval_eq K

end Order

section Functorial

variable {B : Type*} [NonUnitalCStarAlgebra B] {H' : Type*} [NormedAddCommGroup H']
  [InnerProductSpace ℂ H'] [CompleteSpace H'] {β : Γ →* (B →⋆ₙₐ[ℂ] B)}
  {ρ : B →⋆ₙₐ[ℂ] (H' →L[ℂ] H')} (hρ : Function.Injective ρ) {f : A →⋆ₙₐ[ℂ] B}
  (hf : ∀ g a, f (α g a) = β g (f a))

include hf in
lemma coefficientSection_map (a : Γ →₀ A) (K : Finset Γ) :
    coefficientSection β (a.mapRange f (map_zero f)) K =
      CStarMatrix.mapₙₐ f (coefficientSection α a K) :=
  CStarMatrix.ext fun s t ↦ (hf (s : Γ)⁻¹ (a (s * (t : Γ)⁻¹))).symm

include hπ hρ hf

/-- An equivariant *-homomorphism does not increase the norm of the regular operators. -/
theorem norm_regularHilbertFiniteOperator_mapRange_le (a : Γ →₀ A) :
    ‖regularHilbertFiniteOperator β ρ (a.mapRange f (map_zero f))‖ ≤
      ‖regularHilbertFiniteOperator α π a‖ := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  refine norm_regularHilbertFiniteOperator_le β hρ _ (norm_nonneg _) fun K ↦ ?_
  rw [coefficientSection_map α hf]
  exact (NonUnitalStarAlgHom.norm_apply_le _ _).trans (norm_coefficientSection_le α hπ a K)

/-- An injective equivariant *-homomorphism preserves the norm of the regular operators. -/
theorem norm_regularHilbertFiniteOperator_mapRange (hfi : Function.Injective f) (a : Γ →₀ A) :
    ‖regularHilbertFiniteOperator β ρ (a.mapRange f (map_zero f))‖ =
      ‖regularHilbertFiniteOperator α π a‖ := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  refine le_antisymm (norm_regularHilbertFiniteOperator_mapRange_le α hπ hρ hf a) ?_
  refine norm_regularHilbertFiniteOperator_le α hπ _ (norm_nonneg _) fun K ↦ ?_
  have h1 : ‖CStarMatrix.mapₙₐ f (coefficientSection α a K)‖ = ‖coefficientSection α a K‖ :=
    NonUnitalStarAlgHom.norm_map _ (mapNA_injective hfi) _
  rw [← h1, ← coefficientSection_map α hf]
  exact norm_coefficientSection_le β hρ _ K

end Functorial

end Papers.DixmierSpectra260926319v2.Certificate
