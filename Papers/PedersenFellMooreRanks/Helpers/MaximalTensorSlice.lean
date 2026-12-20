module
public import Papers.PedersenFellMooreRanks.Helpers.MaximalCStarTensorProduct
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Algebra.Star.NonUnitalSubalgebra

/-!
# Scalar slice maps on a nonunital maximal tensor product
-/

@[expose] public section

universe u v
namespace Papers.PedersenFellMooreRanks
open Set
open scoped CStarAlgebra
variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- For a complex-valued nonunital *-homomorphism χ on B,
[there is a nonunital *-homomorphism from the maximal tensor product of A and B to A
that sends the elementary tensor of a and b to a multiplied by the scalar χ evaluated at b](goal). -/
lemma maximalTensorSlice_exists (χ : B →⋆ₙₐ[ℂ] ℂ) :
    ∃ p : MaximalCStarTensorProduct (A := A) (B := B) →⋆ₙₐ[ℂ] A,
      ∀ a b, p (maximalCStarTensorProductElementary a b) = χ b • a := by
  let φ : A →⋆ₙₐ[ℂ] Unitization ℂ A := Unitization.inrNonUnitalStarAlgHom ℂ A
  let ψ : B →⋆ₙₐ[ℂ] Unitization ℂ A :=
    (StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom.comp χ
  have hcomm (a : A) (b : B) : φ a * ψ b = ψ b * φ a := by
    exact (Algebra.commutes (χ b) (φ a)).symm
  obtain ⟨F, hF, _⟩ := maximalCStarTensorProduct_universal φ ψ hcomm
  have hFelem (a : A) (b : B) : F (maximalCStarTensorProductElementary a b) =
      ((χ b • a : A) : Unitization ℂ A) := by
    rw [hF]
    change (a : Unitization ℂ A) * algebraMap ℂ (Unitization ℂ A) (χ b) = _
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    exact (Unitization.inr_smul ℂ (χ b) a).symm
  let S : Submodule ℂ (MaximalCStarTensorProduct (A := A) (B := B)) :=
    LinearMap.ker ((Unitization.fstHom ℂ A).toLinearMap.comp
      (F : MaximalCStarTensorProduct (A := A) (B := B) →ₗ[ℂ] Unitization ℂ A))
  have hSclosed : IsClosed (S : Set (MaximalCStarTensorProduct (A := A) (B := B))) := by
    change IsClosed {x | (F x).fst = 0}
    exact isClosed_eq (Unitization.continuous_fst.comp (map_continuous F)) continuous_const
  have hspan : Submodule.span ℂ (Set.range (fun ab : A × B ↦
      maximalCStarTensorProductElementary ab.1 ab.2)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro x ⟨⟨a,b⟩, rfl⟩
    change (F (maximalCStarTensorProductElementary a b)).fst = 0
    rw [hFelem]
    exact Unitization.fst_inr ℂ _
  have hzero (x : MaximalCStarTensorProduct (A := A) (B := B)) : (F x).fst = 0 := by
    have hclosure := closure_minimal hspan hSclosed
    apply hclosure
    unfold maximalCStarTensorProductElementary
    rw [(maximalCStarTensorProductData (A := A) (B := B)).dense_span.closure_eq]
    exact mem_univ x
  let p : MaximalCStarTensorProduct (A := A) (B := B) →⋆ₙₐ[ℂ] A := {
    toFun := fun x ↦ (F x).snd
    map_zero' := by simp
    map_add' := by intro x y; simp
    map_mul' := by intro x y; simp [Unitization.snd_mul, hzero]
    map_smul' := by intro c x; simp
    map_star' := by intro x; simp only [map_star, Unitization.snd_star] }
  refine ⟨p, ?_⟩
  intro a b
  change (F (maximalCStarTensorProductElementary a b)).snd = _
  rw [hFelem]
  exact Unitization.snd_inr ℂ _

end Papers.PedersenFellMooreRanks
