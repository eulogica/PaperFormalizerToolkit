module

public import Toolkit.Staging.CStarTensorNorms.LeastNorm
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Faithful representations

The Hilbert sum of a family of representations of a C*-algebra is a representation. The sum of the
cyclic representations of all quasi-states is faithful. This is the theorem of Gelfand and Naimark.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open Toolkit.Tricks.Analysis.Normed
open scoped InnerProductSpace CStarAlgebra

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A] {ι : Type v} {H : ι → Type w}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

/-- [The operator of a on the Hilbert sum of a family of representations](goal). -/
noncomputable def hilbertSumOperator (π : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i)) (a : A) :
    lp H 2 →L[ℂ] lp H 2 :=
  lp.mapCLM 2 (fun i ↦ π i a) (norm_nonneg a) fun i ↦ NonUnitalStarAlgHom.norm_apply_le (π i) a

lemma hilbertSumOperator_apply (π : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i)) (a : A) (v : lp H 2) (i : ι) :
    hilbertSumOperator π a v i = π i a (v i) := rfl

/-- **The Hilbert sum of representations**: [the representation on the Hilbert sum of a
family](goal). -/
noncomputable def hilbertSumRepresentation (π : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i)) :
    A →⋆ₙₐ[ℂ] (lp H 2 →L[ℂ] lp H 2) where
  toFun := hilbertSumOperator π
  map_smul' c a := by
    ext v i
    change π i (c • a) (v i) = c • π i a (v i)
    rw [map_smul]
    rfl
  map_zero' := by
    ext v i
    change π i 0 (v i) = 0
    rw [map_zero]
    rfl
  map_add' a b := by
    ext v i
    change π i (a + b) (v i) = π i a (v i) + π i b (v i)
    rw [map_add]
    rfl
  map_mul' a b := by
    ext v i
    change π i (a * b) (v i) = π i a (π i b (v i))
    rw [map_mul]
    rfl
  map_star' a := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun v w ↦ ?_
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun i ↦ ?_
    rw [hilbertSumOperator_apply, hilbertSumOperator_apply, map_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma hilbertSumRepresentation_apply (π : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i)) (a : A) (v : lp H 2)
    (i : ι) : hilbertSumRepresentation π a v i = π i a (v i) := rfl

/-- [If the representations separate the points of A](hyp:hπ), then [their Hilbert sum is
faithful](goal). -/
theorem hilbertSumRepresentation_injective {π : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i)}
    (hπ : ∀ a, (∀ i, π i a = 0) → a = 0) : Function.Injective (hilbertSumRepresentation π) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ hπ a fun i ↦ ?_
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 := congrArg (fun T : lp H 2 →L[ℂ] lp H 2 ↦ T (lp.single 2 i x) i) ha
  change π i a ((lp.single 2 i x : lp H 2) i) = 0 at h1
  rwa [lp.single_apply_self] at h1

/-- **The theorem of Gelfand and Naimark**: [each C*-algebra has a faithful representation on a
Hilbert space](goal). -/
theorem exists_faithful_hilbertRepresentation (A : Type u) [NonUnitalCStarAlgebra A] :
    ∃ π : HilbertRepresentation A, Function.Injective π.hom := by
  have h1 (f : quasiStateSpace A) : ∃ π : HilbertRepresentation A, ∃ v : π.H,
      ∀ a, ⟪v, π.hom a v⟫_ℂ = f.1 a := by
    obtain ⟨π, v, -, hv, -⟩ := exists_cyclicRepresentation_of_quasiState f.1 f.2
    exact ⟨π, v, hv⟩
  choose π v hv using h1
  let ρ := hilbertSumRepresentation fun f ↦ (π f).hom
  refine ⟨{ H := lp (fun f ↦ (π f).H) 2, hom := ρ, continuous_hom := map_continuous ρ }, ?_⟩
  refine hilbertSumRepresentation_injective fun a ha ↦ ?_
  obtain ⟨f, hf, hfa⟩ := exists_quasiState_apply_star_mul_self_eq_sq_norm a
  rw [← hv ⟨f, hf⟩, map_mul, ha ⟨f, hf⟩, mul_zero, zero_apply, inner_zero_right] at hfa
  have h2 : ((‖a‖ : ℝ) : ℂ) = 0 := pow_eq_zero_iff two_ne_zero |>.mp hfa.symm
  exact norm_eq_zero.mp (by exact_mod_cast h2)

end Toolkit.Foundations.Operator.Nuclearity
