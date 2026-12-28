module
public import Papers.PedersenFellMooreRanks.Helpers.LiminaryDuals
public import Papers.LiminaryCharacterization20261113.Helpers.IrreducibleIntertwiners
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicStateRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PureStateRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStatePullback
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PureStateNormAttainment

/-!
# Irreducible dilations

Let J be a *-homomorphism from a C*-algebra A to a C*-algebra B. If an irreducible representation
of A occurs in the restriction along J of some representation of B, then it occurs in the
restriction of an irreducible representation of B. The irreducible representation of B is the GNS
representation of an extreme point of the set of quasi-states of B that extend a vector state.
-/

@[expose] public section

universe u v w x

namespace Papers.PedersenFellMooreRanks

open Set
open scoped InnerProductSpace
open Toolkit.Tricks.Analysis.Normed (quasiStateSpace quasiStatePullback quasiStatePullback_mem
  IsPureState isCompact_quasiStateSpace)

variable {A : Type w} [NonUnitalCStarAlgebra A] {B : Type u} [NonUnitalCStarAlgebra B]

/-- [A star representation of a C*-algebra on a Hilbert space](hyp:ρ) and [a vector of norm at
most one](hyp:hξ) [give the quasi-state b ↦ ⟨ξ, ρ(b)ξ⟩](goal). -/
theorem exists_quasiState_of_vector {K : Type x} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) {ξ : K} (hξ : ‖ξ‖ ≤ 1) :
    ∃ F ∈ quasiStateSpace B, ∀ b, F b = ⟪ξ, ρ b ξ⟫_ℂ := by
  have h1 (b : B) : ‖⟪ξ, ρ b ξ⟫_ℂ‖ ≤ 1 * ‖b‖ := by
    calc ‖⟪ξ, ρ b ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖ρ b ξ‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖b‖ * 1) := by
        refine mul_le_mul hξ (((ρ b).le_opNorm ξ).trans ?_) (norm_nonneg _) zero_le_one
        exact mul_le_mul (NonUnitalStarAlgHom.norm_apply_le ρ b) hξ (norm_nonneg _) (norm_nonneg _)
      _ = 1 * ‖b‖ := by rw [mul_one]
  let l : B →ₗ[ℂ] ℂ :=
    { toFun := fun b ↦ ⟪ξ, ρ b ξ⟫_ℂ
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  refine ⟨StrongDual.toWeakDual (l.mkContinuous 1 h1), ⟨fun b ↦ ?_,
    l.mkContinuous_norm_le zero_le_one h1⟩, fun b ↦ rfl⟩
  have h2 : ⟪ξ, ρ (star b * b) ξ⟫_ℂ = ((‖ρ b ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  change 0 ≤ (⟪ξ, ρ (star b * b) ξ⟫_ℂ).re ∧ (⟪ξ, ρ (star b * b) ξ⟫_ℂ).im = 0
  rw [h2]
  exact ⟨by rw [Complex.ofReal_re]; positivity, Complex.ofReal_im _⟩

/-- Let [J be a *-homomorphism between C*-algebras](hyp:J), let [φ be a pure state of the
source](hyp:hφ), and suppose [φ is the restriction of a quasi-state of the target](hyp:hF). Then
[φ is the restriction of a pure state of the target](goal). -/
theorem exists_pureState_extension (J : A →⋆ₙₐ[ℂ] B) {φ : WeakDual ℂ A} (hφ : IsPureState φ)
    {F : WeakDual ℂ B} (hF : F ∈ quasiStateSpace B) (hFφ : ∀ a, F (J a) = φ a) :
    ∃ Φ : WeakDual ℂ B, IsPureState Φ ∧ ∀ a, Φ (J a) = φ a := by
  let E : Set (WeakDual ℂ B) := {Φ | Φ ∈ quasiStateSpace B ∧ ∀ a, Φ (J a) = φ a}
  have hE1 : IsCompact E := by
    have h1 : IsClosed {Φ : WeakDual ℂ B | ∀ a, Φ (J a) = φ a} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a ↦ isClosed_eq (WeakDual.eval_continuous (J a)) continuous_const
    exact isCompact_quasiStateSpace.inter_right h1
  have hE2 : IsExtreme ℝ (quasiStateSpace B) E := by
    refine ⟨fun Φ h ↦ h.1, fun Φ₁ h1 Φ₂ h2 Φ h3 h4 ↦ ⟨h1, fun a ↦ ?_⟩⟩
    obtain ⟨s, t, hs, ht, hst, hsum⟩ := h4
    have h5 : quasiStatePullback J Φ₁ = φ := by
      refine (mem_extremePoints_iff_left.mp hφ.2).2 _ (quasiStatePullback_mem J Φ₁ h1) _
        (quasiStatePullback_mem J Φ₂ h2) ⟨s, t, hs, ht, hst, ?_⟩
      refine DFunLike.ext _ _ fun b ↦ ?_
      rw [← h3.2 b, ← hsum]
      rfl
    exact congrArg (fun Ψ : WeakDual ℂ A ↦ Ψ a) h5
  have : IsScalarTower ℝ ℂ (WeakDual ℂ B) := inferInstanceAs (IsScalarTower ℝ ℂ (StrongDual ℂ B))
  let : LocallyConvexSpace ℝ (WeakDual ℂ B) :=
    (WeakDual.withSeminorms ℂ B).toLocallyConvexSpace
  obtain ⟨Φ, hΦ⟩ := hE1.extremePoints_nonempty ⟨F, hF, hFφ⟩
  refine ⟨Φ, ⟨fun h0 ↦ hφ.1 ?_, hE2.extremePoints_subset_extremePoints hΦ⟩, hΦ.1.2⟩
  refine DFunLike.ext _ _ fun a ↦ ?_
  rw [← hΦ.1.2 a, h0]
  rfl

/-- [Every pure state of a C*-algebra](hyp:hΦ) [is the vector state of a vector of norm at most one
in an irreducible representation](goal). -/
theorem exists_irreducible_of_pureState {Φ : WeakDual ℂ B} (hΦ : IsPureState Φ) :
    ∃ (π : IrreducibleHilbertRepresentation.{u, u} B) (ξ : π.1.H), ‖ξ‖ ≤ 1 ∧
      ∀ b, ⟪ξ, π.1.ρ b ξ⟫_ℂ = Φ b := by
  obtain ⟨τ, ξ, h1, h2, h3⟩ :=
    Toolkit.Tricks.Analysis.Normed.exists_cyclicRepresentation_of_quasiState Φ hΦ.2.1
  have h4 := τ.isIrreducible_of_isPureState Φ ξ hΦ h2 h3
  have h5 : Nontrivial τ.H := by
    obtain ⟨a, ha⟩ := h4.1
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    exact ha (ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ _)
  have h6 (V : Submodule ℂ τ.H) (hV : IsClosed (V : Set τ.H))
      (hinv : ∀ a x, x ∈ V → τ.hom a x ∈ V) : V = ⊥ ∨ V = ⊤ := by
    refine (h4.2 ⟨V, hV⟩ hinv).imp (fun h ↦ ?_) fun h ↦ ?_
    · exact congrArg ClosedSubmodule.toSubmodule h
    · exact congrArg ClosedSubmodule.toSubmodule h
  have h9 : ‖ξ‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg ξ), h1]
    exact hΦ.2.1.2
  refine ⟨⟨⟨τ.H, τ.hom, ?_⟩, h5, h6⟩, ξ, h9, h2⟩
  have h7 : Submodule.span ℂ (Set.range fun a : B ↦ τ.hom a ξ) ≤
      ⨆ a : B, LinearMap.range (τ.hom a).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact Submodule.mem_iSup_of_mem a ⟨ξ, rfl⟩
  have h8 := Submodule.topologicalClosure_mono h7
  rw [Submodule.dense_iff_topologicalClosure_eq_top.mp h3] at h8
  exact top_le_iff.mp h8

/-- Let [J be a *-homomorphism from A to B](hyp:J). [If the state at a unit vector of an irreducible
representation σ of A is the restriction of a vector state of a representation τ of B](hyp:hξ,hη),
then [σ embeds isometrically in τ, compatibly with J](goal). -/
theorem exists_isometry_of_vectorState (J : A →⋆ₙₐ[ℂ] B)
    (σ : IrreducibleHilbertRepresentation.{w, v} A) {K : Type x} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (τ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) {ξ : σ.1.H}
    (hξ : ξ ≠ 0) {η : K} (hη : ∀ a, ⟪η, τ (J a) η⟫_ℂ = ⟪ξ, σ.1.ρ a ξ⟫_ℂ) :
    ∃ V : σ.1.H →ₗᵢ[ℂ] K, (∀ a ζ, V (σ.1.ρ a ζ) = τ (J a) (V ζ)) := by
  let p : A →ₗ[ℂ] σ.1.H :=
    { toFun := fun a ↦ σ.1.ρ a ξ
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  let q : A →ₗ[ℂ] K :=
    { toFun := fun a ↦ τ (J a) η
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  have hp : DenseRange p := by
    change Dense ((LinearMap.range p : Submodule ℂ σ.1.H) : Set σ.1.H)
    refine Submodule.dense_iff_topologicalClosure_eq_top.mpr ?_
    open LiminaryCharacterization20261113.Helpers.KernelModelPrototype in
    exact orbitRange_topologicalClosure_eq_top σ.toLiminary ξ hξ
  have hn (a : A) : ‖q a‖ = ‖p a‖ := by
    have h1 : ⟪q a, q a⟫_ℂ = ⟪p a, p a⟫_ℂ := by
      have h2 := hη (star a * a)
      rw [map_mul, map_mul, map_mul, map_star, map_star, map_star, mul_apply_eq_comp,
        mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right] at h2
      exact h2
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h1]
  have hb : ∃ C, ∀ a, ‖q a‖ ≤ C * ‖p a‖ := ⟨1, fun a ↦ by rw [one_mul, hn]⟩
  let W : σ.1.H →L[ℂ] K := q.extendOfNorm p
  have hW (a : A) : W (p a) = q a := LinearMap.extendOfNorm_eq hp hb a
  refine ⟨⟨W, fun ζ ↦ ?_⟩, fun a ζ ↦ ?_⟩
  · refine hp.induction_on (p := fun ζ ↦ ‖W ζ‖ = ‖ζ‖) ζ
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦ ?_
    rw [hW, hn]
  · refine hp.induction_on (p := fun ζ ↦ W (σ.1.ρ a ζ) = τ (J a) (W ζ)) ζ
      (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ ?_
    have h1 : σ.1.ρ a (p b) = p (a * b) := by
      change σ.1.ρ a (σ.1.ρ b ξ) = σ.1.ρ (a * b) ξ
      rw [map_mul, mul_apply_eq_comp]
    rw [h1, hW, hW]
    change τ (J (a * b)) η = τ (J a) (τ (J b) η)
    rw [map_mul, map_mul, mul_apply_eq_comp]

/-- Let [J be a *-homomorphism from A to B](hyp:J), and suppose [an irreducible representation σ of
A embeds isometrically, compatibly with J, in a representation of B](hyp:hU). Then [σ embeds
isometrically, compatibly with J, in an irreducible representation of B](goal). -/
theorem exists_irreducible_dilation (J : A →⋆ₙₐ[ℂ] B)
    (σ : IrreducibleHilbertRepresentation.{w, v} A) {K : Type x} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    (U : σ.1.H →ₗᵢ[ℂ] K) (hU : ∀ a ξ, U (σ.1.ρ a ξ) = ρ (J a) (U ξ)) :
    ∃ (π : IrreducibleHilbertRepresentation.{u, u} B) (V : σ.1.H →ₗᵢ[ℂ] π.1.H),
      ∀ a ξ, V (σ.1.ρ a ξ) = π.1.ρ (J a) (V ξ) := by
  have := σ.2.1
  obtain ⟨ξ, hξ⟩ := exists_norm_eq σ.1.H zero_le_one
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp at hξ
  have h1 : IsPureState (σ.toLiminary.vectorFunctional ξ) := by
    refine ⟨fun h ↦ ?_, σ.toLiminary.vectorFunctional_mem_extremePoints hξ⟩
    obtain ⟨a, ha⟩ := σ.toLiminary.exists_vectorFunctional_ne_zero hξ0
    exact ha (by rw [h]; rfl)
  obtain ⟨F, hF, hFv⟩ := exists_quasiState_of_vector ρ (ξ := U ξ) (by rw [U.norm_map, hξ])
  obtain ⟨Φ, hΦ, hΦv⟩ := exists_pureState_extension J h1 hF fun a ↦ by
    rw [hFv, ← hU, U.inner_map_map]
    rfl
  obtain ⟨π, η, -, hη⟩ := exists_irreducible_of_pureState hΦ
  obtain ⟨V, hV⟩ := exists_isometry_of_vectorState J σ π.1.ρ hξ0 (η := η) fun a ↦ by
    rw [hη, hΦv]
    rfl
  exact ⟨π, V, hV⟩

end Papers.PedersenFellMooreRanks
