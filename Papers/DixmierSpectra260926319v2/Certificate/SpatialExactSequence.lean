module

public import Papers.DixmierSpectra260926319v2.Certificate.ExactnessLifting
public import Toolkit.Staging.CStarTensorNorms.SpatialAlgebra

/-!
# Exact sequences of spatial tensor products

The spatial tensor product of C*-algebras is a C*-algebra of operators. If algebraic tensors in A ⊗
Q lift to A ⊗ D with a uniform bound on the least norms, then the sequence of the spatial tensor
products with A is an exact sequence of C*-algebras. Conversely, it is enough to find approximate
lifts. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra TensorProduct

universe v

variable {A : Type*} {I D Q : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra I]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra Q]

/-- Approximate lifts with a bound on the norm give lifts with a bound on the norm. -/
theorem hasBoundedLifts_of_approx {i : I →⋆ₙₐ[ℂ] D} {q : D →⋆ₙₐ[ℂ] Q} (hq : Function.Surjective q)
    (hqi : ∀ x, q (i x) = 0) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (z : A ⊗[ℂ] D) (δ : ℝ), 0 < δ → ∃ w : A ⊗[ℂ] I,
      minimalCStarTensorNorm A D (z - LinearMap.lTensor A (i : I →ₗ[ℂ] D) w) ≤
        K * minimalCStarTensorNorm A Q (LinearMap.lTensor A (q : D →ₗ[ℂ] Q) z) + δ) :
    HasBoundedLifts A q := by
  refine ⟨K + 1, by positivity, fun y ↦ ?_⟩
  obtain hy | hy := (apply_nonneg (minimalCStarTensorNorm A Q) y).eq_or_lt
  · refine ⟨0, ?_, ?_⟩
    · rw [map_zero, (minimalCStarTensorNorm A Q).eq_zero_of_map_eq_zero' y hy.symm]
    · rw [map_zero, ← hy, mul_zero]
  obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective A
    (show Function.Surjective (q : D →ₗ[ℂ] Q) from hq) y
  obtain ⟨w, hw⟩ := h z _ hy
  refine ⟨_, ?_, hw.trans_eq (by ring)⟩
  have h1 : (q : D →ₗ[ℂ] Q) ∘ₗ (i : I →ₗ[ℂ] D) = 0 := LinearMap.ext hqi
  rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h1, LinearMap.lTensor_zero,
    LinearMap.zero_apply, sub_zero]

section Dense

variable {V W T : Type*} [NonUnitalCStarAlgebra V] [NonUnitalCStarAlgebra W]
  [NonUnitalCStarAlgebra T] {X Y Z : Type*} [Sub Y] [Zero Z]

/-- A sequence of C*-algebras is exact if it is exact on dense subspaces, with a uniform bound on
the norms of the lifts. -/
theorem shortExact_of_dense {φ : V →⋆ₙₐ[ℂ] W} {ψ : W →⋆ₙₐ[ℂ] T} {eV : X → V}
    {eW : Y → W} {eT : Z → T} (hsW : ∀ y y', eW (y - y') = eW y - eW y') (hzT : eT 0 = 0)
    (dV : DenseRange eV) (dW : DenseRange eW)
    (dT : DenseRange eT) {pX : X → ℝ} {pY : Y → ℝ} {pZ : Z → ℝ}
    (nV : ∀ x, ‖eV x‖ = pX x) (nW : ∀ y, ‖eW y‖ = pY y) (nT : ∀ z, ‖eT z‖ = pZ z)
    {i' : X → Y} {q' : Y → Z} (hφ : ∀ x, φ (eV x) = eW (i' x))
    (hψ : ∀ y, ψ (eW y) = eT (q' y)) (hex : ∀ y, q' y = 0 → ∃ x, i' x = y)
    (hqi : ∀ x, q' (i' x) = 0) (hsurj : Function.Surjective q') (hiso : ∀ x, pY (i' x) = pX x)
    (hl : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ∃ y, q' y = z ∧ pY y ≤ K * pZ z)
    (hsub : ∀ y y', q' y = q' y' → q' (y - y') = 0) :
    CStarShortExactPair φ ψ := by
  refine ⟨?_, ?_, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · have h1 (x : V) : ‖φ x‖ = ‖x‖ := by
      refine DenseRange.induction_on (p := fun x ↦ ‖φ x‖ = ‖x‖) dV
        x (isClosed_eq (map_continuous φ).norm continuous_norm) fun z ↦ ?_
      rw [hφ, nW, nV, hiso]
    exact (AddMonoidHomClass.isometry_of_norm φ h1).injective
  · have h1 : DenseRange ψ := by
      refine dT.mono ?_
      rintro _ ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨eW z, hψ z⟩
    exact Set.range_eq_univ.mp ((isClosed_range_starHom ψ).closure_eq.symm.trans h1.closure_eq)
  · obtain ⟨K, hK, hl⟩ := hl
    refine (isClosed_range_starHom φ).closure_subset (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    have hδ : 0 < ε / (K + 2) := by positivity
    set δ := ε / (K + 2) with hδdef
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp (dW x) δ hδ
    rw [dist_eq_norm] at hz
    have h1 : ‖eT (q' z)‖ ≤ δ := by
      rw [← hψ]
      have h2 : ψ (eW z) = -ψ (x - eW z) := by
        rw [map_sub, hx, zero_sub, neg_neg]
      rw [h2, norm_neg]
      exact (NonUnitalStarAlgHom.norm_apply_le ψ _).trans hz.le
    obtain ⟨y, hy, hyn⟩ := hl (q' z)
    rw [← nW, ← nT] at hyn
    obtain ⟨w, hw⟩ := hex (z - y) (hsub _ _ hy.symm)
    refine ⟨φ (eV w), ⟨_, rfl⟩, ?_⟩
    rw [dist_eq_norm, hφ, hw, hsW]
    calc ‖x - (eW z - eW y)‖ = ‖(x - eW z) + eW y‖ := by
          congr 1
          abel
      _ ≤ ‖x - eW z‖ + ‖eW y‖ := norm_add_le _ _
      _ < δ + K * δ := by
          refine add_lt_add_of_lt_of_le hz (hyn.trans ?_)
          gcongr
      _ < (K + 2) * δ := by linarith
      _ = ε := by
          rw [hδdef]
          field_simp
  · rintro ⟨y, rfl⟩
    refine DenseRange.induction_on (p := fun y ↦ ψ (φ y) = 0) dV y (isClosed_eq
      ((map_continuous ψ).comp (map_continuous φ)) continuous_const) fun z ↦ ?_
    rw [hφ, hψ, hqi, hzT]

end Dense

/-- The distance of two algebraic tensors for the least norm. -/
noncomputable def minimalDist (A D : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (y z : A ⊗[ℂ] D) : ℝ := minimalCStarTensorNorm A D (y - z)

/-- It is enough to find approximate lifts for the elements of a dense set. -/
theorem hasBoundedLifts_of_dense {i : I →⋆ₙₐ[ℂ] D} {q : D →⋆ₙₐ[ℂ] Q} (hq : Function.Surjective q)
    (hqi : ∀ x, q (i x) = 0) {P : Set (A ⊗[ℂ] D)}
    (hP : ∀ (z : A ⊗[ℂ] D) {δ : ℝ}, 0 < δ → ∃ y ∈ P, minimalDist A D z y < δ)
    (h : ∀ z ∈ P, ∀ {δ : ℝ}, 0 < δ → ∃ w : A ⊗[ℂ] I,
      minimalDist A D z (LinearMap.lTensor A (i : I →ₗ[ℂ] D) w) <
        minimalCStarTensorNorm A Q (LinearMap.lTensor A (q : D →ₗ[ℂ] Q) z) + δ) :
    HasBoundedLifts A q := by
  refine hasBoundedLifts_of_approx (i := i) hq hqi zero_le_one fun z δ hδ ↦ ?_
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨y, hy, hzy⟩ := hP z hδ3
  obtain ⟨w, hw⟩ := h y hy hδ3
  refine ⟨w, ?_⟩
  rw [minimalDist] at hzy hw
  have h2 : minimalCStarTensorNorm A Q (LinearMap.lTensor A (q : D →ₗ[ℂ] Q) (y - z)) ≤
      minimalCStarTensorNorm A D (y - z) :=
    (isLeast_minimalCStarTensorNorm A D).map_le (isLeast_minimalCStarTensorNorm A Q)
      (NonUnitalStarAlgHom.id ℂ A) q _
  have h3 := map_add_le_add (minimalCStarTensorNorm A D) (z - y)
    (y - LinearMap.lTensor A (i : I →ₗ[ℂ] D) w)
  have h4 := map_add_le_add (minimalCStarTensorNorm A Q) (LinearMap.lTensor A (q : D →ₗ[ℂ] Q) z)
    (LinearMap.lTensor A (q : D →ₗ[ℂ] Q) (y - z))
  rw [← map_add, add_sub_cancel] at h4
  rw [sub_add_sub_cancel] at h3
  rw [map_sub_rev (minimalCStarTensorNorm A D) y z] at h2
  linarith

/-- An injective *-homomorphism of the second factor preserves the least norm. -/
lemma minimalNorm_lTensor_of_injective {i : I →⋆ₙₐ[ℂ] D} (hi : Function.Injective i)
    (x : A ⊗[ℂ] I) : minimalCStarTensorNorm A D (LinearMap.lTensor A (i : I →ₗ[ℂ] D) x) =
      minimalCStarTensorNorm A I x :=
  IsLeastCStarTensorNorm.map_eq (isLeast_minimalCStarTensorNorm A I)
    (isLeast_minimalCStarTensorNorm A D) (φ := NonUnitalStarAlgHom.id ℂ A) (ψ := i)
    Function.injective_id hi x

section Spatial

variable {H KI KD KQ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup KI] [InnerProductSpace ℂ KI] [CompleteSpace KI]
  [NormedAddCommGroup KD] [InnerProductSpace ℂ KD] [CompleteSpace KD]
  [NormedAddCommGroup KQ] [InnerProductSpace ℂ KQ] [CompleteSpace KQ]
  {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {ρI : I →⋆ₙₐ[ℂ] (KI →L[ℂ] KI)}
  {ρD : D →⋆ₙₐ[ℂ] (KD →L[ℂ] KD)} {ρQ : Q →⋆ₙₐ[ℂ] (KQ →L[ℂ] KQ)}
  (hπ : Function.Injective π) (hI : Function.Injective ρI) (hD : Function.Injective ρD)
  (hQ : Function.Injective ρQ)

/-- The norm of the spatial tensor product, as the chosen least C*-norm. -/
lemma norm_spatial_of (hπ : Function.Injective π) (hD : Function.Injective ρD) (z : A ⊗[ℂ] D) :
    ‖SpatialAlgebra.of π ρD z‖ = minimalCStarTensorNorm A D z :=
  SpatialAlgebra.norm_of hπ hD (isLeast_minimalCStarTensorNorm A D) z

/-- The map of spatial tensor products with the identity of the first factor. -/
noncomputable def spatialTensorRight (f : I →⋆ₙₐ[ℂ] D) :
    SpatialAlgebra π ρI →⋆ₙₐ[ℂ] SpatialAlgebra π ρD :=
  SpatialAlgebra.map hπ hI hπ hD (NonUnitalStarAlgHom.id ℂ A) f

lemma spatialTensorRight_of (f : I →⋆ₙₐ[ℂ] D) (z : A ⊗[ℂ] I) :
    spatialTensorRight hπ hI hD f (SpatialAlgebra.of π ρI z) =
      SpatialAlgebra.of π ρD (LinearMap.lTensor A (f : I →ₗ[ℂ] D) z) :=
  SpatialAlgebra.map_of hπ hI hπ hD (NonUnitalStarAlgHom.id ℂ A) f z

/-- **Exactness of spatial tensor products**: if algebraic tensors have lifts with a uniform bound
on the norm, then the sequence of the spatial tensor products is a short exact sequence. -/
theorem spatial_shortExact {i : I →⋆ₙₐ[ℂ] D} {q : D →⋆ₙₐ[ℂ] Q} (h : CStarShortExactPair i q)
    (hl : HasBoundedLifts A q) : CStarShortExactPair (spatialTensorRight hπ hI hD i)
      (spatialTensorRight hπ hD hQ q) := by
  obtain ⟨hi, hq, hker⟩ := h
  have hq' : Function.Surjective (q : D →ₗ[ℂ] Q) := hq
  have hex : Function.Exact (LinearMap.lTensor A (i : I →ₗ[ℂ] D))
      (LinearMap.lTensor A (q : D →ₗ[ℂ] Q)) :=
    lTensor_exact A (show Function.Exact (i : I →ₗ[ℂ] D) (q : D →ₗ[ℂ] Q) from hker) hq'
  have h1 (y y' : A ⊗[ℂ] D) : SpatialAlgebra.of π ρD (y - y') =
      SpatialAlgebra.of π ρD y - SpatialAlgebra.of π ρD y' := map_sub (SpatialAlgebra.of π ρD) y y'
  have h2 : SpatialAlgebra.of π ρQ 0 = 0 := map_zero (SpatialAlgebra.of π ρQ)
  have h4 (y y' : A ⊗[ℂ] D) (h : LinearMap.lTensor A (q : D →ₗ[ℂ] Q) y =
      LinearMap.lTensor A (q : D →ₗ[ℂ] Q) y') :
      LinearMap.lTensor A (q : D →ₗ[ℂ] Q) (y - y') = 0 := by
    rw [map_sub, h, sub_self]
  have e1 := spatialTensorRight_of hπ hI hD i
  have e2 := spatialTensorRight_of hπ hD hQ q
  generalize spatialTensorRight hπ hI hD i = F at e1 ⊢
  generalize spatialTensorRight hπ hD hQ q = G at e2 ⊢
  exact shortExact_of_dense (eV := SpatialAlgebra.of π ρI) (eW := SpatialAlgebra.of π ρD)
    (eT := SpatialAlgebra.of π ρQ) (i' := LinearMap.lTensor A (i : I →ₗ[ℂ] D))
    (q' := LinearMap.lTensor A (q : D →ₗ[ℂ] Q)) h1 h2 (SpatialAlgebra.denseRange_of π ρI)
    (SpatialAlgebra.denseRange_of π ρD) (SpatialAlgebra.denseRange_of π ρQ) (norm_spatial_of hπ hI)
    (norm_spatial_of hπ hD) (norm_spatial_of hπ hQ) e1 e2 (fun y hy ↦ (hex y).mp hy)
    (fun x ↦ (hex _).mpr ⟨x, rfl⟩) (LinearMap.lTensor_surjective A hq')
    (minimalNorm_lTensor_of_injective hi) hl h4

end Spatial

end Papers.DixmierSpectra260926319v2.Certificate
