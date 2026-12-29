module

public import Papers.DixmierSpectra260926319v2.Certificate.CARCompressionStage
public import Toolkit.Staging.NuclearCompressions.UnitalApproximation

/-!
# One step of the construction of a compression of the CAR algebra

A stage of the construction consists of an isometry V from ℂˡ into a stage of the CAR algebra and a
unital completely positive map ψ from the matrices of size l to an algebra D. It determines the map
x ↦ ψ (V* x V) and the projection V V*. If D has the unital approximation property,
there is a stage beyond it whose projection is smaller, whose map almost extends the given map, and
for which the values at x p y are close to the products of the values at x and at y, where p is the
new projection.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Staging.NuclearCompressions
open scoped CStarAlgebra ComplexOrder Matrix Matrix.Norms.L2Operator

universe u

/-- [A constant and a finite set control the size of all linear maps on a finite-dimensional
space](goal). -/
theorem exists_finset_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (D : Type u) [NormedAddCommGroup D] [NormedSpace ℂ D] :
    ∃ (F : Finset E) (C : ℝ), 1 ≤ C ∧ ∀ R : E → D, (∀ x y, R (x + y) = R x + R y) →
      (∀ (c : ℂ) x, R (c • x) = c • R x) → ∀ δ, 0 ≤ δ → (∀ x ∈ F, ‖R x‖ ≤ δ) →
        ∀ x, ‖R x‖ ≤ C * δ * ‖x‖ := by
  classical
  let b := Module.finBasis ℂ E
  let c : Fin (Module.finrank ℂ E) → StrongDual ℂ E := fun i ↦
    LinearMap.toContinuousLinearMap (b.coord i)
  refine ⟨Finset.univ.image b, 1 + ∑ i, ‖c i‖,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ norm_nonneg _),
    fun R hadd hsmul δ hδ hF x ↦ ?_⟩
  let L : E →ₗ[ℂ] D := { toFun := R, map_add' := hadd, map_smul' := hsmul }
  have h1 : R x = ∑ i, c i x • R (b i) := by
    change L x = ∑ i, c i x • L (b i)
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  rw [h1]
  calc ‖∑ i, c i x • R (b i)‖ ≤ ∑ i, ‖c i‖ * ‖x‖ * δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul]
        exact mul_le_mul ((c i).le_opNorm x)
          (hF _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (norm_nonneg _) (by positivity)
    _ = (∑ i, ‖c i‖) * (δ * ‖x‖) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ (1 + ∑ i, ‖c i‖) * δ * ‖x‖ := by
        have : 0 ≤ δ * ‖x‖ := by positivity
        linarith [mul_nonneg hδ (norm_nonneg x)]

/-- The two norms of a square matrix agree. -/
theorem norm_ofMatrix {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) : ‖CStarMatrix.ofMatrix M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map
    (CStarMatrix.ofMatrixStarAlgEquiv : Matrix (Fin l) (Fin l) ℂ ≃⋆ₐ[ℂ] _)
    CStarMatrix.ofMatrixStarAlgEquiv.injective M

/-- A stage of the construction of a compression of the CAR algebra: [an isometry V into a matrix
stage and a unital completely positive map](goal) into D. -/
structure CompressionStage (D : Type u) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] where
  /-- The stage of the CAR algebra. -/
  level : ℕ
  /-- The size of the matrix algebra. -/
  size : ℕ
  /-- The isometry. -/
  V : Matrix (Fin (2 ^ level)) (Fin size) ℂ
  conj_mul : Vᴴ * V = 1
  /-- The unital completely positive map. -/
  ψ : CStarMatrix (Fin size) (Fin size) ℂ →CP D
  map_one : ψ 1 = 1

namespace CompressionStage

variable {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

/-- [The compression by the isometry](goal). -/
def compress (S : CompressionStage D) :
    CARMatrix S.level →ₗ[ℂ] CStarMatrix (Fin S.size) (Fin S.size) ℂ where
  toFun x := CStarMatrix.ofMatrix (S.Vᴴ * x * S.V)
  map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' c x := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- [The map of the stage](goal). -/
noncomputable def map (S : CompressionStage D) : CARMatrix S.level →ₗ[ℂ] D :=
  S.ψ.toLinearMap.comp S.compress

/-- [The projection of the stage](goal). -/
def proj (S : CompressionStage D) : CARMatrix S.level := S.V * S.Vᴴ

lemma map_apply (S : CompressionStage D) (x : CARMatrix S.level) :
    S.map x = S.ψ (S.compress x) := rfl

lemma compress_one (S : CompressionStage D) : S.compress 1 = 1 := by
  change CStarMatrix.ofMatrix (S.Vᴴ * 1 * S.V) = _
  rw [Matrix.mul_one, S.conj_mul]
  rfl

lemma compress_star (S : CompressionStage D) (x : CARMatrix S.level) :
    S.compress (star x) = star (S.compress x) := by
  change CStarMatrix.ofMatrix (S.Vᴴ * xᴴ * S.V) = CStarMatrix.ofMatrix (S.Vᴴ * x * S.V)ᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

lemma compress_mul (S : CompressionStage D) (x y : CARMatrix S.level) :
    S.compress (x * S.proj * y) = S.compress x * S.compress y := by
  change CStarMatrix.ofMatrix (S.Vᴴ * (x * (S.V * S.Vᴴ) * y) * S.V) =
    CStarMatrix.ofMatrix ((S.Vᴴ * x * S.V) * (S.Vᴴ * y * S.V))
  simp only [Matrix.mul_assoc]

lemma norm_V_le (S : CompressionStage D) : ‖S.V‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self S.V
  have h2 : ‖(1 : Matrix (Fin S.size) (Fin S.size) ℂ)‖ ≤ 1 := by
    have h3 := CStarRing.norm_star_mul_self (x := (1 : Matrix (Fin S.size) (Fin S.size) ℂ))
    rw [star_one, one_mul] at h3
    nlinarith [norm_nonneg (1 : Matrix (Fin S.size) (Fin S.size) ℂ)]
  rw [S.conj_mul] at h1
  nlinarith [norm_nonneg S.V]

lemma norm_expand_le (S : CompressionStage D) (M : Matrix (Fin S.size) (Fin S.size) ℂ) :
    ‖S.V * M * S.Vᴴ‖ ≤ ‖M‖ := by
  have h1 := S.norm_V_le
  have h2 : ‖S.Vᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose S.V).trans_le h1
  calc ‖S.V * M * S.Vᴴ‖ ≤ ‖S.V * M‖ * ‖S.Vᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖S.V * M‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖S.V‖ * ‖M‖ * 1 := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) zero_le_one
    _ ≤ 1 * ‖M‖ * 1 := by gcongr
    _ = ‖M‖ := by ring

lemma norm_compress_le (S : CompressionStage D) (x : CARMatrix S.level) :
    ‖S.compress x‖ ≤ ‖x‖ := by
  have h1 := S.norm_V_le
  have h2 : ‖S.Vᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose S.V).trans_le h1
  refine (norm_ofMatrix _).trans_le ?_
  calc ‖S.Vᴴ * x * S.V‖ ≤ ‖S.Vᴴ * x‖ * ‖S.V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖S.Vᴴ * x‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ ‖S.Vᴴ‖ * ‖x‖ * 1 := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) zero_le_one
    _ ≤ 1 * ‖x‖ * 1 := by gcongr
    _ = ‖x‖ := by ring

lemma norm_map_le (S : CompressionStage D) (x : CARMatrix S.level) : ‖S.map x‖ ≤ ‖x‖ :=
  (Toolkit.Staging.NuclearCompressions.norm_map_le S.ψ S.map_one _).trans (S.norm_compress_le x)

lemma map_star (S : CompressionStage D) (x : CARMatrix S.level) :
    S.map (star x) = star (S.map x) := by
  rw [map_apply, compress_star, map_star_cp S.ψ, map_apply]

lemma map_unit (S : CompressionStage D) : S.map 1 = 1 := by
  rw [map_apply, compress_one, S.map_one]

lemma star_proj (S : CompressionStage D) : star S.proj = S.proj := by
  change (S.V * S.Vᴴ)ᴴ = S.V * S.Vᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma proj_mul_V (S : CompressionStage D) : S.proj * S.V = S.V := by
  rw [proj, Matrix.mul_assoc, S.conj_mul, Matrix.mul_one]

lemma proj_mul_proj (S : CompressionStage D) : S.proj * S.proj = S.proj := by
  rw [show S.proj * S.proj = S.proj * S.V * S.Vᴴ by rw [Matrix.mul_assoc]; rfl, proj_mul_V]
  rfl

/-- [If a matrix fixes the projection of a stage](hyp:hx), then [the map of the stage has the value
one at it](goal). -/
lemma map_eq_one (S : CompressionStage D) {x : CARMatrix S.level} (hx : x * S.proj = S.proj) :
    S.map x = 1 := by
  have h1 : x * S.V = S.V := by
    rw [← S.proj_mul_V, ← Matrix.mul_assoc]
    exact congrArg (· * S.V) hx
  rw [← S.map_unit, map_apply, map_apply]
  congr 1
  change CStarMatrix.ofMatrix (S.Vᴴ * x * S.V) = CStarMatrix.ofMatrix (S.Vᴴ * 1 * S.V)
  rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- [The stage S' continues the stage S with the error ε, approximates the elements of the finite
set G, and lies beyond the stage N of the CAR algebra](goal). -/
structure IsNext (S S' : CompressionStage D) (ε : ℝ) (G : Finset D) (N : ℕ) : Prop where
  le : S.level ≤ S'.level
  le_level : N ≤ S'.level
  proj_mul : carStageMap S.level S'.level le S.proj * S'.proj = S'.proj
  map_sub : ∀ x, ‖S'.map (carStageMap S.level S'.level le x) - S.map x‖ ≤ ε * ‖x‖
  map_mul : ∀ x y, ‖S'.map (carStageMap S.level S'.level le x * S'.proj *
    carStageMap S.level S'.level le y) - S.map x * S.map y‖ ≤ ε * ‖x‖ * ‖y‖
  norm_proj : ∀ x, ‖S'.proj * carStageMap S.level S'.level le x * S'.proj‖ ≤ ‖S.map x‖
  approx : ∀ d ∈ G, ∃ z, ‖z‖ ≤ ‖d‖ ∧ ‖S'.map z - d‖ ≤ ε

/-- **One step of the construction**: [for an algebra with the unital approximation
property](hyp:hD), [each stage is continued by a stage with a given error](goal). -/
theorem exists_isNext (hD : UnitalApproximationProperty D) (S : CompressionStage D) {ε : ℝ}
    (hε : 0 < ε) (G : Finset D) (N : ℕ) : ∃ S' : CompressionStage D, S.IsNext S' ε G N := by
  classical
  obtain ⟨F, C, hC, hF⟩ := exists_finset_bound (CARMatrix S.level) D
  let δ := ε / (C * C)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hδ : 0 < δ := by positivity
  have hδC : C * (C * δ) = ε := by
    change C * (C * (ε / (C * C))) = ε
    field_simp
  have hδ1 : δ ≤ C * δ := le_mul_of_one_le_left hδ.le hC
  have hδ2 : C * δ ≤ ε := hδC ▸ le_mul_of_one_le_left (by positivity) hC
  obtain ⟨l, φ, ψ, hφ, hψ, happ, hmul⟩ :=
    exists_multiplicative_approximation hD (F.image S.map ∪ G) hδ
  have hmem {x : CARMatrix S.level} (hx : x ∈ F) : S.map x ∈ F.image S.map ∪ G :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  obtain ⟨W, hW⟩ := exists_kraus (cpComp φ S.ψ)
  obtain ⟨m, h, V, hN, hV⟩ := exists_stage_sum Finset.univ N fun r ↦ S.V * W r
  -- The new isometry implements the composition of the map of the stage with φ.
  have hkey (x : CARMatrix S.level) :
      Vᴴ * carStageMap S.level m h x * V = CStarMatrix.ofMatrix.symm (φ (S.map x)) := by
    rw [hV]
    refine Eq.trans ?_ (hW (S.Vᴴ * x * S.V)).symm
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hV1 : Vᴴ * V = 1 := by
    have h1 := hkey 1
    rw [_root_.map_one, Matrix.mul_one, S.map_unit, hφ] at h1
    exact h1
  let S' : CompressionStage D := ⟨m, l, V, hV1, ψ, hψ⟩
  have hcomp (x : CARMatrix S.level) : S'.compress (carStageMap S.level m h x) = φ (S.map x) :=
    congrArg CStarMatrix.ofMatrix (hkey x)
  have hφn (d : D) : ‖φ d‖ ≤ ‖d‖ := Toolkit.Staging.NuclearCompressions.norm_map_le φ hφ d
  refine ⟨S', h, hN, ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun d hd ↦ ?_⟩
  · -- The projections decrease.
    let P := carStageMap S.level m h S.proj
    have hP1 : P * P = P := by rw [← _root_.map_mul, proj_mul_proj]
    have hP2 : Pᴴ = P := by
      change star P = P
      rw [← StarHomClass.map_star, star_proj]
    have hP3 : Vᴴ * P * V = 1 := by
      rw [hkey, S.map_eq_one S.proj_mul_proj, hφ]
      rfl
    have h1 : (V - P * V)ᴴ * (V - P * V) = 0 := by
      have h2 : (V - P * V)ᴴ * (V - P * V) =
          Vᴴ * V - Vᴴ * P * V - (Vᴴ * Pᴴ * V - Vᴴ * (Pᴴ * P) * V) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      rw [h2, hP2, hP1, hP3, hV1, sub_self]
    have h3 : P * V = V := (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp h1)).symm
    change P * (V * Vᴴ) = V * Vᴴ
    rw [← Matrix.mul_assoc, h3]
  · -- The maps almost extend each other.
    have h1 := hF (fun x ↦ S'.map (carStageMap S.level m h x) - S.map x)
      (fun x y ↦ by simp only [map_add]; abel) (fun c x ↦ by simp only [map_smul, smul_sub]) δ hδ.le
      (fun x hx ↦ by rw [map_apply S', hcomp]; exact happ _ (hmem hx)) x
    exact h1.trans (mul_le_mul_of_nonneg_right hδ2 (norm_nonneg _))
  · -- The values at products.
    have hval (x y : CARMatrix S.level) : S'.map (carStageMap S.level m h x * S'.proj *
        carStageMap S.level m h y) = ψ (φ (S.map x) * φ (S.map y)) := by
      rw [map_apply S', compress_mul, hcomp, hcomp]
    have h1 (y : CARMatrix S.level) (hy : y ∈ F) (x : CARMatrix S.level) :
        ‖ψ (φ (S.map x) * φ (S.map y)) - S.map x * S.map y‖ ≤ C * δ * ‖x‖ :=
      hF (fun x ↦ ψ (φ (S.map x) * φ (S.map y)) - S.map x * S.map y)
        (fun x x' ↦ by simp only [map_add, add_mul]; abel)
        (fun c x ↦ by simp only [map_smul, smul_mul_assoc, smul_sub]) δ hδ.le
        (fun x hx ↦ hmul _ (hmem hx) _ (hmem hy)) x
    have h2 := hF (fun y ↦ ψ (φ (S.map x) * φ (S.map y)) - S.map x * S.map y)
      (fun y y' ↦ by simp only [map_add, mul_add]; abel)
      (fun c y ↦ by simp only [map_smul, mul_smul_comm, smul_sub]) (C * δ * ‖x‖) (by positivity)
      (fun y hy ↦ h1 y hy x) y
    rw [hval]
    refine h2.trans_eq ?_
    rw [← mul_assoc, hδC]
  · -- The compressions of the old elements by the new projection.
    have h1 : S'.proj * carStageMap S.level m h x * S'.proj =
        V * (Vᴴ * carStageMap S.level m h x * V) * Vᴴ := by
      change V * Vᴴ * _ * (V * Vᴴ) = _
      simp only [Matrix.mul_assoc]
    rw [h1, hkey]
    refine (S'.norm_expand_le _).trans (le_trans (le_of_eq ?_) (hφn _))
    exact (norm_ofMatrix (CStarMatrix.ofMatrix.symm (φ (S.map x)))).symm
  · -- The elements of the finite set are almost in the range.
    let M : Matrix (Fin l) (Fin l) ℂ := CStarMatrix.ofMatrix.symm (φ d)
    refine ⟨V * M * Vᴴ, (S'.norm_expand_le M).trans
      (le_trans (le_of_eq (norm_ofMatrix M).symm) (hφn d)), ?_⟩
    have h1 : S'.compress (V * M * Vᴴ) = φ d := by
      change CStarMatrix.ofMatrix (Vᴴ * (V * M * Vᴴ) * V) = CStarMatrix.ofMatrix M
      rw [show Vᴴ * (V * M * Vᴴ) * V = (Vᴴ * V) * M * (Vᴴ * V) by simp only [Matrix.mul_assoc],
        hV1, Matrix.one_mul, Matrix.mul_one]
    rw [map_apply S', h1]
    exact (happ d (Finset.mem_union_right _ hd)).trans (hδ1.trans hδ2)

/-- [An algebra with the unital approximation property](hyp:hD) [has a stage](goal). -/
theorem exists_stage (hD : UnitalApproximationProperty D) :
    Nonempty (CompressionStage D) := by
  obtain ⟨l, φ, ψ, hφ, hψ, -⟩ := hD ∅ 1 zero_lt_one
  have hl : l ≤ 2 ^ l := Nat.lt_two_pow_self.le
  refine ⟨⟨l, l, (1 : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℂ).submatrix id (Fin.castLE hl), ?_, ψ,
    hψ⟩⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  simp [Fin.castLE_inj, eq_comm]

end CompressionStage

end Papers.DixmierSpectra260926319v2.Certificate
