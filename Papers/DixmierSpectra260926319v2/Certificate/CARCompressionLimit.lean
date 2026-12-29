module

public import Papers.DixmierSpectra260926319v2.Certificate.CARCompressionStep
public import Toolkit.Staging.NuclearCompressions.Compression
public import Toolkit.Staging.NuclearCompressions.LimitMap

/-!
# Nuclear algebras as compressions of the CAR algebra

Every separable unital C*-algebra with the completely positive approximation property is the
compression of the CAR algebra by the infimum, in the bidual, of a decreasing sequence of
projections. This is a form of the theorem of Kirchberg that each separable nuclear C*-algebra is
the quotient of the CAR algebra by the sum of a closed left ideal and its adjoint. The projections
and the map are the limits of the stages of an inductive construction.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter Topology TopologicalSpace
open Toolkit.Staging.NuclearCompressions
open scoped CStarAlgebra ComplexOrder Matrix Matrix.Norms.L2Operator

universe u

variable {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

/-- [A sequence of stages in which each stage continues the preceding one with the error 2⁻ⁿ,
approximates more and more elements of a dense sequence d, and lies beyond the stage n](goal). -/
structure CompressionSequence (D : Type u) [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] where
  /-- The stages. -/
  stage : ℕ → CompressionStage D
  /-- The dense sequence. -/
  d : ℕ → D
  dense_d : DenseRange d
  isNext : ∀ n, (stage n).IsNext (stage (n + 1)) ((1 / 2) ^ n)
    (by classical exact (Finset.range (n + 1)).image d) n

theorem exists_compressionSequence [SeparableSpace D] (hD : UnitalApproximationProperty D) :
    Nonempty (CompressionSequence D) := by
  classical
  obtain ⟨S₀⟩ := CompressionStage.exists_stage hD
  choose next hnext using fun (n : ℕ) (S : CompressionStage D) ↦
    CompressionStage.exists_isNext hD S (ε := (1 / 2 : ℝ) ^ n) (by positivity)
      ((Finset.range (n + 1)).image (denseSeq D)) n
  exact ⟨⟨fun n ↦ Nat.rec S₀ next n, denseSeq D, denseRange_denseSeq D, fun n ↦ hnext n _⟩⟩

namespace CompressionSequence

variable (S : CompressionSequence D)

/-- [The inclusion of the matrix stage of a stage of the construction](goal). -/
noncomputable def incl (n : ℕ) : CARMatrix (S.stage n).level →⋆ₐ[ℂ] CARAlgebra :=
  carInclusion (S.stage n).level

/-- [The projections in the CAR algebra](goal). -/
noncomputable def e (n : ℕ) : CARAlgebra := S.incl n (S.stage n).proj

lemma norm_incl (n : ℕ) (x : CARMatrix (S.stage n).level) : ‖S.incl n x‖ = ‖x‖ :=
  (carInclusion_isometry _).norm_map_of_map_zero (map_zero _) x

/-- [The connecting map](goal). -/
noncomputable def up (n : ℕ) :
    CARMatrix (S.stage n).level →⋆ₐ[ℂ] CARMatrix (S.stage (n + 1)).level :=
  carStageMap _ _ (S.isNext n).le

lemma incl_up (n : ℕ) (x : CARMatrix (S.stage n).level) :
    S.incl (n + 1) (S.up n x) = S.incl n x :=
  DFunLike.congr_fun (carInclusion_comp (S.isNext n).le) x

lemma star_e (n : ℕ) : star (S.e n) = S.e n := by
  rw [e, ← map_star, CompressionStage.star_proj]

lemma e_mul_e (n m : ℕ) (h : n ≤ m) : S.e n * S.e m = S.e m := by
  induction m, h using Nat.le_induction with
  | base => rw [e, ← map_mul, CompressionStage.proj_mul_proj]
  | succ m h ih =>
    have h1 : S.e m * S.e (m + 1) = S.e (m + 1) := by
      rw [e, e, ← incl_up, ← map_mul]
      exact congrArg _ (S.isNext m).proj_mul
    rw [← h1, ← mul_assoc, ih]

theorem isAlmostCoherent : IsAlmostCoherent (fun n ↦ (S.incl n).toAlgHom.toLinearMap)
    (fun n ↦ (S.stage n).map) where
  isometry n x := S.norm_incl n x
  contraction n x := (S.stage n).norm_map_le x
  step n x := ⟨S.up n x, S.incl_up n x, (S.isNext n).map_sub x⟩
  dense := by
    refine dense_iUnion_carInclusion.mono (Set.iUnion_subset fun n ↦ ?_)
    rintro _ ⟨x, rfl⟩
    have h1 := (S.isNext n).le_level
    exact Set.mem_iUnion.mpr ⟨n + 1, carStageMap _ _ h1 x,
      DFunLike.congr_fun (carInclusion_comp h1) x⟩

/-- **Compressions of the CAR algebra**: [the limit of the maps of a sequence of
stages](goal) presents D as the compression by the infimum of the projections. -/
theorem exists_isCompression :
    ∃ Ψ : CARAlgebra →L[ℂ] D, Toolkit.Staging.NuclearCompressions.IsCompression Ψ S.e := by
  classical
  obtain ⟨Ψ, hΨ, hlim, herr⟩ := S.isAlmostCoherent.exists_limit
  replace herr (n : ℕ) (x : CARMatrix (S.stage n).level) :
      ‖Ψ (S.incl n x) - (S.stage n).map x‖ ≤ 2 * (1 / 2 : ℝ) ^ n * ‖x‖ := herr n x
  have hpow : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow2 : Tendsto (fun n ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul 2
  have happ (a : CARAlgebra) := S.isAlmostCoherent.exists_tendsto a
  have hnorm_e (n : ℕ) : ‖S.e n‖ ≤ 1 := by
    have h1 : ‖S.e n‖ * ‖S.e n‖ = ‖S.e n‖ := by
      rw [← CStarRing.norm_star_mul_self, S.star_e, S.e_mul_e n n le_rfl]
    nlinarith [norm_nonneg (S.e n)]
  -- The values at the products with the projections.
  have hmul (a b : CARAlgebra) : Tendsto (fun n ↦ Ψ (a * S.e n * b)) atTop (𝓝 (Ψ a * Ψ b)) := by
    obtain ⟨x, hx⟩ := happ a
    obtain ⟨y, hy⟩ := happ b
    change Tendsto (fun n ↦ S.incl n (x n)) atTop (𝓝 a) at hx
    change Tendsto (fun n ↦ S.incl n (y n)) atTop (𝓝 b) at hy
    rw [← tendsto_add_atTop_iff_nat 1]
    -- The values at the approximations.
    have h1 : Tendsto (fun n ↦ (S.stage n).map (x n) * (S.stage n).map (y n)) atTop
        (𝓝 (Ψ a * Ψ b)) := (hlim a x hx).mul (hlim b y hy)
    have hxy : Tendsto (fun n ↦ (‖S.incl n (x n)‖ * ‖S.incl n (y n)‖)) atTop (𝓝 (‖a‖ * ‖b‖)) :=
      hx.norm.mul hy.norm
    have h2 : Tendsto (fun n ↦ Ψ (S.incl n (x n) * S.e (n + 1) * S.incl n (y n)) -
        (S.stage n).map (x n) * (S.stage n).map (y n)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n ↦ (2 * (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ n) *
          (‖S.incl n (x n)‖ * ‖S.incl n (y n)‖)) atTop (𝓝 0) := by
        have h4 := (((tendsto_add_atTop_iff_nat 1).mpr hpow2).add hpow).mul hxy
        rwa [add_zero, zero_mul] at h4
      refine squeeze_zero_norm (fun n ↦ ?_) h3
      let z := S.up n (x n) * (S.stage (n + 1)).proj * S.up n (y n)
      have h4 : S.incl n (x n) * S.e (n + 1) * S.incl n (y n) = S.incl (n + 1) z := by
        rw [map_mul, map_mul, S.incl_up, S.incl_up]
        rfl
      have h5 : ‖z‖ ≤ ‖S.incl n (x n)‖ * ‖S.incl n (y n)‖ := by
        rw [← S.norm_incl, ← h4]
        calc ‖S.incl n (x n) * S.e (n + 1) * S.incl n (y n)‖
            ≤ ‖S.incl n (x n)‖ * ‖S.e (n + 1)‖ * ‖S.incl n (y n)‖ := norm_mul₃_le
          _ ≤ ‖S.incl n (x n)‖ * 1 * ‖S.incl n (y n)‖ := by gcongr; exact hnorm_e _
          _ = _ := by rw [mul_one]
      have h6 := herr (n + 1) z
      have h7 : ‖(S.stage (n + 1)).map z - (S.stage n).map (x n) * (S.stage n).map (y n)‖ ≤
          (1 / 2 : ℝ) ^ n * ‖x n‖ * ‖y n‖ := (S.isNext n).map_mul (x n) (y n)
      rw [← S.norm_incl, ← S.norm_incl n (y n), mul_assoc] at h7
      have h8 : 2 * (1 / 2 : ℝ) ^ (n + 1) * ‖z‖ ≤
          2 * (1 / 2 : ℝ) ^ (n + 1) * (‖S.incl n (x n)‖ * ‖S.incl n (y n)‖) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      rw [h4]
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((S.stage (n + 1)).map z) _).trans ?_
      rw [add_mul]
      exact add_le_add (h6.trans h8) h7
    have h3 := h2.add h1
    rw [zero_add] at h3
    -- The error of the approximations.
    have h4 : Tendsto (fun n ↦ Ψ (a * S.e (n + 1) * b) -
        Ψ (S.incl n (x n) * S.e (n + 1) * S.incl n (y n))) atTop (𝓝 0) := by
      have hxa : Tendsto (fun n ↦ ‖a - S.incl n (x n)‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := a).sub hx).norm
      have hyb : Tendsto (fun n ↦ ‖b - S.incl n (y n)‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := b).sub hy).norm
      have h5 : Tendsto (fun n ↦ ‖a - S.incl n (x n)‖ * ‖b‖ +
          ‖S.incl n (x n)‖ * ‖b - S.incl n (y n)‖) atTop (𝓝 0) := by
        simpa using (hxa.mul_const ‖b‖).add (hx.norm.mul hyb)
      refine squeeze_zero_norm (fun n ↦ ?_) h5
      rw [← map_sub]
      refine (hΨ _).trans ?_
      have h6 : a * S.e (n + 1) * b - S.incl n (x n) * S.e (n + 1) * S.incl n (y n) =
          (a - S.incl n (x n)) * S.e (n + 1) * b +
            S.incl n (x n) * S.e (n + 1) * (b - S.incl n (y n)) := by noncomm_ring
      have h7 (u v : CARAlgebra) : ‖u * S.e (n + 1) * v‖ ≤ ‖u‖ * ‖v‖ := by
        calc ‖u * S.e (n + 1) * v‖ ≤ ‖u‖ * ‖S.e (n + 1)‖ * ‖v‖ := norm_mul₃_le
          _ ≤ ‖u‖ * 1 * ‖v‖ := by gcongr; exact hnorm_e _
          _ = _ := by rw [mul_one]
      rw [h6]
      exact (norm_add_le _ _).trans (add_le_add (h7 _ _) (h7 _ _))
    have h5 := h4.add h3
    rw [zero_add] at h5
    exact h5.congr fun n ↦ by abel
  have hone : Ψ 1 = 1 := by
    have h1 := hlim 1 (fun n ↦ 1) (tendsto_const_nhds.congr fun n ↦ (map_one (S.incl n)).symm)
    exact tendsto_nhds_unique h1
      (tendsto_const_nhds.congr fun n ↦ ((S.stage n).map_unit).symm)
  refine ⟨Ψ, hΨ, hone, fun a ↦ ?_, ?_, S.star_e, S.e_mul_e, fun n ↦ ?_, fun a δ hδ ↦ ?_, hmul⟩
  · -- The involution.
    obtain ⟨x, hx⟩ := happ a
    have h1 := hlim (star a) (fun n ↦ star (x n))
      (((continuous_star.tendsto _).comp hx).congr fun n ↦ (map_star (S.incl n) _).symm)
    exact tendsto_nhds_unique h1 (((continuous_star.tendsto _).comp (hlim a x hx)).congr
      fun n ↦ ((S.stage n).map_star _).symm)
  · -- The range is dense.
    refine Metric.dense_iff.mpr fun c r hr ↦ ?_
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp S.dense_d c (r / 2) (half_pos hr)
    have h1 : Tendsto (fun n ↦ 2 * (1 / 2 : ℝ) ^ (n + 1) * ‖S.d k‖ + (1 / 2 : ℝ) ^ n) atTop
        (𝓝 0) := by
      simpa using ((((tendsto_add_atTop_iff_nat 1).mpr hpow2)).mul_const ‖S.d k‖).add hpow
    obtain ⟨n, hn, hkn⟩ := ((h1.eventually (gt_mem_nhds (half_pos hr))).and
      (eventually_ge_atTop k)).exists
    obtain ⟨z, hz, hz'⟩ := (S.isNext n).approx (S.d k)
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
    refine ⟨Ψ (S.incl (n + 1) z), ?_, Set.mem_range_self _⟩
    rw [Metric.mem_ball, dist_comm]
    have h2 : dist (S.d k) (Ψ (S.incl (n + 1) z)) < r / 2 := by
      rw [dist_comm, dist_eq_norm]
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((S.stage (n + 1)).map z) _).trans_lt ?_
      refine lt_of_le_of_lt (add_le_add ((herr (n + 1) z).trans ?_) hz') hn
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    linarith [dist_triangle c (S.d k) (Ψ (S.incl (n + 1) z))]
  · -- The projections have the value one.
    have h1 : Tendsto (fun m ↦ Ψ (S.e n * S.e m * 1)) atTop (𝓝 (Ψ 1 * Ψ 1)) := by
      refine (hmul 1 1).congr' ((eventually_ge_atTop n).mono fun m hm ↦ ?_)
      change Ψ (1 * S.e m * 1) = Ψ (S.e n * S.e m * 1)
      rw [S.e_mul_e n m hm, one_mul]
    have h2 := tendsto_nhds_unique (hmul (S.e n) 1) h1
    rwa [hone, mul_one, mul_one] at h2
  · -- The norms of the compressions.
    obtain ⟨x, hx⟩ := happ a
    have hT := (hlim a x hx).norm
    change Tendsto (fun n ↦ S.incl n (x n)) atTop (𝓝 a) at hx
    have hxa : Tendsto (fun n ↦ ‖a - S.incl n (x n)‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := a).sub hx).norm
    obtain ⟨n, h1, h2⟩ := ((hxa.eventually (gt_mem_nhds (half_pos hδ))).and
      (hT.eventually (gt_mem_nhds (lt_add_of_pos_right ‖Ψ a‖ (half_pos hδ))))).exists
    refine ⟨n + 1, ?_⟩
    have h3 : S.e (n + 1) * a * S.e (n + 1) = S.e (n + 1) * (a - S.incl n (x n)) * S.e (n + 1) +
        S.e (n + 1) * S.incl n (x n) * S.e (n + 1) := by noncomm_ring
    have h4 : ‖S.e (n + 1) * (a - S.incl n (x n)) * S.e (n + 1)‖ ≤ ‖a - S.incl n (x n)‖ := by
      calc _ ≤ ‖S.e (n + 1)‖ * ‖a - S.incl n (x n)‖ * ‖S.e (n + 1)‖ := norm_mul₃_le
        _ ≤ 1 * ‖a - S.incl n (x n)‖ * 1 := by gcongr <;> exact hnorm_e _
        _ = _ := by rw [one_mul, mul_one]
    have h5 : ‖S.e (n + 1) * S.incl n (x n) * S.e (n + 1)‖ ≤ ‖(S.stage n).map (x n)‖ := by
      rw [← S.incl_up, e, ← map_mul, ← map_mul, S.norm_incl]
      exact (S.isNext n).norm_proj (x n)
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    linarith

end CompressionSequence

/-- **Nuclear algebras as compressions of the CAR algebra**: [every separable unital
C*-algebra with the unital approximation property](hyp:hD) [is the compression of the
CAR algebra by the infimum of a decreasing sequence of projections](goal). -/
theorem exists_isCompression_car [SeparableSpace D] (hD : UnitalApproximationProperty D) :
    ∃ (Ψ : CARAlgebra →L[ℂ] D) (e : ℕ → CARAlgebra),
      Toolkit.Staging.NuclearCompressions.IsCompression Ψ e := by
  obtain ⟨S⟩ := exists_compressionSequence hD
  obtain ⟨Ψ, hΨ⟩ := S.exists_isCompression
  exact ⟨Ψ, S.e, hΨ⟩

end Papers.DixmierSpectra260926319v2.Certificate
