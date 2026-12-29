module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Toolkit.Foundations.Operator.Bicommutant
public import Toolkit.Foundations.Operator.Intertwiners
public import Toolkit.Foundations.Operator.KaplanskyDensity
public import Toolkit.Foundations.Operator.StarHomLift

/-!
# Two inequivalent irreducible representations

Let π and ρ be irreducible representations of a unital C*-algebra A, on Hilbert spaces H and K,
without a nonzero intertwiner. By Schur's lemma the commutant of π ⊕ ρ consists of the operators
c ⊕ d with scalars c and d, so the bicommutant contains X ⊕ Y for all bounded X and Y. Kaplansky's
density theorem gives elements a of norm at most one for which π(a) and ρ(a) are close to two given
contractions X and Y on finitely many vectors.

As a consequence, vector states of inequivalent irreducible representations have distance two
(J. Glimm and R. V. Kadison, *Unitary operators in C\*-algebras*, Pacific J. Math. 10 (1960),
547–556, Corollary 9).
-/

@[expose] public section

universe u v w

namespace Toolkit.Foundations.Operator

open scoped InnerProductSpace

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The operator X ⊕ Y on the Hilbert sum H ⊕ K. -/
noncomputable def sumOperator (X : H →L[ℂ] H) (Y : K →L[ℂ] K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm : H × K →L[ℂ] WithLp 2 (H × K)).comp
    ((X.prodMap Y).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H K : WithLp 2 (H × K) →L[ℂ] H × K))

/-- [Two vectors of the Hilbert sum with the same coordinates](hyp:h₁,h₂) [are equal](goal). -/
lemma prod_ext {E F : Type*} {x y : WithLp 2 (E × F)} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) :
    x = y :=
  (WithLp.ofLp_injective 2) (Prod.ext h₁ h₂)

omit [CompleteSpace H] [CompleteSpace K] in
@[simp]
lemma sumOperator_apply (X : H →L[ℂ] H) (Y : K →L[ℂ] K) (x : WithLp 2 (H × K)) :
    sumOperator X Y x = WithLp.toLp 2 (X x.fst, Y x.snd) := rfl

omit [CompleteSpace H] [CompleteSpace K] in
/-- [The norm of X ⊕ Y](hyp:X,Y) is [at most one for contractions](goal). -/
lemma norm_sumOperator_le {X : H →L[ℂ] H} {Y : K →L[ℂ] K} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖sumOperator X Y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, sumOperator_apply]
  refine add_le_add ?_ ?_
  · exact pow_le_pow_left₀ (norm_nonneg _) (X.le_of_opNorm_le_of_le hX le_rfl |>.trans_eq
      (one_mul _)) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) (Y.le_of_opNorm_le_of_le hY le_rfl |>.trans_eq
      (one_mul _)) 2

/-- [The adjoint of X ⊕ Y](hyp:X,Y) is [X* ⊕ Y*](goal). -/
lemma star_sumOperator (X : H →L[ℂ] H) (Y : K →L[ℂ] K) :
    star (sumOperator X Y) = sumOperator (star X) (star Y) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [WithLp.prod_inner_apply, sumOperator_apply, ContinuousLinearMap.star_eq_adjoint]
  exact congrArg₂ (· + ·) (ContinuousLinearMap.adjoint_inner_left X _ _)
    (ContinuousLinearMap.adjoint_inner_left Y _ _)

variable {A : Type u} [CStarAlgebra A]

/-- The direct sum π ⊕ ρ of [two unital representations](hyp:π,ρ). -/
noncomputable def sumRepresentation (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    A →⋆ₐ[ℂ] (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) where
  toFun a := sumOperator (π a) (ρ a)
  map_one' := ContinuousLinearMap.ext fun x ↦ prod_ext
    (DFunLike.congr_fun (map_one π) x.fst) (DFunLike.congr_fun (map_one ρ) x.snd)
  map_mul' a b := ContinuousLinearMap.ext fun x ↦ prod_ext
    (DFunLike.congr_fun (map_mul π a b) x.fst) (DFunLike.congr_fun (map_mul ρ a b) x.snd)
  map_zero' := ContinuousLinearMap.ext fun x ↦ prod_ext
    (DFunLike.congr_fun (map_zero π) x.fst) (DFunLike.congr_fun (map_zero ρ) x.snd)
  map_add' a b := ContinuousLinearMap.ext fun x ↦ prod_ext
    (DFunLike.congr_fun (map_add π a b) x.fst) (DFunLike.congr_fun (map_add ρ a b) x.snd)
  commutes' c := ContinuousLinearMap.ext fun x ↦ prod_ext
    (DFunLike.congr_fun (AlgHomClass.commutes π c) x.fst)
    (DFunLike.congr_fun (AlgHomClass.commutes ρ c) x.snd)
  map_star' a := by rw [star_sumOperator, map_star, map_star]

lemma sumRepresentation_apply (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : A) :
    sumRepresentation π ρ a = sumOperator (π a) (ρ a) := rfl

/-- **Density for two inequivalent representations**: let π and ρ be [irreducible](hyp:hπ,hρ)
[without a nonzero intertwiner](hyp:h). For [contractions X and Y](hyp:hX,hY), [a vector ξ, a vector
η](hyp:ξ,η) and [ε > 0](hyp:hε) [some element of norm at most one satisfies ‖π(a)ξ − Xξ‖ < ε and
‖ρ(a)η − Yη‖ < ε](goal). -/
theorem exists_norm_le_one_of_disjoint {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hπ : IsIrreducibleAction π.toNonUnitalStarAlgHom)
    (hρ : IsIrreducibleAction ρ.toNonUnitalStarAlgHom)
    (h : ∀ T : H →L[ℂ] K,
      Intertwines π.toNonUnitalStarAlgHom ρ.toNonUnitalStarAlgHom T → T = 0)
    {X : H →L[ℂ] H} {Y : K →L[ℂ] K} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (ξ : H) (η : K)
    {ε : ℝ} (hε : 0 < ε) : ∃ a : A, ‖a‖ ≤ 1 ∧ ‖π a ξ - X ξ‖ < ε ∧ ‖ρ a η - Y η‖ < ε := by
  classical
  let σ := sumRepresentation π ρ
  let i₁ : H →L[ℂ] WithLp 2 (H × K) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm : H × K →L[ℂ] WithLp 2 (H × K)).comp
      (ContinuousLinearMap.inl ℂ H K)
  let i₂ : K →L[ℂ] WithLp 2 (H × K) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm : H × K →L[ℂ] WithLp 2 (H × K)).comp
      (ContinuousLinearMap.inr ℂ H K)
  let p₁ : WithLp 2 (H × K) →L[ℂ] H := WithLp.fstL 2 ℂ H K
  let p₂ : WithLp 2 (H × K) →L[ℂ] K := WithLp.sndL 2 ℂ H K
  have hsplit (x : WithLp 2 (H × K)) : x = i₁ x.fst + i₂ x.snd := by
    refine prod_ext ?_ ?_
    · change x.fst = x.fst + 0
      rw [add_zero]
    · change x.snd = 0 + x.snd
      rw [zero_add]
  have hσ₁ (a : A) (y : H) : σ a (i₁ y) = i₁ (π a y) := by
    refine prod_ext ?_ ?_
    · rfl
    · exact map_zero (ρ a)
  have hσ₂ (a : A) (y : K) : σ a (i₂ y) = i₂ (ρ a y) := by
    refine prod_ext ?_ ?_
    · exact map_zero (π a)
    · rfl
  -- There are no intertwiners in the other direction either.
  have h' (T : K →L[ℂ] H)
      (hT : Intertwines ρ.toNonUnitalStarAlgHom π.toNonUnitalStarAlgHom T) : T = 0 := by
    have h1 := h _ hT.adjoint
    rw [← ContinuousLinearMap.adjoint_adjoint T, h1, map_zero]
  -- X ⊕ Y lies in the bicommutant.
  have hbi (T : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) (hT : ∀ a y, T (σ a y) = σ a (T y))
      (y : WithLp 2 (H × K)) : T (sumOperator X Y y) = sumOperator X Y (T y) := by
    obtain ⟨c, hc⟩ := hπ.exists_eq_smul_one (T := p₁.comp (T.comp i₁)) fun a y ↦ by
      change (T (i₁ (π a y))).fst = π a (T (i₁ y)).fst
      rw [← hσ₁, hT]
      rfl
    obtain ⟨d, hd⟩ := hρ.exists_eq_smul_one (T := p₂.comp (T.comp i₂)) fun a y ↦ by
      change (T (i₂ (ρ a y))).snd = ρ a (T (i₂ y)).snd
      rw [← hσ₂, hT]
      rfl
    have h12 := h (p₂.comp (T.comp i₁)) fun a y ↦ by
      change (T (i₁ (π a y))).snd = ρ a (T (i₁ y)).snd
      rw [← hσ₁, hT]
      rfl
    have h21 := h' (p₁.comp (T.comp i₂)) fun a y ↦ by
      change (T (i₂ (ρ a y))).fst = π a (T (i₂ y)).fst
      rw [← hσ₂, hT]
      rfl
    have hT1 (y : H) : T (i₁ y) = i₁ (c • y) := by
      refine prod_ext ?_ ?_
      · exact DFunLike.congr_fun hc y
      · exact DFunLike.congr_fun h12 y
    have hT2 (y : K) : T (i₂ y) = i₂ (d • y) := by
      refine prod_ext ?_ ?_
      · exact DFunLike.congr_fun h21 y
      · exact DFunLike.congr_fun hd y
    have hTall (z : WithLp 2 (H × K)) : T z = i₁ (c • z.fst) + i₂ (d • z.snd) := by
      conv_lhs => rw [hsplit z]
      rw [map_add, hT1, hT2]
    rw [hTall, hTall]
    refine prod_ext ?_ ?_
    · change c • X y.fst + 0 = X (c • y.fst + 0)
      rw [add_zero, add_zero, map_smul]
    · change 0 + d • Y y.snd = Y (0 + d • y.snd)
      rw [zero_add, zero_add, map_smul]
  have hnd (z : WithLp 2 (H × K)) (hz : ∀ a, σ.toNonUnitalStarAlgHom a z = 0) : z = 0 := by
    have h1 := hz 1
    change σ 1 z = 0 at h1
    rwa [map_one] at h1
  -- Kaplansky's density theorem for the range of π ⊕ ρ.
  have hrange : IsClosed (σ.range : Set (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K))) := by
    have h1 := isClosed_range_starHom σ.toNonUnitalStarAlgHom
    exact h1
  have hstrong : IsStrongLimit (σ.range : Set (WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)))
      (sumOperator X Y) := by
    intro F δ hδ
    obtain ⟨a, ha⟩ := exists_norm_sub_lt_of_bicommutant (ρ := σ.toNonUnitalStarAlgHom) hnd hbi
      (fun z : F ↦ (z : WithLp 2 (H × K))) hδ
    exact ⟨σ a, ⟨a, rfl⟩, fun z hz ↦ ha ⟨z, hz⟩⟩
  obtain ⟨s, ⟨a₀, hs⟩, hs1, hsF⟩ := exists_norm_le_one_approx hrange (norm_sumOperator_le hX hY)
    hstrong {i₁ ξ, i₂ η} hε
  obtain ⟨a, ha, han⟩ := exists_apply_eq_norm_eq σ.toNonUnitalStarAlgHom a₀
  have hsa : σ a = s := ha.trans hs
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [han]
    exact (congrArg norm hs).trans_le hs1
  · have h1 := hsF (i₁ ξ) (by simp)
    rw [← hsa] at h1
    exact (WithLp.norm_fst_le _ _).trans_lt h1
  · have h1 := hsF (i₂ η) (by simp)
    rw [← hsa] at h1
    exact (WithLp.norm_snd_le _ _).trans_lt h1

/-- **Vector states of inequivalent irreducible representations are at distance two**: for
[irreducible π and ρ](hyp:hπ,hρ) [without a nonzero intertwiner](hyp:h), [unit vectors ξ and
η](hyp:hξ,hη) and [δ > 0](hyp:hδ), [some element of norm at most one separates the two vector states
by more than 2 − δ](goal). -/
theorem exists_two_sub_lt_norm_of_disjoint {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    {ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)} (hπ : IsIrreducibleAction π.toNonUnitalStarAlgHom)
    (hρ : IsIrreducibleAction ρ.toNonUnitalStarAlgHom)
    (h : ∀ T : H →L[ℂ] K,
      Intertwines π.toNonUnitalStarAlgHom ρ.toNonUnitalStarAlgHom T → T = 0)
    {ξ : H} {η : K} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : A, ‖a‖ ≤ 1 ∧ 2 - δ < ‖⟪ξ, π a ξ⟫_ℂ - ⟪η, ρ a η⟫_ℂ‖ := by
  obtain ⟨a, ha, h1, h2⟩ := exists_norm_le_one_of_disjoint hπ hρ h (X := 1) (Y := -1)
    ContinuousLinearMap.norm_id_le (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le) ξ η
    (half_pos hδ)
  refine ⟨a, ha, ?_⟩
  have hξ1 : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; simp
  have hη1 : ⟪η, η⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hη]; simp
  have h3 : ⟪ξ, π a ξ⟫_ℂ - ⟪η, ρ a η⟫_ℂ =
      2 + (⟪ξ, π a ξ - ξ⟫_ℂ - ⟪η, ρ a η + η⟫_ℂ) := by
    rw [inner_sub_right, inner_add_right, hξ1, hη1]
    ring
  have h4 : ‖⟪ξ, π a ξ - ξ⟫_ℂ‖ < δ / 2 := by
    refine (norm_inner_le_norm _ _).trans_lt ?_
    rw [hξ, one_mul]
    exact h1
  have h5 : ‖⟪η, ρ a η + η⟫_ℂ‖ < δ / 2 := by
    refine (norm_inner_le_norm _ _).trans_lt ?_
    rw [hη, one_mul]
    simpa using h2
  have h6 := norm_sub_le ⟪ξ, π a ξ - ξ⟫_ℂ ⟪η, ρ a η + η⟫_ℂ
  have h7 := norm_sub_norm_le (2 : ℂ) (-(⟪ξ, π a ξ - ξ⟫_ℂ - ⟪η, ρ a η + η⟫_ℂ))
  rw [sub_neg_eq_add, norm_neg, Complex.norm_ofNat] at h7
  rw [h3]
  linarith

end Toolkit.Foundations.Operator
