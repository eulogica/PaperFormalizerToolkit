module

public import Toolkit.Foundations.Operator.L2Fubini
public import Toolkit.Staging.CStarTensorNorms.FaithfulRepresentation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Representations without compact operators

A separable unital C*-algebra has a faithful representation on ℓ² in which only the zero element
acts by a compact operator: take the sum of a separating sequence of cyclic representations, each
repeated infinitely often.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open Toolkit.Tricks.Analysis.Normed TopologicalSpace Filter Topology
open scoped InnerProductSpace CStarAlgebra

universe u v w

/-! ### Separable Hilbert spaces -/

/-- [A countable Hilbert sum of separable Hilbert spaces](hyp:H) [is separable](goal). -/
theorem separableSpace_hilbertSum {ι : Type v} [Countable ι] (H : ι → Type w)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, SeparableSpace (H i)] :
    SeparableSpace (lp H 2) := by
  classical
  let S : Set (lp H 2) := ⋃ i, Set.range (lp.single 2 i : H i → lp H 2)
  have hS : IsSeparable S := .iUnion fun i ↦
    isSeparable_range (lp.isometry_single (p := 2) i).continuous
  let V : Submodule ℂ (lp H 2) := (Submodule.span ℂ S).topologicalClosure
  have hV : (V : Set (lp H 2)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (lp.hasSum_single (p := 2) (by norm_num) v) (.of_forall fun s ↦ V.sum_mem fun i _ ↦ ?_)
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Set.mem_range_self _⟩))
  have h1 : IsSeparable (V : Set (lp H 2)) := hS.span.closure
  rw [hV] at h1
  exact isSeparable_univ_iff.mp h1

/-- [An orthonormal family](hyp:hv) in a separable Hilbert space [is countable](goal). -/
theorem _root_.Orthonormal.countable_index {K : Type w} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [SeparableSpace K] {ι : Type v} {v : ι → K} (hv : Orthonormal ℂ v) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun i ↦ Metric.isOpen_ball)
    fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  have h1 : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, hv.2 hij, hv.1 i, hv.1 j]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v i - v j)]

/-- [A separable Hilbert space of infinite dimension](hyp:hK) [is isometric to ℓ²](goal). -/
theorem nonempty_linearIsometryEquiv_l2 (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [SeparableSpace K] (hK : ¬ FiniteDimensional ℂ K) :
    Nonempty (K ≃ₗᵢ[ℂ] HilbertSumL2 ℕ ℂ) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ K
  have hc : Countable s := b.orthonormal.countable_index
  have hs : Infinite s := by
    by_contra h
    have hf : Finite s := not_infinite_iff_finite.mp h
    have h1 : Set.Finite (Set.range b) := Set.finite_range b
    have h2 : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ h1
    have h3 : Submodule.span ℂ (Set.range b) = ⊤ := by
      rw [← b.dense_span]
      exact (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq.symm
    rw [h3] at h2
    exact hK (Module.Finite.equiv Submodule.topEquiv)
  obtain ⟨e⟩ : Nonempty (s ≃ ℕ) := nonempty_equiv_of_countable
  have he : Orthonormal ℂ (b ∘ e.symm) := b.orthonormal.comp _ e.symm.injective
  have hd : ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ e.symm))).topologicalClosure := by
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, b.dense_span]
  exact ⟨(HilbertBasis.mk he hd).repr⟩

/-! ### The representation -/

variable (A : Type u) [CStarAlgebra A] [SeparableSpace A]

/-- [A separable unital C*-algebra](hyp:A) [has a sequence of unital representations on separable
Hilbert spaces that separates its points](goal). -/
theorem exists_separating_sequence :
    ∃ (H : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (H n)) (_ : ∀ n, InnerProductSpace ℂ (H n))
      (_ : ∀ n, CompleteSpace (H n)) (_ : ∀ n, SeparableSpace (H n))
      (π : ∀ n, A →⋆ₙₐ[ℂ] (H n →L[ℂ] H n)), (∀ n, π n 1 = 1) ∧
        ∀ a, (∀ n, π n a = 0) → a = 0 := by
  let d := denseSeq A
  choose f hf hfa using fun n ↦ exists_quasiState_apply_star_mul_self_eq_sq_norm (d n)
  choose π v hvn hv hcyc using fun n ↦ exists_cyclicRepresentation_of_quasiState (f n) (hf n)
  have hsep (n : ℕ) : SeparableSpace (π n).H := by
    have h1 : IsSeparable (Set.range fun a : A ↦ (π n).hom a (v n)) :=
      isSeparable_range ((ContinuousLinearMap.apply ℂ (π n).H (v n)).continuous.comp
        (π n).continuous_hom)
    have h2 := (h1.span (R := ℂ)).closure
    rw [(hcyc n).closure_eq] at h2
    exact isSeparable_univ_iff.mp h2
  have h1 (n : ℕ) : (π n).hom 1 = 1 := by
    refine ContinuousLinearMap.ext_on (hcyc n) ?_
    rintro _ ⟨a, rfl⟩
    change (π n).hom 1 ((π n).hom a (v n)) = (π n).hom a (v n)
    have h2 := congrArg (fun T ↦ T (v n)) (map_mul (π n).hom 1 a)
    rw [one_mul] at h2
    exact h2.symm
  have hv1 (n : ℕ) : ‖v n‖ ≤ 1 := by
    have h2 : ‖(f n).toStrongDual‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
        rw [one_mul]
        exact norm_quasiState_apply_le (f n) (hf n) a
    rw [← hvn n] at h2
    nlinarith [norm_nonneg (v n)]
  have hd (n : ℕ) : ‖(π n).hom (d n) (v n)‖ = ‖d n‖ := by
    have h2 : ((‖(π n).hom (d n) (v n)‖ ^ 2 : ℝ) : ℂ) = ((‖d n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, Complex.ofReal_pow, ← hfa n, ← hv n, map_mul, map_star]
      change _ = ⟪v n, star ((π n).hom (d n)) ((π n).hom (d n) (v n))⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      rfl
    have h3 : ‖(π n).hom (d n) (v n)‖ ^ 2 = ‖d n‖ ^ 2 := by exact_mod_cast h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3
  refine ⟨fun n ↦ (π n).H, fun n ↦ inferInstance, fun n ↦ inferInstance, fun n ↦ inferInstance,
    hsep, fun n ↦ (π n).hom, h1, fun a ha ↦ ?_⟩
  by_contra hne
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq A) a (‖a‖ / 2) (by positivity)
  rw [dist_eq_norm] at hn
  have h2 : ‖d n‖ ≤ ‖a - d n‖ := by
    calc ‖d n‖ = ‖(π n).hom (a - d n) (v n)‖ := by
          rw [map_sub, ha n, zero_sub, neg_apply, norm_neg, hd]
      _ ≤ ‖(π n).hom (a - d n)‖ * ‖v n‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖a - d n‖ * 1 := by
          gcongr
          · exact NonUnitalStarAlgHom.norm_apply_le _ _
          · exact hv1 n
      _ = ‖a - d n‖ := mul_one _
  have h3 : ‖a‖ ≤ ‖a - d n‖ + ‖d n‖ := by simpa using norm_add_le (a - d n) (d n)
  have h4 : ‖a - d n‖ < ‖a‖ / 2 := hn
  linarith

/-- In a Hilbert sum in which each summand occurs infinitely often, [a sum of representations that
is compact at a](hyp:ha) [vanishes at a in each summand](goal). -/
theorem apply_eq_zero_of_isCompactOperator_repeated {A : Type u} [NonUnitalCStarAlgebra A]
    {H : ℕ → Type w} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    [∀ n, CompleteSpace (H n)] (π : ∀ n, A →⋆ₙₐ[ℂ] (H n →L[ℂ] H n)) {a : A}
    (ha : IsCompactOperator (hilbertSumRepresentation (fun p : ℕ × ℕ ↦ π p.1) a)) (n : ℕ) :
    π n a = 0 := by
  classical
  let E : ℕ × ℕ → Type w := fun p ↦ H p.1
  refine ContinuousLinearMap.ext fun x ↦ ?_
  by_contra hx
  change π n a x ≠ 0 at hx
  let T := hilbertSumRepresentation (fun p : ℕ × ℕ ↦ π p.1) a
  let e : ℕ → lp E 2 := fun m ↦ lp.single 2 (n, m) x
  have hT (m k : ℕ) : T (e m) (n, k) = if k = m then π n a x else 0 := by
    change π n a ((lp.single 2 (n, m) x : lp E 2) (n, k)) = _
    split_ifs with h
    · subst h
      rw [lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ (fun h' ↦ h (congrArg Prod.snd h')), map_zero]
  have hmem (m : ℕ) : T (e m) ∈ closure (T '' Metric.closedBall 0 ‖x‖) := by
    refine subset_closure ⟨e m, ?_, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (lp.norm_single (E := E) (by norm_num) (n, m) x).le
  obtain ⟨y, -, φ, hφ, hy⟩ := (ha.isCompact_closure_image_closedBall ‖x‖).tendsto_subseq hmem
  have hcau := hy.cauchySeq
  rw [Metric.cauchySeq_iff'] at hcau
  obtain ⟨N, hN⟩ := hcau ‖π n a x‖ (norm_pos_iff.mpr hx)
  have h1 := hN (N + 1) N.le_succ
  have h2 : φ N ≠ φ (N + 1) := (hφ N.lt_succ_self).ne
  have h3 : (T (e (φ (N + 1))) - T (e (φ N))) (n, φ (N + 1)) = π n a x := by
    rw [lp.coeFn_sub, Pi.sub_apply, hT, hT, if_pos rfl, if_neg h2.symm, sub_zero]
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm] at h1
  have h4 := lp.norm_apply_le_norm (E := E) (by norm_num : (2 : ENNReal) ≠ 0)
    (T (e (φ (N + 1))) - T (e (φ N))) (n, φ (N + 1))
  rw [h3] at h4
  exact absurd h4 (not_le.mpr h1)

/-- **Representations without compact operators**: [a separable unital C*-algebra A ≠ 0](hyp:A)
[has a faithful unital representation on ℓ² in which only 0 acts by a compact operator](goal). -/
theorem exists_faithful_essential_representation [Nontrivial A] :
    ∃ ρ : A →⋆ₐ[ℂ] (HilbertSumL2 ℕ ℂ →L[ℂ] HilbertSumL2 ℕ ℂ), Function.Injective ρ ∧
      ∀ a, IsCompactOperator (ρ a) → a = 0 := by
  obtain ⟨H, _, _, _, _, π, h1, hπ⟩ := exists_separating_sequence A
  let E : ℕ × ℕ → Type u := fun p ↦ H p.1
  let σ₀ := hilbertSumRepresentation (H := E) fun p : ℕ × ℕ ↦ π p.1
  let σ : A →⋆ₐ[ℂ] (lp E 2 →L[ℂ] lp E 2) :=
    { σ₀ with
      map_one' := by
        ext v p
        change π p.1 1 (v p) = v p
        rw [h1]
        rfl
      commutes' := fun c ↦ by
        ext v p
        change π p.1 (algebraMap ℂ A c) (v p) = c • v p
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h1]
        rfl }
  have hσ (a : A) (ha : IsCompactOperator (σ a)) : a = 0 :=
    hπ a fun n ↦ apply_eq_zero_of_isCompactOperator_repeated π ha n
  have hinj : Function.Injective σ := (injective_iff_map_eq_zero σ).mpr fun a ha ↦ hσ a <| by
    rw [ha]
    exact isCompactOperator_zero
  have hinf : ¬ FiniteDimensional ℂ (lp E 2) := fun h ↦ by
    have := FiniteDimensional.proper ℂ (lp E 2)
    exact one_ne_zero (hσ 1 (isCompactOperator_of_locallyCompactSpace_dom (σ 1)))
  have : SeparableSpace (lp E 2) := separableSpace_hilbertSum E
  obtain ⟨U⟩ := nonempty_linearIsometryEquiv_l2 (lp E 2) hinf
  let Φ := U.conjStarAlgEquiv
  let Ψ : (lp E 2 →L[ℂ] lp E 2) →⋆ₐ[ℂ] (HilbertSumL2 ℕ ℂ →L[ℂ] HilbertSumL2 ℕ ℂ) := Φ
  have hΨ : Function.Injective Ψ := Φ.injective
  refine ⟨Ψ.comp σ, hΨ.comp hinj, fun a ha ↦ hσ a ?_⟩
  have h2 : (σ a : lp E 2 → lp E 2) = U.symm ∘ (Ψ (σ a)) ∘ U := by
    ext1 v
    change σ a v = U.symm (U.conjStarAlgEquiv (σ a) (U v))
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply, U.symm_apply_apply]
  rw [h2]
  exact (ha.comp_clm (U : lp E 2 →L[ℂ] HilbertSumL2 ℕ ℂ)).clm_comp
    (U.symm : HilbertSumL2 ℕ ℂ →L[ℂ] lp E 2)

end Toolkit.Foundations.Operator.Nuclearity
