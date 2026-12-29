module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Topology.Baire.Lemmas
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveNormAttainment
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveSpectrumTopology

/-!
# The primitive spectrum is a Baire space

The primitive spectrum of every C*-algebra, separable or not, is a Baire space: B. Blackadar,
*Operator Algebras* (2006), II.6.5.14. The proof is direct. Given dense open sets, it builds
positive elements `b n` of norm one, each supported where a cutoff of its predecessor equals one,
such that a primitive ideal omitting `b (n + 1)` lies in the `n`-th set. Weak-star compactness and
the Krein-Milman lemma give one pure state equal to one at all the cutoffs. The kernel of its
Gelfand-Naimark-Segal representation lies in all the open sets.
-/

public section

universe u

open Set Topology
open scoped ComplexOrder

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- If [finitely many of the contractions e n always share a quasi-state equal to one at each of
them](hyp:h), then [one pure state equals one at every e n](goal). -/
theorem exists_isPureState_forall_eq_one (e : ℕ → A) (he : ∀ n, ‖e n‖ ≤ 1)
    (h : ∀ N, ∃ f ∈ quasiStateSpace A, ∀ n < N, f (e n) = 1) :
    ∃ f : WeakDual ℂ A, IsPureState f ∧ ∀ n, f (e n) = 1 := by
  let : IsScalarTower ℝ ℂ (WeakDual ℂ A) :=
    inferInstanceAs (IsScalarTower ℝ ℂ (A →L[ℂ] ℂ))
  let : LocallyConvexSpace ℝ (WeakDual ℂ A) :=
    (WeakDual.withSeminorms ℂ A).toLocallyConvexSpace
  let F : ℕ → Set (WeakDual ℂ A) := fun n ↦ quasiStateSpace A ∩ {f | f (e n) = 1}
  have hclosed (n : ℕ) : IsClosed {f : WeakDual ℂ A | f (e n) = 1} :=
    isClosed_eq (WeakDual.eval_continuous _) continuous_const
  have hextr (n : ℕ) : IsExtreme ℝ (quasiStateSpace A) (F n) := by
    refine ⟨inter_subset_left, ?_⟩
    intro f hf g hg k hk hseg
    refine ⟨hf, ?_⟩
    obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hseg
    have hfn := (norm_quasiState_apply_le f hf (e n)).trans (he n)
    have hgn := (norm_quasiState_apply_le g hg (e n)).trans (he n)
    have hreal := congrArg (fun l : WeakDual ℂ A ↦ (l (e n)).re) hcomb
    change (s • f (e n) + t • g (e n)).re = _ at hreal
    have hk1 : k (e n) = 1 := hk.2
    rw [hk1] at hreal
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re] at hreal
    have hf1 := (Complex.re_le_norm (f (e n))).trans hfn
    have hg1 := (Complex.re_le_norm (g (e n))).trans hgn
    have hre : (f (e n)).re = 1 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hg1)]
    have him : (f (e n)).im = 0 := by
      have hsq := Complex.sq_norm (f (e n))
      rw [Complex.normSq_apply, hre] at hsq
      nlinarith [norm_nonneg (f (e n)), mul_self_nonneg (f (e n)).im]
    exact Complex.ext hre him
  have hcompact : IsCompact (⋂ n, F n) := by
    refine (isCompact_quasiStateSpace (A := A)).of_isClosed_subset ?_
      (iInter_subset_of_subset 0 inter_subset_left)
    exact isClosed_iInter fun n ↦
      (isCompact_quasiStateSpace (A := A)).isClosed.inter (hclosed n)
  have hne : (⋂ n, F n).Nonempty := by
    have hfin := (isCompact_quasiStateSpace (A := A)).inter_iInter_nonempty
      (fun n ↦ {f : WeakDual ℂ A | f (e n) = 1}) hclosed (by
        intro u
        obtain ⟨N, hN⟩ := u.exists_nat_subset_range
        obtain ⟨f, hf, hfe⟩ := h N
        exact ⟨f, hf, mem_iInter₂.mpr fun n hn ↦ hfe n (Finset.mem_range.mp (hN hn))⟩)
    obtain ⟨f, hf, hfe⟩ := hfin
    exact ⟨f, mem_iInter.mpr fun n ↦ ⟨hf, mem_iInter.mp hfe n⟩⟩
  obtain ⟨f, hf⟩ := hcompact.extremePoints_nonempty hne
  have hfe (n : ℕ) : f (e n) = 1 := (mem_iInter.mp hf.1 n).2
  refine ⟨f, ⟨?_, (isExtreme_iInter hextr).extremePoints_subset_extremePoints hf⟩, hfe⟩
  rintro rfl
  exact zero_ne_one (hfe 0)

/-- A cutoff function that vanishes up to 1/4 and equals one from 1/2 on. -/
private noncomputable def upperCut (t : ℝ) : ℝ := max 0 (min 1 (4 * t - 1))

/-- A cutoff function that vanishes up to 1/2 and is positive beyond. -/
private noncomputable def innerCut (t : ℝ) : ℝ := max 0 (2 * t - 1)

private lemma upperCut_mul_innerCut (t : ℝ) : upperCut t * innerCut t = innerCut t := by
  unfold upperCut innerCut
  rcases le_total t (1 / 2) with h | h
  · rw [max_eq_left (by linarith : 2 * t - 1 ≤ 0), mul_zero]
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 4 * t - 1), max_eq_right zero_le_one, one_mul]

private lemma mul_upperCut_div (t : ℝ) : t * (upperCut t * (max t (1 / 4))⁻¹) = upperCut t := by
  rcases le_total t (1 / 4) with h | h
  · have : upperCut t = 0 := by
      unfold upperCut
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [this]
  · have ht : t ≠ 0 := by linarith
    rw [max_eq_left h]
    field_simp

private lemma mul_innerCut_div (t : ℝ) : t * (innerCut t * (max t (1 / 4))⁻¹) = innerCut t := by
  rcases le_total t (1 / 4) with h | h
  · have : innerCut t = 0 := by
      unfold innerCut
      exact max_eq_left (by linarith)
    simp [this]
  · have ht : t ≠ 0 := by linarith
    rw [max_eq_left h]
    field_simp

private lemma continuous_upperCut : Continuous upperCut := by unfold upperCut; fun_prop

private lemma continuous_innerCut : Continuous innerCut := by unfold innerCut; fun_prop

private lemma upperCut_zero : upperCut 0 = 0 := by norm_num [upperCut]

private lemma innerCut_zero : innerCut 0 = 0 := by norm_num [innerCut]

private lemma continuous_div {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun t : ℝ ↦ g t * (max t (1 / 4))⁻¹ :=
  hg.mul (Continuous.inv₀ (by fun_prop) fun t ↦
    (lt_of_lt_of_le (by norm_num) (le_max_right t (1 / 4))).ne')

private lemma cutoff_facts {b : A} (hb : IsSelfAdjoint b) :
    (∃ c, cfcₙ upperCut b = b * c) ∧ (∃ c, cfcₙ innerCut b = b * c) ∧
      cfcₙ upperCut b * cfcₙ innerCut b = cfcₙ innerCut b ∧ ‖cfcₙ upperCut b‖ ≤ 1 := by
  have hu := continuous_upperCut
  have hi := continuous_innerCut
  have factor {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0)
      (hmul : ∀ t, t * (g t * (max t (1 / 4))⁻¹) = g t) : ∃ c, cfcₙ g b = b * c := by
    refine ⟨cfcₙ (fun t ↦ g t * (max t (1 / 4))⁻¹) b, ?_⟩
    have h := cfcₙ_mul (fun t : ℝ ↦ t) (fun t ↦ g t * (max t (1 / 4))⁻¹) b
      continuous_id.continuousOn rfl (continuous_div hg).continuousOn (by simp [hg0])
    rw [cfcₙ_id' ℝ b] at h
    rw [← h]
    exact congrArg (fun k ↦ cfcₙ k b) (funext fun t ↦ (hmul t).symm)
  refine ⟨factor hu upperCut_zero mul_upperCut_div, factor hi innerCut_zero mul_innerCut_div,
    ?_, ?_⟩
  · rw [← cfcₙ_mul upperCut innerCut b hu.continuousOn upperCut_zero hi.continuousOn
      innerCut_zero]
    exact congrArg (fun k ↦ cfcₙ k b) (funext upperCut_mul_innerCut)
  · refine norm_cfcₙ_le (fun t _ ↦ ?_)
    unfold upperCut
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)

private lemma coe_bot_eq : ((⊥ : TwoSidedIdeal A) : Set A) = {0} := by
  ext x
  exact TwoSidedIdeal.mem_bot A

/-- A primitive ideal outside which [d](hyp:hd) does not vanish and that lies in [an open set
U](hyp:hU,hp) yields [a norm-one multiple y of d such that every primitive ideal omitting y y*
lies in U](goal). -/
lemma exists_localised_multiple {U : Set (PrimitiveSpectrum A)} (hU : IsOpen U)
    {p : PrimitiveSpectrum A} (hp : p ∈ U) {d : A} (hd : d ∉ p.val) :
    ∃ y : A, ‖y‖ = 1 ∧ (∃ z, y = d * z) ∧
      ∀ q : PrimitiveSpectrum A, y * star y ∉ q.val → q ∈ U := by
  obtain ⟨I, hI⟩ := (isClosed_primitiveSpectrum_iff Uᶜ).mp hU.isClosed_compl
  have hnot : ¬ I.val ≤ p.val := fun hle ↦ (hI.symm ▸ hle : p ∈ Uᶜ) hp
  obtain ⟨c, hcI, hcp⟩ := SetLike.not_le_iff_exists.mp hnot
  obtain ⟨π, hπ⟩ := p.property
  rw [← hπ, π.val.mem_kernel_iff] at hd hcp
  obtain ⟨v, hv⟩ : ∃ v, π.val.hom c v ≠ 0 := by
    by_contra! hz
    exact hcp (ContinuousLinearMap.ext hz)
  obtain ⟨x, hx⟩ : ∃ x, π.val.hom d (π.val.hom x (π.val.hom c v)) ≠ 0 := by
    by_contra! hz
    refine hd (ContinuousLinearMap.ext_on (π.dense_orbit_span _ hv) ?_)
    rintro _ ⟨x, rfl⟩
    simpa using hz x
  let y₀ : A := d * (x * c)
  have hy₀ : y₀ ≠ 0 := by
    intro hz
    apply hx
    have := congrArg (fun a ↦ π.val.hom a v) hz
    simpa [y₀] using this
  refine ⟨((‖y₀‖⁻¹ : ℝ) : ℂ) • y₀, ?_, ⟨((‖y₀‖⁻¹ : ℝ) : ℂ) • (x * c), ?_⟩, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]
  · simp only [y₀, mul_smul_comm]
  · intro q hq
    by_contra hqU
    have hIq : I.val ≤ q.val := by
      have : q ∈ primitiveHull I.val := hI ▸ hqU
      exact this
    have hcq : y₀ ∈ q.val := q.val.mul_mem_left _ _ (q.val.mul_mem_left _ _ (hIq hcI))
    apply hq
    obtain ⟨σ, hσ⟩ := q.property
    rw [← hσ, σ.val.mem_kernel_iff] at hcq ⊢
    rw [map_mul, map_smul, hcq, smul_zero, zero_mul]

/-- For [an element b = yy* of norm one](hyp:hb) there are [a self-adjoint contraction e and a
nonzero element d, both multiples of b, with ed = d](goal). -/
lemma exists_cutoff {b : A} (hb : ∃ y : A, ‖y‖ = 1 ∧ b = y * star y) :
    ∃ e d : A, IsSelfAdjoint e ∧ ‖e‖ ≤ 1 ∧ (∃ c, e = b * c) ∧ d ≠ 0 ∧ (∃ c, d = b * c) ∧
      e * d = d := by
  obtain ⟨y, hy, rfl⟩ := hb
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hb0 : 0 ≤ y * star y := mul_star_self_nonneg y
  have hbn : ‖y * star y‖ = 1 := by rw [CStarRing.norm_self_mul_star, hy, one_mul]
  have hmem : (1 : ℝ) ∈ quasispectrum ℝ (y * star y) := by
    obtain ⟨t, ht, htn⟩ :=
      (NonUnitalIsometricContinuousFunctionalCalculus.isGreatest_norm_quasispectrum
        (𝕜 := ℝ) (y * star y) hb0.isSelfAdjoint).1
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg _ hb0 t ht
    have ht1 : t = 1 := by
      have h : ‖t‖ = 1 := htn.trans hbn
      rwa [Real.norm_of_nonneg ht0] at h
    exact ht1 ▸ ht
  obtain ⟨h1, h2, h3, h4⟩ := cutoff_facts hb0.isSelfAdjoint
  refine ⟨cfcₙ upperCut (y * star y), cfcₙ innerCut (y * star y),
    cfcₙ_predicate upperCut (y * star y), h4, h1, ?_, h2, h3⟩
  intro hz
  have h := norm_apply_le_norm_cfcₙ innerCut (y * star y) hmem
    continuous_innerCut.continuousOn innerCut_zero hb0.isSelfAdjoint
  rw [hz, norm_zero] at h
  norm_num [innerCut] at h

/-- Let [every b n be of the form yy* with y of norm one](hyp:hb), let [every e n be a self-adjoint
contraction](hyp:he,hen), and suppose that [e n fixes b (n + 1)](hyp:hfix) and that [b (n + 1) is a
right multiple of b n](hyp:hmul). Then [one pure state equals one at every (e n)*(e n)](goal). -/
theorem exists_isPureState_of_nested (b e : ℕ → A)
    (hb : ∀ n, ∃ y : A, ‖y‖ = 1 ∧ b n = y * star y) (he : ∀ n, IsSelfAdjoint (e n))
    (hen : ∀ n, ‖e n‖ ≤ 1) (hfix : ∀ n, e n * b (n + 1) = b (n + 1))
    (hmul : ∀ n, ∃ w, b (n + 1) = b n * w) :
    ∃ f : WeakDual ℂ A, IsPureState f ∧ ∀ n, f (star (e n) * e n) = 1 := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hsa (n : ℕ) : IsSelfAdjoint (b n) := by
    obtain ⟨y, -, hy⟩ := hb n
    rw [hy]
    exact .mul_star_self y
  have hfix' (n k : ℕ) : e n * b (n + 1 + k) = b (n + 1 + k) := by
    induction k with
    | zero => exact hfix n
    | succ k ih =>
      obtain ⟨w, hw⟩ := hmul (n + 1 + k)
      change e n * b (n + 1 + k + 1) = b (n + 1 + k + 1)
      rw [hw, ← mul_assoc, ih]
  refine exists_isPureState_forall_eq_one (fun n ↦ star (e n) * e n) (fun n ↦ ?_) fun N ↦ ?_
  · rw [CStarRing.norm_star_mul_self]
    exact mul_le_one₀ (hen n) (norm_nonneg _) (hen n)
  · obtain ⟨y, hy, hby⟩ := hb N
    obtain ⟨f, hf, -, hfy⟩ := idealNormAttainingQuasiStates_nonempty (⊥ : TwoSidedIdeal A) (star y)
    refine ⟨f, hf, fun n hn ↦ ?_⟩
    have hone : f (b N) = 1 := by
      rw [coe_bot_eq, Metric.infDist_singleton, dist_zero_right, norm_star, hy, star_star] at hfy
      rw [hby, hfy]
      norm_num
    have hle : b N ≤ star (e n) * e n := by
      obtain ⟨k, rfl⟩ : ∃ k, N = n + 1 + k := ⟨N - (n + 1), by omega⟩
      have h1 := hfix' n k
      have h2 : b (n + 1 + k) * e n = b (n + 1 + k) := by
        have := congrArg star h1
        rwa [star_mul, (he n).star_eq, (hsa _).star_eq] at this
      have h3 := CStarAlgebra.star_left_conjugate_le_norm_smul (a := e n)
        (b := b (n + 1 + k)) (hsa _)
      have h4 : ‖b (n + 1 + k)‖ = 1 := by
        rw [hby, CStarRing.norm_self_mul_star, hy, one_mul]
      rw [h4, one_smul, (he n).star_eq, h1, h2] at h3
      rwa [(he n).star_eq]
    have hmono : (f (b N)).re ≤ (f (star (e n) * e n)).re :=
      (Complex.le_def.mp ((quasiStatePositiveLinearMap f hf).monotone' hle)).1
    rw [hone, Complex.one_re] at hmono
    have hbound := quasiState_star_mul_self_re_le_norm_sq f hf (e n)
    have hsq : ‖e n‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hen n)
    exact Complex.ext (le_antisymm (hbound.trans hsq) hmono) (hf.1 (e n)).2

/-- [Every nonzero element of a C*-algebra](hyp:hd) [lies outside some primitive ideal that belongs
to](goal) [a given dense set](hyp:hdense). -/
lemma exists_not_mem_of_dense {U : Set (PrimitiveSpectrum A)} (hdense : Dense U) {d : A}
    (hd : d ≠ 0) : ∃ q ∈ U, d ∉ q.val := by
  have hpos : 0 < Metric.infDist d ((⊥ : TwoSidedIdeal A) : Set A) := by
    rwa [coe_bot_eq, Metric.infDist_singleton, dist_zero_right, norm_pos_iff]
  obtain ⟨p, -, hp⟩ := exists_primitiveQuotientNorm_eq_infDist ⊥ _ hpos
  obtain ⟨q, hqpos, hqU⟩ := hdense.inter_open_nonempty _ (isOpen_primitiveQuotientNorm_gt d 0) ⟨p, by
    change 0 < primitiveQuotientNorm p d
    rw [hp]
    exact hpos⟩
  refine ⟨q, hqU, fun hmem ↦ ?_⟩
  have h : 0 < primitiveQuotientNorm q d := hqpos
  exact h.ne' (Metric.infDist_zero_of_mem hmem)

/-- The [primitive spectrum of every complex C*-algebra](hyp:A,hA) [is a Baire space](goal). -/
theorem primitiveSpectrum_baireSpace : BaireSpace (PrimitiveSpectrum A) := by
  refine ⟨fun U hU hdense ↦ dense_iff_inter_open.mpr fun W hW hWne ↦ ?_⟩
  choose cut core hcut hcut1 hcutb hcore hcoreb hfix using
    fun b : {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y} ↦ exists_cutoff b.2
  -- One step of the construction.
  have hstep (n : ℕ) (b : {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y}) :
      ∃ b' : {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y},
        (∃ w, b'.1 = core b * w) ∧ ∀ q : PrimitiveSpectrum A, b'.1 ∉ q.val → q ∈ U n := by
    obtain ⟨q, hqU, hdq⟩ := exists_not_mem_of_dense (hdense n) (hcore b)
    obtain ⟨y', hy', ⟨z, hz⟩, hq'⟩ := exists_localised_multiple (hU n) hqU hdq
    exact ⟨⟨y' * star y', y', hy', rfl⟩, ⟨z * star y', by rw [← mul_assoc, ← hz]⟩, hq'⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b : {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y},
      ∀ q : PrimitiveSpectrum A, b.1 ∉ q.val → q ∈ W := by
    obtain ⟨p, hp⟩ := hWne
    obtain ⟨π, hπ⟩ := p.property
    obtain ⟨a, ha⟩ := π.property.1
    obtain ⟨y, hy, -, hq⟩ := exists_localised_multiple hW hp (d := a) (by
      rwa [← hπ, π.val.mem_kernel_iff])
    exact ⟨⟨y * star y, y, hy, rfl⟩, hq⟩
  choose next hnext hnextU using hstep
  let b : ℕ → {b : A // ∃ y : A, ‖y‖ = 1 ∧ b = y * star y} :=
    fun n ↦ Nat.rec b₀ (fun n b ↦ next n b) n
  obtain ⟨f, hpure, hf⟩ := exists_isPureState_of_nested (fun n ↦ (b n).1) (fun n ↦ cut (b n))
    (fun n ↦ (b n).2) (fun n ↦ hcut _) (fun n ↦ hcut1 _)
    (fun n ↦ by
      obtain ⟨w, hw⟩ := hnext n (b n)
      change cut (b n) * (next n (b n)).1 = (next n (b n)).1
      rw [hw, ← mul_assoc, hfix])
    (fun n ↦ by
      obtain ⟨w, hw⟩ := hnext n (b n)
      obtain ⟨c, hc⟩ := hcoreb (b n)
      exact ⟨c * w, by
        change (next n (b n)).1 = _
        rw [hw, hc, mul_assoc]⟩)
  obtain ⟨π, v, -, hvector, hcyclic⟩ := exists_cyclicRepresentation_of_quasiState f hpure.2.1
  have hirred := π.isIrreducible_of_isPureState f v hpure hvector hcyclic
  let p : PrimitiveSpectrum A := ⟨π.kernel, ⟨π, hirred⟩, rfl⟩
  have hbp (n : ℕ) : (b n).1 ∉ p.val := by
    intro hmem
    have hz : π.hom (b n).1 = 0 := (π.mem_kernel_iff _).mp hmem
    obtain ⟨c, hc⟩ := hcutb (b n)
    have hez : π.hom (star (cut (b n)) * cut (b n)) = 0 := by
      rw [map_mul, show cut (b n) = (b n).1 * c from hc, map_mul, hz, zero_mul, mul_zero]
    have h1 := hvector (star (cut (b n)) * cut (b n))
    rw [hez, hf n] at h1
    simp at h1
  exact ⟨p, hb₀ p (hbp 0), mem_iInter.mpr fun n ↦ hnextU n (b n) p (hbp (n + 1))⟩

end Toolkit.Tricks.Analysis.Normed
