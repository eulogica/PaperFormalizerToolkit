module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LocalReflexivitySelection

/-!
# The stages of the Davis–Johnson construction

Let `X` be a Banach space whose canonical image has infinite codimension in the bidual. This file
chooses, by recursion, bidual vectors `F N` that are biorthogonal modulo `X` to functionals `G N`,
increasing finite sets of functionals `A N`, and for each stage `N` vectors `σ N j`, for `j ≤ N`,
of `X` which agree with `F j` on `A N`.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.DavisJohnson

open Set Topology

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

/-- A sequence can be chosen recursively so that its `N`-th term satisfies a condition on the terms
up to `N`. -/
theorem exists_seq_of_update {D : Type*} [Nonempty D] (Q : ℕ → (ℕ → D) → Prop)
    (hcongr : ∀ N s s', (∀ m ≤ N, s m = s' m) → Q N s → Q N s')
    (step : ∀ N s, (∀ m < N, Q m s) → ∃ x, Q N (Function.update s N x)) :
    ∃ s, ∀ N, Q N s := by
  classical
  choose! g hg using step
  let t : ℕ → ℕ → D := fun N ↦ Nat.rec (fun _ ↦ Classical.arbitrary D)
    (fun N u ↦ Function.update u N (g N u)) N
  have ht (N : ℕ) : t (N + 1) = Function.update (t N) N (g N (t N)) := rfl
  have hinv (N : ℕ) : ∀ m < N, Q m (t N) := by
    induction N with
    | zero => exact fun m hm ↦ absurd hm (Nat.not_lt_zero m)
    | succ N ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · refine hcongr m (t N) _ (fun i hi ↦ ?_) (ih m hm)
        rw [ht, Function.update_of_ne (by omega)]
      · rw [ht]
        exact hg m (t m) ih
  have hstable (N K : ℕ) : t (N + 1 + K) N = t (N + 1) N := by
    induction K with
    | zero => rfl
    | succ K ih =>
      rw [← Nat.add_assoc, ht, Function.update_of_ne (by omega)]
      exact ih
  refine ⟨fun N ↦ t (N + 1) N, fun N ↦ hcongr N (t (N + 1)) _ (fun m hm ↦ ?_)
    (hinv (N + 1) N (Nat.lt_succ_self N))⟩
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : m + K + 1 = m + 1 + K := by omega
  rw [h1]
  exact hstable m K

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "J" => NormedSpace.inclusionInDoubleDual ℝ X

section Next

variable [CompleteSpace X]

/-- One more bidual vector, annihilated by given finite sets of functionals and biorthogonal modulo
the space to the earlier ones. -/
theorem exists_next (hX : ¬ FiniteDimensional ℝ
      (StrongDual ℝ (StrongDual ℝ X) ⧸ LinearMap.range (J).toLinearMap))
    (A : Finset (StrongDual ℝ X)) (N : ℕ) (F : ℕ → StrongDual ℝ (StrongDual ℝ X))
    (G : ℕ → StrongDual ℝ (StrongDual ℝ (StrongDual ℝ X))) :
    ∃ (F' : StrongDual ℝ (StrongDual ℝ X)) (G' : StrongDual ℝ (StrongDual ℝ (StrongDual ℝ X))),
      ‖F'‖ ≤ 1 ∧ (∀ f ∈ A, F' f = 0) ∧ (∀ m < N, G m F' = 0) ∧ (∀ x, G' (J x) = 0) ∧
        G' F' = 1 ∧ ∀ m < N, G' (F m) = 0 := by
  classical
  let R : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := LinearMap.range (J).toLinearMap
  have hR : IsClosed (R : Set (StrongDual ℝ (StrongDual ℝ X))) :=
    LocalReflexivity.isClosed_range_inclusionInDoubleDual
  let κ : StrongDual ℝ (StrongDual ℝ X) →ₗ[ℝ] (A → ℝ) × (Fin N → ℝ) :=
    LinearMap.prod (LinearMap.pi fun f ↦ (ContinuousLinearMap.apply ℝ ℝ f.val).toLinearMap)
      (LinearMap.pi fun m ↦ (G m.val).toLinearMap)
  let S : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := Submodule.span ℝ (F '' Iio N)
  have hSfin : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((finite_Iio N).image F)
  have hex : ∃ F₀ ∈ LinearMap.ker κ, F₀ ∉ R ⊔ S := by
    by_contra! hle
    apply hX
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker κ)
    have hCfin : FiniteDimensional ℝ C := by
      have h1 : FiniteDimensional ℝ (LinearMap.range κ) := inferInstance
      have h2 : FiniteDimensional ℝ (StrongDual ℝ (StrongDual ℝ X) ⧸ LinearMap.ker κ) :=
        (κ.quotKerEquivRange.symm : _ ≃ₗ[ℝ] _).finiteDimensional
      exact (Submodule.quotientEquivOfIsCompl _ C hC).finiteDimensional
    have hfin : FiniteDimensional ℝ (S ⊔ C : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X))) :=
      Submodule.finiteDimensional_sup S C
    refine Module.Finite.of_surjective (R.mkQ.comp (S ⊔ C).subtype) fun q ↦ ?_
    obtain ⟨z, rfl⟩ := R.mkQ_surjective q
    have hz : z ∈ R ⊔ (S ⊔ C) := by
      have h1 : z ∈ LinearMap.ker κ ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
      rw [← sup_assoc]
      exact sup_le_sup_right (show LinearMap.ker κ ≤ R ⊔ S from hle) C h1
    obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨⟨w, hw⟩, ?_⟩
    have hr' : R.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero R).mpr hr
    change R.mkQ w = R.mkQ (r + w)
    rw [map_add, hr', zero_add]
  obtain ⟨F₀, hF₀, hF₀P⟩ := hex
  have hne : F₀ ≠ 0 := fun h ↦ hF₀P (h ▸ Submodule.zero_mem _)
  have hpos : 0 < ‖F₀‖ := norm_pos_iff.mpr hne
  let F' : StrongDual ℝ (StrongDual ℝ X) := ‖F₀‖⁻¹ • F₀
  have hF' : F' ∈ LinearMap.ker κ := Submodule.smul_mem _ _ hF₀
  have hκ : κ F' = 0 := hF'
  let P : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X) ⧸ R) := S.map R.mkQ
  have hPfin : FiniteDimensional ℝ P := inferInstance
  have hP : IsClosed (P : Set (StrongDual ℝ (StrongDual ℝ X) ⧸ R)) :=
    P.closed_of_finiteDimensional
  have hq : Submodule.Quotient.mk (p := R) F' ∉ P := by
    rintro ⟨s, hs, hsF⟩
    apply hF₀P
    have h1 : F' - s ∈ R := (Submodule.Quotient.eq R).mp hsF.symm
    have h2 : F' ∈ R ⊔ S := by
      have h3 := Submodule.add_mem_sup h1 hs
      rwa [sub_add_cancel] at h3
    have h3 := Submodule.smul_mem (R ⊔ S) ‖F₀‖ h2
    rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h3
  obtain ⟨g, hgP, hg⟩ : ∃ g : StrongDual ℝ (StrongDual ℝ (StrongDual ℝ X) ⧸ R),
      (∀ p ∈ P, g p = 0) ∧ g (Submodule.Quotient.mk (p := R) F') = 1 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hP.isOpen_compl _ hq
    obtain ⟨g₀, -, hg₀P, hg₀⟩ := LocalReflexivity.exists_functional_of_le_norm_sub P
      (Submodule.Quotient.mk (p := R) F') (r := r) fun p hp ↦ by
        by_contra! h
        rw [← dist_eq_norm, dist_comm] at h
        exact hball h hp
    have hne' : g₀ (Submodule.Quotient.mk (p := R) F') ≠ 0 := (hr.trans_le hg₀).ne'
    refine ⟨(g₀ (Submodule.Quotient.mk (p := R) F'))⁻¹ • g₀, fun p hp ↦ ?_, ?_⟩
    · rw [smul_apply, hg₀P p hp, smul_zero]
    · rw [smul_apply]
      exact inv_mul_cancel₀ hne'
  refine ⟨F', g.comp R.mkQL, ?_, ?_, ?_, ?_, hg, ?_⟩
  · change ‖‖F₀‖⁻¹ • F₀‖ ≤ 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · intro f hf
    exact congrFun (congrArg Prod.fst hκ) ⟨f, hf⟩
  · intro m hm
    exact congrFun (congrArg Prod.snd hκ) ⟨m, hm⟩
  · intro x
    change g (Submodule.Quotient.mk (p := R) (J x)) = 0
    have h1 : Submodule.Quotient.mk (p := R) (J x) = 0 :=
      (Submodule.Quotient.mk_eq_zero R).mpr ⟨x, rfl⟩
    rw [h1, map_zero]
  · intro m hm
    exact hgP _ ⟨F m, Submodule.subset_span ⟨m, hm, rfl⟩, rfl⟩

end Next

variable (X) in
/-- The data chosen at one stage. -/
structure Stage where
  A : Finset (StrongDual ℝ X)
  F : StrongDual ℝ (StrongDual ℝ X)
  G : StrongDual ℝ (StrongDual ℝ (StrongDual ℝ X))
  e : StrongDual ℝ X
  σ : ℕ → X

/-- The vectors of the bidual that are normed at stage `N`. -/
def stageVectors (s : ℕ → Stage X) (N : ℕ) : Set (StrongDual ℝ (StrongDual ℝ X)) :=
  {w | ∃ m < N, w = (s m).F ∨ ∃ j ≤ m, w = J ((s m).σ j)}

/-- The conditions on the first `N + 1` stages. -/
structure Good (N : ℕ) (s : ℕ → Stage X) : Prop where
  subset : ∀ m < N, (s m).A ⊆ (s N).A
  mem : ∀ m < N, (s m).e ∈ (s N).A
  norming : ∀ w ∈ Submodule.span ℝ (stageVectors s N), ∀ M : ℝ, 0 ≤ M →
    (∀ f ∈ (s N).A, |w f| ≤ M * ‖f‖) → ‖w‖ ≤ 2 * M
  norm_F : ‖(s N).F‖ ≤ 1
  F_A : ∀ f ∈ (s N).A, (s N).F f = 0
  G_J : ∀ x, (s N).G (J x) = 0
  G_F : (s N).G (s N).F = 1
  G_lt : ∀ m < N, (s N).G (s m).F = 0
  lt_G : ∀ m < N, (s m).G (s N).F = 0
  F_e : (s N).F (s N).e = 1
  exact : ∀ j ≤ N, ∀ f, f ∈ (s N).A ∨ f = (s N).e → f ((s N).σ j) = (s j).F f
  select : ∀ (c : ℕ → ℝ) (x : X),
    ‖∑ j ∈ Finset.range (N + 1), c j • (J ((s N).σ j) - (s j).F)‖ ≤
      10 * ‖∑ j ∈ Finset.range (N + 1), c j • (s j).F - J x‖

theorem Good.congr {N : ℕ} {s s' : ℕ → Stage X} (h : ∀ m ≤ N, s m = s' m) (hs : Good N s) :
    Good N s' := by
  have hN := h N le_rfl
  have hlt (m : ℕ) (hm : m < N) := h m hm.le
  have hvec : stageVectors s N = stageVectors s' N := by
    ext w
    constructor
    · rintro ⟨m, hm, hw⟩
      exact ⟨m, hm, by rwa [← hlt m hm]⟩
    · rintro ⟨m, hm, hw⟩
      exact ⟨m, hm, by rwa [hlt m hm]⟩
  have hsum (g : ℕ → Stage X → StrongDual ℝ (StrongDual ℝ X)) :
      ∑ j ∈ Finset.range (N + 1), g j (s j) = ∑ j ∈ Finset.range (N + 1), g j (s' j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  constructor
  · exact fun m hm ↦ by rw [← hN, ← hlt m hm]; exact hs.subset m hm
  · exact fun m hm ↦ by rw [← hN, ← hlt m hm]; exact hs.mem m hm
  · rw [← hvec, ← hN]; exact hs.norming
  · rw [← hN]; exact hs.norm_F
  · rw [← hN]; exact hs.F_A
  · rw [← hN]; exact hs.G_J
  · rw [← hN]; exact hs.G_F
  · exact fun m hm ↦ by rw [← hN, ← hlt m hm]; exact hs.G_lt m hm
  · exact fun m hm ↦ by rw [← hN, ← hlt m hm]; exact hs.lt_G m hm
  · rw [← hN]; exact hs.F_e
  · exact fun j hj ↦ by rw [← hN, ← h j hj]; exact hs.exact j hj
  · intro c x
    have h1 := hs.select c x
    rw [hsum fun j t ↦ c j • t.F, hsum fun j t ↦ c j • (J ((s N).σ j) - t.F), hN] at h1
    exact h1

theorem finite_stageVectors (s : ℕ → Stage X) (N : ℕ) : (stageVectors s N).Finite := by
  have h : stageVectors s N ⊆ (fun m ↦ (s m).F) '' Iio N ∪
      (fun p : ℕ × ℕ ↦ J ((s p.1).σ p.2)) '' (Iio N ×ˢ Iic N) := by
    rintro w ⟨m, hm, rfl | ⟨j, hj, rfl⟩⟩
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨(m, j), ⟨hm, hj.trans hm.le⟩, rfl⟩
  exact (((finite_Iio N).image _).union (((finite_Iio N).prod (finite_Iic N)).image _)).subset h

variable [CompleteSpace X]

theorem exists_good_update (hX : ¬ FiniteDimensional ℝ
      (StrongDual ℝ (StrongDual ℝ X) ⧸ LinearMap.range (J).toLinearMap))
    (N : ℕ) (s : ℕ → Stage X) (hs : ∀ m < N, Good m s) :
    ∃ x, Good N (Function.update s N x) := by
  classical
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (stageVectors s N)) :=
    FiniteDimensional.span_of_finite ℝ (finite_stageVectors s N)
  obtain ⟨A₀, hA₀⟩ := LocalReflexivity.exists_finset_norming (Submodule.span ℝ (stageVectors s N))
  let A : Finset (StrongDual ℝ X) := A₀ ∪
    ((Finset.range N).biUnion (fun m ↦ (s m).A) ∪ (Finset.range N).image fun m ↦ (s m).e)
  obtain ⟨F, G, hF1, hFA, hGF', hGJ, hGF, hGm⟩ := exists_next hX A N (fun m ↦ (s m).F)
    fun m ↦ (s m).G
  have hFne : F ≠ 0 := by
    rintro rfl
    rw [map_zero] at hGF
    exact zero_ne_one hGF
  obtain ⟨e₀, he₀⟩ : ∃ e, F e ≠ 0 := by
    by_contra! h
    exact hFne (ContinuousLinearMap.ext h)
  let e : StrongDual ℝ X := (F e₀)⁻¹ • e₀
  have he : F e = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ he₀]
  let Fs : ℕ → StrongDual ℝ (StrongDual ℝ X) := fun j ↦ if j = N then F else (s j).F
  let Gs : ℕ → StrongDual ℝ (StrongDual ℝ (StrongDual ℝ X)) := fun j ↦ if j = N then G else (s j).G
  have hbi (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) : Gs i (Fs j) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      by_cases hiN : i = N
      · simp only [Gs, Fs, if_pos hiN]
        exact hGF
      · simp only [Gs, Fs, if_neg hiN]
        exact (hs i (lt_of_le_of_ne hi hiN)).G_F
    · rw [if_neg hij]
      by_cases hiN : i = N
      · have hjN : j ≠ N := fun h ↦ hij (hiN.trans h.symm)
        simp only [Gs, Fs, if_pos hiN, if_neg hjN]
        exact hGm j (lt_of_le_of_ne hj hjN)
      · by_cases hjN : j = N
        · simp only [Gs, Fs, if_neg hiN, if_pos hjN]
          exact hGF' i (lt_of_le_of_ne hi hiN)
        · simp only [Gs, Fs, if_neg hiN, if_neg hjN]
          rcases lt_or_gt_of_ne hij with h | h
          · exact (hs j (lt_of_le_of_ne hj hjN)).lt_G i h
          · exact (hs i (lt_of_le_of_ne hi hiN)).G_lt j h
  have hGsJ (i : ℕ) (hi : i ≤ N) (x : X) : Gs i (J x) = 0 := by
    by_cases hiN : i = N
    · simp only [Gs, if_pos hiN]
      exact hGJ x
    · simp only [Gs, if_neg hiN]
      exact (hs i (lt_of_le_of_ne hi hiN)).G_J x
  have hind (c : Fin (N + 1) → ℝ) (x : X) (h : ∑ j, c j • Fs j.val = J x) : c = 0 := by
    funext i
    have hi := Nat.lt_succ_iff.mp i.isLt
    have h1 := congrArg (Gs i.val) h
    rw [hGsJ i.val hi, map_sum, Finset.sum_eq_single i] at h1
    · rw [map_smul, hbi _ _ hi hi, if_pos rfl, smul_eq_mul, mul_one] at h1
      exact h1
    · intro j _ hji
      rw [map_smul, hbi _ _ hi (Nat.lt_succ_iff.mp j.isLt),
        if_neg fun h ↦ hji (Fin.ext h.symm), smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  obtain ⟨τ, hτ, hsel⟩ := LocalReflexivity.exists_selection (fun j : Fin (N + 1) ↦ Fs j.val) hind
    (insert e A)
  let σ : ℕ → X := fun j ↦ if h : j < N + 1 then τ ⟨j, h⟩ else 0
  have hσ (j : Fin (N + 1)) : σ j.val = τ j := by
    simp only [σ, dif_pos j.isLt]
  let x : Stage X := ⟨A, F, G, e, σ⟩
  have hN : Function.update s N x N = x := Function.update_self N x s
  have hlt (m : ℕ) (hm : m < N) : Function.update s N x m = s m := Function.update_of_ne hm.ne x s
  have hFs (j : ℕ) (hj : j ≤ N) : (Function.update s N x j).F = Fs j := by
    by_cases hjN : j = N
    · subst hjN
      rw [hN]
      simp only [Fs, if_pos]
      rfl
    · rw [hlt j (lt_of_le_of_ne hj hjN)]
      simp only [Fs, if_neg hjN]
  have hvec : stageVectors (Function.update s N x) N = stageVectors s N := by
    ext w
    constructor
    · rintro ⟨m, hm, hw⟩
      exact ⟨m, hm, by rwa [hlt m hm] at hw⟩
    · rintro ⟨m, hm, hw⟩
      exact ⟨m, hm, by rwa [hlt m hm]⟩
  refine ⟨x, ?_⟩
  constructor
  · intro m hm f hf
    rw [hN]
    rw [hlt m hm] at hf
    exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, hf⟩))
  · intro m hm
    rw [hN, hlt m hm]
    exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩))
  · rw [hvec, hN]
    exact fun w hw M hM h ↦ hA₀ w hw M hM fun f hf ↦ h f (Finset.mem_union_left _ hf)
  · rw [hN]; exact hF1
  · rw [hN]; exact hFA
  · rw [hN]; exact hGJ
  · rw [hN]; exact hGF
  · exact fun m hm ↦ by rw [hN, hlt m hm]; exact hGm m hm
  · exact fun m hm ↦ by rw [hN, hlt m hm]; exact hGF' m hm
  · rw [hN]; exact he
  · intro j hj f hf
    rw [hFs j hj]
    rw [hN] at hf ⊢
    have h1 := hτ f (Finset.mem_insert.mpr hf.symm) ⟨j, Nat.lt_succ_iff.mpr hj⟩
    rw [← hσ] at h1
    exact h1
  · intro c y
    have h1 := hsel (fun j ↦ c j.val) y
    have h2 : ∑ j ∈ Finset.range (N + 1),
        c j • (J ((Function.update s N x N).σ j) - (Function.update s N x j).F) =
        ∑ j : Fin (N + 1), c j.val • (J (τ j) - Fs j.val) := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hFs j.val (Nat.lt_succ_iff.mp j.isLt), hN, ← hσ]
    have h3 : ∑ j ∈ Finset.range (N + 1), c j • (Function.update s N x j).F =
        ∑ j : Fin (N + 1), c j.val • Fs j.val := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hFs j.val (Nat.lt_succ_iff.mp j.isLt)]
    rw [h2, h3]
    exact h1

/-- The recursive choice of the stages. -/
theorem exists_stages (hX : ¬ FiniteDimensional ℝ
      (StrongDual ℝ (StrongDual ℝ X) ⧸ LinearMap.range (J).toLinearMap)) :
    ∃ s : ℕ → Stage X, ∀ N, Good N s :=
  have : Nonempty (Stage X) := ⟨⟨∅, 0, 0, 0, 0⟩⟩
  exists_seq_of_update Good (fun _ _ _ h hs ↦ hs.congr h) fun N s hs ↦ exists_good_update hX N s hs

end Papers.ComplexityPolishSubgroups20261115.DavisJohnson

#print axioms Papers.ComplexityPolishSubgroups20261115.DavisJohnson.exists_stages
