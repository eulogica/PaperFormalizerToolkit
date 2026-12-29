module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.TorsionAmenability
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.WhirlyAmenability
public import Mathlib.MeasureTheory.Group.Integral

/-! Lévy groups are whirly amenable: a theorem of Glasner, Tsirelson and Weiss. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open MeasureTheory TopologicalSpace Filter
open scoped NNReal ENNReal Topology

/-- For [a left-invariant probability measure](hyp:m) on a compact group,
[integrals of continuous functions are unchanged by inversion](goal). -/
lemma integral_comp_neg_of_compactSpace {K : Type u} [AddGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [IsProbabilityMeasure m] [m.IsAddLeftInvariant] {F : K → ℝ}
    (hF : Continuous F) : ∫ k, F (-k) ∂m = ∫ k, F k ∂m := by
  have h1 : ∫ h, ∫ k, F (-k + h) ∂m ∂m = ∫ k, F (-k) ∂m := by
    have (h : K) : ∫ k, F (-k + h) ∂m = ∫ k, F (-k) ∂m := by
      rw [← integral_add_left_eq_self (fun k ↦ F (-k + h)) h]
      simp [neg_add_rev]
    simp [this]
  have h2 : ∫ k, ∫ h, F (-k + h) ∂m ∂m = ∫ k, F k ∂m := by
    have (k : K) : ∫ h, F (-k + h) ∂m = ∫ h, F h ∂m :=
      integral_add_left_eq_self F (-k)
    simp [this]
  rw [← h1, ← h2]
  exact integral_integral_swap_of_hasCompactSupport (f := fun h k ↦ F (-k + h))
    (by fun_prop) (HasCompactSupport.of_compactSpace _)

/-- Let [every measurable set of probability at least one half have a neighborhood of
probability at least one minus a small number](hyp:hA), and let [a continuous function](hyp:hθ)
[have a uniform bound](hyp:hM) and [vary little at small distances](hyp:hδθ). Then
[the function is close in mean to a constant](goal). -/
lemma exists_integral_abs_sub_le {K : Type u} [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [IsProbabilityMeasure m] {r δ η M : ℝ} (hδ : 0 < δ)
    (hA : ∀ A : Set K, MeasurableSet A → 1 / 2 ≤ m.real A →
      1 - η ≤ m.real (openNeighborhood A r))
    {θ : K → ℝ} (hθ : Continuous θ) (hM : ∀ k, |θ k| ≤ M)
    (hδθ : ∀ k k', dist k k' < r → |θ k - θ k'| ≤ δ) :
    ∃ c : ℝ, ∫ k, |θ k - c| ∂m ≤ 2 * δ + (2 * M + δ) * (2 * η) := by
  have hmeas (t : ℝ) : MeasurableSet {k | θ k ≤ t} :=
    measurableSet_le hθ.measurable measurable_const
  let S : Set ℝ := {t | 1 / 2 ≤ m.real {k | θ k ≤ t}}
  have hSM : M ∈ S := by
    have : {k | θ k ≤ M} = Set.univ := Set.eq_univ_of_forall fun k ↦ (abs_le.mp (hM k)).2
    simp only [S, Set.mem_ofPred_eq, this, probReal_univ]
    norm_num
  have hSb : ∀ t ∈ S, -M ≤ t := by
    intro t ht
    by_contra hlt
    have : {k | θ k ≤ t} = ∅ := Set.eq_empty_of_forall_notMem fun k hk ↦
      absurd ((abs_le.mp (hM k)).1.trans hk) hlt
    simp only [S, Set.mem_ofPred_eq, this, measureReal_empty] at ht
    norm_num at ht
  obtain ⟨c, hcS, hc⟩ := exists_lt_of_csInf_lt ⟨M, hSM⟩ (lt_add_of_pos_right (sInf S) hδ)
  have hcS' : c - δ ∉ S := fun h ↦ by
    have := csInf_le ⟨-M, hSb⟩ h
    linarith
  have hcM : c ≤ M + δ := by
    by_contra hlt
    exact hcS' (le_trans hSM (measureReal_mono fun k (hk : θ k ≤ M) ↦ by
      change θ k ≤ c - δ
      linarith))
  have hcm : -M ≤ c := hSb c hcS
  have hup : 1 - η ≤ m.real {k | θ k ≤ c + δ} := by
    refine (hA _ (hmeas c) hcS).trans (measureReal_mono ?_)
    rintro k ⟨a, ha, hka⟩
    have := (abs_le.mp (hδθ k a hka)).2
    have ha' : θ a ≤ c := ha
    change θ k ≤ c + δ
    linarith
  have hlow : 1 - η ≤ m.real {k | c - 2 * δ ≤ θ k} := by
    have hhalf : 1 / 2 ≤ m.real {k | θ k ≤ c - δ}ᶜ := by
      rw [probReal_compl_eq_one_sub (hmeas _)]
      have : m.real {k | θ k ≤ c - δ} < 1 / 2 := lt_of_not_ge hcS'
      linarith
    refine (hA _ (hmeas _).compl hhalf).trans (measureReal_mono ?_)
    rintro k ⟨a, ha, hka⟩
    have := (abs_le.mp (hδθ k a hka)).1
    have ha' : c - δ < θ a := lt_of_not_ge ha
    change c - 2 * δ ≤ θ k
    linarith
  let B : Set K := {k | θ k ≤ c + δ}ᶜ ∪ {k | c - 2 * δ ≤ θ k}ᶜ
  have hlowm : MeasurableSet {k | c - 2 * δ ≤ θ k} :=
    measurableSet_le measurable_const hθ.measurable
  have hBm : MeasurableSet B := (hmeas _).compl.union hlowm.compl
  have hB : m.real B ≤ 2 * η := by
    refine (measureReal_union_le _ _).trans ?_
    rw [probReal_compl_eq_one_sub (hmeas _), probReal_compl_eq_one_sub hlowm]
    linarith
  have hM0 : 0 ≤ 2 * M + δ := by linarith
  refine ⟨c, ?_⟩
  have hint : Integrable (fun k ↦ |θ k - c|) m := by
    refine Integrable.of_bound (hθ.sub continuous_const).abs.aestronglyMeasurable (2 * M + δ)
      (.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [(abs_le.mp (hM k)).1, (abs_le.mp (hM k)).2]
  have hint2 : Integrable (B.indicator fun _ ↦ 2 * M + δ) m :=
    (integrable_const _).indicator hBm
  calc ∫ k, |θ k - c| ∂m ≤ ∫ k, (2 * δ + B.indicator (fun _ ↦ 2 * M + δ) k) ∂m := by
        refine integral_mono hint ((integrable_const _).add hint2) fun k ↦ ?_
        by_cases hk : k ∈ B
        · simp only [Set.indicator_of_mem hk]
          rw [abs_le]
          constructor <;> linarith [(abs_le.mp (hM k)).1, (abs_le.mp (hM k)).2]
        · simp only [Set.indicator_of_notMem hk, add_zero]
          simp only [B, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or,
            not_not] at hk
          rw [abs_le]
          constructor <;> linarith [hk.1, hk.2]
    _ = 2 * δ + (2 * M + δ) * m.real B := by
        rw [integral_add (integrable_const _) hint2, integral_indicator_const _ hBm]
        simp [mul_comm]
    _ ≤ _ := by gcongr

/-- If [the neighborhoods of measurable sets of probability at least one half have probability
tending to one](hyp:h), then [this convergence is uniform in the sets](goal). -/
lemma eventually_forall_neighborhood {K : ℕ → Type u} [∀ i, MetricSpace (K i)]
    [∀ i, MeasurableSpace (K i)] (μ : ∀ i, Measure (K i)) [∀ i, IsProbabilityMeasure (μ i)]
    {r : ℝ}
    (h : ∀ A : ∀ i, Set (K i), (∀ i, MeasurableSet (A i)) →
      (∀ i, (1 / 2 : ℝ) ≤ (μ i).real (A i)) →
        Tendsto (fun i ↦ (μ i).real (openNeighborhood (A i) r)) atTop (𝓝 1))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ A : Set (K i), MeasurableSet A → 1 / 2 ≤ (μ i).real A →
      1 - η ≤ (μ i).real (openNeighborhood A r) := by
  classical
  by_contra hcon
  have hbad (i : ℕ) : ∃ A : Set (K i), MeasurableSet A ∧ 1 / 2 ≤ (μ i).real A ∧
      ((∃ B : Set (K i), MeasurableSet B ∧ 1 / 2 ≤ (μ i).real B ∧
        ¬ 1 - η ≤ (μ i).real (openNeighborhood B r)) →
          ¬ 1 - η ≤ (μ i).real (openNeighborhood A r)) := by
    by_cases hB : ∃ B : Set (K i), MeasurableSet B ∧ 1 / 2 ≤ (μ i).real B ∧
        ¬ 1 - η ≤ (μ i).real (openNeighborhood B r)
    · obtain ⟨B, h1, h2, h3⟩ := hB
      exact ⟨B, h1, h2, fun _ ↦ h3⟩
    · exact ⟨Set.univ, .univ, by rw [probReal_univ]; norm_num, fun h' ↦ absurd h' hB⟩
  choose A hAm hA2 hA3 using hbad
  have hev := (h A hAm hA2).eventually (lt_mem_nhds (show 1 - η < 1 by linarith))
  apply hcon
  filter_upwards [hev] with i hi B hB1 hB2
  by_contra hB3
  exact hA3 i ⟨B, hB1, hB2, hB3⟩ hi.le

section Main

variable {G : Type u} [AddGroup G] [MetricSpace G] [IsTopologicalAddGroup G]
  {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [AddAction G X] [ContinuousVAdd G X]

omit [IsTopologicalAddGroup G] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- For a continuous action on a compact space and [a continuous function](hyp:f),
[small group elements move the function by little, uniformly](goal). -/
lemma exists_dist_forall_abs_sub_le (f : C(X, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ g : G, dist g 0 < r → ∀ x : X, |f (g +ᵥ x) - f x| ≤ δ := by
  let c : C(G, C(X, ℝ)) := ContinuousMap.curry ⟨fun p : G × X ↦ f (p.1 +ᵥ p.2), by fun_prop⟩
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (c.continuous.continuousAt (x := (0 : G))) δ hδ
  refine ⟨r, hr, fun g hg x ↦ ?_⟩
  have h1 := (ContinuousMap.dist_apply_le_dist (f := c g) (g := c 0) x).trans (h hg).le
  have h0 : c 0 x = f x := congrArg f (zero_vadd G x)
  rw [h0, Real.dist_eq] at h1
  exact h1

omit [IsTopologicalAddGroup G] [T2Space X] in
/-- For a probability measure and [a continuous function](hyp:f), the
[mean displacement of the function depends continuously on the group element](goal). -/
lemma continuous_integral_displacement (μ : Measure X) [IsProbabilityMeasure μ] (f : C(X, ℝ)) :
    Continuous fun g : G ↦ ∫ x, |f (g +ᵥ x) - f x| ∂μ := by
  refine continuous_of_dominated (bound := fun _ ↦ 2 * ‖f‖) (fun g ↦ ?_) (fun g ↦ ?_)
    (integrable_const _) (.of_forall fun x ↦ by fun_prop)
  · exact (by fun_prop : Continuous fun x : X ↦ |f (g +ᵥ x) - f x|).aestronglyMeasurable
  · refine .of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := f.norm_coe_le_norm (g +ᵥ x)
    have h2 := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h1 h2
    exact (abs_sub _ _).trans (by linarith)

end Main

/-- [A Lévy group is whirly amenable](goal). -/
theorem LevyGroup.whirlyAmenable {G : Type u} [AddGroup G] [MetricSpace G] (h : LevyGroup G) :
    WhirlyAmenable.{u, v} G := by
  have := h.polish
  have := h.topological_group
  obtain ⟨K, hKc, hKm, hKd, μ, hprob, hhaar, hlevy⟩ := h.compact_approximation
  let (i : ℕ) : MeasurableSpace (K i) := borel (K i)
  have (i : ℕ) : BorelSpace (K i) := ⟨rfl⟩
  have (i : ℕ) : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hKc i)
  have (i : ℕ) : IsProbabilityMeasure (μ i) := hprob i
  have (i : ℕ) : (μ i).IsAddHaarMeasure := hhaar i
  constructor
  · -- amenability: averages over the compact subgroups
    refine amenable_of_denseFiniteApproximation G hKd fun X _ _ _ _ _ _ _ _ s hs ↦ ?_
    have hsi : ∃ i, ∀ g ∈ s, g ∈ K i := by
      choose! j hj using fun g (hg : g ∈ s) ↦ Set.mem_iUnion.mp (hs hg)
      exact ⟨s.sup j, fun g hg ↦ hKm (Finset.le_sup hg) (hj g hg)⟩
    obtain ⟨i, hi⟩ := hsi
    let x₀ : X := Classical.choice inferInstance
    have horb : Continuous fun k : K i ↦ (k : G) +ᵥ x₀ := by fun_prop
    refine ⟨⟨(μ i).map fun k : K i ↦ (k : G) +ᵥ x₀,
      Measure.isProbabilityMeasure_map horb.measurable.aemeasurable⟩, fun g hg f ↦ ?_⟩
    change ∫ x, f (g +ᵥ x) ∂((μ i).map fun k : K i ↦ (k : G) +ᵥ x₀) =
      ∫ x, f x ∂((μ i).map fun k : K i ↦ (k : G) +ᵥ x₀)
    rw [integral_map horb.measurable.aemeasurable
        (by fun_prop : Continuous fun x : X ↦ f (g +ᵥ x)).aestronglyMeasurable,
      integral_map horb.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      ← integral_add_left_eq_self (fun k : K i ↦ f ((k : G) +ᵥ x₀)) ⟨g, hi g hg⟩]
    simp only [AddSubgroup.coe_add, add_vadd]
  · -- concentration of the orbit maps
    intro X _ _ _ _ _ _ _ ν _ _ hinv
    have hinvInt (g : G) {F : X → ℝ} (hF : Continuous F) :
        ∫ x, F (g +ᵥ x) ∂ν = ∫ x, F x ∂ν := by
      conv_rhs => rw [← hinv g]
      rw [integral_map (by fun_prop) hF.aestronglyMeasurable]
    have key (f : C(X, ℝ)) (g : G) (hg : g ∈ ⋃ i, (K i : Set G)) :
        ∫ x, |f (g +ᵥ x) - f x| ∂ν = 0 := by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (integral_nonneg fun x ↦ abs_nonneg _)
      let M := ‖f‖
      have hM : 0 ≤ M := norm_nonneg f
      let δ := ε / 8
      have hδ : 0 < δ := by positivity
      let η := ε / (8 * (2 * M + δ))
      have hη : 0 < η := by positivity
      obtain ⟨r, hr, hfr⟩ := exists_dist_forall_abs_sub_le (G := G) f hδ
      obtain ⟨i, hiA, hji⟩ := ((eventually_forall_neighborhood μ
        (fun A hA hA' ↦ hlevy A hA hA' r hr) hη).and (eventually_ge_atTop j)).exists
      have hgi : g ∈ K i := hKm hji hj
      have hbound (x : X) :
          ∫ k : K i, |f (g +ᵥ (k : G) +ᵥ x) - f ((k : G) +ᵥ x)| ∂(μ i) ≤ ε := by
        let θ : K i → ℝ := fun k ↦ f (-(k : G) +ᵥ x)
        have hθ : Continuous θ := by fun_prop
        have hθM (k : K i) : |θ k| ≤ M := f.norm_coe_le_norm _
        have hθδ (k k' : K i) (hkk : dist k k' < r) : |θ k - θ k'| ≤ δ := by
          have h1 : dist (-(k : G) + k') 0 < r := by
            have h2 := h.invariant (-(k : G)) k' k
            rw [neg_add_cancel] at h2
            rw [h2, dist_comm]
            exact hkk
          have h3 := hfr _ h1 (-(k' : G) +ᵥ x)
          rwa [← add_vadd, add_neg_cancel_right] at h3
        obtain ⟨c, hc⟩ := exists_integral_abs_sub_le (μ i) hδ hiA hθ hθM hθδ
        have hψ : Continuous fun k : K i ↦ |f ((k : G) +ᵥ x) - c| := by fun_prop
        have hψ' : ∫ k : K i, |f ((k : G) +ᵥ x) - c| ∂(μ i) ≤
            2 * δ + (2 * M + δ) * (2 * η) := by
          rw [← integral_comp_neg_of_compactSpace (μ i) hψ]
          exact hc
        have hψg : ∫ k : K i, |f (g +ᵥ (k : G) +ᵥ x) - c| ∂(μ i) =
            ∫ k : K i, |f ((k : G) +ᵥ x) - c| ∂(μ i) := by
          rw [← integral_add_left_eq_self
            (fun k : K i ↦ |f ((k : G) +ᵥ x) - c|) ⟨g, hgi⟩]
          simp only [AddSubgroup.coe_add, add_vadd]
        have hcalc : 2 * δ + (2 * M + δ) * (2 * η) = ε / 2 := by
          have : (2 * M + δ) ≠ 0 := by positivity
          simp only [η, δ] at this ⊢
          field_simp
          ring
        have hint {F : K i → ℝ} (hF : Continuous F) : Integrable F (μ i) :=
          hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        calc _ ≤ ∫ k : K i, (|f (g +ᵥ (k : G) +ᵥ x) - c| + |f ((k : G) +ᵥ x) - c|) ∂(μ i) :=
              integral_mono (hint (by fun_prop)) (hint (by fun_prop)) fun k ↦ by
                rw [abs_sub_comm (f ((k : G) +ᵥ x)) c]
                exact abs_sub_le _ _ _
          _ ≤ ε := by
              rw [integral_add (hint (by fun_prop)) (hint (by fun_prop)), hψg]
              linarith
      have hfub : ∫ k : K i, ∫ x, |f (g +ᵥ (k : G) +ᵥ x) - f ((k : G) +ᵥ x)| ∂ν ∂(μ i) =
          ∫ x, ∫ k : K i, |f (g +ᵥ (k : G) +ᵥ x) - f ((k : G) +ᵥ x)| ∂(μ i) ∂ν :=
        integral_integral_swap_of_hasCompactSupport
          (f := fun (k : K i) (x : X) ↦ |f (g +ᵥ (k : G) +ᵥ x) - f ((k : G) +ᵥ x)|)
          (by fun_prop) (HasCompactSupport.of_compactSpace _)
      have hconst (k : K i) :
          ∫ x, |f (g +ᵥ (k : G) +ᵥ x) - f ((k : G) +ᵥ x)| ∂ν = ∫ x, |f (g +ᵥ x) - f x| ∂ν :=
        hinvInt (k : G) (F := fun x ↦ |f (g +ᵥ x) - f x|) (by fun_prop)
      simp only [hconst, integral_const, probReal_univ, one_smul] at hfub
      rw [hfub, zero_add]
      calc _ ≤ ∫ _ : X, ε ∂ν := by
            refine integral_mono_of_nonneg (.of_forall fun x ↦ integral_nonneg fun k ↦
              abs_nonneg _) (integrable_const _) (.of_forall hbound)
        _ = ε := by simp
    refine measure_fixedPoints_eq_one ν fun g f ↦ ?_
    have hzero : ∫ x, |f (g +ᵥ x) - f x| ∂ν = 0 :=
      hKd.induction (P := fun g ↦ ∫ x, |f (g +ᵥ x) - f x| ∂ν = 0) (key f)
        (isClosed_eq (continuous_integral_displacement ν f) continuous_const) g
    have hcont : Continuous fun x : X ↦ |f (g +ᵥ x) - f x| := by fun_prop
    rw [integral_eq_zero_iff_of_nonneg (fun x ↦ abs_nonneg _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hzero
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- [Lévy groups are whirly amenable, and whirly amenable groups are extremely
amenable](goal). -/
theorem levyWhirlyExtremeImplications_holds : LevyWhirlyExtremeImplications.{u, v} :=
  ⟨fun _ _ _ h ↦ h.whirlyAmenable, fun _ _ _ _ h ↦ h.extremelyAmenable⟩

end Papers.NiemiecUniversalGroups260925151v1
