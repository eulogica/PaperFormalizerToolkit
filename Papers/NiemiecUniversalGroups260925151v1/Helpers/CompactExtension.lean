module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.NiemiecCharacterization

/-! Extending isometric homomorphisms with totally bounded range. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology Pointwise

variable {r : ℝ≥0∞} {N : ℕ} {X : Type u} [NormedAddCommGroup X]

/-- In a group with [dense elements of finite order](hyp:ht), [a totally bounded set](hyp:hs)
[is contained in a given neighbourhood of a finite subgroup](goal). -/
lemma exists_finite_subgroup_near (ht : Dense {x : X | IsOfFinAddOrder x}) {s : Set X}
    (hs : TotallyBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : AddSubgroup X, Finite F ∧ ∀ x ∈ s, ∃ f ∈ F, ‖x - f‖ ≤ ε := by
  obtain ⟨t, htf, hst⟩ := Metric.totallyBounded_iff.mp hs (ε / 2) (by positivity)
  have hb (y : X) : ∃ b : X, IsOfFinAddOrder b ∧ ‖y - b‖ < ε / 2 := by
    obtain ⟨b, hb, hbt⟩ := Metric.dense_iff.mp ht y (ε / 2) (by positivity)
    refine ⟨b, hbt, ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact hb
  choose b hbt hby using hb
  refine ⟨AddSubgroup.closure (b '' t), finite_closure_of_torsion (htf.image b) ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact hbt y
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hst hx)
    refine ⟨b y, AddSubgroup.subset_closure ⟨y, hy, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxy
    calc ‖x - b y‖ = ‖(x - y) + (y - b y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - y‖ + ‖y - b y‖ := norm_add_le _ _
      _ ≤ ε := by linarith [hby y]

/-- For [a homomorphism with totally bounded range](hyp:hg) and [a homomorphism](hyp:ψ) on a finite
group, [the range of their sum is totally bounded](goal). -/
lemma totallyBounded_range_coprod {F H : Type u} [AddCommGroup F] [AddCommGroup H] [Finite H]
    {g : F →+ X} (hg : TotallyBounded (Set.range g)) (ψ : H →+ X) :
    TotallyBounded (Set.range (g.coprod ψ)) := by
  have h : Set.range (g.coprod ψ) ⊆ ⋃ h : H, (fun x ↦ x + ψ h) '' Set.range g := by
    rintro _ ⟨⟨c, h⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨h, g c, ⟨c, rfl⟩, rfl⟩
  refine TotallyBounded.subset h ?_
  have h1 : ⋃ h : H, (fun x ↦ x + ψ h) '' Set.range g =
      ⋃ h ∈ (Set.univ : Set H), (fun x ↦ x + ψ h) '' Set.range g := by simp
  rw [h1, totallyBounded_biUnion Set.finite_univ]
  intro h _
  exact hg.image (uniformContinuous_id.add uniformContinuous_const)

section Extension

variable (hX : InNormedClass r N X) (ht : Dense {x : X | IsOfFinAddOrder x})
  (hE : HasFiniteExtension r N X) {L F H : Type u} [NormedAddCommGroup L] [AddCommGroup F]
  [AddCommGroup H] [Finite H]

include hX ht hE

/-- Let a group of [the class](hyp:hX) have [dense elements of finite order](hyp:ht) and [the finite
extension property](hyp:hE), and let [two homomorphisms have equal norms](hyp:hfg), [the second one
with totally bounded range](hyp:hg). For [a homomorphism from a finite group](hyp:ρ) into [the
first group](hyp:hL), [there is a homomorphism into the second group for which all distances to the
range are the same up to a given tolerance](goal). -/
lemma exists_approximate_compact_extension (hL : InNormedClass r N L) {f : F →+ L} {g : F →+ X}
    (hfg : ∀ c, ‖f c‖ = ‖g c‖) (hg : TotallyBounded (Set.range g)) (ρ : H →+ L) {ε : ℝ}
    (hε : 0 < ε) : ∃ ψ : H →+ X, ∀ h c, |‖ψ h - g c‖ - ‖ρ h - f c‖| ≤ ε := by
  obtain ⟨P, hP, hPg⟩ := exists_finite_subgroup_near ht hg (half_pos hε)
  obtain ⟨D, _, wL, wX, hD, hwL, hwX, -, hw⟩ := exists_class_extension hL hX
    (0 : AddGroupSeminorm F) f g (fun c ↦ by rw [hfg c]; exact le_add_of_nonneg_right le_rfl)
    (fun c ↦ by rw [hfg c]; exact le_add_of_nonneg_right le_rfl)
  have hwfg (c : F) : wL (f c) = wX (g c) := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    exact hw c
  obtain ⟨D', _, _, j, a, b, hD', hj, ha, hb⟩ :=
    exists_finite_receiver hD (wL.comp ρ) (wX.comp P.subtype)
  obtain ⟨τ, hτ, hτb⟩ := hE D' hD' P b P.subtype fun x ↦ by
    rw [← hj, hb]
    exact hwX _
  refine ⟨τ.comp a, fun h c ↦ ?_⟩
  obtain ⟨x, hx, hxc⟩ := hPg (g c) ⟨c, rfl⟩
  have h1 : ‖τ (a h) - x‖ = ‖wL (ρ h) - wX x‖ := by
    have h2 : τ (b ⟨x, hx⟩) = x := hτb ⟨x, hx⟩
    rw [← h2, ← map_sub, hτ, ← hj, map_sub, ha, hb, h2]
    rfl
  have h3 : ‖ρ h - f c‖ = ‖wL (ρ h) - wX (g c)‖ := by
    rw [← hwfg, ← map_sub, hwL]
  have h4 : |‖τ (a h) - g c‖ - ‖τ (a h) - x‖| ≤ ε / 2 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact hxc
  have h5 : |‖wL (ρ h) - wX x‖ - ‖wL (ρ h) - wX (g c)‖| ≤ ε / 2 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← map_sub, hwX]
    exact hxc
  change |‖τ (a h) - g c‖ - ‖ρ h - f c‖| ≤ ε
  rw [h3]
  rw [h1] at h4
  rw [abs_le] at h4 h5 ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- In the same situation, [a homomorphism that preserves the distances up to one
tolerance](hyp:hε,hψ) can be replaced by [one that preserves them up to a given smaller tolerance
and is close to it](goal). -/
lemma exists_better_compact_extension (hL : InNormedClass r N L) {f : F →+ L} {g : F →+ X}
    (hfg : ∀ c, ‖f c‖ = ‖g c‖) (hg : TotallyBounded (Set.range g)) (ρ : H →+ L) {ε : ℝ}
    (hε : 0 ≤ ε) {ψ : H →+ X} (hψ : ∀ h c, |‖ψ h - g c‖ - ‖ρ h - f c‖| ≤ ε) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ψ' : H →+ X, (∀ h c, |‖ψ' h - g c‖ - ‖ρ h - f c‖| ≤ δ) ∧
      ∀ h, ‖ψ' h - ψ h‖ ≤ ε + δ := by
  let γ : AddGroupSeminorm (F × H) := (discreteSeminorm H ε hε).comp (AddMonoidHom.snd F H)
  have hγ0 (c : F) : γ (c, 0) = 0 := discreteSeminorm_zero hε
  let α : F × H →+ L := f.coprod ρ
  let β : F × H →+ X := g.coprod ψ
  have hα (c : F) (h : H) : α (c, h) = f c + ρ h := rfl
  have hβ (c : F) (h : H) : β (c, h) = g c + ψ h := rfl
  have hαβ (c : F) (h : H) : |‖β (c, h)‖ - ‖α (c, h)‖| ≤ γ (c, h) := by
    by_cases hh : h = 0
    · subst hh
      rw [hγ0, hα, hβ, map_zero, map_zero, add_zero, add_zero, hfg, sub_self, abs_zero]
    · rw [show γ (c, h) = ε from discreteSeminorm_of_ne hε hh, hα, hβ]
      have h1 := hψ h (-c)
      rwa [map_neg, map_neg, sub_neg_eq_add, sub_neg_eq_add, add_comm (ψ h), add_comm (ρ h)] at h1
  obtain ⟨D, _, wL, wX, hD, hwL, hwX, -, hw⟩ := exists_class_extension hL hX γ α β
    (fun e ↦ by linarith [(abs_le.mp (hαβ e.1 e.2)).1])
    (fun e ↦ by linarith [(abs_le.mp (hαβ e.1 e.2)).2])
  obtain ⟨ψ', hψ'⟩ := exists_approximate_compact_extension hX ht hE hD (f := wX.comp β) (g := β)
    (fun e ↦ hwX _) (totallyBounded_range_coprod hg ψ) (wL.comp ρ) hδ
  have hwf (c : F) : wL (f c) = wX (g c) := by
    have h1 := hw (c, 0)
    rw [hγ0, hα, hβ, map_zero, map_zero, add_zero, add_zero] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  refine ⟨ψ', fun h c ↦ ?_, fun h ↦ ?_⟩
  · have h1 := hψ' h (c, 0)
    have h2 : (wX.comp β) (c, 0) = wL (f c) := by
      rw [hwf, AddMonoidHom.comp_apply, hβ, map_zero, add_zero]
    rwa [h2, hβ, map_zero, add_zero, AddMonoidHom.comp_apply, ← map_sub, hwL] at h1
  · have h1 := (abs_le.mp (hψ' h (0, h))).2
    have h2 := (hw (0, h)).trans (discreteSeminorm_le hε h)
    rw [hα, map_zero, zero_add] at h2
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at h1
    have h3 : β (0, h) = ψ h := by rw [hβ, map_zero, zero_add]
    rw [h3] at h1 h2
    linarith

/-- In the same situation, for a complete second group, [there is a homomorphism for which the
distances to the range are the same](goal). -/
lemma exists_compact_extension [CompleteSpace X] (hL : InNormedClass r N L) {f : F →+ L}
    {g : F →+ X} (hfg : ∀ c, ‖f c‖ = ‖g c‖) (hg : TotallyBounded (Set.range g)) (ρ : H →+ L) :
    ∃ ψ : H →+ X, ∀ h c, ‖ψ h - g c‖ = ‖ρ h - f c‖ := by
  let e (n : ℕ) : ℝ := (1 / 2) ^ n
  have he (n : ℕ) : 0 < e n := by positivity
  let S (n : ℕ) : Type u := {ψ : H →+ X // ∀ h c, |‖ψ h - g c‖ - ‖ρ h - f c‖| ≤ e n}
  have h0 : Nonempty (S 0) := by
    obtain ⟨ψ, h⟩ := exists_approximate_compact_extension hX ht hE hL hfg hg ρ (he 0)
    exact ⟨⟨ψ, h⟩⟩
  have hstep (n : ℕ) (ψ : S n) : ∃ ψ' : S (n + 1), ∀ h, ‖ψ'.val h - ψ.val h‖ ≤ 2 * e n := by
    obtain ⟨ψ', h1, h2⟩ := exists_better_compact_extension hX ht hE hL hfg hg ρ (he n).le
      ψ.property (he (n + 1))
    refine ⟨⟨ψ', h1⟩, fun h ↦ (h2 h).trans ?_⟩
    have : e (n + 1) = e n * (1 / 2) := pow_succ _ _
    linarith [he n]
  choose next hnext using hstep
  let s : ∀ n, S n := fun n ↦ Nat.rec h0.some (fun n ψ ↦ next n ψ) n
  have hs (n : ℕ) (h : H) : ‖(s (n + 1)).val h - (s n).val h‖ ≤ 2 * e n := hnext n (s n) h
  have hlim (h : H) : ∃ x, Tendsto (fun n ↦ (s n).val h) atTop (𝓝 x) := by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num)
      fun n ↦ ?_)
    rw [dist_eq_norm, norm_sub_rev]
    exact hs n h
  choose ψ hψ using hlim
  have hesmall : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨AddMonoidHom.mk' ψ fun x y ↦ ?_, fun h c ↦ ?_⟩
  · refine tendsto_nhds_unique (hψ (x + y)) (((hψ x).add (hψ y)).congr fun n ↦ ?_)
    rw [map_add]
  · have h1 : Tendsto (fun n ↦ |‖(s n).val h - g c‖ - ‖ρ h - f c‖|) atTop
        (𝓝 |‖ψ h - g c‖ - ‖ρ h - f c‖|) := (((hψ h).sub_const _).norm.sub_const _).abs
    have h2 := le_of_tendsto_of_tendsto' h1 hesmall fun n ↦ (s n).property h c
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h2)

omit [AddCommGroup F] in
/-- Let a complete group of [the class](hyp:hX) have [dense elements of finite order](hyp:ht) and
[the finite extension property](hyp:hE). [An isometric graph](hyp:hΓ) between [a group of the
class with dense elements of finite order](hyp:hL,htL) and this group, [with totally bounded second
projection](hyp:hb), [is contained in the graph of an isometric homomorphism](goal). -/
theorem IsoGraph.exists_isometric_extension [CompleteSpace X] (hL : InNormedClass r N L)
    (htL : Dense {x : L | IsOfFinAddOrder x}) {Γ : AddSubgroup (L × X)} (hΓ : IsoGraph Γ)
    (hb : TotallyBounded (Prod.snd '' (Γ : Set (L × X)))) :
    ∃ Φ : L →+ X, (∀ x, ‖Φ x‖ = ‖x‖) ∧ ∀ z ∈ Γ, Φ z.1 = z.2 := by
  obtain ⟨a, ha, had⟩ := exists_dense_torsion_seq hL htL
  obtain ⟨Λ, hΛ, hΓΛ, hS⟩ := exists_isoGraph_meeting
    (fun Γ : AddSubgroup (L × X) ↦ IsoGraph Γ ∧ TotallyBounded (Prod.snd '' (Γ : Set (L × X))))
    (fun _ h ↦ h.1) (fun n : ℕ ↦ {z | z.1 = a n}) (fun Γ hΓ n ↦ by
      have : Finite (AddSubgroup.zmultiples (a n)) := (ha n).finite_zmultiples
      let f : Γ →+ L := (AddMonoidHom.fst L X).comp Γ.subtype
      let g : Γ →+ X := (AddMonoidHom.snd L X).comp Γ.subtype
      let ρ : AddSubgroup.zmultiples (a n) →+ L := (AddSubgroup.zmultiples (a n)).subtype
      have hg : TotallyBounded (Set.range g) := by
        refine hΓ.2.subset ?_
        rintro _ ⟨z, rfl⟩
        exact ⟨z, z.property, rfl⟩
      obtain ⟨ψ, hψ⟩ := exists_compact_extension hX ht hE hL (f := f) (g := g)
        (fun z ↦ hΓ.1 z z.property) hg ρ
      refine ⟨((f.coprod ρ).prod (g.coprod ψ)).range, ⟨?_, ?_⟩, fun z hz ↦ ⟨(⟨z, hz⟩, 0), ?_⟩,
        _, ⟨(0, ⟨a n, AddSubgroup.mem_zmultiples _⟩), rfl⟩, ?_⟩
      · rintro _ ⟨⟨z, h⟩, rfl⟩
        change ‖f z + ρ h‖ = ‖g z + ψ h‖
        have h1 := hψ h (-z)
        rw [map_neg, map_neg, sub_neg_eq_add, sub_neg_eq_add] at h1
        rw [add_comm, ← h1, add_comm]
      · refine (totallyBounded_range_coprod hg ψ).subset ?_
        rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨z, rfl⟩
      · change (f ⟨z, hz⟩ + ρ 0, g ⟨z, hz⟩ + ψ 0) = z
        rw [map_zero, map_zero, add_zero, add_zero]
        rfl
      · change f 0 + ρ _ = a n
        rw [map_zero, zero_add]
        rfl) Γ ⟨hΓ, hb⟩
  obtain ⟨Φ, hΦ, hΦΛ, -⟩ := hΛ.exists_hom (had.mono (by
    rintro _ ⟨n, rfl⟩
    obtain ⟨z, hz, h⟩ := hS n
    exact ⟨z, hz, h⟩))
  exact ⟨Φ, hΦ, fun z hz ↦ hΦΛ z (hΓΛ hz)⟩

end Extension

end Papers.NiemiecUniversalGroups260925151v1
