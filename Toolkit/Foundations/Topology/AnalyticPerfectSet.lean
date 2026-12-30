module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.MetricSpace.Perfect

/-!
# The perfect set theorem for analytic sets

An uncountable analytic subset of a Hausdorff space contains a homeomorphic copy of the Cantor space
(M. Souslin; A. S. Kechris, *Classical Descriptive Set Theory*, Springer 1995, Theorem 29.1).
Mathlib has the theorem for closed sets and Borel sets. The proof is the same as for closed sets: if
the set is the image of the Baire space under a continuous map f, then one constructs a Cantor
scheme of closed sets in the Baire space such that the images under f of the two halves are
disjoint. -/

@[expose] public section

open Set Topology Filter MeasureTheory Metric CantorScheme
open scoped ENNReal

namespace Toolkit.Foundations.Topology

universe u v

variable {W : Type u} [MetricSpace W] [SecondCountableTopology W] {X : Type v} [TopologicalSpace X]
  [T2Space X] {f : W → X}

/-- [A closed set](hyp:hE) with [uncountable image under the continuous map f](hyp:hE') [contains
two closed sets of small diameter with uncountable and disjoint images](goal). -/
theorem exists_split_of_not_countable_image (hf : Continuous f) {E : Set W} (hE : IsClosed E)
    (hE' : ¬ (f '' E).Countable) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ E₀ E₁ : Set W, (IsClosed E₀ ∧ ¬ (f '' E₀).Countable ∧ E₀ ⊆ E ∧ ediam E₀ ≤ ε) ∧
      (IsClosed E₁ ∧ ¬ (f '' E₁).Countable ∧ E₁ ⊆ E ∧ ediam E₁ ≤ ε) ∧
        Disjoint (f '' E₀) (f '' E₁) := by
  classical
  let Z : Set W := {x ∈ E | ∀ U : Set W, IsOpen U → x ∈ U → ¬ (f '' (E ∩ U)).Countable}
  have hZ : (f '' (E \ Z)).Countable := by
    let B := {U ∈ TopologicalSpace.countableBasis W | (f '' (E ∩ U)).Countable}
    have hB : (⋃ U ∈ B, f '' (E ∩ U)).Countable :=
      ((TopologicalSpace.countable_countableBasis W).mono (sep_subset _ _)).biUnion fun U hU ↦ hU.2
    refine hB.mono ?_
    rintro _ ⟨x, ⟨hxE, hxZ⟩, rfl⟩
    have : ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ (f '' (E ∩ U)).Countable := by
      by_contra hcon
      exact hxZ ⟨hxE, fun U hU hxU h ↦ hcon ⟨U, hU, hxU, h⟩⟩
    obtain ⟨U, hU, hxU, h⟩ := this
    obtain ⟨V, hV, hxV, hVU⟩ :=
      (TopologicalSpace.isBasis_countableBasis W).exists_subset_of_mem_open hxU hU
    exact mem_iUnion₂.2 ⟨V, ⟨hV, h.mono (image_mono (inter_subset_inter_right _ hVU))⟩,
      mem_image_of_mem _ ⟨hxE, hxV⟩⟩
  have hZ' : ¬ (f '' Z).Subsingleton := fun h ↦ hE' <| (h.countable.union hZ).mono <| by
    rw [← image_union]
    exact image_mono fun x hx ↦ by
      by_cases h : x ∈ Z
      exacts [.inl h, .inr ⟨hx, h⟩]
  rw [not_subsingleton_iff] at hZ'
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, _, ⟨x₁, hx₁, rfl⟩, hne⟩ := hZ'
  obtain ⟨V₀, V₁, hV₀, hV₁, h₀, h₁, hV⟩ := t2_separation hne
  have key (x : W) (hx : x ∈ Z) (V : Set X) (hV : IsOpen V) (hxV : f x ∈ V) :
      ∃ E' : Set W, (IsClosed E' ∧ ¬ (f '' E').Countable ∧ E' ⊆ E ∧ ediam E' ≤ ε) ∧
        f '' E' ⊆ V := by
    obtain ⟨δ, hδ, hδV⟩ := Metric.nhds_basis_closedEBall.mem_iff.1
      ((hV.preimage hf).mem_nhds hxV)
    refine ⟨E ∩ closedEBall x (min δ (ε / 2)), ⟨hE.inter isClosed_closedEBall, ?_,
      inter_subset_left, ?_⟩, ?_⟩
    · exact fun h ↦ hx.2 (eball x (min δ (ε / 2))) isOpen_eball
        (mem_eball_self (lt_min hδ (ENNReal.half_pos hε.ne')))
        (h.mono (image_mono (inter_subset_inter_right _ eball_subset_closedEBall)))
    · refine (ediam_mono inter_subset_right).trans (ediam_closedEBall_le.trans ?_)
      calc 2 * min δ (ε / 2) ≤ 2 * (ε / 2) := by gcongr; exact min_le_right _ _
        _ = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
    · rintro _ ⟨y, hy, rfl⟩
      exact hδV (closedEBall_subset_closedEBall (min_le_left _ _) hy.2)
  obtain ⟨E₀, hE₀, h₀'⟩ := key x₀ hx₀ V₀ hV₀ h₀
  obtain ⟨E₁, hE₁, h₁'⟩ := key x₁ hx₁ V₁ hV₁ h₁
  exact ⟨E₀, E₁, hE₀, hE₁, hV.mono h₀' h₁'⟩

/-- If [the image of the continuous map f](hyp:hf) [is uncountable](hyp:hunc), then [there is a
continuous map g of the Cantor space to W such that f ∘ g is injective](goal). -/
theorem exists_cantor_injective_comp [CompleteSpace W] (hf : Continuous f)
    (hunc : ¬ (range f).Countable) :
    ∃ g : (ℕ → Bool) → W, Continuous g ∧ Function.Injective (f ∘ g) := by
  obtain ⟨u, -, upos', hu⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have upos := fun n ↦ (upos' n).1
  let P := {E : Set W // IsClosed E ∧ ¬ (f '' E).Countable}
  choose C0 C1 h0 h1 hdisj using fun (E : P) (n : ℕ) ↦
    exists_split_of_not_countable_image hf E.2.1 E.2.2 (upos n)
  let DP : List Bool → P := fun l ↦ List.rec ⟨univ, isClosed_univ, by rwa [image_univ]⟩
    (fun a l ih ↦ cond a ⟨C1 ih (l.length + 1), (h1 _ _).1, (h1 _ _).2.1⟩
      ⟨C0 ih (l.length + 1), (h0 _ _).1, (h0 _ _).2.1⟩) l
  let D : List Bool → Set W := fun l ↦ (DP l).1
  have hDf (l : List Bool) : D (false :: l) = C0 (DP l) (l.length + 1) := rfl
  have hDt (l : List Bool) : D (true :: l) = C1 (DP l) (l.length + 1) := rfl
  have hne (l : List Bool) : (D l).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have h2 := (DP l).2.2
    change ¬ (f '' (D l)).Countable at h2
    rw [h, image_empty] at h2
    exact h2 countable_empty
  have hanti : ClosureAntitone D := by
    refine CantorScheme.Antitone.closureAntitone ?_ fun l ↦ (DP l).2.1
    rintro l (_ | _)
    · rw [hDf]
      exact (h0 _ _).2.2.1
    · rw [hDt]
      exact (h1 _ _).2.2.1
  have hdiam : VanishingDiam D := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · simp
    rw [eventually_atTop]
    refine ⟨1, fun m hm ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hm)
    rw [PiNat.res_succ]
    cases x n
    · rw [hDf, PiNat.res_length]
      exact (h0 _ _).2.2.2
    · rw [hDt, PiNat.res_length]
      exact (h1 _ _).2.2.2
  have hdom : ∀ x : ℕ → Bool, x ∈ (inducedMap D).1 := fun x ↦ by
    rw [hanti.map_of_vanishingDiam hdiam hne]
    exact mem_univ x
  refine ⟨fun x ↦ (inducedMap D).2 ⟨x, hdom x⟩,
    hdiam.map_continuous.comp (continuous_id.subtype_mk _), fun x y hxy ↦ ?_⟩
  by_contra hcon
  have hex : ∃ n, x n ≠ y n := Function.ne_iff.1 hcon
  classical
  let n := Nat.find hex
  have hres : PiNat.res x n = PiNat.res y n := PiNat.res_eq_res.2 fun m hm ↦ by
    by_contra h
    exact Nat.find_min hex hm h
  have hx := map_mem (A := D) ⟨x, hdom x⟩ (n + 1)
  have hy := map_mem (A := D) ⟨y, hdom y⟩ (n + 1)
  rw [PiNat.res_succ] at hx hy
  rw [← hres] at hy
  have hxy' : f ((inducedMap D).2 ⟨x, hdom x⟩) = f ((inducedMap D).2 ⟨y, hdom y⟩) := hxy
  have hn : x n ≠ y n := Nat.find_spec hex
  have hd := disjoint_left.1 (hdisj (DP (PiNat.res x n)) ((PiNat.res x n).length + 1))
  change _ ∈ D (x n :: _) at hx
  change _ ∈ D (y n :: _) at hy
  cases hxn : x n <;> cases hyn : y n <;> rw [hxn] at hx hn <;> rw [hyn] at hy hn
  · exact hn rfl
  · exact hd (mem_image_of_mem f hx) (hxy' ▸ mem_image_of_mem f hy)
  · exact hd (mem_image_of_mem f hy) (hxy' ▸ mem_image_of_mem f hx)
  · exact hn rfl

/-- **The perfect set theorem**: [an analytic set](hyp:hN) that is [not countable](hyp:hunc)
[contains the range of a continuous injective map of the Cantor space](goal). -/
theorem exists_cantor_injection_of_analyticSet {N : Set X} (hN : AnalyticSet N)
    (hunc : ¬ N.Countable) :
    ∃ g : (ℕ → Bool) → X, Continuous g ∧ Function.Injective g ∧ range g ⊆ N := by
  rw [AnalyticSet] at hN
  rcases hN with rfl | ⟨β, hβ, rfl⟩
  · exact absurd countable_empty hunc
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (ℕ → ℕ)
  obtain ⟨g, hg, hg'⟩ := exists_cantor_injective_comp hβ hunc
  exact ⟨β ∘ g, hβ.comp hg, hg', range_comp_subset_range g β⟩

end Toolkit.Foundations.Topology
