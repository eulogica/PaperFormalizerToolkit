module

public import Papers.LiminaryCharacterization20261113.Helpers.WeightedLastStratum

/-! # The last derivative of a compact weighted space -/

public section

universe u
namespace Papers.LiminaryCharacterization20261113
open Set

-- @node: compact_weighted_last_derivative
/-- On a nonempty compact space, suppose the weight is [strictly positive everywhere](hyp:hw),
[finite everywhere](hyp:hf), and [has an empty weighted derivative at some countable
ordinal](hyp:hex). Then [there are a countable ordinal α and an integer d at least one such
that the weighted length is α + 1, the weighted rank is ω · α + d, and the derivative at α
is compact with greatest weight d](goal). -/
lemma compact_weighted_last_derivative {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (w : X → ℕ∞)
    (hw : ∀ x, 0 < w x) (hf : FiniteWeight w)
    (hex : ∃ δ < omegaOne, weightDerivative w δ = ∅) :
    ∃ α < omegaOne, ∃ d : ℕ, 1 ≤ d ∧ spaceLength w = α + 1 ∧
      spaceRank w = omegaMul α + d ∧ IsCompact (weightDerivative w α) ∧
      IsGreatest (w '' weightDerivative w α) (d : ℕ∞) := by
  classical
  obtain ⟨γ, hγ, hγempty⟩ := hex
  have hs : Function.support w = Set.univ := by
    ext x
    exact iff_of_true (ne_of_gt (hw x)) (Set.mem_univ x)
  have hopen : IsOpen (Function.support w) := hs ▸ isOpen_univ
  have hpre (β : Ordinal.{u}) :
      weightDerivative (fun x : Function.support w ↦ w x.1) β = ∅ ↔
        weightDerivative w β = ∅ := by
    rw [weightDerivative_open_preimage w _ hopen]
    constructor
    · intro h
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx' : (⟨x, ne_of_gt (hw x)⟩ : Function.support w) ∈
          Subtype.val ⁻¹' weightDerivative w β := hx
      rw [h] at hx'
      exact hx'
    · intro h
      rw [h, Set.preimage_empty]
  let δ := spaceLength w
  have hδ : weightDerivative w δ = ∅ :=
    (hpre δ).mp (csInf_mem (support_derivative_exhausts w ⟨γ, hγempty⟩))
  have hδle : δ ≤ γ := csInf_le' ((hpre γ).mpr hγempty)
  have hmin (β : Ordinal.{u}) (hβ : β < δ) : (weightDerivative w β).Nonempty := by
    by_contra hn
    have hle : δ ≤ β := csInf_le' ((hpre β).mpr (Set.not_nonempty_iff_eq_empty.mp hn))
    exact (not_le_of_gt hβ) hle
  have hsucc' : ∀ η : Ordinal.{u}, weightDerivative w η = ∅ →
      (∀ β < η, (weightDerivative w β).Nonempty) → ∃ α, η = α + 1 := by
    intro η
    induction η using Ordinal.limitRecOn with
    | zero =>
        intro hempty _
        rw [weightDerivative_zero] at hempty
        exact False.elim (Set.univ_nonempty.ne_empty hempty)
    | add_one α _ => exact fun _ _ ↦ ⟨α, rfl⟩
    | limit δ hlim _ =>
        intro hδ hmin
        have : Nonempty (Set.Iio δ) := ⟨⟨0, hlim.pos⟩⟩
        have hinter := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          (fun β : Set.Iio δ ↦ weightDerivative w β.1)
          (fun β η ↦ ⟨max β η,
            weightDerivative_antitone w (le_max_left _ _),
            weightDerivative_antitone w (le_max_right _ _)⟩)
          (fun β ↦ hmin β.1 β.2)
          (fun β ↦ (weightDerivative_isClosed w β.1).isCompact)
          (fun β ↦ weightDerivative_isClosed w β.1)
        rw [← weightDerivative_limit w δ hlim, hδ] at hinter
        exact False.elim (Set.not_nonempty_empty hinter)
  obtain ⟨α, hα⟩ := hsucc' δ hδ hmin
  have hαempty : weightDerivative w (α + 1) = ∅ := hα ▸ hδ
  have hαnonempty : (weightDerivative w α).Nonempty := hmin α (hα ▸ lt_add_one α)
  have hcompact : IsCompact (weightDerivative w α) := (weightDerivative_isClosed w α).isCompact
  have hstratum : weightStratum w α = weightDerivative w α := by
    rw [weightStratum, hαempty, Set.sdiff_empty]
  have : CompactSpace (weightDerivative w α) := isCompact_iff_compactSpace.mp hcompact
  have hloc := weightStratum_isLocallyConstant w α
  rw [hstratum] at hloc
  have hfinite := hloc.range_finite
  have hrange : (Set.range fun x : weightDerivative w α ↦ w x.1).Nonempty := by
    obtain ⟨x, hx⟩ := hαnonempty
    exact ⟨w x, ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨m, hm, hmax⟩ := hfinite.toFinset.exists_max_image id
    (by simpa using hrange)
  have hmem : m ∈ Set.range (fun x : weightDerivative w α ↦ w x.1) := by simpa using hm
  obtain ⟨x, hx⟩ := hmem
  change w x.1 = m at hx
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hx ▸ hf x.1)
  have hg : IsGreatest (w '' weightDerivative w α) (d : ℕ∞) := by
    refine ⟨⟨x.1, x.2, hx.trans hd.symm⟩, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    rw [hd]
    exact hmax (w z) (by simpa using (show w z ∈ Set.range
      (fun x : weightDerivative w α ↦ w x.1) from ⟨⟨z, hz⟩, rfl⟩))
  have hdpos : 1 ≤ d := by
    have hp : (0 : ℕ∞) < (d : ℕ∞) := by rw [hd, ← hx]; exact hw x.1
    exact_mod_cast hp
  have hαle : α + 1 ≤ γ := hα ▸ hδle
  refine ⟨α, lt_trans (lt_of_lt_of_le (lt_add_one α) hαle) hγ,
    d, hdpos, hα, ?_, hcompact, hg⟩
  rw [spaceRank_eq_lastStratumRank_of_exhausts w hw ⟨γ, hγempty⟩ α hα]
  have hscaled := lastStratumRank_nat_mul_of_isGreatest w 1 (by omega) α d
    (hstratum.symm ▸ hg)
  simpa only [Nat.cast_one, one_mul] using hscaled

end Papers.LiminaryCharacterization20261113
