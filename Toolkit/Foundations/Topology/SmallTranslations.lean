module

public import Toolkit.Foundations.External.TauCeti.Topology.Baire.KuratowskiUlam
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Borel maps with countably many values on small translations

Let ε be a sequence of positive real numbers. The translations of a sequence x of real numbers by
the sequences t with |t n| ≤ ε n form a compact set. If a Borel map on the space of sequences takes
countably many values on every such set, it is constant on a comeagre subset of a nonempty open set.

If the squares of ε are summable, this shows that the relation of square summable differences isn't
Borel reducible to an equivalence relation with countable classes. It is the case that is needed
here of the theorem of Hjorth on turbulent actions, and the proof is the one for turbulent actions:
a small translation is a step in a local orbit, and the local orbits are dense in open sets.
-/

@[expose] public section

namespace Toolkit.Foundations.Topology

open Set Filter _root_.Topology TopologicalSpace

/-- The compact space of the sequences between -1 and 1. -/
local notation "Steps" => (ℕ → Icc (-1 : ℝ) 1)

/-- [The translation of a sequence by a sequence with absolute values at most ε](goal). -/
def smallTranslation (ε : ℕ → ℝ) (x : ℕ → ℝ) (t : ℕ → Icc (-1 : ℝ) 1) : ℕ → ℝ :=
  fun n ↦ x n + ε n * t n

theorem continuous_smallTranslation (ε : ℕ → ℝ) :
    Continuous fun p : (ℕ → ℝ) × Steps ↦ smallTranslation ε p.1 p.2 := by
  refine continuous_pi fun n ↦ ?_
  exact ((continuous_apply n).comp continuous_fst).add (continuous_const.mul
    (continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd)))

theorem isOpenMap_smallTranslation (ε : ℕ → ℝ) :
    IsOpenMap fun p : (ℕ → ℝ) × Steps ↦ smallTranslation ε p.1 p.2 := by
  let e : (ℕ → ℝ) × Steps ≃ₜ (ℕ → ℝ) × Steps :=
    { toFun := fun p ↦ (smallTranslation ε p.1 p.2, p.2)
      invFun := fun p ↦ (fun n ↦ p.1 n - ε n * p.2 n, p.2)
      left_inv := fun p ↦ Prod.ext (funext fun n ↦ add_sub_cancel_right _ _) rfl
      right_inv := fun p ↦ Prod.ext (funext fun n ↦ sub_add_cancel _ _) rfl
      continuous_toFun := (continuous_smallTranslation ε).prodMk continuous_snd
      continuous_invFun := by
        refine Continuous.prodMk (continuous_pi fun n ↦ ?_) continuous_snd
        exact ((continuous_apply n).comp continuous_fst).sub (continuous_const.mul
          (continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd))) }
  exact isOpenMap_fst.comp e.isOpenMap

/-- Almost all small translations of almost all sequences lie in a given comeagre set. -/
theorem eventually_smallTranslation_mem (ε : ℕ → ℝ) {R : Set (ℕ → ℝ)} (hR : R ∈ residual _) :
    ∀ᶠ x in residual (ℕ → ℝ), ∀ᶠ t in residual Steps, smallTranslation ε x t ∈ R := by
  have h1 : (fun p : (ℕ → ℝ) × Steps ↦ smallTranslation ε p.1 p.2) ⁻¹' R ∈ residual _ :=
    tendsto_residual_of_isOpenMap (continuous_smallTranslation ε) (isOpenMap_smallTranslation ε) hR
  exact (BaireMeasurableSet.of_mem_residual h1).eventually_eventually_left_iff_mem_residual.mpr h1

/-- [A property of almost all points](hyp:hp) [holds at some point of a nonempty open
set](goal). -/
theorem exists_mem_of_eventually {Z : Type*} [TopologicalSpace Z] [BaireSpace Z] {O : Set Z}
    (hO : IsOpen O) (hne : O.Nonempty) {p : Z → Prop} (hp : ∀ᶠ z in residual Z, p z) :
    ∃ z ∈ O, p z := by
  obtain ⟨z, hzO, hz⟩ := (dense_of_mem_residual hp).exists_mem_open hO hne
  exact ⟨z, hz, hzO⟩

/-- [A map with countably many values](hyp:hc) and [measurable fibres](hyp:hf) [is constant on a
comeagre subset of a set of a countable base](goal). -/
theorem exists_basis_eventually_eq {T Y : Type*} [TopologicalSpace T] [SecondCountableTopology T]
    [BaireSpace T] [Nonempty T] [MeasurableSpace T] [BorelSpace T] {g : T → Y}
    (hf : ∀ y, MeasurableSet (g ⁻¹' {y})) (hc : (range g).Countable) :
    ∃ V ∈ countableBasis T, ∃ y, ∀ᶠ t in residual T, t ∈ V → g t = y := by
  obtain ⟨y, hy⟩ : ∃ y ∈ range g, ¬ IsMeagre (g ⁻¹' {y}) := by
    by_contra! h
    have h1 : IsMeagre (⋃ y ∈ range g, g ⁻¹' {y}) := isMeagre_biUnion hc h
    refine not_isMeagre_of_isOpen isOpen_univ (univ_nonempty (α := T)) (h1.mono fun t _ ↦ ?_)
    exact mem_biUnion (mem_range_self t) rfl
  obtain ⟨O, hO, hOy⟩ := (hf y).residualEq_isOpen
  have hne : O.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    refine hy.2 ?_
    filter_upwards [hOy] with t ht hty
    exact (ht.mp hty).elim
  obtain ⟨t, ht⟩ := hne
  obtain ⟨V, hV, htV, hVO⟩ := (isBasis_countableBasis T).exists_subset_of_mem_open ht hO
  refine ⟨V, hV, y, ?_⟩
  filter_upwards [hOy] with s hs hsV
  exact hs.mpr (hVO hsV)

/-- [One of countably many sets that cover a Baire space](hyp:hA) [meets every comeagre subset of
every nonempty open part of some open set](goal). -/
theorem exists_open_meets_residual {Z ι : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    [BaireSpace Z] [Nonempty Z] {I : Set ι} (hI : I.Countable) {A : ι → Set Z}
    (hA : ∀ z, ∃ i ∈ I, z ∈ A i) :
    ∃ i ∈ I, ∃ W : Set Z, IsOpen W ∧ W.Nonempty ∧ ∀ O ⊆ W, IsOpen O → O.Nonempty →
      ∀ p : Z → Prop, (∀ᶠ z in residual Z, p z) → ∃ z ∈ O, z ∈ A i ∧ p z := by
  obtain ⟨i, hi, hmeagre⟩ : ∃ i ∈ I, ¬ IsMeagre (A i) := by
    by_contra! h
    refine not_isMeagre_of_isOpen isOpen_univ (univ_nonempty (α := Z))
      ((isMeagre_biUnion hI h).mono fun z _ ↦ ?_)
    obtain ⟨i, hi, hz⟩ := hA z
    exact mem_biUnion hi hz
  refine ⟨i, hi, ?_⟩
  -- The union of the basic open sets in which the set is meagre.
  let J : Set (Set Z) := {O | O ∈ countableBasis Z ∧ IsMeagre (A i ∩ O)}
  have hJ : J.Countable := (countable_countableBasis Z).mono fun O hO ↦ hO.1
  have hopen : IsOpen (⋃₀ J) := isOpen_sUnion fun O hO ↦ isOpen_of_mem_countableBasis hO.1
  refine ⟨(closure (⋃₀ J))ᶜ, isClosed_closure.isOpen_compl, ?_, ?_⟩
  · by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    have h1 : IsMeagre (⋃₀ J)ᶜ := by
      rw [IsMeagre, compl_compl]
      exact residual_of_dense_open hopen (dense_iff_closure_eq.mpr h)
    have h2 : IsMeagre (⋃ O ∈ J, A i ∩ O) := isMeagre_biUnion hJ fun O hO ↦ hO.2
    refine hmeagre ((h1.union h2).mono fun z hz ↦ ?_)
    by_cases hzJ : z ∈ ⋃₀ J
    · obtain ⟨O, hO, hzO⟩ := hzJ
      exact Or.inr (mem_biUnion hO ⟨hz, hzO⟩)
    · exact Or.inl hzJ
  · intro O hOW hO ⟨z, hz⟩ p hp
    by_contra! h
    obtain ⟨V, hV, hzV, hVO⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open hz hO
    refine hOW hz (subset_closure ⟨V, ⟨hV, ?_⟩, hzV⟩)
    have h3 : IsMeagre {z | ¬ p z} := by
      rw [IsMeagre]
      filter_upwards [hp] with z hz hz'
      exact hz' hz
    exact h3.mono fun z hz ↦ h z (hVO hz.2) hz.1

/-- A nonempty open set of steps has a point with all coordinates of absolute value less than
one. -/
theorem exists_mem_abs_lt_one {V : Set Steps} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ t ∈ V, ∀ n, |(t n : ℝ)| < 1 := by
  obtain ⟨t, ht⟩ := hne
  let g (c : ℝ) : Steps := fun n ↦ projIcc (-1) 1 (by norm_num) (c * t n)
  have hg : Continuous g := continuous_pi fun n ↦
    continuous_projIcc.comp (continuous_id.mul continuous_const)
  have hg1 : g 1 = t := funext fun n ↦ by
    change projIcc (-1) 1 _ (1 * (t n : ℝ)) = t n
    rw [one_mul, projIcc_val]
  have h1 : ∀ᶠ c in 𝓝[<] (1 : ℝ), g c ∈ V :=
    nhdsWithin_le_nhds (hg.continuousAt.eventually (hV.mem_nhds (hg1.symm ▸ ht)))
  have h2 : ∀ᶠ c in 𝓝[<] (1 : ℝ), 0 < c :=
    nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  obtain ⟨c, hcV, hc0, hc1⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  refine ⟨g c, hcV, fun n ↦ ?_⟩
  have h3 : |c * (t n : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos hc0]
    have h4 : |(t n : ℝ)| ≤ 1 := abs_le.mpr (t n).2
    have h5 : c < 1 := hc1
    nlinarith [abs_nonneg (t n : ℝ)]
  have h4 := abs_lt.mp h3
  change |(projIcc (-1) 1 _ (c * (t n : ℝ)) : ℝ)| < 1
  rwa [projIcc_of_mem _ ⟨h4.1.le, h4.2.le⟩]

/-- [The small multiples of a finite sequence](hyp:hw) can be subtracted from [the points of an open
part of a nonempty open set of steps](goal). -/
theorem exists_open_sub_mem {V : Set Steps} (hV : IsOpen V) (hne : V.Nonempty) {w : ℕ → ℝ} {L : ℕ}
    (hw : ∀ n, L ≤ n → w n = 0) :
    ∃ δ > 0, ∃ V' ⊆ V, IsOpen V' ∧ V'.Nonempty ∧ ∀ τ : ℝ, |τ| < δ → ∀ t ∈ V',
      ∃ t' ∈ V, ∀ n, (t' n : ℝ) = t n - τ * w n := by
  obtain ⟨t₁, ht₁, hlt⟩ := exists_mem_abs_lt_one hV hne
  let g (p : ℝ × Steps) : Steps := fun n ↦ projIcc (-1) 1 (by norm_num) ((p.2 n : ℝ) - p.1 * w n)
  have hcoord (n : ℕ) : Continuous fun p : ℝ × Steps ↦ (p.2 n : ℝ) - p.1 * w n :=
    (continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd)).sub
      (continuous_fst.mul continuous_const)
  have hg : Continuous g := continuous_pi fun n ↦ continuous_projIcc.comp (hcoord n)
  let O : Set (ℝ × Steps) := g ⁻¹' V ∩
    ⋂ n ∈ Finset.range L, {p | (p.2 n : ℝ) - p.1 * w n ∈ Ioo (-1 : ℝ) 1}
  have hO : IsOpen O := (hV.preimage hg).inter
    (isOpen_biInter_finset fun n _ ↦ isOpen_Ioo.preimage (hcoord n))
  have hmem : ((0 : ℝ), t₁) ∈ O := by
    refine ⟨?_, mem_iInter₂.mpr fun n _ ↦ ?_⟩
    · have h1 : g (0, t₁) = t₁ := funext fun n ↦ by
        change projIcc (-1) 1 _ ((t₁ n : ℝ) - 0 * w n) = t₁ n
        rw [zero_mul, sub_zero, projIcc_val]
      exact mem_preimage.mpr (h1.symm ▸ ht₁)
    · change (t₁ n : ℝ) - 0 * w n ∈ Ioo (-1 : ℝ) 1
      rw [zero_mul, sub_zero]
      exact abs_lt.mp (hlt n)
  obtain ⟨u, v, hu, hv, h0, h1, huv⟩ := isOpen_prod_iff.mp hO 0 t₁ hmem
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu 0 h0
  refine ⟨δ, hδ, v ∩ V, inter_subset_right, hv.inter hV, ⟨t₁, h1, ht₁⟩, fun τ hτ t ht ↦ ?_⟩
  have hτu : τ ∈ u := hball (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
  obtain ⟨h2, h3⟩ := huv (mk_mem_prod hτu ht.1)
  refine ⟨g (τ, t), h2, fun n ↦ ?_⟩
  change (projIcc (-1) 1 _ ((t n : ℝ) - τ * w n) : ℝ) = _
  by_cases hn : n < L
  · have h4 := mem_iInter₂.mp h3 n (Finset.mem_range.mpr hn)
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self h4)]
  · rw [hw n (not_lt.mp hn), mul_zero, sub_zero, projIcc_val]

section Dichotomy

variable {ε : ℕ → ℝ} {V : Set Steps} {W A : Set (ℕ → ℝ)} {U U' : Set (ℕ → ℝ)}

/-- If the points of A decide whether almost all their translations lie in C, then all points of W
have the translations outside U or outside U'. -/
theorem forall_notMem_or_forall_notMem (hV : IsOpen V) (hWo : IsOpen W)
    (hW : ∀ O ⊆ W, IsOpen O → O.Nonempty → ∀ p : (ℕ → ℝ) → Prop,
      (∀ᶠ z in residual _, p z) → ∃ z ∈ O, z ∈ A ∧ p z)
    (hU : IsOpen U) (hU' : IsOpen U') (hdisj : Disjoint U U') {C : Set (ℕ → ℝ)}
    (hC : ∀ᶠ z in residual _, z ∈ C ↔ z ∈ U)
    (hA : ∀ x ∈ A, (∀ᶠ t in residual _, t ∈ V → smallTranslation ε x t ∈ C) ∨
      ∀ᶠ t in residual _, t ∈ V → smallTranslation ε x t ∉ C) {x : ℕ → ℝ} (hx : x ∈ W) :
    (∀ t ∈ V, smallTranslation ε x t ∉ U) ∨ ∀ t ∈ V, smallTranslation ε x t ∉ U' := by
  by_contra! h
  obtain ⟨⟨t₁, ht₁, h₁⟩, t₂, ht₂, h₂⟩ := h
  have hcx (t : Steps) : Continuous fun x ↦ smallTranslation ε x t :=
    (continuous_smallTranslation ε).comp (continuous_id.prodMk continuous_const)
  have hct (x : ℕ → ℝ) : Continuous fun t ↦ smallTranslation ε x t :=
    (continuous_smallTranslation ε).comp (continuous_const.prodMk continuous_id)
  obtain ⟨z, ⟨-, hz₁, hz₂⟩, hzA, hz⟩ := hW
    (W ∩ ((fun x ↦ smallTranslation ε x t₁) ⁻¹' U ∩ (fun x ↦ smallTranslation ε x t₂) ⁻¹' U'))
    inter_subset_left (hWo.inter ((hU.preimage (hcx t₁)).inter (hU'.preimage (hcx t₂))))
    ⟨x, hx, h₁, h₂⟩ _ (eventually_smallTranslation_mem ε hC)
  rcases hA z hzA with h | h
  · obtain ⟨t, ⟨htV, htU⟩, h3, h4⟩ := exists_mem_of_eventually
      (hV.inter (hU'.preimage (hct z))) ⟨t₂, ht₂, hz₂⟩ (h.and hz)
    exact hdisj.notMem_of_mem_right htU (h4.mp (h3 htV))
  · obtain ⟨t, ⟨htV, htU⟩, h3, h4⟩ := exists_mem_of_eventually
      (hV.inter (hU.preimage (hct z))) ⟨t₁, ht₁, hz₁⟩ (h.and hz)
    exact h3 htV (h4.mpr htU)

/-- The decision is the same for all points of a convex open set. -/
theorem forall_notMem_or_forall_notMem_of_convex (hε : ∀ n, 0 < ε n) (hV : IsOpen V)
    (hVne : V.Nonempty) (hWo : IsOpen W) (hconv : Convex ℝ W) (hU : IsOpen U) (hU' : IsOpen U')
    (hdense : ∀ᶠ z in residual _, z ∈ U ∪ U')
    (h : ∀ x ∈ W, (∀ t ∈ V, smallTranslation ε x t ∉ U) ∨ ∀ t ∈ V, smallTranslation ε x t ∉ U') :
    (∀ x ∈ W, ∀ t ∈ V, smallTranslation ε x t ∉ U) ∨
      ∀ x ∈ W, ∀ t ∈ V, smallTranslation ε x t ∉ U' := by
  by_contra! hne
  obtain ⟨⟨x₂, hx₂, t₂, ht₂, h₂⟩, x₁, hx₁, t₁, ht₁, h₁⟩ := hne
  have hcx (t : Steps) : Continuous fun x ↦ smallTranslation ε x t :=
    (continuous_smallTranslation ε).comp (continuous_id.prodMk continuous_const)
  let O₁ : Set (ℕ → ℝ) := W ∩ (fun x ↦ smallTranslation ε x t₁) ⁻¹' U'
  have hO₁ : IsOpen O₁ := hWo.inter (hU'.preimage (hcx t₁))
  -- Change the second point in finitely many coordinates.
  let z (L : ℕ) : ℕ → ℝ := fun n ↦ if n < L then x₁ n else x₂ n
  have hz : Tendsto z atTop (𝓝 x₁) := tendsto_pi_nhds.mpr fun n ↦
    tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono fun L hL ↦ (if_pos hL).symm)
  obtain ⟨L, hL⟩ := (hz.eventually (hO₁.mem_nhds ⟨hx₁, h₁⟩)).exists
  let v : ℕ → ℝ := z L - x₂
  let w : ℕ → ℝ := fun n ↦ v n / ε n
  have hw (n : ℕ) (hn : L ≤ n) : w n = 0 := by
    change (z L n - x₂ n) / ε n = 0
    rw [show z L n = x₂ n from if_neg (not_lt.mpr hn), sub_self, zero_div]
  have hεw (n : ℕ) : ε n * w n = v n := mul_div_cancel₀ _ (hε n).ne'
  obtain ⟨δ, hδ, V', hV'V, hV', hV'ne, hshift⟩ := exists_open_sub_mem hV hVne hw
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
  let c (i : ℕ) : ℝ := (i : ℝ) / (K + 1)
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  let Q : Set (ℕ → ℝ) := (W ∩ (fun x ↦ smallTranslation ε x t₂) ⁻¹' U) ∩ (fun p ↦ p + v) ⁻¹' O₁
  have hQ : IsOpen Q := (hWo.inter (hU.preimage (hcx t₂))).inter
    (hO₁.preimage (continuous_id.add continuous_const))
  have hgen : ∀ᶠ p in residual (ℕ → ℝ), ∀ i : ℕ, ∀ᶠ t in residual Steps,
      smallTranslation ε (p + c i • v) t ∈ U ∪ U' :=
    eventually_countable_forall.mpr fun i ↦
      (tendsto_residual_of_isOpenMap (continuous_add_const (c i • v))
        (isOpenMap_add_right (c i • v))).eventually (eventually_smallTranslation_mem ε hdense)
  obtain ⟨p, ⟨⟨hpW, hpU⟩, hpvW, hpv⟩, hp⟩ := exists_mem_of_eventually hQ
    ⟨x₂, ⟨hx₂, h₂⟩, by change x₂ + (z L - x₂) ∈ O₁; rwa [add_sub_cancel]⟩ hgen
  have hstep (i : ℕ) (hi : i ≤ K + 1) : p + c i • v ∈ W := by
    refine hconv.add_smul_mem hpW hpvW ⟨by positivity, ?_⟩
    rw [div_le_one hK1]
    exact_mod_cast hi
  have hind (i : ℕ) (hi : i ≤ K + 1) : ∀ t ∈ V, smallTranslation ε (p + c i • v) t ∉ U' := by
    induction i with
    | zero =>
      have h0 : p + c 0 • v = p := by simp [c]
      rw [h0]
      exact (h p hpW).resolve_left fun h3 ↦ h3 t₂ ht₂ hpU
    | succ i ih =>
      refine (h _ (hstep (i + 1) hi)).resolve_left fun h3 ↦ ?_
      obtain ⟨t, htV', ht⟩ := exists_mem_of_eventually hV' hV'ne (hp i)
      have htU := ht.resolve_right (ih (by omega) t (hV'V htV'))
      obtain ⟨t', ht', heq⟩ := hshift (1 / (K + 1)) (by rwa [abs_of_pos (by positivity)]) t htV'
      refine h3 t' ht' ?_
      have h4 : smallTranslation ε (p + c (i + 1) • v) t' = smallTranslation ε (p + c i • v) t := by
        funext n
        simp only [smallTranslation, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq, mul_sub, c]
        rw [← hεw n]
        push_cast
        ring
      rwa [h4]
  have hlast : p + c (K + 1) • v = p + v := by
    have h5 : c (K + 1) = 1 := by
      change ((K + 1 : ℕ) : ℝ) / (K + 1) = 1
      push_cast
      exact div_self hK1.ne'
    rw [h5, one_smul]
  exact hind (K + 1) le_rfl t₁ ht₁ (by rw [hlast]; exact hpv)

end Dichotomy

/-- Let ε be [a sequence of positive numbers](hyp:hε). [A Borel map](hyp:hf) with [countably many
values on the set of the translations of each sequence by at most ε](hyp:hc) [is constant on a
comeagre subset of a nonempty open set](goal). -/
theorem exists_open_eventually_eq_of_countable_smallTranslations {Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountablySeparated Y] {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) {f : (ℕ → ℝ) → Y}
    (hf : Measurable f) (hc : ∀ x, (range fun t ↦ f (smallTranslation ε x t)).Countable) :
    ∃ W : Set (ℕ → ℝ), IsOpen W ∧ W.Nonempty ∧ ∃ y, ∀ᶠ x in residual _, x ∈ W → f x = y := by
  have : MeasurableSingletonClass Y :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  have : Nonempty Steps := ⟨fun _ ↦ ⟨0, by norm_num⟩⟩
  have hct (x : ℕ → ℝ) : Continuous fun t ↦ smallTranslation ε x t :=
    (continuous_smallTranslation ε).comp (continuous_const.prodMk continuous_id)
  let A (V : Set Steps) : Set (ℕ → ℝ) :=
    {x | ∃ y, ∀ᶠ t in residual _, t ∈ V → f (smallTranslation ε x t) = y}
  let I : Set (Set Steps) := {V | V ∈ countableBasis Steps ∧ V.Nonempty}
  have hI : I.Countable := (countable_countableBasis Steps).mono fun V hV ↦ hV.1
  obtain ⟨V, ⟨hVb, hVne⟩, W₀, hW₀, ⟨x₀, hx₀⟩, hmeet⟩ := exists_open_meets_residual hI (A := A)
    fun x ↦ by
      obtain ⟨V, hV, y, hy⟩ := exists_basis_eventually_eq
        (g := fun t ↦ f (smallTranslation ε x t))
        (fun y ↦ (hf.comp (hct x).measurable) (measurableSet_singleton y)) (hc x)
      exact ⟨V, ⟨hV, nonempty_of_mem_countableBasis hV⟩, y, hy⟩
  have hV : IsOpen V := isOpen_of_mem_countableBasis hVb
  -- A convex open part of the open set.
  obtain ⟨N, ⟨hN0, hN, hNconv⟩, hNW⟩ :=
    (LocallyConvexSpace.convex_open_basis_zero ℝ (ℕ → ℝ)).mem_iff.mp
      ((hW₀.preimage (continuous_const.add continuous_id : Continuous fun z ↦ x₀ + z)).mem_nhds
        (by simpa using hx₀ : (0 : ℕ → ℝ) ∈ _))
  let W : Set (ℕ → ℝ) := (fun z ↦ -x₀ + z) ⁻¹' N
  have hWo : IsOpen W := hN.preimage (continuous_const.add continuous_id)
  have hWconv : Convex ℝ W := hNconv.translate_preimage_right (-x₀)
  have hWW : W ⊆ W₀ := fun z hz ↦ by
    have h1 : x₀ + (-x₀ + z) ∈ W₀ := hNW hz
    rwa [add_neg_cancel_left] at h1
  have hWne : W.Nonempty := ⟨x₀, by change -x₀ + x₀ ∈ N; rwa [neg_add_cancel]⟩
  obtain ⟨t₀, ht₀⟩ := hVne
  let W₁ : Set (ℕ → ℝ) := (fun x ↦ smallTranslation ε x t₀) '' W
  have hW₁ : IsOpen W₁ := by
    have h1 : (fun x ↦ smallTranslation ε x t₀) = fun x ↦ x + fun n ↦ ε n * t₀ n := rfl
    change IsOpen ((fun x ↦ smallTranslation ε x t₀) '' W)
    rw [h1]
    exact isOpenMap_add_right _ _ hWo
  -- The map decides every measurable set on the open set.
  have hdecide (B : Set Y) (hB : MeasurableSet B) :
      (∀ᶠ z in residual _, z ∈ W₁ → f z ∈ B) ∨ ∀ᶠ z in residual _, z ∈ W₁ → f z ∉ B := by
    obtain ⟨U, hU, hCU⟩ := (hf hB).residualEq_isOpen
    have hC : ∀ᶠ z in residual _, z ∈ f ⁻¹' B ↔ z ∈ U := hCU.mono fun z hz ↦ hz.to_iff
    let U' : Set (ℕ → ℝ) := (closure U)ᶜ
    have hU' : IsOpen U' := isClosed_closure.isOpen_compl
    have hdense : ∀ᶠ z in residual _, z ∈ U ∪ U' := by
      refine residual_of_dense_open (hU.union hU') ?_
      change Dense (U ∪ U')
      rw [dense_iff_closure_eq, closure_union]
      exact eq_univ_of_forall fun z ↦ (em (z ∈ closure U)).imp id fun h ↦ subset_closure h
    have hdisj : Disjoint U U' := disjoint_compl_right.mono_left subset_closure
    have hA (x : ℕ → ℝ) (hx : x ∈ A V) :
        (∀ᶠ t in residual _, t ∈ V → smallTranslation ε x t ∈ f ⁻¹' B) ∨
          ∀ᶠ t in residual _, t ∈ V → smallTranslation ε x t ∉ f ⁻¹' B := by
      obtain ⟨y, hy⟩ := hx
      by_cases hyB : y ∈ B
      · exact Or.inl (hy.mono fun t ht htV ↦ by rw [mem_preimage, ht htV]; exact hyB)
      · exact Or.inr (hy.mono fun t ht htV ↦ by rw [mem_preimage, ht htV]; exact hyB)
    rcases forall_notMem_or_forall_notMem_of_convex hε hV ⟨t₀, ht₀⟩ hWo hWconv hU hU' hdense
      fun x hx ↦ forall_notMem_or_forall_notMem hV hW₀ hmeet hU hU' hdisj hC hA (hWW hx)
      with h | h
    · right
      filter_upwards [hC] with z hz hzW hzB
      obtain ⟨x, hx, rfl⟩ := hzW
      exact h x hx t₀ ht₀ (hz.mp hzB)
    · left
      filter_upwards [hC, hdense] with z hz hzU hzW
      obtain ⟨x, hx, rfl⟩ := hzW
      exact hz.mpr (hzU.resolve_right (h x hx t₀ ht₀))
  obtain ⟨S, hSc, hSm, hS⟩ := (inferInstance :
    HasCountableSeparatingOn Y MeasurableSet univ).exists_countable_separating
  have hall : ∀ᶠ z in residual _, ∀ B ∈ S, z ∈ W₁ → (f z ∈ B ↔ ∀ᶠ z in residual _,
      z ∈ W₁ → f z ∈ B) := by
    refine (eventually_countable_ball hSc).mpr fun B hB ↦ ?_
    by_cases h : ∀ᶠ z in residual _, z ∈ W₁ → f z ∈ B
    · filter_upwards [h] with z hz hzW
      exact iff_of_true (hz hzW) h
    · filter_upwards [(hdecide B (hSm B hB)).resolve_left h] with z hz hzW
      exact iff_of_false (hz hzW) h
  have hW₁ne : W₁.Nonempty := hWne.image _
  obtain ⟨z₀, hz₀, hz₀S⟩ := exists_mem_of_eventually hW₁ hW₁ne hall
  refine ⟨W₁, hW₁, hW₁ne, f z₀, hall.mono fun z hz hzW ↦ ?_⟩
  exact hS _ (mem_univ _) _ (mem_univ _) fun B hB ↦ (hz B hB hzW).trans (hz₀S B hB hz₀).symm

end Toolkit.Foundations.Topology
