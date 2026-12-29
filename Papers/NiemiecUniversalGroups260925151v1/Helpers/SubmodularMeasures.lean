module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Submeasure
public import Mathlib.Order.Zorn
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Finitely additive measures below submodular functions, and pathological submeasures. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open Filter
open scoped NNReal Topology

variable {B : Type u} [BooleanAlgebra B]

/-- A real function on a Boolean algebra is a [normalized submodular function](goal) if it
[vanishes at the bottom element](step:1), [is monotone](step:2) and
[satisfies the submodular inequality](step:3). -/
structure IsSubmodular (d : B → ℝ) : Prop where
  bot : d ⊥ = 0
  mono : Monotone d
  submodular : ∀ a b, d (a ⊔ b) + d (a ⊓ b) ≤ d a + d b

/-- For [a normalized submodular function](hyp:hd) and an event a, [the function that measures an
event by its intersection with a and by the increment of its union with a is again
submodular](goal). -/
lemma IsSubmodular.contract {d : B → ℝ} (hd : IsSubmodular d) (a : B) :
    IsSubmodular fun b ↦ d (b ⊓ a) + (d (b ⊔ a) - d a) := by
  refine ⟨by simp [hd.bot], fun b c h ↦ ?_, fun b c ↦ ?_⟩
  · have h1 := hd.mono (inf_le_inf_right a h)
    have h2 := hd.mono (sup_le_sup_right h a)
    linarith
  · have h1 := hd.submodular (b ⊓ a) (c ⊓ a)
    have h2 := hd.submodular (b ⊔ a) (c ⊔ a)
    rw [← inf_sup_right, ← inf_inf_distrib_right] at h1
    rw [← sup_sup_distrib_right, ← sup_inf_right] at h2
    linarith

/-- [A normalized submodular function](hyp:hd) [dominates a nonnegative finitely additive function
with the same value at the top element](goal). A minimal submodular function with this value is
additive. -/
theorem IsSubmodular.exists_additive_le {d : B → ℝ} (hd : IsSubmodular d) :
    ∃ ν : B → ℝ, (∀ b, 0 ≤ ν b) ∧ (∀ b, ν b ≤ d b) ∧ ν ⊤ = d ⊤ ∧
      ∀ a b, Disjoint a b → ν (a ⊔ b) = ν a + ν b := by
  let S : Set (B → ℝ)ᵒᵈ :=
    {e | IsSubmodular (OrderDual.ofDual e) ∧ OrderDual.ofDual e ≤ d ∧ OrderDual.ofDual e ⊤ = d ⊤}
  obtain ⟨m, hm⟩ := zorn_le₀ S (by
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨OrderDual.toDual d, ⟨hd, le_rfl, rfl⟩, by simp⟩
    have : Nonempty c := hne.to_subtype
    let e : B → ℝ := fun b ↦ ⨅ f : c, OrderDual.ofDual f.1 b
    have hnn (f : c) (b : B) : 0 ≤ OrderDual.ofDual f.1 b := by
      rw [← (hc f.2).1.bot]
      exact (hc f.2).1.mono bot_le
    have hbdd (b : B) : BddBelow (Set.range fun f : c ↦ OrderDual.ofDual f.1 b) :=
      ⟨0, by rintro _ ⟨f, rfl⟩; exact hnn f b⟩
    have hle (f : c) (b : B) : e b ≤ OrderDual.ofDual f.1 b := ciInf_le (hbdd b) f
    have hconst (b : B) (t : ℝ) (h : ∀ f : c, OrderDual.ofDual f.1 b = t) : e b = t := by
      simp only [e, h, ciInf_const]
    refine ⟨OrderDual.toDual e, ⟨⟨hconst ⊥ 0 fun f ↦ (hc f.2).1.bot, fun a b h ↦ ?_,
      fun a b ↦ ?_⟩, ?_, hconst ⊤ _ fun f ↦ (hc f.2).2.2⟩, fun f hf b ↦ hle ⟨f, hf⟩ b⟩
    · exact le_ciInf fun f ↦ (hle f a).trans ((hc f.2).1.mono h)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨f₁, hf₁⟩ := exists_lt_of_ciInf_lt
        (show (⨅ f : c, OrderDual.ofDual f.1 a) < e a + ε / 2 from
          lt_add_of_pos_right (e a) (half_pos hε))
      obtain ⟨f₂, hf₂⟩ := exists_lt_of_ciInf_lt
        (show (⨅ f : c, OrderDual.ofDual f.1 b) < e b + ε / 2 from
          lt_add_of_pos_right (e b) (half_pos hε))
      obtain ⟨f, h1, h2⟩ : ∃ f : c, OrderDual.ofDual f.1 a ≤ OrderDual.ofDual f₁.1 a ∧
          OrderDual.ofDual f.1 b ≤ OrderDual.ofDual f₂.1 b := by
        rcases hchain.total f₁.2 f₂.2 with h | h
        · exact ⟨f₂, h a, le_rfl⟩
        · exact ⟨f₁, le_rfl, h b⟩
      have h3 := (hc f.2).1.submodular a b
      have h4 := hle f (a ⊔ b)
      have h5 := hle f (a ⊓ b)
      change e (a ⊔ b) + e (a ⊓ b) ≤ e a + e b + ε
      linarith
    · obtain ⟨f⟩ := this
      exact fun b ↦ (hle f b).trans ((hc f.2).2.1 b))
  let ν : B → ℝ := OrderDual.ofDual m
  have hν : IsSubmodular ν := hm.prop.1
  have hcontract (a b : B) : ν b ≤ ν (b ⊓ a) + (ν (b ⊔ a) - ν a) := by
    have hmem : OrderDual.toDual (fun b ↦ ν (b ⊓ a) + (ν (b ⊔ a) - ν a)) ∈ S := by
      refine ⟨hν.contract a, fun b ↦ ?_, ?_⟩
      · have h1 := hν.submodular b a
        have h2 : ν b ≤ d b := hm.prop.2.1 b
        change ν (b ⊓ a) + (ν (b ⊔ a) - ν a) ≤ d b
        linarith
      · have h1 : ν ⊤ = d ⊤ := hm.prop.2.2
        change ν (⊤ ⊓ a) + (ν (⊤ ⊔ a) - ν a) = d ⊤
        rw [top_inf_eq, top_sup_eq, ← h1]
        ring
    refine hm.le_of_ge hmem (fun b ↦ ?_) b
    have h1 := hν.submodular b a
    change ν (b ⊓ a) + (ν (b ⊔ a) - ν a) ≤ ν b
    linarith
  refine ⟨ν, fun b ↦ hν.bot ▸ hν.mono bot_le, hm.prop.2.1, hm.prop.2.2, fun a b hab ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · have := hν.submodular a b
    rw [hab.eq_bot, hν.bot, add_zero] at this
    exact this
  · have := hcontract a b
    rw [hab.symm.eq_bot, hν.bot, zero_add, sup_comm] at this
    linarith

/-- A submeasure on a Boolean algebra, which need not be countable, is [pathological](goal) if every
nonnegative finitely additive function bounded above by it is zero. The zero submeasure is
pathological. -/
def IsPathologicalSubmeasure (φ : BooleanSubmeasure B) : Prop :=
  ∀ ν : B → ℝ≥0, ν ⊥ = 0 → (∀ a b, Disjoint a b → ν (a ⊔ b) = ν a + ν b) →
    (∀ a, ν a ≤ φ.val a) → ∀ a, ν a = 0

/-- For [a pathological submeasure](hyp:hφ) and [a positive number](hyp:hδ), [the whole space is
covered by finitely many events of smaller submeasure](goal). -/
lemma pathological_exists_cover {φ : BooleanSubmeasure B}
    (hφ : IsPathologicalSubmeasure φ) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ F : Finset B, (∀ b ∈ F, φ.val b < δ) ∧ ⊤ ≤ F.sup id := by
  classical
  let cov (b : B) : Prop := ∃ F : Finset B, (∀ b ∈ F, φ.val b < δ) ∧ b ≤ F.sup id
  have hmono {a b : B} (h : a ≤ b) (hb : cov b) : cov a := by
    obtain ⟨F, h1, h2⟩ := hb
    exact ⟨F, h1, h.trans h2⟩
  have hsup {a b : B} (ha : cov a) (hb : cov b) : cov (a ⊔ b) := by
    obtain ⟨F, h1, h2⟩ := ha
    obtain ⟨F', h1', h2'⟩ := hb
    refine ⟨F ∪ F', fun b hb ↦ (Finset.mem_union.mp hb).elim (h1 b) (h1' b), ?_⟩
    rw [Finset.sup_union]
    exact sup_le_sup h2 h2'
  by_contra hcon
  let d : B → ℝ := fun b ↦ if cov b then 0 else δ
  have hdδ (b : B) : 0 ≤ d b ∧ d b ≤ δ := by
    by_cases h : cov b <;> simp [d, h]
  have hd : IsSubmodular d := by
    refine ⟨if_pos ⟨∅, by simp, bot_le⟩, fun a b h ↦ ?_, fun a b ↦ ?_⟩
    · by_cases hb : cov b
      · simp [d, hb, hmono h hb]
      · exact (hdδ a).2.trans (by simp [d, hb])
    · by_cases ha : cov a
      · by_cases hb : cov b
        · simp [d, ha, hb, hsup ha hb, hmono inf_le_left ha]
        · have := (hdδ (a ⊔ b)).2
          simpa [d, ha, hb, hmono inf_le_left ha] using this
      · by_cases hb : cov b
        · have := (hdδ (a ⊔ b)).2
          simpa [d, ha, hb, hmono inf_le_right hb] using this
        · have h1 := (hdδ (a ⊔ b)).2
          have h2 := (hdδ (a ⊓ b)).2
          simp only [d, ha, hb, if_false] at h1 h2 ⊢
          linarith
  obtain ⟨ν, hν0, hνd, hνt, hadd⟩ := hd.exists_additive_le
  have hφν (b : B) : d b ≤ φ.val b := by
    by_cases hb : cov b
    · simp [d, hb]
    · simp only [d, hb, if_false]
      by_contra hlt
      exact hb ⟨{b}, by simpa using lt_of_not_ge fun h ↦ hlt (by exact_mod_cast h), by simp⟩
  have hzero := hφ (fun b ↦ ⟨ν b, hν0 b⟩)
    (Subtype.ext (le_antisymm ((hνd ⊥).trans hd.bot.le) (hν0 ⊥)))
    (fun a b hab ↦ Subtype.ext (hadd a b hab)) (fun a ↦ (hνd a).trans (hφν a)) ⊤
  have h1 : ν ⊤ = 0 := congrArg Subtype.val hzero
  rw [hνt] at h1
  have h2 : ¬ cov ⊤ := hcon
  simp only [d, h2, if_false] at h1
  exact hδ.ne' (by exact_mod_cast h1)

/-- [A nonnegative finitely additive function](hyp:h0,hadd) that is [absolutely
continuous](hyp:hac) with respect to [a pathological submeasure](hyp:hφ)
[has total mass zero](goal). -/
theorem pathological_additive_eq_zero {φ : BooleanSubmeasure B}
    (hφ : IsPathologicalSubmeasure φ) {ν : B → ℝ} (h0 : ∀ b, 0 ≤ ν b)
    (hadd : ∀ a b, Disjoint a b → ν (a ⊔ b) = ν a + ν b)
    (hac : ∀ ε > 0, ∃ δ > (0 : ℝ), ∀ b, (φ.val b : ℝ) < δ → ν b ≤ ε) : ν ⊤ = 0 := by
  classical
  by_contra hne
  have hm : 0 < ν ⊤ := lt_of_le_of_ne (h0 ⊤) (Ne.symm hne)
  have hbot : ν ⊥ = 0 := by
    have := hadd ⊥ ⊥ disjoint_bot_left
    rw [sup_idem] at this
    linarith
  have hmono : Monotone ν := by
    intro a b h
    have h1 := hadd a (b \ a) disjoint_sdiff_self_right
    rw [sup_sdiff_cancel_right h] at h1
    linarith [h0 (b \ a)]
  obtain ⟨δ, hδ, hδν⟩ := hac (ν ⊤ / 2) (by positivity)
  let C : ℝ := 2 * ν ⊤ / δ
  have hC : 0 < C := by positivity
  let S : Set ℝ := {t | ∃ b, C * φ.val b ≤ ν b ∧ ν b = t}
  have hS0 : (0 : ℝ) ∈ S := ⟨⊥, by simp [φ.property.1, hbot], hbot⟩
  have hSle : ∀ t ∈ S, t ≤ ν ⊤ / 2 := by
    rintro _ ⟨b, hb, rfl⟩
    refine hδν b ?_
    have h1 : C * φ.val b ≤ ν ⊤ := hb.trans (hmono le_top)
    have h2 : (φ.val b : ℝ) ≤ ν ⊤ / C := by rwa [le_div_iff₀' hC]
    refine h2.trans_lt ?_
    have : ν ⊤ / C = δ / 2 := by
      simp only [C]
      field_simp
    rw [this]
    linarith
  have hSb : BddAbove S := ⟨ν ⊤ / 2, hSle⟩
  let s := sSup S
  have hex (n : ℕ) : ∃ b, C * φ.val b ≤ ν b ∧ s - 1 / ((n : ℝ) + 1) < ν b := by
    obtain ⟨_, ⟨b, hb, rfl⟩, h⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩
      (sub_lt_self s (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact ⟨b, hb, h⟩
  choose b hb hbs using hex
  have hbound (n : ℕ) (c : B) : ν (c \ b n) ≤ C * φ.val c + 1 / ((n : ℝ) + 1) := by
    by_cases h : ν (c \ b n) ≤ C * φ.val (c \ b n)
    · refine h.trans (le_add_of_le_of_nonneg ?_ (by positivity))
      gcongr
      exact_mod_cast φ.property.2.1 sdiff_le
    · rw [not_le] at h
      have hdisj : Disjoint (b n) (c \ b n) := disjoint_sdiff_self_right
      have hmem : ν (b n ⊔ c \ b n) ∈ S := by
        refine ⟨_, ?_, rfl⟩
        have h1 : (φ.val (b n ⊔ c \ b n) : ℝ) ≤ φ.val (b n) + φ.val (c \ b n) := by
          exact_mod_cast φ.property.2.2 _ _
        rw [hadd _ _ hdisj]
        calc C * φ.val (b n ⊔ c \ b n) ≤ C * (φ.val (b n) + φ.val (c \ b n)) := by gcongr
          _ = C * φ.val (b n) + C * φ.val (c \ b n) := mul_add _ _ _
          _ ≤ _ := add_le_add (hb n) h.le
      have h2 := le_csSup hSb hmem
      rw [hadd _ _ hdisj] at h2
      have h3 := hbs n
      have h4 : (0 : ℝ) ≤ C * φ.val c := by positivity
      change _ ≤ s at h2
      linarith
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hlim (c : B) : ∃ t, Tendsto (fun n ↦ ν (c \ b n)) U (𝓝 t) := by
    obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ν ⊤)).ultrafilter_le_nhds
      (U.map fun n ↦ ν (c \ b n)) (by
        rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
        exact Eventually.of_forall fun n ↦
          (⟨h0 _, hmono le_top⟩ : ν (c \ b n) ∈ Set.Icc 0 (ν ⊤)))
    exact ⟨t, ht⟩
  choose ν' hν' using hlim
  have hsmall : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (by
      rw [← Nat.cofinite_eq_atTop]
      exact hyperfilter_le_cofinite)
  have hν'0 (c : B) : 0 ≤ ν' c := ge_of_tendsto (hν' c) (.of_forall fun n ↦ h0 _)
  have hν'φ (c : B) : ν' c ≤ C * φ.val c := by
    have := le_of_tendsto_of_tendsto' (hν' c) (tendsto_const_nhds.add hsmall)
      (hbound · c)
    simpa using this
  have hν'add (a c : B) (h : Disjoint a c) : ν' (a ⊔ c) = ν' a + ν' c := by
    refine tendsto_nhds_unique (hν' (a ⊔ c)) (((hν' a).add (hν' c)).congr fun n ↦ ?_)
    rw [sup_sdiff, hadd _ _ (h.mono sdiff_le sdiff_le)]
  have hν't : ν ⊤ / 2 ≤ ν' ⊤ := by
    refine ge_of_tendsto (hν' ⊤) (.of_forall fun n ↦ ?_)
    have h1 := hadd (b n) (⊤ \ b n) disjoint_sdiff_self_right
    rw [sup_sdiff_cancel_right le_top] at h1
    have h2 := hSle _ ⟨b n, hb n, rfl⟩
    linarith
  have hzero := hφ (fun c ↦ ⟨ν' c / C, div_nonneg (hν'0 c) hC.le⟩)
    (Subtype.ext (by
      have h1 := hν'φ ⊥
      rw [φ.property.1] at h1
      have h2 : ν' ⊥ = 0 := le_antisymm (by simpa using h1) (hν'0 ⊥)
      change ν' ⊥ / C = 0
      rw [h2, zero_div]))
    (fun a c h ↦ Subtype.ext (by
      change ν' (a ⊔ c) / C = ν' a / C + ν' c / C
      rw [hν'add a c h, add_div]))
    (fun c ↦ by
      change ν' c / C ≤ φ.val c
      rw [div_le_iff₀' hC]
      exact hν'φ c) ⊤
  have h1 : ν' ⊤ / C = 0 := congrArg Subtype.val hzero
  have h2 : ν' ⊤ = 0 := by simpa [hC.ne'] using h1
  linarith

/-- [A normalized submodular function](hyp:hd) that is [absolutely continuous](hyp:hac) with
respect to [a pathological submeasure](hyp:hφ) [vanishes at the top element](goal). -/
theorem IsSubmodular.top_eq_zero {φ : BooleanSubmeasure B}
    (hφ : IsPathologicalSubmeasure φ) {d : B → ℝ} (hd : IsSubmodular d)
    (hac : ∀ ε > 0, ∃ δ > (0 : ℝ), ∀ b, (φ.val b : ℝ) < δ → d b ≤ ε) : d ⊤ = 0 := by
  obtain ⟨ν, hν0, hνd, hνt, hadd⟩ := hd.exists_additive_le
  rw [← hνt]
  refine pathological_additive_eq_zero hφ hν0 hadd fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := hac ε hε
  exact ⟨δ, hδ, fun b hb ↦ (hνd b).trans (h b hb)⟩

end Papers.NiemiecUniversalGroups260925151v1
