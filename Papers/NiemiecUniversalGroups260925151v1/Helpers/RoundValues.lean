module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Glue

/-! Changing a value on a finite group slightly so that it takes its values in a dense set. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open scoped NNReal ENNReal

variable {D : Type u} [AddCommGroup D] [Finite D]

/-- For [a dense set of numbers closed under addition](hyp:hdense,hadd) and [a value on a finite
group](hyp:p) which [takes values in this set on a subgroup](hyp:hK), [there is a value with all
its values in the set that agrees with the given one on the subgroup, is not smaller and exceeds it
by at most a given positive number](goal). -/
lemma exists_round_above (p : AddGroupNorm D) (K : AddSubgroup D) {Q : Set ℝ≥0}
    (hdense : Dense Q) (hadd : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Q)
    (hK : ∀ k ∈ K, ∃ s ∈ Q, (s : ℝ) = p k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : AddGroupNorm D, (∀ k ∈ K, q k = p k) ∧
      (∀ x, ∃ s ∈ Q, (s : ℝ) = q x) ∧ ∀ x, p x ≤ q x ∧ q x ≤ p x + δ := by
  classical
  have hf (t : ℝ) : ∃ s ∈ Q, 0 ≤ t → t + δ / 2 < s ∧ (s : ℝ) < t + δ := by
    by_cases ht : 0 ≤ t
    · obtain ⟨s, hs, h1, h2⟩ := hdense.exists_between
        (show Real.toNNReal (t + δ / 2) < Real.toNNReal (t + δ) from
          (Real.toNNReal_lt_toNNReal_iff (by positivity)).mpr (by linarith))
      refine ⟨s, hs, fun _ ↦ ⟨?_, ?_⟩⟩
      · exact (Real.toNNReal_lt_iff_lt_coe (by positivity)).mp h1
      · exact Real.lt_toNNReal_iff_coe_lt.mp h2
    · obtain ⟨s, hs⟩ := hdense.nonempty
      exact ⟨s, hs, fun h ↦ absurd h ht⟩
  choose f hfQ hf using hf
  let w (d : D) : ℝ := f (p d)
  have hw1 (d : D) : p d + δ / 2 < w d := (hf (p d) (apply_nonneg p d)).1
  have hw2 (d : D) : w d < p d + δ := (hf (p d) (apply_nonneg p d)).2
  have hwneg (d : D) : w (-d) = w d := by simp only [w, map_neg_eq_map]
  have hm (d : D) : ∃ m : ℝ, (∀ k ∈ K, m ≤ p k + w (d - k)) ∧ ∃ k ∈ K, m = p k + w (d - k) := by
    have : Nonempty K := ⟨0⟩
    obtain ⟨k, hk⟩ := Finite.exists_min fun k : K ↦ p k + w (d - k)
    exact ⟨_, fun k' hk' ↦ hk ⟨k', hk'⟩, k, k.property, rfl⟩
  choose m hmle hmex using hm
  have hmp (d : D) : p d + δ / 2 ≤ m d := by
    obtain ⟨k, -, hk⟩ := hmex d
    have h1 := map_add_le_add p k (d - k)
    rw [add_sub_cancel] at h1
    linarith [hw1 (d - k)]
  have hmu (d : D) : m d ≤ p d + δ := by
    have h1 := hmle d 0 K.zero_mem
    rw [map_zero, sub_zero, zero_add] at h1
    exact h1.trans (hw2 d).le
  have hmneg (d : D) : m (-d) ≤ m d := by
    obtain ⟨k, hkK, hk⟩ := hmex d
    refine (hmle (-d) (-k) (K.neg_mem hkK)).trans_eq ?_
    rw [hk, map_neg_eq_map, ← hwneg (d - k)]
    congr 2
    abel
  have hmK (k d : D) (hk : k ∈ K) : m (k + d) ≤ p k + m d := by
    obtain ⟨k', hk'K, hk'⟩ := hmex d
    refine (hmle (k + d) (k + k') (K.add_mem hk hk'K)).trans ?_
    rw [hk', add_sub_add_left_eq_sub, ← add_assoc]
    gcongr
    exact map_add_le_add p k k'
  have hmm (x y : D) : m (x + y) ≤ m x + m y := by
    obtain ⟨k, hkK, hk⟩ := hmex x
    obtain ⟨k', hk'K, hk'⟩ := hmex y
    refine (hmle (x + y) (k + k') (K.add_mem hkK hk'K)).trans ?_
    have h1 := map_add_le_add p k k'
    have h2 := map_add_le_add p (x - k) (y - k')
    have h3 := hw2 (x + y - (k + k'))
    rw [add_sub_add_comm] at h3 ⊢
    linarith [hw1 (x - k), hw1 (y - k')]
  let q (d : D) : ℝ := if d ∈ K then p d else m d
  have hqK {d : D} (hd : d ∈ K) : q d = p d := if_pos hd
  have hqm {d : D} (hd : d ∉ K) : q d = m d := if_neg hd
  have hpq (d : D) : p d ≤ q d := by
    by_cases hd : d ∈ K
    · rw [hqK hd]
    · rw [hqm hd]
      linarith [hmp d]
  have hqp (d : D) : q d ≤ p d + δ := by
    by_cases hd : d ∈ K
    · rw [hqK hd]
      linarith
    · rw [hqm hd]
      exact hmu d
  let q' : AddGroupNorm D :=
    { toFun := q
      map_zero' := by rw [hqK K.zero_mem, map_zero]
      add_le' := fun x y ↦ by
        by_cases hxy : x + y ∈ K
        · rw [hqK hxy]
          exact (map_add_le_add p x y).trans (add_le_add (hpq x) (hpq y))
        · by_cases hx : x ∈ K
          · have hy : y ∉ K := fun hy ↦ hxy (K.add_mem hx hy)
            rw [hqm hxy, hqK hx, hqm hy]
            exact hmK x y hx
          · by_cases hy : y ∈ K
            · rw [hqm hxy, hqK hy, hqm hx, add_comm x y, add_comm (m x)]
              exact hmK y x hy
            · rw [hqm hxy, hqm hx, hqm hy]
              exact hmm x y
      neg' := fun x ↦ by
        by_cases hx : x ∈ K
        · rw [hqK hx, hqK (K.neg_mem hx), map_neg_eq_map]
        · have hx' : -x ∉ K := fun h ↦ hx (by simpa using K.neg_mem h)
          rw [hqm hx, hqm hx']
          refine le_antisymm (hmneg x) ?_
          simpa using hmneg (-x)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h1 := hpq x
        rw [hx] at h1
        exact (map_eq_zero_iff_eq_zero p).mp (le_antisymm h1 (apply_nonneg p x)) }
  refine ⟨q', fun k hk ↦ hqK hk, fun x ↦ ?_, fun x ↦ ⟨hpq x, hqp x⟩⟩
  by_cases hx : x ∈ K
  · obtain ⟨s, hs, h⟩ := hK x hx
    exact ⟨s, hs, h.trans (hqK hx).symm⟩
  · obtain ⟨k, hkK, hk⟩ := hmex x
    obtain ⟨s, hs, h⟩ := hK k hkK
    refine ⟨s + f (p (x - k)), hadd s hs _ (hfQ _), ?_⟩
    rw [NNReal.coe_add, h]
    exact ((hqm hx).trans hk).symm

/-- For [a positive number](hyp:hc), the [truncation](goal) of [a value](hyp:p) is the minimum
of the number and the value. -/
noncomputable def truncNorm {A : Type u} [AddCommGroup A] (p : AddGroupNorm A) (c : ℝ)
    (hc : 0 < c) : AddGroupNorm A :=
  { truncSeminorm p.toAddGroupSeminorm c hc.le with
    eq_zero_of_map_eq_zero' := fun x hx ↦ by
      change min c (p x) = 0 at hx
      rcases min_choice c (p x) with h | h
      · exact absurd (h.symm.trans hx) hc.ne'
      · exact (map_eq_zero_iff_eq_zero p).mp (h.symm.trans hx) }

/-- Let [a value on a finite group](hyp:p) [take values in a dense set of numbers closed under
addition](hyp:hdense,hadd) on a subgroup [with these values](hyp:hK), and [be bounded by one if the
diameter parameter is one](hyp:hb). [There is a value with all its values in the set that agrees
with the given one on the subgroup, differs from it by at most a given positive number, and has the
same bound](goal). -/
theorem exists_round_norm (p : AddGroupNorm D) (K : AddSubgroup D) {Q : Set ℝ≥0}
    (hdense : Dense Q) (hadd : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Q)
    (hK : ∀ k ∈ K, ∃ s ∈ Q, (s : ℝ) = p k) {r : ℝ≥0∞}
    (hb : r = 1 → ∀ x, p x ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : AddGroupNorm D, (∀ k ∈ K, q k = p k) ∧
      (∀ x, ∃ s ∈ Q, (s : ℝ) = q x) ∧ (∀ x, |q x - p x| ≤ δ) ∧
      (r = 1 → ∀ x, q x ≤ 1) := by
  obtain ⟨q, hqK, hqQ, hq⟩ := exists_round_above p K hdense hadd hK hδ
  by_cases hr : r = 1
  swap
  · refine ⟨q, hqK, hqQ, fun x ↦ ?_, fun h ↦ absurd h hr⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (hq x).1)]
    linarith [(hq x).2]
  obtain ⟨c, hc0, hc1, hcQ, hcK, hcδ⟩ : ∃ c : ℝ≥0, 0 < c ∧ c ≤ 1 ∧ c ∈ Q ∧
      (∀ k ∈ K, p k ≤ c) ∧ 1 - δ ≤ (c : ℝ) := by
    have : Nonempty K := ⟨0⟩
    obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k : K ↦ p k
    let t : ℝ := max (max (p k₀) (1 - δ)) (1 / 2)
    by_cases ht : p k₀ = 1
    · obtain ⟨s, hs, h⟩ := hK k₀ k₀.property
      rw [ht] at h
      have h1 : s = 1 := by exact_mod_cast h
      subst h1
      exact ⟨1, one_pos, le_rfl, hs, fun k hk ↦ hb hr k, by
        rw [NNReal.coe_one]
        linarith⟩
    · have ht1 : t < 1 := max_lt (max_lt (lt_of_le_of_ne (hb hr _) ht) (by linarith)) (by norm_num)
      have ht0 : 0 ≤ t := le_max_of_le_right (by norm_num)
      obtain ⟨c, hcQ, h1, h2⟩ := hdense.exists_between
        (show Real.toNNReal t < 1 from Real.toNNReal_lt_one.mpr ht1)
      have h1' : t < c := (Real.toNNReal_lt_iff_lt_coe ht0).mp h1
      refine ⟨c, lt_of_le_of_lt (zero_le) h1, h2.le, hcQ, fun k hk ↦ ?_, ?_⟩
      · exact ((hk₀ ⟨k, hk⟩).trans ((le_max_left _ _).trans (le_max_left _ _))).trans h1'.le
      · exact ((le_max_right _ _).trans (le_max_left _ _)).trans h1'.le
  refine ⟨truncNorm q c hc0, fun k hk ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun _ x ↦ ?_⟩
  · change min (c : ℝ) (q k) = p k
    rw [hqK k hk, min_eq_right (hcK k hk)]
  · rcases min_choice (c : ℝ) (q x) with h | h
    · exact ⟨c, hcQ, h.symm⟩
    · obtain ⟨s, hs, h'⟩ := hqQ x
      exact ⟨s, hs, h'.trans h.symm⟩
  · change |min (c : ℝ) (q x) - p x| ≤ δ
    have h1 := hb hr x
    rw [abs_le]
    refine ⟨?_, by linarith [min_le_right (c : ℝ) (q x), (hq x).2]⟩
    have : p x - δ ≤ min (c : ℝ) (q x) := le_min (by linarith) (by linarith [(hq x).1])
    linarith
  · exact (min_le_left _ _).trans (by exact_mod_cast hc1)

end Papers.NiemiecUniversalGroups260925151v1
