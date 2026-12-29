module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.UrysohnIsometry
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.MetricBackAndForth
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ExtensionTheorem

/-! The universal valued groups of exponent zero are isometric to the Urysohn spaces. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

section Words

variable {H : Type u} [NormedAddCommGroup H] [Fintype H]

/-- Let [a function on a finite normed group dominate the distances](hyp:hf). For [integer
coefficients with sum zero](hyp:h0), [the norm of the linear combination of all elements is at most
the sum of the function with the absolute values of the coefficients](goal). -/
lemma norm_combination_le {f : H → ℝ} (hf : ∀ x y : H, ‖x - y‖ ≤ f x + f y) :
    ∀ (n : ℕ) (e : H → ℤ), ∑ x, (e x).natAbs = n → ∑ x, e x = 0 →
      ‖∑ x, e x • x‖ ≤ ∑ x, |(e x : ℝ)| * f x := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e hn h0
    have hf0 (x : H) : 0 ≤ f x := by
      have h1 := hf x x
      rw [sub_self, norm_zero] at h1
      linarith
    by_cases he : ∀ x, e x = 0
    · simp [he]
    push Not at he
    obtain ⟨z, hz⟩ := he
    obtain ⟨x, -, hx⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero e h0
      ⟨z, Finset.mem_univ z, hz⟩
    obtain ⟨y, -, hy⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (fun x ↦ -e x)
      (by rw [Finset.sum_neg_distrib, h0, neg_zero])
      ⟨z, Finset.mem_univ z, neg_ne_zero.mpr hz⟩
    have hy' : e y < 0 := by simpa using hy
    have hxy : x ≠ y := by
      rintro rfl
      omega
    let e' : H → ℤ := e - Pi.single x 1 + Pi.single y 1
    have he'x : e' x = e x - 1 := by simp [e', hxy]
    have he'y : e' y = e y + 1 := by simp [e', hxy.symm]
    have he' {w : H} (h1 : w ≠ x) (h2 : w ≠ y) : e' w = e w := by simp [e', h1, h2]
    have hsum : ∑ w, e' w = 0 := by
      simp [e', Finset.sum_add_distrib, h0]
    have hlt : ∑ w, (e' w).natAbs < n := by
      rw [← hn]
      refine Finset.sum_lt_sum (fun w _ ↦ ?_) ⟨x, Finset.mem_univ x, ?_⟩
      · by_cases h1 : w = x
        · subst h1
          omega
        · by_cases h2 : w = y
          · subst h2
            omega
          · rw [he' h1 h2]
      · omega
    have h1 := ih _ hlt e' rfl hsum
    have h2 : ∑ w, e w • w = ∑ w, e' w • w + (x - y) := by
      simp [e', add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply]
    have h3 : ∑ w, |(e' w : ℝ)| * f w = ∑ w, |(e w : ℝ)| * f w - (f x + f y) := by
      have h4 (w : H) : |(e' w : ℝ)| * f w =
          |(e w : ℝ)| * f w - ((if w = x then f w else 0) + if w = y then f w else 0) := by
        by_cases hwx : w = x
        · subst hwx
          have h5 : (1 : ℝ) ≤ e w := by exact_mod_cast hx
          rw [he'x, if_pos rfl, if_neg hxy, Int.cast_sub, Int.cast_one,
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          ring
        · by_cases hwy : w = y
          · subst hwy
            have h5 : (e w : ℝ) ≤ -1 := by exact_mod_cast (by omega : e w ≤ -1)
            rw [he'y, if_pos rfl, if_neg hwx, Int.cast_add, Int.cast_one,
              abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            ring
          · rw [he' hwx hwy, if_neg hwx, if_neg hwy, add_zero, sub_zero]
      rw [Finset.sum_congr rfl fun w _ ↦ h4 w, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ x, Finset.sum_ite_eq' Finset.univ y,
        if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [h3] at h1
    linarith [hf x y]

/-- Let [a function on a finite normed group be a family of possible distances](hyp:hf). For
[integer coefficients with sum one](hyp:h1), [the function at any element is at most the distance to
the linear combination of all elements plus the sum of the function with the absolute values of the
coefficients](goal). -/
lemma le_norm_combination {f : H → ℝ} (hf : IsKatetov (fun x : H ↦ x) f) (e : H → ℤ)
    (h1 : ∑ x, e x = 1) (a : H) :
    f a ≤ ‖a - ∑ x, e x • x‖ + ∑ x, |(e x : ℝ)| * f x := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, 0 < e x := by
    by_contra! h
    have := Finset.sum_nonpos fun x (_ : x ∈ Finset.univ) ↦ h x
    omega
  let e' : H → ℤ := e - Pi.single x 1
  have hsum : ∑ w, e' w = 0 := by simp [e', Finset.sum_sub_distrib, h1]
  have h2 := norm_combination_le (f := f)
    (fun x y ↦ by rw [← dist_eq_norm]; exact (hf x y).2) _ e' rfl hsum
  have h3 : ∑ w, e' w • w = ∑ w, e w • w - x := by
    simp [e', sub_smul, Finset.sum_sub_distrib, Pi.single_apply]
  have h4 : ∑ w, |(e' w : ℝ)| * f w = ∑ w, |(e w : ℝ)| * f w - f x := by
    have h5 (w : H) : |(e' w : ℝ)| * f w = |(e w : ℝ)| * f w - if w = x then f w else 0 := by
      by_cases h : w = x
      · subst h
        have h6 : (1 : ℝ) ≤ e w := by exact_mod_cast hx
        have h7 : e' w = e w - 1 := by simp [e']
        rw [h7, if_pos rfl, Int.cast_sub, Int.cast_one, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        ring
      · have h7 : e' w = e w := by simp [e', h]
        rw [h7, if_neg h, sub_zero]
    rw [Finset.sum_congr rfl fun w _ ↦ h5 w, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ _)]
  have h5 := (hf a x).1
  rw [dist_eq_norm] at h5
  have h6 : ‖a - x‖ ≤ ‖a - ∑ w, e w • w‖ + ‖∑ w, e' w • w‖ := by
    rw [h3]
    refine le_of_eq_of_le ?_ (norm_add_le _ _)
    rw [sub_add_sub_cancel]
  linarith

/-- [Possible positive distances](hyp:hf,hpos) of a new point to all elements of [a finite group of
the class with exponent zero](hyp:hH), [bounded by one if the diameter parameter is one](hyp:hf1),
[are attained in a finite group of the class which contains the given one isometrically](goal). This
is Theorem 2.17 of Niemiec's paper for exponent zero. -/
theorem exists_group_point_extension {r : ℝ≥0∞} (hH : InNormedClass r 0 H) {f : H → ℝ}
    (hf : IsKatetov (fun x : H ↦ x) f) (hpos : ∀ x, 0 < f x) (hf1 : r = 1 → ∀ x, f x ≤ 1) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : Finite D) (w : H →+ D) (b : D),
      InNormedClass r 0 D ∧ (∀ x, ‖w x‖ = ‖x‖) ∧ ∀ x, ‖b - w x‖ = f x := by
  classical
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min f
  obtain ⟨x₁, hx₁⟩ := Finite.exists_max f
  obtain ⟨y₁, hy₁⟩ := Finite.exists_max fun x : H ↦ ‖x‖
  let c := f x₀
  let M := max (f x₁) ‖y₁‖
  have hc : 0 < c := hpos _
  have hM : 0 ≤ M := (hpos _).le.trans (le_max_left _ _)
  have hfM (x : H) : f x ≤ M := (hx₁ x).trans (le_max_left _ _)
  have hnM (x : H) : ‖x‖ ≤ M := (hy₁ x).trans (le_max_right _ _)
  obtain ⟨l, hl⟩ := exists_nat_ge (M / c)
  rw [div_le_iff₀ hc] at hl
  let m := l + 1
  let up : ULift.{u} ℤ →+ ℤ := AddEquiv.ulift.toAddMonoidHom
  obtain ⟨B, _, q, hq, hqt⟩ := exists_normed_quotient ((modSeminorm m M hM).comp up)
  have hqn (k : ℤ) (hk : ¬ (m : ℤ) ∣ k) : ‖q ⟨k⟩‖ = M := (hqt _).trans (if_neg hk)
  have hqz (k : ℤ) (hk : (m : ℤ) ∣ k) : q ⟨k⟩ = 0 := norm_eq_zero.mp ((hqt _).trans (if_pos hk))
  have hBtor (x : B) : IsOfFinAddOrder x := by
    obtain ⟨k, rfl⟩ := hq x
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, by positivity, ?_⟩
    rw [← map_nsmul]
    exact hqz _ ⟨k.down, by simp⟩
  have hB : InNormedClass ⊤ 0 B := by
    have : Countable B := hq.countable
    exact ⟨inferInstance, fun x ↦ sublinear_of_isOfFinAddOrder (hBtor x),
      fun h ↦ absurd h ENNReal.top_ne_one, fun x ↦ zero_nsmul x⟩
  let γ : AddGroupSeminorm (H → ℤ) :=
    { toFun := fun e ↦ ∑ x, |(e x : ℝ)| * f x
      map_zero' := by simp
      add_le' := fun e e' ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← add_mul, Pi.add_apply, Int.cast_add]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hpos x).le
      neg' := fun e ↦ by simp }
  have hγ (e : H → ℤ) : γ e = ∑ x, |(e x : ℝ)| * f x := rfl
  have hγc (e : H → ℤ) : c * |((∑ x, e x : ℤ) : ℝ)| ≤ γ e := by
    rw [hγ, Int.cast_sum]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hx₀ x) (abs_nonneg _)
  have hγ0 (e : H → ℤ) : 0 ≤ γ e := apply_nonneg γ e
  let σ : (H → ℤ) →+ ULift.{u} ℤ := AddMonoidHom.mk' (fun e ↦ ⟨∑ x, e x⟩) fun e e' ↦
    ULift.ext _ _ (Finset.sum_add_distrib (f := e) (g := e'))
  let lin : (H → ℤ) →+ H := AddMonoidHom.mk' (fun e ↦ ∑ x, e x • x) fun e e' ↦ by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hσ (e : H → ℤ) : σ e = ⟨∑ x, e x⟩ := rfl
  have hlin (e : H → ℤ) : lin e = ∑ x, e x • x := rfl
  have hbig (e : H → ℤ) (hl' : (l : ℝ) ≤ |((∑ x, e x : ℤ) : ℝ)|) : M ≤ γ e := by
    refine le_trans ?_ (hγc e)
    nlinarith
  have hfd (x y : H) : ‖x - y‖ ≤ f x + f y := by
    rw [← dist_eq_norm]
    exact (hf x y).2
  have h₂ (e : H → ℤ) : ‖lin e‖ ≤ ‖(q.comp σ) e‖ + γ e := by
    rw [AddMonoidHom.comp_apply, hσ]
    by_cases hd : (m : ℤ) ∣ ∑ x, e x
    · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
      by_cases hs : ∑ x, e x = 0
      · exact norm_combination_le hfd _ e rfl hs
      · refine (hnM _).trans (hbig e ?_)
        have h1 : (m : ℤ) ≤ |∑ x, e x| := Int.le_of_dvd (abs_pos.mpr hs) ((dvd_abs _ _).mpr hd)
        have h2 : (l : ℤ) ≤ |∑ x, e x| := by
          simp only [m] at h1
          push_cast at h1
          omega
        exact_mod_cast h2
    · rw [hqn _ hd]
      linarith [hnM (lin e), hγ0 e]
  obtain ⟨D, _, w₁, w₂, hD, hform, hw₂, -, hw⟩ :=
    exists_class_amalgam (r := r) hB hH γ (q.comp σ) lin h₂ hH.bounded
  have hsingle (a : H) : (q.comp σ) (Pi.single a 1) = q ⟨1⟩ ∧ lin (Pi.single a 1) = a ∧
      γ (Pi.single a 1) = f a := by
    refine ⟨?_, ?_, ?_⟩
    · rw [AddMonoidHom.comp_apply, hσ, Finset.sum_pi_single']
      simp
    · simp [hlin, Pi.single_apply]
    · rw [hγ, Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp
  have hdist (a : H) : ‖w₁ (q ⟨1⟩) - w₂ a‖ = f a := by
    obtain ⟨hs1, hs2, hs3⟩ := hsingle a
    refine le_antisymm ?_ ?_
    · have h1 := hw (Pi.single a 1)
      rwa [hs1, hs2, hs3] at h1
    · have h1 := hform (q ⟨1⟩) (-a)
      rw [map_neg, ← sub_eq_add_neg] at h1
      have h3 : f a ≤ glueSeminorm (normAddGroupSeminorm B) (normAddGroupSeminorm H) γ (q.comp σ)
          lin (q ⟨1⟩, -a) := by
        refine le_glueSeminorm fun e ↦ ?_
        change f a ≤ ‖q ⟨1⟩ - (q.comp σ) e‖ + γ e + ‖-a + lin e‖
        have h4 : ‖-a + lin e‖ = ‖a - lin e‖ := by
          rw [neg_add_eq_sub, norm_sub_rev]
        rw [h4, AddMonoidHom.comp_apply, hσ, ← map_sub]
        change f a ≤ ‖q ⟨1 - ∑ x, e x⟩‖ + γ e + ‖a - lin e‖
        by_cases hd : (m : ℤ) ∣ 1 - ∑ x, e x
        · by_cases hs : ∑ x, e x = 1
          · have h5 := le_norm_combination hf e hs a
            rw [← hlin, ← hγ] at h5
            linarith [norm_nonneg (q ⟨1 - ∑ x, e x⟩)]
          · have h5 : M ≤ γ e := by
              refine hbig e ?_
              have h6 : (m : ℤ) ≤ |1 - ∑ x, e x| :=
                Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hs))) ((dvd_abs _ _).mpr hd)
              have h7 : |1 - ∑ x, e x| ≤ 1 + |∑ x, e x| := by
                simpa using abs_sub (1 : ℤ) (∑ x, e x)
              have h8 : (l : ℤ) ≤ |∑ x, e x| := by
                simp only [m] at h6
                push_cast at h6
                omega
              exact_mod_cast h8
            linarith [hfM a, norm_nonneg (q ⟨1 - ∑ x, e x⟩), norm_nonneg (a - lin e)]
        · rw [hqn _ hd]
          linarith [hfM a, hγ0 e, norm_nonneg (a - lin e)]
      rw [h1]
      split_ifs with hr
      · exact le_min (hf1 hr a) h3
      · exact h3
  have hBfin : Finite (AddSubgroup.zmultiples (q ⟨1⟩)) := (hBtor _).finite_zmultiples
  obtain ⟨D', _, _, j, a', b', hD', hj, ha, hb⟩ :=
    exists_finite_receiver hD w₂ (w₁.comp (AddSubgroup.zmultiples (q ⟨1⟩)).subtype)
  refine ⟨D', inferInstance, inferInstance, a', b' ⟨q ⟨1⟩, AddSubgroup.mem_zmultiples _⟩, hD',
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← hj, ha, hw₂]
  · rw [← hj, map_sub, ha, hb]
    exact hdist x

/-- [Possible positive distances](hyp:hf,hpos) of a new point to all elements of [a finite group of
the class with exponent two](hyp:hH), [bounded by one if the diameter parameter is one](hyp:hf1),
[are attained in a finite group of the class which contains the given one isometrically](goal). This
is Theorem 2.17 of Niemiec's paper for exponent two. -/
theorem exists_group_point_extension_two {r : ℝ≥0∞} (hH : InNormedClass r 2 H) {f : H → ℝ}
    (hf : IsKatetov (fun x : H ↦ x) f) (hpos : ∀ x, 0 < f x) (hf1 : r = 1 → ∀ x, f x ≤ 1) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : Finite D) (w : H →+ D) (b : D),
      InNormedClass r 2 D ∧ (∀ x, ‖w x‖ = ‖x‖) ∧ ∀ x, ‖b - w x‖ = f x := by
  have h2 (x : H) : x + x = 0 := by rw [← two_nsmul]; exact hH.exponent x
  have hneg (x : H) : -x = x := neg_eq_of_add_eq_zero_left (h2 x)
  have hk (x y : H) : f x ≤ f y + ‖x + y‖ ∧ ‖x + y‖ ≤ f x + f y := by
    have h := hf x y
    rwa [dist_eq_norm, sub_eq_add_neg, hneg] at h
  have hu (t : ULift.{u} (ZMod 2)) : t = 0 ∨ t = 1 := by
    obtain ⟨t⟩ := t
    fin_cases t
    · exact .inl rfl
    · exact .inr rfl
  have h11 : (1 : ULift.{u} (ZMod 2)) + 1 = 0 := rfl
  have h10 : (1 : ULift.{u} (ZMod 2)) ≠ 0 := fun h ↦ absurd (congrArg ULift.down h) (by decide)
  classical
  let p : AddGroupNorm (H × ULift.{u} (ZMod 2)) :=
    { toFun := fun z ↦ if z.2 = 0 then ‖z.1‖ else f z.1
      map_zero' := by simp
      add_le' := by
        rintro ⟨x, s⟩ ⟨y, t⟩
        have h3 := hk (x + y) y
        have h4 := hk (x + y) x
        have h5 := hk x y
        have h6 : x + y + y = x := by rw [add_assoc, h2, add_zero]
        have h7 : x + y + x = y := by rw [add_comm x y, add_assoc, h2, add_zero]
        rw [h6] at h3
        rw [h7] at h4
        rcases hu s with rfl | rfl <;> rcases hu t with rfl | rfl <;>
          simp only [Prod.mk_add_mk, add_zero, zero_add, h11, h10, if_true, if_false]
        · exact norm_add_le _ _
        · linarith [h3.1]
        · linarith [h4.1]
        · exact h5.2
      neg' := by
        rintro ⟨x, s⟩
        rcases hu s with rfl | rfl <;> simp [hneg]
      eq_zero_of_map_eq_zero' := by
        rintro ⟨x, s⟩ h
        rcases hu s with rfl | rfl
        · simpa using h
        · simp only [h10, if_false] at h
          exact absurd h (hpos x).ne' }
  let _ : NormedAddCommGroup (H × ULift.{u} (ZMod 2)) := p.toNormedAddCommGroup
  have hp (z : H × ULift.{u} (ZMod 2)) : ‖z‖ = if z.2 = 0 then ‖z.1‖ else f z.1 := rfl
  refine ⟨H × ULift.{u} (ZMod 2), inferInstance, inferInstance, AddMonoidHom.inl _ _, (0, 1),
    .of_finite (fun hr z ↦ ?_) fun z ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hp]
    split_ifs
    · exact hH.bounded hr _
    · exact hf1 hr _
  · obtain ⟨x, t⟩ := z
    refine Prod.ext (hH.exponent x) ?_
    rcases hu t with rfl | rfl
    · exact smul_zero 2
    · exact (two_nsmul _).trans h11
  · rw [hp]
    exact if_pos rfl
  · rw [hp]
    simp only [AddMonoidHom.inl_apply, Prod.mk_sub_mk, sub_zero, zero_sub, hneg]
    exact if_neg h10

end Words

/-- [A complete group of the class with exponent zero or two](hyp:hN,hX) with [dense elements of
finite order](hyp:ht) and [the finite extension property](hyp:hE) [has the one-point extension
property as a metric space](goal). -/
theorem HasFiniteExtension.hasPointExtension {r : ℝ≥0∞} {N : ℕ} (hN : N = 0 ∨ N = 2)
    {X : Type u} [NormedAddCommGroup X] [CompleteSpace X] (hX : InNormedClass r N X)
    (ht : Dense {x : X | IsOfFinAddOrder x}) (hE : HasFiniteExtension r N X)
    (hX1 : r = 1 → ∀ x y : X, dist x y ≤ 1) : HasPointExtension r X := by
  refine hasPointExtension_of_approximate fun ι _ _ a f hf hpos hf1 ε hε ↦ ?_
  obtain ⟨F, hF, hFa, hFpos, hF1⟩ := hf.exists_extension hX1 hpos hf1
  have hc (i : ι) : ∃ c : X, IsOfFinAddOrder c ∧ dist (a i) c < ε / 2 := by
    obtain ⟨c, hc, hct⟩ := Metric.dense_iff.mp ht (a i) (ε / 2) (half_pos hε)
    exact ⟨c, hct, by rwa [dist_comm]⟩
  choose c hct hac using hc
  let P : AddSubgroup X := AddSubgroup.closure (Set.range c)
  have hP : Finite P := finite_closure_of_torsion (Set.finite_range c) (by
    rintro _ ⟨i, rfl⟩
    exact hct i)
  let _ : Fintype P := Fintype.ofFinite P
  have hPcl : InNormedClass r N P := .of_finite (fun hr x ↦ hX.bounded hr x) fun x ↦
    Subtype.ext (hX.exponent x)
  obtain ⟨D, _, _, w, b, hD, hw, hb⟩ : ∃ (D : Type u) (_ : NormedAddCommGroup D) (_ : Finite D)
      (w : P →+ D) (b : D), InNormedClass r N D ∧ (∀ x, ‖w x‖ = ‖x‖) ∧ ∀ x, ‖b - w x‖ = F x := by
    rcases hN with rfl | rfl
    · exact exists_group_point_extension hPcl (f := fun x : P ↦ F x) (fun x y ↦ hF x y)
        (fun x ↦ hFpos x) fun hr x ↦ hF1 hr x
    · exact exists_group_point_extension_two hPcl (f := fun x : P ↦ F x) (fun x y ↦ hF x y)
        (fun x ↦ hFpos x) fun hr x ↦ hF1 hr x
  obtain ⟨ψ, hψ, hψw⟩ := hE D hD P w P.subtype hw
  refine ⟨ψ b, fun i ↦ ?_⟩
  let y : P := ⟨c i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩
  have h1 : dist (ψ b) (c i) = F (c i) := by
    have h2 : ψ (w y) = c i := hψw y
    rw [← h2, dist_eq_norm, ← map_sub, hψ, hb, h2]
  have h2 : |dist (ψ b) (a i) - dist (ψ b) (c i)| ≤ dist (a i) (c i) := by
    rw [abs_le]
    constructor
    · linarith [dist_triangle (ψ b) (a i) (c i)]
    · linarith [dist_triangle_right (ψ b) (a i) (c i)]
  have h3 : |F (c i) - F (a i)| ≤ dist (a i) (c i) := by
    have h4 := (hF (c i) (a i)).1
    have h5 := (hF (a i) (c i)).1
    rw [dist_comm] at h4
    rw [abs_le]
    constructor <;> linarith
  rw [← hFa i]
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [hac i, h2.1, h2.2, h3.1, h3.2]

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)] (v : ∀ r N, AddGroupNorm (U r N))
variable (Ur : ℝ≥0∞ → Type u) [∀ r, MetricSpace (Ur r)]

/-- [The members of exponent zero of a family of valued groups](goal) with [Niemiec's
characterization](hyp:hChar) are isometric to the Urysohn spaces. This is Theorem 5.1 of Niemiec's
paper for exponent zero. -/
theorem niemiecUrysohnIsometry_holds (hChar : niemiecCharacterization U v) :
    niemiecUrysohnIsometry U v Ur hChar := by
  intro r hr hUr
  have hN : ValidExponentParameter 0 := .inl rfl
  have hU := niemiecCharacterization_specification U v hChar hr hN
  have := hU.1.1
  have hX := (inValuedClass_iff _ r hN).mp hU.1.2
  have hX1 (h : r = 1) (x y : WithValue (U r 0) (v r 0)) : dist x y ≤ 1 := by
    rw [dist_eq_norm]
    exact hX.bounded h _
  have hP := (hU.hasFiniteExtension hN).hasPointExtension (.inl rfl) hX (hU.dense_torsion hN) hX1
  have := hX.separable
  have := hUr.2.1
  have := hUr.2.2.1
  exact exists_isometryEquiv hX1 (fun h ↦ (hUr.2.2.2.1 h).1) hP hUr.hasPointExtension

end Papers.NiemiecUniversalGroups260925151v1
