module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Concentration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.InformationTheory.Hamming

/-! Talagrand's inequality: concentration of product measures for the Hamming distance. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open MeasureTheory TopologicalSpace Filter
open scoped NNReal ENNReal Topology

/-- [Four times a product is at most the square of the sum](goal), for finite extended
nonnegative numbers. -/
lemma ennreal_four_mul_mul_le_sq {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    4 * a * b ≤ (a + b) ^ 2 := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

/-- For [a finite number](hyp:hq') and [a function with values at most one](hyp:hg) on a
probability space, [the integral of the truncated inverse and the integral of the function have
product at most a constant that depends only on the number](goal). -/
lemma four_mul_lintegral_min_inv_mul_le {X : Type u} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {q : ℝ≥0∞}
    (hq' : q ≠ ∞) {g : X → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) :
    4 * q * ((∫⁻ x, min q (g x)⁻¹ ∂μ) * ∫⁻ x, g x ∂μ) ≤ (1 + q) ^ 2 := by
  have hpt (x : X) : min q (g x)⁻¹ + q * g x ≤ 1 + q := by
    rcases le_total q (g x)⁻¹ with h | h
    · rw [min_eq_left h, add_comm]
      gcongr
      calc q * g x ≤ (g x)⁻¹ * g x := by gcongr
        _ ≤ 1 := ENNReal.inv_mul_le_one _
    · rw [min_eq_right h]
      have h0 : g x ≠ 0 := by
        rintro h0
        rw [h0, ENNReal.inv_zero] at h
        exact hq' (top_le_iff.mp h)
      have htop : g x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg x)
      have h1 : 1 ≤ q * g x := by
        calc 1 = (g x)⁻¹ * g x := (ENNReal.inv_mul_cancel h0 htop).symm
          _ ≤ q * g x := by gcongr
      have h2 := hg x
      have hgx : g x = ((g x).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal htop).symm
      have hqq : q = (q.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hq').symm
      have h0' : (g x).toNNReal ≠ 0 := fun h ↦ h0 (by rw [hgx, h, ENNReal.coe_zero])
      rw [hgx, hqq] at h1 ⊢
      rw [hgx] at h2
      rw [← ENNReal.coe_inv h0']
      norm_cast at h1 h2 ⊢
      set a := (g x).toNNReal
      set b := q.toNNReal
      have ha : (0 : ℝ) < a := by exact_mod_cast pos_iff_ne_zero.mpr h0'
      have h1' : (1 : ℝ) ≤ b * a := by exact_mod_cast h1
      have h2' : (a : ℝ) ≤ 1 := by exact_mod_cast h2
      rw [← NNReal.coe_le_coe]
      push_cast
      have : (a : ℝ)⁻¹ - (1 + b - b * a) = (b * a - 1) * (a - 1) / a := by
        field_simp
        ring
      have h3 : (b * a - 1) * (a - 1) / (a : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) ha.le
      linarith
  have hsum : (∫⁻ x, min q (g x)⁻¹ ∂μ) + q * ∫⁻ x, g x ∂μ ≤ 1 + q := by
    rw [← lintegral_const_mul _ (.of_discrete), ← lintegral_add_left (.of_discrete)]
    calc _ ≤ ∫⁻ _, (1 + q) ∂μ := lintegral_mono hpt
      _ = 1 + q := by simp
  set H := ∫⁻ x, min q (g x)⁻¹ ∂μ
  set m := ∫⁻ x, g x ∂μ
  have hfin : (1 : ℝ≥0∞) + q ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hq'⟩
  have hH : H ≠ ∞ := ne_top_of_le_ne_top hfin (le_self_add.trans hsum)
  have hqm : q * m ≠ ∞ := ne_top_of_le_ne_top hfin (le_add_self.trans hsum)
  calc 4 * q * (H * m) = 4 * H * (q * m) := by ring
    _ ≤ (H + q * m) ^ 2 := ennreal_four_mul_mul_le_sq hH hqm
    _ ≤ (1 + q) ^ 2 := by gcongr

open scoped Classical in
/-- For [a positive number](hyp:q) and [a set of tuples](hyp:A), the [exponential of the distance
to the set](goal) is the least power of the number whose exponent is the number of coordinates to
be changed in order to reach the set. -/
noncomputable def hammingExp {X : Type u} {n : ℕ} (q : ℝ≥0∞) (A : Set (Fin n → X))
    (x : Fin n → X) : ℝ≥0∞ := ⨅ y ∈ A, q ^ hammingDist x y

section Step

variable {X : Type u} {n : ℕ} {q : ℝ≥0∞} (A : Set (Fin (n + 1) → X)) (ω : X) (z : Fin n → X)

/-- [The Hamming distance of two tuples counts the first coordinate and the others](goal). -/
lemma hammingDist_cons [DecidableEq X] (ω' : X) (z' : Fin n → X) :
    hammingDist (Fin.cons ω z : Fin (n + 1) → X) (Fin.cons ω' z') =
      (if ω ≠ ω' then 1 else 0) + hammingDist z z' := by
  simp only [hammingDist]
  rw [Fin.card_filter_univ_succ']
  simp

/-- [Distances to a set are at most the distances inside a section](goal). -/
lemma hammingExp_cons_le_section :
    hammingExp q A (Fin.cons ω z) ≤ hammingExp q {z' | Fin.cons ω z' ∈ A} z := by
  classical
  refine le_iInf₂ fun z' hz' ↦ (iInf₂_le (Fin.cons ω z') hz').trans (le_of_eq ?_)
  rw [hammingDist_cons]
  simp

/-- [Distances to a set are, up to one coordinate, distances to its projection](goal). -/
lemma hammingExp_cons_le_projection (hq : 1 ≤ q) (hq' : q ≠ ∞) :
    hammingExp q A (Fin.cons ω z) ≤ q * hammingExp q {z' | ∃ ω', Fin.cons ω' z' ∈ A} z := by
  classical
  have h0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  simp only [hammingExp]
  simp_rw [ENNReal.mul_iInf_of_ne h0 hq']
  refine le_iInf₂ fun z' ⟨ω', hz'⟩ ↦ (iInf₂_le (Fin.cons ω' z') hz').trans ?_
  rw [hammingDist_cons, ← pow_succ']
  refine pow_le_pow_right₀ hq ?_
  split <;> omega

end Step

/-- For [a number at least one](hyp:hq), a probability measure on a countable space and [a set of
tuples](hyp:A), [the mean of the exponential of the distance to the set, times the measure of the
set, is at most a power of a constant](goal). This is Talagrand's induction. -/
lemma lintegral_hammingExp_mul_le {X : Type u} [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hq' : q ≠ ∞) (n : ℕ) (A : Set (Fin n → X)) :
    (∫⁻ x, hammingExp q A x ∂(Measure.pi fun _ : Fin n ↦ μ)) * Measure.pi (fun _ ↦ μ) A ≤
      ((1 + q) ^ 2 / (4 * q)) ^ n := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  induction n with
  | zero =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have : A = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim a x ▸ ha
      rw [this, measure_univ, mul_one, pow_zero]
      calc _ ≤ ∫⁻ _, 1 ∂(Measure.pi fun _ : Fin 0 ↦ μ) := lintegral_mono fun x ↦
            (iInf₂_le x (Set.mem_univ x)).trans (by simp)
        _ = 1 := by simp
  | succ n ih =>
    set P := Measure.pi fun _ : Fin n ↦ μ
    set c := (1 + q) ^ 2 / (4 * q)
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
    have hcons (ω : X) (z : Fin n → X) :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0).symm (ω, z) =
          Fin.cons ω z := by
      simp [MeasurableEquiv.piFinSuccAbove, Fin.consEquiv]
    let S (ω : X) : Set (Fin n → X) := {z | Fin.cons ω z ∈ A}
    let B : Set (Fin n → X) := {z | ∃ ω, Fin.cons ω z ∈ A}
    have hint (F : (Fin (n + 1) → X) → ℝ≥0∞) :
        ∫⁻ x, F x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
          ∫⁻ ω, ∫⁻ z, F (Fin.cons ω z) ∂P ∂μ := by
      rw [← hmp.lintegral_comp .of_discrete, lintegral_prod _ (.of_discrete)]
      simp only [hcons]
      rfl
    have hA : Measure.pi (fun _ : Fin (n + 1) ↦ μ) A = ∫⁻ ω, P (S ω) ∂μ := by
      rw [← lintegral_indicator_one (.of_discrete), hint]
      refine lintegral_congr fun ω ↦ ?_
      rw [← lintegral_indicator_one (.of_discrete)]
      rfl
    have hSB (ω : X) : P (S ω) ≤ P B := measure_mono fun z hz ↦ ⟨ω, hz⟩
    rcases eq_or_ne (P B) 0 with hB | hB
    · have : Measure.pi (fun _ : Fin (n + 1) ↦ μ) A = 0 := by
        rw [hA]
        simp [fun ω ↦ le_zero_iff.mp ((hSB ω).trans hB.le)]
      rw [this, mul_zero]
      exact zero_le
    have hB' : P B ≠ ∞ := measure_ne_top _ _
    have hc0 : c ^ n ≠ 0 := pow_ne_zero _ (by
      simp only [c, ne_eq, ENNReal.div_eq_zero_iff, not_or]
      refine ⟨by positivity, ENNReal.mul_ne_top (by simp) hq'⟩)
    have hF (ω : X) : ∫⁻ z, hammingExp q A (Fin.cons ω z) ∂P ≤
        c ^ n * (P B)⁻¹ * min q (P (S ω) * (P B)⁻¹)⁻¹ := by
      rw [mul_min]
      refine le_min ?_ ?_
      · calc _ ≤ ∫⁻ z, q * hammingExp q B z ∂P :=
              lintegral_mono fun z ↦ hammingExp_cons_le_projection A ω z hq hq'
          _ = q * ∫⁻ z, hammingExp q B z ∂P := lintegral_const_mul _ (.of_discrete)
          _ ≤ q * (c ^ n / P B) := by
              gcongr
              rw [ENNReal.le_div_iff_mul_le (.inl hB) (.inl hB')]
              exact ih B
          _ = _ := by rw [div_eq_mul_inv]; ring
      · rw [ENNReal.mul_inv (.inr (ENNReal.inv_ne_top.mpr hB)) (.inl (measure_ne_top _ _)),
          inv_inv]
        calc _ ≤ ∫⁻ z, hammingExp q (S ω) z ∂P :=
              lintegral_mono fun z ↦ hammingExp_cons_le_section A ω z
          _ ≤ c ^ n / P (S ω) := by
              rw [ENNReal.le_div_iff_mul_le (.inr hc0) (.inl (measure_ne_top _ _))]
              exact ih (S ω)
          _ = c ^ n * (P (S ω))⁻¹ * ((P B)⁻¹ * P B) := by
              rw [ENNReal.inv_mul_cancel hB hB', mul_one, div_eq_mul_inv]
          _ = _ := by ring
    set g : X → ℝ≥0∞ := fun ω ↦ P (S ω) * (P B)⁻¹
    have hg (ω : X) : g ω ≤ 1 := by
      calc g ω ≤ P B * (P B)⁻¹ := mul_le_mul' (hSB ω) le_rfl
        _ = 1 := ENNReal.mul_inv_cancel hB hB'
    have hAg : Measure.pi (fun _ : Fin (n + 1) ↦ μ) A = P B * ∫⁻ ω, g ω ∂μ := by
      rw [hA, ← lintegral_const_mul _ (.of_discrete)]
      refine lintegral_congr fun ω ↦ ?_
      simp only [g]
      rw [mul_left_comm, ENNReal.mul_inv_cancel hB hB', mul_one]
    have h4q : 4 * q ≠ 0 := by simp [hq0]
    have h4q' : 4 * q ≠ ∞ := ENNReal.mul_ne_top (by simp) hq'
    calc _ ≤ (∫⁻ ω, c ^ n * (P B)⁻¹ * min q (g ω)⁻¹ ∂μ) * (P B * ∫⁻ ω, g ω ∂μ) := by
          rw [hint, hAg]
          gcongr with ω
          exact hF ω
      _ = c ^ n * ((P B)⁻¹ * P B) * ((∫⁻ ω, min q (g ω)⁻¹ ∂μ) * ∫⁻ ω, g ω ∂μ) := by
          rw [lintegral_const_mul _ (.of_discrete)]
          ring
      _ ≤ c ^ n * c := by
          rw [ENNReal.inv_mul_cancel hB hB', mul_one]
          gcongr
          rw [ENNReal.le_div_iff_mul_le (.inl h4q) (.inl h4q'), mul_comm]
          exact four_mul_lintegral_min_inv_mul_le μ hq' hg
      _ = c ^ (n + 1) := (pow_succ _ _).symm

/-- For a probability measure on a countable space, a positive radius and [a set of tuples of
probability at least one half](hyp:hA), [the tuples whose distance to the set is at least the
radius times the length have probability at most twice a Gaussian term](goal). -/
lemma pi_measureReal_far_le {X : Type u} [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [DecidableEq X] (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ}
    {ε : ℝ} (hε : 0 < ε) (A : Set (Fin n → X))
    (hA : 1 / 2 ≤ (Measure.pi fun _ : Fin n ↦ μ).real A) :
    (Measure.pi fun _ : Fin n ↦ μ).real {x | ∀ y ∈ A, ε * n ≤ hammingDist x y} ≤
      2 * Real.exp (-ε ^ 2 * n) := by
  set P := Measure.pi fun _ : Fin n ↦ μ
  set F : Set (Fin n → X) := {x | ∀ y ∈ A, ε * n ≤ hammingDist x y}
  let q : ℝ≥0∞ := ENNReal.ofReal (Real.exp (2 * ε))
  have hq : 1 ≤ q := by
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_exp (by positivity)
  have hq' : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hlow (x : Fin n → X) (hx : x ∈ F) :
      ENNReal.ofReal (Real.exp (2 * ε * (ε * n))) ≤ hammingExp q A x := by
    refine le_iInf₂ fun y hy ↦ ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h1 : ε * n ≤ hammingDist x y := hx y hy
    calc 2 * ε * (ε * n) ≤ 2 * ε * hammingDist x y := by gcongr
      _ = _ := by
        rw [mul_comm]
        congr!
  have hmarkov : ENNReal.ofReal (Real.exp (2 * ε * (ε * n))) * P F ≤
      ∫⁻ x, hammingExp q A x ∂P := by
    refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (.of_discrete)
      (ENNReal.ofReal (Real.exp (2 * ε * (ε * n)))))
    gcongr
    exact hlow
  have hc : (1 + q) ^ 2 / (4 * q) ≤ ENNReal.ofReal (Real.exp (ε ^ 2)) := by
    refine ENNReal.div_le_of_le_mul ?_
    have h1 : (1 : ℝ≥0∞) + q = ENNReal.ofReal (1 + Real.exp (2 * ε)) := by
      rw [ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ENNReal.ofReal_one]
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
    rw [h1, h4, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := Real.cosh_le_exp_half_sq ε
    have h3 : (1 + Real.exp (2 * ε)) ^ 2 = 4 * Real.exp (2 * ε) * Real.cosh ε ^ 2 := by
      rw [Real.cosh_eq, Real.exp_neg, two_mul, Real.exp_add]
      have := (Real.exp_pos ε).ne'
      field_simp
      ring
    have h5 : Real.cosh ε ^ 2 ≤ Real.exp (ε ^ 2) := by
      calc _ ≤ Real.exp (ε ^ 2 / 2) ^ 2 := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h3, mul_comm (Real.exp (ε ^ 2))]
    gcongr
  have hmain := lintegral_hammingExp_mul_le μ hq hq' n A
  have hE : ENNReal.ofReal (Real.exp (2 * ε * (ε * n))) * P F * P A ≤
      ENNReal.ofReal (Real.exp (ε ^ 2) ^ n) := by
    refine (mul_le_mul' hmarkov le_rfl).trans (hmain.trans ?_)
    rw [ENNReal.ofReal_pow (Real.exp_pos _).le]
    gcongr
  have hR : Real.exp (2 * ε * (ε * n)) * P.real F * P.real A ≤ Real.exp (ε ^ 2) ^ n := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (by positivity)] at this
  rw [← Real.exp_nat_mul] at hR
  have hFn : 0 ≤ P.real F := measureReal_nonneg
  have h6 : Real.exp (2 * ε * (ε * n)) * P.real F * (1 / 2) ≤ Real.exp (n * ε ^ 2) :=
    (by gcongr : _ ≤ Real.exp (2 * ε * (ε * n)) * P.real F * P.real A).trans hR
  have h7 : Real.exp (-ε ^ 2 * n) = Real.exp (n * ε ^ 2) / Real.exp (2 * ε * (ε * n)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [h7, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- On a countable discrete space, [a probability measure on the Hamming power that satisfies the
product law](hyp:h) gives, for [a positive radius](hyp:hε) and [a set of probability at least one
half](hyp:hA), [the neighborhood of the set probability at least one minus twice a Gaussian
term](goal). -/
lemma one_sub_le_openNeighborhood {X : Type u} [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ+)
    (ν : @Measure (HammingPower X n) (borel (HammingPower X n)))
    (h : HammingProductLaw X μ n ν) {ε : ℝ} (hε : 0 < ε) (A : Set (HammingPower X n))
    (hA : 1 / 2 ≤ ν.real A) :
    1 - 2 * Real.exp (-ε ^ 2 * (n : ℕ)) ≤ ν.real (openNeighborhood A ε) := by
  classical
  have hmeas : borel (HammingPower X n) =
      (MeasurableSpace.pi : MeasurableSpace (Fin (n : ℕ) → X)) := by
    refine le_antisymm (fun S _ ↦ (Set.to_countable (α := Fin (n : ℕ) → X) S).measurableSet)
      fun S _ ↦ ?_
    have := hammingPower_borelSpace X n
    let : MeasurableSpace (HammingPower X n) := borel (HammingPower X n)
    have : Countable (HammingPower X n) := inferInstanceAs (Countable (Fin (n : ℕ) → X))
    exact (Set.to_countable (α := HammingPower X n) S).measurableSet
  have hν : ∀ (m : MeasurableSpace (Fin (n : ℕ) → X)) (_ : m = MeasurableSpace.pi)
      (ν' : @Measure (Fin (n : ℕ) → X) m),
      (∀ B : Fin (n : ℕ) → Set X, (∀ i, MeasurableSet (B i)) →
        ν' (Set.pi Set.univ B) = ∏ i, μ (B i)) →
      ∀ S : Set (Fin (n : ℕ) → X), ν' S = (Measure.pi fun _ : Fin (n : ℕ) ↦ μ) S := by
    rintro _ rfl ν' hν' S
    rw [Measure.pi_eq hν']
  have hS := hν _ hmeas ν h
  have hSr (S : Set (Fin (n : ℕ) → X)) :
      ν.real S = (Measure.pi fun _ : Fin (n : ℕ) ↦ μ).real S :=
    congrArg ENNReal.toReal (hS S)
  let N : Set (Fin (n : ℕ) → X) := openNeighborhood (X := HammingPower X n) A ε
  have hfar := pi_measureReal_far_le μ hε A (hA.trans (hSr A).le)
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hcompl : Nᶜ ⊆ {x : Fin (n : ℕ) → X | ∀ y ∈ A, ε * (n : ℕ) ≤ hammingDist x y} := by
    intro x hx y hy
    by_contra hlt
    refine hx ⟨y, hy, ?_⟩
    change (hammingDist x y : ℝ) / (n : ℕ) < ε
    rw [div_lt_iff₀ hn]
    convert lt_of_not_ge hlt
  have h1 : (Measure.pi fun _ : Fin (n : ℕ) ↦ μ).real Nᶜ =
      1 - (Measure.pi fun _ : Fin (n : ℕ) ↦ μ).real N :=
    probReal_compl_eq_one_sub (Set.to_countable N).measurableSet
  have h2 := (measureReal_mono (μ := Measure.pi fun _ : Fin (n : ℕ) ↦ μ) hcompl).trans hfar
  rw [h1] at h2
  change _ ≤ ν.real N
  rw [hSr]
  linarith

/-- [Product measures on Hamming powers concentrate at a Gaussian rate](goal). This is
Proposition 2.1.1 of Talagrand's paper, with its consequence for the concentration function. -/
theorem discreteProductConcentration_holds : DiscreteProductConcentration.{u} := by
  intro X _ _ _ μ _ ν _ hν
  constructor
  · intro n ε hε
    have := hammingPower_borelSpace X n
    let mb : MeasurableSpace (HammingPower X n) := borel (HammingPower X n)
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    change concentrationFunction (ν n) ε ≤ _
    rw [concentrationFunction, if_neg hε.ne', sub_le_comm]
    refine le_csInf ⟨_, Set.univ, .univ, by rw [probReal_univ]; norm_num, rfl⟩ ?_
    rintro t ⟨A, -, hA, rfl⟩
    exact one_sub_le_openNeighborhood μ n (ν n) (hν n) hε' A hA
  · intro ε hε A _ hA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ+ ↦ 1 - 2 * Real.exp (-ε ^ 2 * (n : ℕ))) (h := fun _ ↦ 1) ?_
      tendsto_const_nhds
      (fun n ↦ one_sub_le_openNeighborhood μ n (ν n) (hν n) hε (A n) (hA n))
      (fun n ↦ measureReal_le_one)
    have h1 : Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
    have h2 : Tendsto (fun n : ℕ+ ↦ -ε ^ 2 * ((n : ℕ) : ℝ)) atTop atBot :=
      h1.const_mul_atTop_of_neg (by nlinarith [sq_pos_of_pos hε])
    have h3 := (Real.tendsto_exp_atBot.comp h2).const_mul 2 |>.const_sub 1
    simpa using h3

end Papers.NiemiecUniversalGroups260925151v1
