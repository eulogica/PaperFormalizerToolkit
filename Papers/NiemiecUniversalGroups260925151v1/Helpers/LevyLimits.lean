module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.LevyPowers
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The Gaussian estimate and neighborhood limits in the Levy construction. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v

open Filter MeasureTheory
open scoped Topology NNReal

/-- For a probability measure and [a measurable set](hyp:hE) with
[probability at least one half](hyp:hhalf), at [a nonnegative radius ε](hyp:ε)
that [is positive](hyp:hε), [one minus the probability of the set's open ε-neighborhood
is at most the concentration function at ε](goal). -/
-- @node: neighborhood_deficit_le_concentrationFunction
lemma neighborhood_deficit_le_concentrationFunction
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (E : Set X) (hE : MeasurableSet E)
    (hhalf : (1 / 2 : ℝ) ≤ μ.real E) (ε : ℝ≥0) (hε : 0 < ε) :
    1 - μ.real (openNeighborhood E ε) ≤ concentrationFunction μ ε := by
  let S : Set ℝ := {t | ∃ A : Set X, MeasurableSet A ∧ (1 / 2 : ℝ) ≤ μ.real A ∧
    t = μ.real (openNeighborhood A ε)}
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro t ⟨A, _, _, rfl⟩
    exact measureReal_nonneg
  have hi : sInf S ≤ μ.real (openNeighborhood E ε) :=
    csInf_le hb ⟨E, hE, hhalf, rfl⟩
  rw [concentrationFunction, if_neg (ne_of_gt hε)]
  change 1 - μ.real (openNeighborhood E ε) ≤ 1 - sInf S
  exact sub_le_sub_left hi 1

/-- For metric spaces equipped with [a sequence of Borel probability measures](hyp:μ),
if [their concentration functions tend to zero at every positive radius](hyp:hc),
[they form a Lévy sequence: the probabilities of fixed-radius neighborhoods of any
sequence of measurable sets of probability at least one half tend to one](goal). -/
-- @node: levySequence_of_concentration_tendsto_zero
lemma levySequence_of_concentration_tendsto_zero
    (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)] (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    (hc : ∀ ε : ℝ≥0, 0 < ε →
      Tendsto (fun n ↦ concentrationFunction (μ n) ε) atTop (𝓝 0)) :
    LevySequence X μ := by
  refine ⟨?_⟩
  intro E hE hhalf ε hε
  let δ : ℝ≥0 := ⟨ε, hε.le⟩
  have hδ : 0 < δ := hε
  have hd : Tendsto (fun n ↦ 1 - (μ n).real (openNeighborhood (E n) ε))
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ sub_nonneg.mpr measureReal_le_one) ?_ (hc δ hδ)
    intro n
    exact neighborhood_deficit_le_concentrationFunction (μ n) (E n)
      (hE n) (hhalf n) δ hδ
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hd

/-- If [the real radius ε is positive](hyp:hε), [twice the exponential of minus ε squared
times n tends to zero as the natural number n tends to infinity](goal). -/
-- @node: tendsto_levy_gaussian
lemma tendsto_levy_gaussian (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ 2 * Real.exp (-ε ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ ε ^ 2 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sq_pos_of_pos hε)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  simpa only [neg_mul, Function.comp_def, mul_zero] using he.const_mul 2

/-- For metric spaces equipped with [Borel probability measures indexed by n](hyp:μ),
if [at every positive radius ε their concentration functions are bounded by twice the
exponential of minus ε squared times n](hyp:hb), [they form a Lévy sequence](goal). -/
-- @node: levySequence_of_gaussian_bound
lemma levySequence_of_gaussian_bound
    (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)] (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    (hb : ∀ ε : ℝ≥0, 0 < ε → ∀ n,
      concentrationFunction (μ n) ε ≤ 2 * Real.exp (-(ε : ℝ) ^ 2 * (n : ℝ))) :
    LevySequence X μ := by
  apply levySequence_of_concentration_tendsto_zero X μ
  intro ε hε
  exact squeeze_zero (fun n ↦ (concentrationFunction_range (μ n) ε).1)
    (hb ε hε) (tendsto_levy_gaussian ε hε)

/-- If [D is positive](hyp:hD), then for every natural number n,
[there is a positive integer m such that n is at most m divided by D squared](goal). -/
-- @node: exists_levy_power_dimension
lemma exists_levy_power_dimension (D : ℝ) (hD : 0 < D) (n : ℕ) :
    ∃ m : ℕ+, (n : ℝ) ≤ (m : ℕ) / D ^ 2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) * D ^ 2)
  refine ⟨⟨k + 1, Nat.succ_pos k⟩, ?_⟩
  apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
  exact hk.le.trans (by exact_mod_cast Nat.le_succ k)

/-- Assume [every family of Hamming product laws on a countable discrete probability space has
concentration at positive radius r in dimension k is at most twice the exponential of
minus r squared times k, and fixed-positive-radius neighborhoods of measurable sets of
probability at least one half have probabilities tending to one](hyp:hc), and let
[ν be probability measures on all positive finite Hamming powers](hyp:ν) that
[are product laws of the base probability measure](hyp:hlaw).
If a map from the m-coordinate power to a metric probability space
[is measurable](hyp:hf), [sends ν at dimension m to the target law](hyp:hmap), and
[increases normalized Hamming distances by at most a factor D](hyp:hdist), where
[D is positive](hyp:hD) and [n is at most m divided by D squared](hyp:hdim), then at
[a nonnegative radius ε](hyp:ε) that [is positive](hyp:hε),
[the target concentration function is at most twice the exponential of minus ε squared
times n](goal). -/
-- @node: hamming_pushforward_gaussian_bound
lemma hamming_pushforward_gaussian_bound
    (hc : DiscreteProductConcentration.{u})
    (X : Type u) [Countable X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : ∀ m : ℕ+, @Measure (HammingPower X m) (borel (HammingPower X m)))
    [∀ m, @IsProbabilityMeasure (HammingPower X m) (borel (HammingPower X m)) (ν m)]
    (hlaw : ∀ m, HammingProductLaw X μ m (ν m))
    {Y : Type v} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (η : Measure Y) [IsProbabilityMeasure η] (m : ℕ+) (n : ℕ)
    (f : HammingPower X m → Y)
    (hf : @Measurable (HammingPower X m) Y (borel (HammingPower X m)) _ f)
    (hmap : @Measure.map (HammingPower X m) Y (borel (HammingPower X m)) _ f (ν m) = η)
    (D : ℝ) (hD : 0 < D)
    (hdist : ∀ x y, dist (f x) (f y) ≤ D * normalizedHammingDist X m x y)
    (hdim : (n : ℝ) ≤ (m : ℕ) / D ^ 2) (ε : ℝ≥0) (hε : 0 < ε) :
    concentrationFunction η ε ≤ 2 * Real.exp (-(ε : ℝ) ^ 2 * (n : ℝ)) := by
  let : MeasurableSpace (HammingPower X m) := borel (HammingPower X m)
  let : BorelSpace (HammingPower X m) := ⟨rfl⟩
  let δ : ℝ≥0 := ⟨(ε : ℝ) / D, div_nonneg ε.coe_nonneg hD.le⟩
  have hδ : 0 < δ := div_pos (show (0 : ℝ) < ε from hε) hD
  have hprod := (hc X μ ν hlaw).1 m δ hδ
  have hcompare := concentrationFunction_le_of_pushforward_dist_le
    (ν m) η f hf hmap D hD hdist ε hε
  calc
    concentrationFunction η ε ≤ concentrationFunction (ν m) δ := hcompare
    _ ≤ 2 * Real.exp (-(δ : ℝ) ^ 2 * (m : ℕ)) := hprod
    _ ≤ 2 * Real.exp (-(ε : ℝ) ^ 2 * (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hm := mul_le_mul_of_nonneg_left hdim (sq_nonneg (ε : ℝ))
      have heq : -(δ : ℝ) ^ 2 * (m : ℕ) =
          -(ε : ℝ) ^ 2 * ((m : ℕ) / D ^ 2) := by
        change -((ε : ℝ) / D) ^ 2 * (m : ℕ) = _
        rw [div_pow]
        ring
      rw [heq]
      linarith

/-- Assume [every family of Hamming product laws on a countable discrete probability space has
concentration at positive radius r in dimension k is at most twice the exponential of
minus r squared times k, and fixed-positive-radius neighborhoods of measurable sets of
probability at least one half have probabilities tending to one](hyp:hc), with
[base probability measures indexed by n](hyp:μ) and
[probability measures on their finite Hamming powers](hyp:ν) that
[are the corresponding product laws](hyp:hlaw). For
[target probability measures indexed by n](hyp:η), suppose
[maps from the chosen Hamming powers to the target spaces](hyp:f)
[are measurable](hyp:hf), [send the product laws to the target laws](hyp:hmap), and
[increase normalized Hamming distances by at most factors D at each stage](hyp:hdist),
where [these factors are positive](hyp:hD) and
[each dimension divided by the square of its factor is at least n](hyp:hdim).
Then [the target spaces and measures form a Lévy sequence](goal). -/
-- @node: levySequence_of_hamming_realizations
lemma levySequence_of_hamming_realizations
    (hc : DiscreteProductConcentration.{u})
    (X : ℕ → Type u) [∀ n, Countable (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, DiscreteMeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : ∀ n, ∀ m : ℕ+, @Measure (HammingPower (X n) m) (borel (HammingPower (X n) m)))
    [∀ n m, @IsProbabilityMeasure (HammingPower (X n) m)
      (borel (HammingPower (X n) m)) (ν n m)]
    (hlaw : ∀ n m, HammingProductLaw (X n) (μ n) m (ν n m))
    (Y : ℕ → Type v) [∀ n, MetricSpace (Y n)] [∀ n, MeasurableSpace (Y n)]
    [∀ n, BorelSpace (Y n)] (η : ∀ n, Measure (Y n)) [∀ n, IsProbabilityMeasure (η n)]
    (m : ℕ → ℕ+) (D : ℕ → ℝ) (hD : ∀ n, 0 < D n)
    (f : ∀ n, HammingPower (X n) (m n) → Y n)
    (hf : ∀ n, @Measurable (HammingPower (X n) (m n)) (Y n)
      (borel (HammingPower (X n) (m n))) _ (f n))
    (hmap : ∀ n, @Measure.map (HammingPower (X n) (m n)) (Y n)
      (borel (HammingPower (X n) (m n))) _ (f n) (ν n (m n)) = η n)
    (hdist : ∀ n x y, dist (f n x) (f n y) ≤
      D n * normalizedHammingDist (X n) (m n) x y)
    (hdim : ∀ n : ℕ, (n : ℝ) ≤ (m n : ℕ) / D n ^ 2) : LevySequence Y η := by
  apply levySequence_of_gaussian_bound Y η
  intro ε hε n
  exact hamming_pushforward_gaussian_bound hc (X n) (μ n) (ν n) (hlaw n)
    (η n) (m n) n (f n) (hf n) (hmap n) (D n) (hD n) (hdist n) (hdim n) ε hε

end Papers.NiemiecUniversalGroups260925151v1
