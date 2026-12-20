module
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Logic.Function.Iterate

/-!
# Finite-order automorphisms preserve the actual Haar measure
Haar uniqueness gives a nonnegative scaling coefficient. Iterating the automorphism
forces its nth power to be one, so the coefficient is one when the period is positive.
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open MeasureTheory MeasureTheory.Measure Function
open scoped NNReal

/-- For a Haar measure μ and a continuous group automorphism T, if [n is positive](hyp:hn)
and [applying T n times gives the identity](hyp:hT), then [T preserves μ exactly](goal). -/
lemma finiteOrderAutomorphism_measurePreserving
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (T : G ≃ₜ* G)
    (n : ℕ) (hn : 0 < n) (hT : (T : G → G)^[n] = id) :
    MeasurePreserving T μ μ := by
  let c : ℝ≥0 := haarScalarFactor (μ.map T) μ
  have hc : μ.map T = c • μ := isMulLeftInvariant_eq_smul _ _
  have hTc : Continuous (T : G → G) := T.continuous
  have hp : ∀ j : ℕ, μ.map ((T : G → G)^[j]) = c^j • μ := by
    intro j
    induction j with
    | zero => simp
    | succ j hj =>
      have hTj : Measurable ((T : G → G)^[j]) := (hTc.iterate j).measurable
      rw [Function.iterate_succ', ← Measure.map_map hTc.measurable hTj,
        hj, Measure.map_smul, hc, smul_smul, pow_succ]
  have hcn : c^n = 1 := by
    have heq := hp n
    rw [hT, Measure.map_id] at heq
    have hfactor : haarScalarFactor (c^n • μ) μ = haarScalarFactor μ μ := by congr 1; exact heq.symm
    simpa only [haarScalarFactor_self, haarScalarFactor_smul, smul_eq_mul, mul_one] using hfactor
  have hc1 : c = 1 := by
    have hcn' : (c : ℝ)^n = 1^n := by rw [one_pow]; exact_mod_cast hcn
    have heq : (c : ℝ) = 1 :=
      (pow_left_inj₀ (NNReal.coe_nonneg c) (by norm_num) hn.ne').mp hcn'
    exact NNReal.coe_injective heq
  exact ⟨T.continuous.measurable, by simpa only [hc1, one_smul] using hc⟩

end Papers.PedersenFellMooreRanks



