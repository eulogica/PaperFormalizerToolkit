module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite counting-measure Hilbert spaces and normalization

Functions on a finite measurable-singleton space identify isometrically with actual L2 for
counting measure. The inverse is evaluation of the Lp representative: counting measure makes
almost-everywhere equality pointwise equality. Scaling the measure by a positive finite c
scales inner products by c.toReal; scaling functions by its inverse square root gives an
explicit linear isometry. The normalized counting measure has total mass one.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open MeasureTheory Measure
open scoped InnerProductSpace ENNReal
variable {ι E : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [Fintype ι] [InnerProductSpace ℂ E] in
/-- [Every function on a finite measurable space with measurable singletons is square
integrable for counting measure](goal). -/
lemma finiteCountingMemL2 [Finite ι] (f : ι → E) : MemLp f 2 (count : Measure ι) :=
  ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable,
    eLpNorm_count_lt_top_of_lt (fun _ ↦ by simp)⟩

/-- For [the finite index space ι with measurable singletons](hyp:ι) and [the complex inner
product space E](hyp:E), [the linear equivalence from vectors with the sum-of-squares norm
to square-integrable functions for counting measure](goal) sends each vector to its function
class and recovers a vector by evaluating that class at each index. -/
noncomputable def finiteCountingToL2 :
    PiLp 2 (fun _ : ι ↦ E) ≃ₗ[ℂ] Lp E 2 (count : Measure ι) where
  toFun v := (finiteCountingMemL2 (WithLp.ofLp v)).toLp (WithLp.ofLp v)
  invFun f := WithLp.toLp 2 (fun i ↦ f i)
  left_inv v := by
    apply (WithLp.equiv 2 _).injective
    funext i
    exact ae_count_iff.mp (MemLp.coeFn_toLp (finiteCountingMemL2 (WithLp.ofLp v))) i
  right_inv f := by
    apply Lp.ext
    exact MemLp.coeFn_toLp (finiteCountingMemL2 (fun i ↦ f i))
  map_add' v w := rfl
  map_smul' c v := rfl

/-- [Converting a finite vector to a square-integrable function for counting measure preserves
its value at each index](goal). -/
lemma finiteCountingToL2_apply (v : PiLp 2 (fun _ : ι ↦ E)) (i : ι) :
    finiteCountingToL2 v i = v i :=
  ae_count_iff.mp (MemLp.coeFn_toLp (finiteCountingMemL2 (WithLp.ofLp v))) i

/-- [Converting two finite vectors to square-integrable functions for counting measure
preserves their complex inner product](goal). -/
lemma finiteCountingToL2_inner (v w : PiLp 2 (fun _ : ι ↦ E)) :
    inner ℂ (finiteCountingToL2 v) (finiteCountingToL2 w) = inner ℂ v w := by
  rw [L2.inner_def, integral_count, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [finiteCountingToL2_apply, finiteCountingToL2_apply]

/-- For [the finite index space ι with measurable singletons](hyp:ι) and [the complex inner
product space E](hyp:E), [the linear isometric equivalence between finite vectors and
square-integrable functions for counting measure](goal) identifies vectors with their
function classes. -/
noncomputable def finiteCountingL2Equiv :
    PiLp 2 (fun _ : ι ↦ E) ≃ₗᵢ[ℂ] Lp E 2 (count : Measure ι) :=
  (finiteCountingToL2 (ι := ι) (E := E)).isometryOfInner finiteCountingToL2_inner

omit [Fintype ι] in
/-- [Relabeling a countable measurable space with measurable singletons by any bijection
leaves counting measure unchanged](goal). -/
lemma finiteCountingMeasure_invariant [Countable ι] (e : ι ≃ ι) :
    (count : Measure ι).map e = count := by
  have hm : Measurable e := measurable_of_countable _
  apply Measure.ext
  intro s hs
  rw [map_apply hm hs, count_apply (hs.preimage hm), count_apply hs]
  exact congrArg ENat.toENNReal (Set.encard_preimage_of_bijective e.bijective s)

/-- For [the finite index space ι with measurable singletons](hyp:ι), [the complex inner
product space E](hyp:E), and [an extended nonnegative scaling factor c](hyp:c) that
[is nonzero](hyp:hc0) and [finite](hyp:hcTop), [the linear equivalence to square-integrable
functions for counting measure multiplied by c](goal) sends each vector to its unchanged
function class and recovers a vector by evaluation. -/
noncomputable def finiteCountingScaledToL2 (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcTop : c ≠ ⊤) :
    PiLp 2 (fun _ : ι ↦ E) ≃ₗ[ℂ] Lp E 2 (c • (count : Measure ι)) where
  toFun v := ((finiteCountingMemL2 (WithLp.ofLp v)).smul_measure hcTop).toLp (WithLp.ofLp v)
  invFun f := WithLp.toLp 2 (fun i ↦ f i)
  left_inv v := by
    apply (WithLp.equiv 2 _).injective
    funext i
    exact ae_count_iff.mp ((ae_ennreal_smul_measure_iff hc0).mp
      (MemLp.coeFn_toLp ((finiteCountingMemL2 (WithLp.ofLp v)).smul_measure hcTop))) i
  right_inv f := by
    apply Lp.ext
    exact MemLp.coeFn_toLp ((finiteCountingMemL2 (fun i ↦ f i)).smul_measure hcTop)
  map_add' v w := rfl
  map_smul' a v := rfl

/-- For [an extended nonnegative measure scaling factor c](hyp:c) that
[is nonzero](hyp:hc0) and [finite](hyp:hcTop),
[conversion to square-integrable functions for scaled counting measure preserves every
coordinate of a finite vector](goal). -/
lemma finiteCountingScaledToL2_apply (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcTop : c ≠ ⊤)
    (v : PiLp 2 (fun _ : ι ↦ E)) (i : ι) :
    finiteCountingScaledToL2 c hc0 hcTop v i = v i :=
  ae_count_iff.mp ((ae_ennreal_smul_measure_iff hc0).mp
    (MemLp.coeFn_toLp ((finiteCountingMemL2 (WithLp.ofLp v)).smul_measure hcTop))) i

/-- For [an extended nonnegative measure scaling factor c](hyp:c) that
[is nonzero](hyp:hc0) and [finite](hyp:hcTop),
[the inner product of two vectors after conversion to square-integrable functions for
scaled counting measure equals their original inner product multiplied by the real value
of c](goal). -/
lemma finiteCountingScaledToL2_inner (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcTop : c ≠ ⊤)
    (v w : PiLp 2 (fun _ : ι ↦ E)) :
    inner ℂ (finiteCountingScaledToL2 c hc0 hcTop v)
      (finiteCountingScaledToL2 c hc0 hcTop w) = c.toReal • inner ℂ v w := by
  rw [L2.inner_def, integral_smul_measure, integral_count, PiLp.inner_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [finiteCountingScaledToL2_apply, finiteCountingScaledToL2_apply]

-- keep: Preserve the verified public finiteCountingScaledCLE interface in FiniteCountingHilbert from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- For [the finite index space ι with measurable singletons](hyp:ι), [the finite-dimensional
complex inner product space E](hyp:E), and [an extended nonnegative factor c](hyp:c) that
[is nonzero](hyp:hc0) and [finite](hyp:hcTop), [the continuous linear equivalence to
square-integrable functions for counting measure multiplied by c](goal) identifies each
vector with its unchanged function class. -/
noncomputable def finiteCountingScaledCLE [FiniteDimensional ℂ E]
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcTop : c ≠ ⊤) :
    PiLp 2 (fun _ : ι ↦ E) ≃L[ℂ] Lp E 2 (c • (count : Measure ι)) :=
  (finiteCountingScaledToL2 c hc0 hcTop).toContinuousLinearEquiv

omit [Fintype ι] in
/-- For [an extended nonnegative scaling factor c](hyp:c), [relabeling a countable
measurable space with measurable singletons by a bijection leaves counting measure
multiplied by c unchanged](goal). -/
lemma finiteCountingScaledMeasure_invariant [Countable ι] (e : ι ≃ ι) (c : ℝ≥0∞) :
    (c • (count : Measure ι)).map e = c • count := by
  rw [Measure.map_smul, finiteCountingMeasure_invariant]

omit [MeasurableSingletonClass ι] in
/-- [On a nonempty finite measurable space, counting measure divided by the number of points
assigns mass one to the whole space](goal). -/
lemma finiteCountingNormalizedMeasure_univ [Nonempty ι] :
    ((Fintype.card ι : ℝ≥0∞)⁻¹ • (count : Measure ι)) Set.univ = 1 := by
  simp [ENNReal.inv_mul_cancel, Fintype.card_ne_zero]

/-- For [the finite index space ι with measurable singletons](hyp:ι), [the complex inner
product space E](hyp:E), and [an extended nonnegative factor c](hyp:c) that
[is nonzero](hyp:hc0) and [finite](hyp:hcTop), [the linear isometric equivalence to
square-integrable functions for counting measure multiplied by c](goal) uses [the reciprocal
square root of the real value of c](step:1) to [rescale vectors before identifying them with
function classes](step:2). -/
noncomputable def finiteCountingScaledL2Equiv (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcTop : c ≠ ⊤) :
    PiLp 2 (fun _ : ι ↦ E) ≃ₗᵢ[ℂ] Lp E 2 (c • (count : Measure ι)) := by
  let r : ℝ := (Real.sqrt c.toReal)⁻¹
  have hr : r ≠ 0 := inv_ne_zero ((Real.sqrt_pos.mpr (ENNReal.toReal_pos hc0 hcTop)).ne')
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  let e := (LinearEquiv.smulOfNeZero ℂ (PiLp 2 (fun _ : ι ↦ E)) (r : ℂ) hrc).trans
    (finiteCountingScaledToL2 c hc0 hcTop)
  apply e.isometryOfInner
  intro v w
  change inner ℂ (finiteCountingScaledToL2 c hc0 hcTop ((r : ℂ) • v))
    (finiteCountingScaledToL2 c hc0 hcTop ((r : ℂ) • w)) = inner ℂ v w
  rw [finiteCountingScaledToL2_inner]
  have hrr : c.toReal * (r*r) = 1 := by
    dsimp [r]
    rw [← mul_inv, ← pow_two, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact mul_inv_cancel₀ (ENNReal.toReal_pos hc0 hcTop).ne'
  have hrrc : (c.toReal : ℂ) * ((r : ℂ)*(r : ℂ)) = 1 := by exact_mod_cast hrr
  change (c.toReal : ℂ) * inner ℂ ((r : ℂ) • v) ((r : ℂ) • w) = _
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  calc
    _ = ((c.toReal : ℂ) * ((r : ℂ)*(r : ℂ))) * inner ℂ v w := by ring
    _ = inner ℂ v w := by rw [hrrc, one_mul]

/-- For [an extended nonnegative measure scaling factor c](hyp:c) that
[is nonzero](hyp:hc0) and [finite](hyp:hcTop),
[the isometric conversion to square-integrable functions for scaled counting measure
multiplies each vector coordinate by the reciprocal square root of the real value of c](goal). -/
lemma finiteCountingScaledL2Equiv_apply (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcTop : c ≠ ⊤)
    (v : PiLp 2 (fun _ : ι ↦ E)) (i : ι) :
    finiteCountingScaledL2Equiv c hc0 hcTop v i =
      (((Real.sqrt c.toReal)⁻¹ : ℝ) : ℂ) • v i :=
  finiteCountingScaledToL2_apply c hc0 hcTop _ i

end Papers.PedersenFellMooreRanks
