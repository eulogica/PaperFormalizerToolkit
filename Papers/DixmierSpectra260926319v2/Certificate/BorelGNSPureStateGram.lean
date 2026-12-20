module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSGramRows
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateGNSUnitization
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The scalar Gram formulas for actual GNS vectors

Weak-star evaluation gives the input Gram entries and the entries with a
represented algebra element inserted. The scalar recursion on these
matrices computes inner products of the actual normalized GNS residuals
in the varying representation spaces.
-/

@[expose] public section

open InnerProductSpace

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- The entries of the Gram matrix of the enumerated algebra vectors. -/
noncomputable def pureStateGNSGram (a : ℕ → A) (f : Pure) (i j : ℕ) : ℂ :=
  f.val (star (a i) * a j)

/-- The Gram matrix with one represented operator inserted. -/
noncomputable def pureStateGNSTranslatedGram (a : ℕ → A) (b : A) (f : Pure) (i j : ℕ) : ℂ :=
  f.val (star (a i) * b * a j)

/-- The algebra orbit of the cyclic vector, indexed by the enumeration. -/
noncomputable def pureStateGNSOrbitVector {f : Pure} (d : PureStateGNSData f) (a : ℕ → A) (i : ℕ) :
    d.rep.val.H :=
  d.rep.val.hom (a i) d.vector

/-- The Gram entries are continuous weak-star coordinates. -/
theorem continuous_pureStateGNSGram (a : ℕ → A) (i j : ℕ) :
    Continuous (fun f : Pure => pureStateGNSGram a f i j) :=
  (WeakDual.eval_continuous (star (a i) * a j)).comp continuous_subtype_val

/-- The entries for the inserted operator are continuous weak-star coordinates. -/
theorem continuous_pureStateGNSTranslatedGram (a : ℕ → A) (b : A) (i j : ℕ) :
    Continuous (fun f : Pure => pureStateGNSTranslatedGram a b f i j) :=
  (WeakDual.eval_continuous (star (a i) * b * a j)).comp continuous_subtype_val

/-- The matrix defined by weak-star evaluation is the actual GNS Gram matrix. -/
theorem pureStateGNSGram_eq_inner {f : Pure} (d : PureStateGNSData f) (a : ℕ → A) (i j : ℕ) :
    pureStateGNSGram a f i j =
      inner ℂ (pureStateGNSOrbitVector d a i) (pureStateGNSOrbitVector d a j) := by
  unfold pureStateGNSGram pureStateGNSOrbitVector
  rw [← d.eval, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- The translated Gram entry is the inner product after applying the
represented operator on the right. -/
theorem pureStateGNSTranslatedGram_eq_inner {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) (b : A) (i j : ℕ) :
    pureStateGNSTranslatedGram a b f i j =
      inner ℂ (pureStateGNSOrbitVector d a i)
        (d.rep.val.hom b (pureStateGNSOrbitVector d a j)) := by
  unfold pureStateGNSTranslatedGram pureStateGNSOrbitVector
  rw [← d.eval, map_mul, map_mul, map_star, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- The zero tests for the GNS residuals are read off from the weak-star coordinates. -/
theorem pureStateGNSGram_residual_ne_zero_iff {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) (n : ℕ) :
    gramSchmidtRowNormSq (pureStateGNSGram a f) n ≠ 0 ↔
      gramSchmidt ℂ (pureStateGNSOrbitVector d a) n ≠ 0 := by
  rw [gramSchmidtRowNormSq_eq_norm_sq (pureStateGNSOrbitVector d a)
    (pureStateGNSGram_eq_inner d a)]
  constructor
  · intro h hZero
    simp [hZero] at h
  · intro h
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

/-- A translated matrix coefficient in the normalized residuals at fixed raw indices. -/
noncomputable def pureStateGNSResidualMatrixEntry (a : ℕ → A) (b : A) (f : Pure)
    (m n : ℕ) : ℂ :=
  gramRowPair (pureStateGNSTranslatedGram a b f) (m + 1) (n + 1)
    (gramSchmidtNormalizedRow (pureStateGNSGram a f) m)
    (gramSchmidtNormalizedRow (pureStateGNSGram a f) n)

/-- Each residual matrix coefficient is Borel for the weak-star Borel space. -/
theorem measurable_pureStateGNSResidualMatrixEntry [MeasurableSpace Pure] [BorelSpace Pure]
    (a : ℕ → A) (b : A) (m n : ℕ) :
    Measurable (fun f : Pure => pureStateGNSResidualMatrixEntry a b f m n) :=
  measurable_gramRowPair (fun i j => (continuous_pureStateGNSTranslatedGram a b i j).measurable)
    (measurable_gramSchmidtNormalizedRow
      (fun i j => (continuous_pureStateGNSGram a i j).measurable) m)
    (measurable_gramSchmidtNormalizedRow
      (fun i j => (continuous_pureStateGNSGram a i j).measurable) n) _ _

/-- The coefficient formula agrees with the matrix coefficient of the
actual GNS operator in the normalized residuals. -/
theorem pureStateGNSResidualMatrixEntry_eq_inner {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) (b : A) (m n : ℕ) :
    pureStateGNSResidualMatrixEntry a b f m n =
      inner ℂ (gramSchmidtNormed ℂ (pureStateGNSOrbitVector d a) m)
        (d.rep.val.hom b (gramSchmidtNormed ℂ (pureStateGNSOrbitVector d a) n)) := by
  let v := pureStateGNSOrbitVector d a
  let T := d.rep.val.hom b
  have hAction (r : ℕ → ℂ) :
      gramRowEval (fun j => T (v j)) (n + 1) r = T (gramRowEval v (n + 1) r) := by
    simp only [gramRowEval_apply, map_sum, map_smul]
  unfold pureStateGNSResidualMatrixEntry
  rw [gramRowPair_eq_inner v (fun j => T (v j)) (pureStateGNSTranslatedGram_eq_inner d a b),
    hAction, gramRowEval_gramSchmidtNormalizedRow v (pureStateGNSGram_eq_inner d a),
    gramRowEval_gramSchmidtNormalizedRow v (pureStateGNSGram_eq_inner d a)]

end Papers.DixmierSpectra260926319v2.Certificate
