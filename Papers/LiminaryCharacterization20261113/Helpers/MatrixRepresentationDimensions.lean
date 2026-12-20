module

public import Papers.LiminaryCharacterization20261113.Helpers.UnitizationCharacter
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Dimension divisibility for representations of unital matrix amplifications

Matrix units identify a module with one copy of a fixed corner for each matrix index.
This gives the dimension obstruction used by the recursive realization components.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Helpers

section MatrixUnits

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module ℂ H]
    (E : ι → ι → Module.End ℂ H)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hsum : ∑ i, E i i = 1) (o : ι)

/-- For [a complex vector space H](hyp:H), [a finite index set](hyp:ι), and [a family E
of linear operators indexed by pairs of indices](hyp:E) such that [the product of E(i, j)
and E(k, l) is E(i, l) when j equals k, and zero otherwise](hyp:hmul), fix [an index
o](hyp:o). The [corner-coordinate linear map](goal) sends a vector x to the family
E(o, i)x, each member lying in the range of E(o, o). -/
-- @node: matrixUnits_toCorner
noncomputable def matrixUnits_toCorner : H →ₗ[ℂ] (ι → LinearMap.range (E o o)) where
  toFun x i := ⟨E o i x, ⟨E o i x, by
    change (E o o * E o i) x = E o i x
    rw [hmul, if_pos rfl]⟩⟩
  map_add' x y := by ext i; exact (E o i).map_add x y
  map_smul' c x := by ext i; exact (E o i).map_smul c x

include hsum in
/-- If the operators E satisfy the matrix-unit multiplication rule and
their diagonal sum is the identity, then [the map sending x to its family
of corner coordinates E(o, i)x is injective](goal). -/
-- @node: matrixUnits_toCorner_injective
lemma matrixUnits_toCorner_injective :
    Function.Injective (matrixUnits_toCorner E hmul o) := by
  apply (matrixUnits_toCorner E hmul o).ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hcoords (i : ι) : E o i x = 0 :=
    congrArg (fun f : ι → LinearMap.range (E o o) ↦ (f i).1) hx
  have hdiag (i : ι) : E i i x = 0 := by
    have hi : E i o * E o i = E i i := by rw [hmul, if_pos rfl]
    rw [← hi]
    change E i o (E o i x) = 0
    rw [hcoords, map_zero]
  have h := congrArg (fun T : Module.End ℂ H ↦ T x) hsum
  simpa only [LinearMap.sum_apply, hdiag, Finset.sum_const_zero,
    Module.End.one_apply] using h.symm

/-- If the operators E satisfy the matrix-unit multiplication rule, then
[every family of vectors in the range of E(o, o) is the family of corner coordinates
E(o, i)x of some vector x](goal). -/
-- @node: matrixUnits_toCorner_surjective
lemma matrixUnits_toCorner_surjective :
    Function.Surjective (matrixUnits_toCorner E hmul o) := by
  intro y
  refine ⟨∑ i, E i o (y i).1, ?_⟩
  ext j
  change E o j (∑ i, E i o (y i).1) = (y j).1
  rw [map_sum]
  have hterm (i : ι) : E o j (E i o (y i).1) = if j = i then (y i).1 else 0 := by
    change (E o j * E i o) (y i).1 = _
    rw [hmul]
    split_ifs with h
    · obtain ⟨x, hx⟩ := (y i).2
      rw [← hx]
      change (E o o * E o o) x = E o o x
      rw [hmul, if_pos rfl]
    · rfl
  simp only [hterm]
  simp

/-- For [a complex vector space H](hyp:H), [a finite index set](hyp:ι), and [a family E
of linear operators indexed by pairs of indices](hyp:E) such that [E(i, j)E(k, l) equals
E(i, l) when j equals k and zero otherwise](hyp:hmul) and [the diagonal operators sum
to the identity](hyp:hsum), fix [an index o](hyp:o). The [corner-coordinate linear
isomorphism](goal) identifies H with one copy of the range of E(o, o) for each index,
by sending x to the family E(o, i)x. -/
-- @node: matrixUnits_cornerEquiv
noncomputable def matrixUnits_cornerEquiv :
    H ≃ₗ[ℂ] (ι → LinearMap.range (E o o)) :=
  LinearEquiv.ofBijective (matrixUnits_toCorner E hmul o)
    ⟨matrixUnits_toCorner_injective E hmul hsum o,
      matrixUnits_toCorner_surjective E hmul o⟩

include hmul hsum in
/-- In a finite-dimensional complex vector space, if E satisfies the matrix-unit
multiplication rule and the diagonal operators sum to the identity,
then [the dimension of the space equals the number of indices times the dimension of
the range of E(o, o)](goal). -/
-- @node: matrixUnits_finrank
lemma matrixUnits_finrank [FiniteDimensional ℂ H] :
    Module.finrank ℂ H = Fintype.card ι * Module.finrank ℂ (LinearMap.range (E o o)) := by
  rw [(matrixUnits_cornerEquiv E hmul hsum o).finrank_eq, Module.finrank_pi_fintype]
  simp

end MatrixUnits

/-- If [the linear operators E on a complex inner product space satisfy the matrix-unit
multiplication rule](hyp:hmul) and [their diagonal sum is the identity](hyp:hsum), then
[the extended dimension of the space equals the number of indices times the extended
dimension of the range of E(o, o)](goal), where every infinite dimension is recorded
as infinity. -/
-- @node: matrixUnits_hilbertDimension
lemma matrixUnits_hilbertDimension {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : ι → ι → Module.End ℂ H)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hsum : ∑ i, E i i = 1) (o : ι) :
    hilbertDimension H = (Fintype.card ι : ℕ∞) *
      hilbertDimension (LinearMap.range (E o o)) := by
  classical
  by_cases hfin : FiniteDimensional ℂ H
  · have hcorner : FiniteDimensional ℂ (LinearMap.range (E o o)) := inferInstance
    simp only [hilbertDimension, if_pos hfin, if_pos hcorner]
    exact_mod_cast matrixUnits_finrank E hmul hsum o
  · have hcorner : ¬ FiniteDimensional ℂ (LinearMap.range (E o o)) := by
      intro hc
      have : FiniteDimensional ℂ (LinearMap.range (E o o)) := hc
      exact hfin (matrixUnits_cornerEquiv E hmul hsum o).symm.finiteDimensional
    have hcard : Fintype.card ι ≠ 0 := by
      have : Nonempty ι := ⟨o⟩
      exact ne_of_gt Fintype.card_pos
    simp [hilbertDimension, hfin, hcorner, hcard]

section Amplification

variable {A : Type} [CStarAlgebra A]

/-- For [a unital complex C*-algebra A](hyp:A), [a row index i](hyp:i), and [a column
index j](hyp:j) in a square matrix of size d, the [canonical matrix unit over A](goal)
has the identity of A in position (i, j) and zero in every other position. -/
-- @node: amplificationMatrixUnit
noncomputable def amplificationMatrixUnit {d : ℕ} (i j : Fin d) :
    (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1 :=
  CStarMatrix.ofMatrix (Matrix.single i j 1)

/-- [The product of the canonical matrix units over A in positions (i, j) and (k, l)
equals the unit in position (i, l) when j equals k, and equals zero otherwise](goal). -/
-- @node: amplificationMatrixUnit_mul
lemma amplificationMatrixUnit_mul {d : ℕ} (i j k l : Fin d) :
    amplificationMatrixUnit (A := A) i j * amplificationMatrixUnit k l =
      if j = k then amplificationMatrixUnit i l else 0 := by
  classical
  change CStarMatrix.ofMatrix (Matrix.single i j (1 : A) * Matrix.single k l 1) =
    if j = k then CStarMatrix.ofMatrix (Matrix.single i l (1 : A)) else 0
  by_cases h : j = k
  · subst k
    rw [if_pos rfl]
    exact congrArg CStarMatrix.ofMatrix (by
      simpa only [one_mul] using Matrix.single_mul_single_same (1 : A) i j l (1 : A))
  · rw [if_neg h]
    exact congrArg CStarMatrix.ofMatrix
      (Matrix.single_mul_single_of_ne (1 : A) i j k h (1 : A))

/-- [The sum of the d diagonal canonical matrix units over A is the identity of the
d-by-d matrix algebra over A](goal). -/
-- @node: amplificationMatrixUnit_sum
lemma amplificationMatrixUnit_sum (d : ℕ) :
    ∑ i : Fin d, amplificationMatrixUnit (A := A) i i = 1 := by
  exact Matrix.sum_single_one

/-- For a Hilbert-space representation of the matrix algebra over A, [the product of
the operators representing the units in positions (i, j) and (k, l) equals the operator
representing the unit in position (i, l) when j equals k, and equals zero otherwise](goal). -/
-- @node: representation_amplificationMatrixUnit_mul
lemma representation_amplificationMatrixUnit_mul {d : ℕ}
    (π : HilbertRepresentation
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1)
    (i j k l : Fin d) :
    (π.ρ (amplificationMatrixUnit i j)).toLinearMap *
        (π.ρ (amplificationMatrixUnit k l)).toLinearMap =
      if j = k then (π.ρ (amplificationMatrixUnit i l)).toLinearMap else 0 := by
  classical
  by_cases h : j = k
  · rw [if_pos h]
    ext x
    change (π.ρ (amplificationMatrixUnit i j) *
      π.ρ (amplificationMatrixUnit k l)) x = _
    rw [← map_mul, amplificationMatrixUnit_mul, if_pos h]
    rfl
  · rw [if_neg h]
    ext x
    change (π.ρ (amplificationMatrixUnit i j) *
      π.ρ (amplificationMatrixUnit k l)) x = _
    rw [← map_mul, amplificationMatrixUnit_mul, if_neg h, map_zero]
    rfl

/-- For a Hilbert-space representation of the d-by-d matrix algebra over A, [the sum
of the operators representing its diagonal matrix units is the identity operator](goal). -/
-- @node: representation_amplificationMatrixUnit_sum
lemma representation_amplificationMatrixUnit_sum {d : ℕ}
    (π : HilbertRepresentation
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :
    ∑ i : Fin d, (π.ρ (amplificationMatrixUnit i i)).toLinearMap = 1 := by
  ext x
  simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe, Module.End.one_apply]
  change (∑ i : Fin d, π.ρ (amplificationMatrixUnit i i) x) = x
  rw [← sum_apply, ← map_sum, amplificationMatrixUnit_sum, representation_map_one]
  rfl

/-- If [the matrix size d is positive](hyp:hd), then for any Hilbert-space representation
of the d-by-d matrix algebra over A, [the extended dimension of the representation space
equals d times the extended dimension of the range of its first diagonal matrix unit](goal),
with infinite dimensions recorded as infinity. -/
-- @node: matrixUnital_representation_hilbertDimension
lemma matrixUnital_representation_hilbertDimension {d : ℕ} (hd : 0 < d)
    (π : HilbertRepresentation
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :
    hilbertDimension π.H = (d : ℕ∞) * hilbertDimension
      (LinearMap.range (π.ρ (amplificationMatrixUnit ⟨0, hd⟩ ⟨0, hd⟩)).toLinearMap) := by
  simpa only [Fintype.card_fin] using
    matrixUnits_hilbertDimension (fun i j ↦ (π.ρ (amplificationMatrixUnit i j)).toLinearMap)
      (representation_amplificationMatrixUnit_mul π)
      (representation_amplificationMatrixUnit_sum π) ⟨0, hd⟩

/-- If [the matrix size d is positive](hyp:hd), then [every finite-dimensional
Hilbert-space representation of the d-by-d matrix algebra over A has complex dimension
divisible by d](goal). -/
-- @node: matrixUnital_representation_finrank_dvd
lemma matrixUnital_representation_finrank_dvd {d : ℕ} (hd : 0 < d)
    (π : HilbertRepresentation
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1)
    [FiniteDimensional ℂ π.H] : d ∣ Module.finrank ℂ π.H := by
  let E : Fin d → Fin d → Module.End ℂ π.H :=
    fun i j ↦ (π.ρ (amplificationMatrixUnit i j)).toLinearMap
  have hsum : ∑ i, E i i = 1 := representation_amplificationMatrixUnit_sum π
  have hdim := matrixUnits_finrank E
    (representation_amplificationMatrixUnit_mul π) hsum ⟨0, hd⟩
  rw [Fintype.card_fin] at hdim
  exact ⟨_, hdim⟩

/-- If [the matrix size d is at least two](hyp:hd), then [the dimension assigned to any
irreducible representation class of the d-by-d matrix algebra over A is not one](goal). -/
-- @node: matrixUnital_dimensionWeight_ne_one
lemma matrixUnital_dimensionWeight_ne_one {d : ℕ} (hd : 2 ≤ d)
    (t : Spectrum (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :
    dimensionWeight _ t ≠ 1 := by
  classical
  induction t using Quotient.inductionOn with
  | h π =>
    intro hdim
    change hilbertDimension π.H = 1 at hdim
    have hfin : FiniteDimensional ℂ π.H := by
      by_contra h
      simp [hilbertDimension, h] at hdim
    have hrank : Module.finrank ℂ π.H = 1 := by
      simpa [hilbertDimension, hfin] using hdim
    have hdiv := matrixUnital_representation_finrank_dvd (by omega : 0 < d) π
    rw [hrank, Nat.dvd_one] at hdiv
    omega

end Amplification

end Papers.LiminaryCharacterization20261113

