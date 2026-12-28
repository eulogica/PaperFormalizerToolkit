module

public import Papers.LiminaryCharacterization20261113.Helpers.FibreEvaluations
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Two-by-two matrix functions on a compact space

The two-by-two complex matrices act on the two-dimensional Hilbert space, and the evaluations at
the points of a compact Hausdorff space are the irreducible representations of the algebra of
continuous functions from the space to the two-by-two matrices.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers Topology
open scoped CStarAlgebra ComplexOrder

/-- The [C*-algebra of two-by-two complex matrices](goal). -/
abbrev TwoMatrix : Type := CStarMatrix (Fin 2) (Fin 2) ℂ

/-- The [two-dimensional complex Hilbert space](goal). -/
abbrev TwoSpace : Type := EuclideanSpace ℂ (Fin 2)

/-- The [action of two-by-two matrices on the two-dimensional Hilbert space](goal) is an
isomorphism onto the algebra of all bounded operators. -/
noncomputable def twoMatrixAction : TwoMatrix ≃⋆ₐ[ℂ] (TwoSpace →L[ℂ] TwoSpace) :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm.trans Matrix.toEuclideanCLM

/-- [The action of a matrix on a vector is the usual product](goal). -/
lemma twoMatrixAction_apply (M : TwoMatrix) (v : TwoSpace) (i : Fin 2) :
    twoMatrixAction M v i = M i 0 * v 0 + M i 1 * v 1 := by
  change (Matrix.mulVec (CStarMatrix.ofMatrix.symm M) v.ofLp) i = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rfl

/-- In a finite-dimensional Hilbert space, [the dimension of the closed range of an operator is the
rank of the operator](goal). -/
lemma hilbertDimension_closedRange_eq_finrank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    hilbertDimension (LinearMap.range T.toLinearMap).topologicalClosure =
      Module.finrank ℂ (LinearMap.range T.toLinearMap) := by
  rw [(Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq, hilbertDimension,
    if_pos (inferInstance : FiniteDimensional ℂ (LinearMap.range T.toLinearMap))]

/-- The [diagonal matrix](goal) with entries [r](hyp:r) and [s](hyp:s). -/
def twoDiagonal (r s : ℂ) : TwoMatrix := CStarMatrix.ofMatrix !![r, 0; 0, s]

/-- [A diagonal matrix with nonzero entries](hyp:hr,hs) [acts with rank two](goal). -/
lemma finrank_twoDiagonal {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0) :
    Module.finrank ℂ (LinearMap.range (twoMatrixAction (twoDiagonal r s)).toLinearMap) = 2 := by
  have h1 : LinearMap.range (twoMatrixAction (twoDiagonal r s)).toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun v ↦ ⟨!₂[r⁻¹ * v 0, s⁻¹ * v 1], ?_⟩
    ext i
    change twoMatrixAction (twoDiagonal r s) _ i = v i
    rw [twoMatrixAction_apply]
    fin_cases i
    · simp [twoDiagonal, hr]
    · simp [twoDiagonal, hs]
  rw [h1, finrank_top]
  simp

/-- [A diagonal matrix whose first entry is nonzero](hyp:hr) and whose second entry is zero [acts
with rank one](goal). -/
lemma finrank_twoDiagonal_zero {r : ℂ} (hr : r ≠ 0) :
    Module.finrank ℂ (LinearMap.range (twoMatrixAction (twoDiagonal r 0)).toLinearMap) = 1 := by
  have h1 : LinearMap.range (twoMatrixAction (twoDiagonal r 0)).toLinearMap =
      Submodule.span ℂ {(!₂[1, 0] : TwoSpace)} := by
    ext v
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨r * u 0, ?_⟩
      ext i
      change _ = twoMatrixAction (twoDiagonal r 0) u i
      rw [twoMatrixAction_apply]
      fin_cases i <;> simp [twoDiagonal]
    · rintro ⟨c, rfl⟩
      refine ⟨!₂[r⁻¹ * c, 0], ?_⟩
      ext i
      change twoMatrixAction (twoDiagonal r 0) _ i = _
      rw [twoMatrixAction_apply]
      fin_cases i <;> simp [twoDiagonal, hr]
  rw [h1, finrank_span_singleton]
  intro h
  have := congrArg (fun v : TwoSpace ↦ v 0) h
  simp at this

section MatrixFunctions

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- For [a scalar function](hyp:f), the [scalar matrix function](goal) is its product with the
identity matrix. -/
noncomputable def scalarFunction : C(X, ℂ) →⋆ₐ[ℂ] C(X, TwoMatrix) :=
  ContinuousMap.compStarAlgHom X (StarAlgHom.ofId ℂ TwoMatrix)
    (by exact continuous_algebraMap ℂ TwoMatrix)

/-- [The value of a scalar matrix function is a multiple of the identity matrix](goal). -/
lemma scalarFunction_apply (f : C(X, ℂ)) (x : X) : scalarFunction f x = f x • (1 : TwoMatrix) :=
  Algebra.algebraMap_eq_smul_one (R := ℂ) (A := TwoMatrix) (f x)

/-- [Scalar matrix functions are central](goal). -/
lemma scalarFunction_commute (f : C(X, ℂ)) (F : C(X, TwoMatrix)) :
    Commute (scalarFunction f) F := by
  refine ContinuousMap.ext fun x ↦ ?_
  change scalarFunction f x * F x = F x * scalarFunction f x
  rw [scalarFunction_apply, smul_one_mul, mul_smul_one]

/-- If [a matrix function vanishes at a point](hyp:hF), then [its product with some scalar function
taking the value one at the point has norm less than a given](goal) [positive number](hyp:hε). -/
lemma exists_scalarFunction_mul_norm_lt [T2Space X] {F : C(X, TwoMatrix)} {x : X} (hF : F x = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ f : C(X, ℂ), f x = 1 ∧ ‖scalarFunction f * F‖ < ε := by
  have hU : IsOpen {y | ‖F y‖ < ε / 2} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    (isClosed_singleton (x := x)) (disjoint_singleton_right.mpr fun h ↦ h (by
      change ‖F x‖ < ε / 2
      rw [hF, norm_zero]
      exact half_pos hε))
  refine ⟨⟨fun z ↦ (f z : ℂ), by fun_prop⟩, ?_, ?_⟩
  · change ((f x : ℝ) : ℂ) = 1
    rw [hf1 rfl]
    exact Complex.ofReal_one
  · refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun y ↦ ?_)
      (half_lt_self hε)
    change ‖scalarFunction _ y * F y‖ ≤ ε / 2
    rw [scalarFunction_apply, smul_one_mul, norm_smul]
    change ‖((f y : ℝ) : ℂ)‖ * ‖F y‖ ≤ ε / 2
    by_cases hy : ‖F y‖ < ε / 2
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf y).1]
      calc f y * ‖F y‖ ≤ 1 * ‖F y‖ := by gcongr; exact (hf y).2
        _ ≤ ε / 2 := by rw [one_mul]; exact hy.le
    · have h0 : f y = 0 := hf0 hy
      rw [h0, Complex.ofReal_zero, norm_zero, zero_mul]
      exact (half_pos hε).le

/-- The [evaluation at a point](goal), acting on the two-dimensional Hilbert space. -/
noncomputable def matrixEvaluation (x : X) :
    C(X, TwoMatrix) →⋆ₙₐ[ℂ] (TwoSpace →L[ℂ] TwoSpace) where
  toFun F := twoMatrixAction (F x)
  map_zero' := map_zero twoMatrixAction
  map_add' F G := map_add twoMatrixAction (F x) (G x)
  map_mul' F G := map_mul twoMatrixAction (F x) (G x)
  map_smul' c F := map_smul twoMatrixAction c (F x)
  map_star' F := map_star twoMatrixAction (F x)

omit [CompactSpace X] in
/-- [Evaluation at a point maps onto all operators on the two-dimensional Hilbert space](goal). -/
lemma matrixEvaluation_surjective (x : X) : Function.Surjective (matrixEvaluation x) := fun T ↦
  ⟨ContinuousMap.const X (twoMatrixAction.symm T), twoMatrixAction.apply_symm_apply T⟩

/-- [The evaluations at the points are the fibre evaluations of the algebra of matrix
functions](goal). -/
noncomputable def matrixFibres [T2Space X] : FibreEvaluation X C(X, TwoMatrix) where
  central := scalarFunction
  commute := scalarFunction_commute
  fibre x := .ofSurjective (matrixEvaluation x) (matrixEvaluation_surjective x)
  finite _ := (inferInstance : FiniteDimensional ℂ TwoSpace)
  fibre_central x f := by
    change twoMatrixAction (scalarFunction f x) = _
    rw [scalarFunction_apply, map_smul, map_one]
    rfl
  small x F hF ε hε := by
    have h1 : F x = 0 := (map_eq_zero_iff twoMatrixAction twoMatrixAction.injective).mp hF
    exact exists_scalarFunction_mul_norm_lt h1 hε
  isOpen_ne_zero F := by
    have h1 : {x : X | twoMatrixAction (F x) ≠ 0} = {x | F x ≠ 0} := by
      ext x
      exact not_congr (map_eq_zero_iff twoMatrixAction twoMatrixAction.injective)
    change IsOpen {x : X | twoMatrixAction (F x) ≠ 0}
    rw [h1]
    exact isOpen_ne_fun (map_continuous F) continuous_const

/-- [The weight of a matrix function at a point is the rank of its value](goal). -/
lemma elementWeight_matrixFibres_point [T2Space X] (F : C(X, TwoMatrix)) (x : X) :
    elementWeight F (matrixFibres.point x) =
      Module.finrank ℂ (LinearMap.range (twoMatrixAction (F x)).toLinearMap) :=
  hilbertDimension_closedRange_eq_finrank (twoMatrixAction (F x))

/-- [The irreducible representation at each point has dimension two](goal). -/
lemma dimensionWeight_matrixFibres_point [T2Space X] (x : X) :
    dimensionWeight C(X, TwoMatrix) (matrixFibres.point x) = 2 := by
  change hilbertDimension TwoSpace = 2
  rw [hilbertDimension, if_pos (inferInstance : FiniteDimensional ℂ TwoSpace)]
  simp

/-- [The algebra of matrix functions on a second-countable compact Hausdorff space is
separable](goal). -/
lemma matrixFunctions_separability [T2Space X] [SecondCountableTopology X] :
    Separability C(X, TwoMatrix) := by
  have h1 : SecondCountableTopology TwoMatrix :=
    (inferInstance : SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (inferInstance : TopologicalSpace.SeparableSpace C(X, TwoMatrix))

end MatrixFunctions

end Papers.LiminaryCharacterization20261113
