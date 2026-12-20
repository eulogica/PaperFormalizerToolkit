module

public import Papers.LiminaryCharacterization20261113.Helpers.MatrixRepresentationDimensions
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-! # Irreducible representations on matrix corners

Compression to one diagonal matrix unit gives an irreducible representation of the
coefficient algebra. The matrix-unit decomposition then proves that amplifying a
preliminary unital algebra preserves preliminarity.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type} [CStarAlgebra A] {d : ℕ}

/-- For [a chosen diagonal index](hyp:o), the [corner embedding](goal) sends each
coefficient-algebra element to the matrix with that element in the chosen diagonal
entry and zero elsewhere, preserving addition, multiplication, complex scaling, and adjoints. -/
-- @node: amplificationCornerEmbedding
noncomputable def amplificationCornerEmbedding (o : Fin d) :
    A →⋆ₙₐ[ℂ] (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1 where
  toFun a := CStarMatrix.ofMatrix (Matrix.single o o a)
  map_zero' := by exact congrArg CStarMatrix.ofMatrix (Matrix.single_zero _ _)
  map_add' a b := by exact congrArg CStarMatrix.ofMatrix (Matrix.single_add _ _ _ _)
  map_mul' a b := by
    exact congrArg CStarMatrix.ofMatrix (Matrix.single_mul_single_same a o o o b).symm
  map_smul' c a := by
    change Matrix.single o o (c • a) = c • Matrix.single o o a
    ext i j
    simp [Matrix.single, smul_ite]
  map_star' a := by
    change Matrix.single o o (star a) = (Matrix.single o o a).conjTranspose
    ext i j
    simp [Matrix.single, Matrix.conjTranspose_apply, and_comm]
    split_ifs <;> simp

/-- [Embedding the identity of the coefficient algebra at a chosen diagonal index gives
the corresponding diagonal matrix unit](goal). -/
-- @node: amplificationCornerEmbedding_one
lemma amplificationCornerEmbedding_one (o : Fin d) :
    amplificationCornerEmbedding (A := A) o 1 = amplificationMatrixUnit o o := rfl

/-- [Multiplying a matrix on both sides by a chosen diagonal matrix unit equals the
corner embedding of its diagonal entry at that index](goal). -/
-- @node: amplificationCornerEmbedding_sandwich
lemma amplificationCornerEmbedding_sandwich (o : Fin d)
    (b : (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :
    amplificationMatrixUnit o o * b * amplificationMatrixUnit o o =
      amplificationCornerEmbedding o (b o o) := by
  let b' : Matrix (Fin d) (Fin d) A := CStarMatrix.ofMatrix.symm b
  change CStarMatrix.ofMatrix (Matrix.single o o (1 : A) * b' * Matrix.single o o 1) =
    CStarMatrix.ofMatrix (Matrix.single o o (b' o o))
  simpa only [one_mul, mul_one] using
    congrArg CStarMatrix.ofMatrix (Matrix.single_mul_mul_single o o o o (1 : A) b' (1 : A))

variable (π : HilbertRepresentation.{0, 0}
    (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) (o : Fin d)

/-- [In an irreducible Hilbert-space representation of the matrix algebra, the operator
representing a chosen diagonal matrix unit equals its own square](goal). -/
-- @node: amplificationCorner_idempotent
lemma amplificationCorner_idempotent :
    IsIdempotentElem (π.ρ (amplificationMatrixUnit o o)) := by
  change π.ρ (amplificationMatrixUnit o o) * π.ρ (amplificationMatrixUnit o o) = _
  rw [← map_mul, amplificationMatrixUnit_mul, if_pos rfl]

/-- For [an irreducible Hilbert-space representation of the matrix algebra](hyp:π) and
[a diagonal index](hyp:o), the [corner space](goal) is the range of the operator
representing that diagonal matrix unit. -/
-- @node: amplificationCornerSpace
noncomputable abbrev amplificationCornerSpace : Submodule ℂ π.H :=
  LinearMap.range (π.ρ (amplificationMatrixUnit o o)).toLinearMap

/-- [The range of the operator representing a chosen diagonal matrix unit is a closed
subset of the representation's Hilbert space](goal). -/
-- @node: amplificationCornerSpace_isClosed
lemma amplificationCornerSpace_isClosed :
    IsClosed (amplificationCornerSpace π o : Set π.H) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range (amplificationCorner_idempotent π o)

/-- For [an irreducible Hilbert-space representation of the matrix algebra](hyp:π) and
[a diagonal index](hyp:o), the [corner space is complete in its inherited metric](goal). -/
-- @node: amplificationCornerSpace_completeSpace
noncomputable instance amplificationCornerSpace_completeSpace :
    CompleteSpace (amplificationCornerSpace π o) :=
  (amplificationCornerSpace_isClosed π o).completeSpace_coe

/-- [The operator representing a chosen diagonal matrix unit fixes every vector in
its corner space](goal). -/
-- @node: amplificationCornerSpace_fixed
lemma amplificationCornerSpace_fixed (x : amplificationCornerSpace π o) :
    π.ρ (amplificationMatrixUnit o o) x.1 = x.1 := by
  obtain ⟨y, hy⟩ := x.2
  rw [← hy]
  change (π.ρ (amplificationMatrixUnit o o) * π.ρ (amplificationMatrixUnit o o)) y = _
  rw [(amplificationCorner_idempotent π o).eq]
  rfl

/-- [In an irreducible Hilbert-space representation of the matrix algebra, the corner
space at any diagonal index contains at least two distinct vectors](goal). -/
-- @node: amplificationCornerSpace_nontrivial
lemma amplificationCornerSpace_nontrivial : Nontrivial (amplificationCornerSpace π o) := by
  classical
  have : Nontrivial π.H := π.nontrivial
  by_contra hn
  have : Subsingleton (amplificationCornerSpace π o) :=
    not_nontrivial_iff_subsingleton.mp hn
  have : Subsingleton π.H :=
    (matrixUnits_toCorner_injective
      (fun i j ↦ (π.ρ (amplificationMatrixUnit i j)).toLinearMap)
      (representation_amplificationMatrixUnit_mul π)
      (representation_amplificationMatrixUnit_sum π) o).subsingleton
  exact not_subsingleton π.H this

/-- For [an irreducible Hilbert-space representation of the matrix algebra](hyp:π) and
[a diagonal index](hyp:o), the [corner action of the coefficient algebra](goal) sends an
element to the restriction of its represented corner embedding to the corner space,
preserving addition, multiplication, complex scaling, and adjoints. -/
-- @node: amplificationCornerAction
noncomputable def amplificationCornerAction :
    A →⋆ₙₐ[ℂ] (amplificationCornerSpace π o →L[ℂ] amplificationCornerSpace π o) where
  toFun a := (π.ρ (amplificationCornerEmbedding o a)).restrict (fun x _ ↦ by
    refine ⟨π.ρ (amplificationCornerEmbedding o a) x, ?_⟩
    change (π.ρ (amplificationMatrixUnit o o) *
      π.ρ (amplificationCornerEmbedding o a)) x = _
    rw [← map_mul, ← amplificationCornerEmbedding_one, ← map_mul, one_mul])
  map_zero' := by ext x; change π.ρ (amplificationCornerEmbedding o 0) x.1 = 0; simp
  map_add' a b := by ext x; change π.ρ (amplificationCornerEmbedding o (a + b)) x.1 = _; simp
  map_mul' a b := by
    ext x
    change π.ρ (amplificationCornerEmbedding o (a * b)) x.1 = _
    simp only [map_mul, mul_apply_eq_comp]
    rfl
  map_smul' c a := by ext x; change π.ρ (amplificationCornerEmbedding o (c • a)) x.1 = _; simp
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    change inner ℂ (π.ρ (amplificationCornerEmbedding o (star a)) x.1) y.1 =
      inner ℂ x.1 (π.ρ (amplificationCornerEmbedding o a) y.1)
    rw [map_star, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

/-- [The identity of the coefficient algebra acts as the identity operator on the
corner space](goal). -/
-- @node: amplificationCornerAction_one
lemma amplificationCornerAction_one : amplificationCornerAction π o 1 = 1 := by
  ext x
  exact amplificationCornerSpace_fixed π o x

/-- [Applying a represented matrix to a corner vector and then projecting back to the
corner equals applying the corner action of the matrix's corresponding diagonal entry
to that vector](goal). -/
-- @node: amplificationCornerAction_projected_orbit
lemma amplificationCornerAction_projected_orbit
    (b : (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1)
    (x : amplificationCornerSpace π o) :
    π.ρ (amplificationMatrixUnit o o) (π.ρ b x.1) =
      (amplificationCornerAction π o (b o o) x).1 := by
  change π.ρ (amplificationMatrixUnit o o) (π.ρ b x.1) =
    π.ρ (amplificationCornerEmbedding o (b o o)) x.1
  have heq := congrArg (fun c ↦ π.ρ c x.1) (amplificationCornerEmbedding_sandwich o b)
  simpa only [map_mul, mul_apply_eq_comp, amplificationCornerSpace_fixed] using heq

/-- If [a linear subspace of the corner space is closed](hyp:hV) and [is invariant under
the corner action of every coefficient-algebra element](hyp:hinv), then [it is either
the zero subspace or the entire corner space](goal). -/
-- @node: amplificationCornerAction_irreducible
lemma amplificationCornerAction_irreducible
    (V : Submodule ℂ (amplificationCornerSpace π o))
    (hV : IsClosed (V : Set (amplificationCornerSpace π o)))
    (hinv : ∀ a x, x ∈ V → amplificationCornerAction π o a x ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  classical
  by_cases hbot : V = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hx, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let R := amplificationCornerSpace π o
  let W := V.map R.subtype
  have hW : IsClosed (W : Set π.H) :=
    (R.isClosedEmbedding_subtype (amplificationCornerSpace_isClosed π o)).isClosedMap _ hV
  have hxne' : x.1 ≠ 0 := fun h ↦ hxne (Subtype.ext h)
  have hdense := π.toToolkitIrreducible.dense_orbit_span x.1 hxne'
  have hspan : Submodule.span ℂ (Set.range fun b ↦ π.ρ b x.1) ≤
      W.comap (π.ρ (amplificationMatrixUnit o o)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    change π.ρ (amplificationMatrixUnit o o) (π.ρ b x.1) ∈ W
    rw [amplificationCornerAction_projected_orbit]
    exact ⟨amplificationCornerAction π o (b o o) x, hinv _ _ hx, rfl⟩
  have hall (y : π.H) : π.ρ (amplificationMatrixUnit o o) y ∈ W := by
    apply Submodule.topologicalClosure_minimal _ hspan
      (hW.preimage (π.ρ (amplificationMatrixUnit o o)).continuous)
    exact hdense y
  apply top_unique
  intro y _
  have hy := hall y.1
  rw [amplificationCornerSpace_fixed] at hy
  obtain ⟨z, hz, heq⟩ := hy
  exact (Subtype.ext heq : z = y) ▸ hz

/-- For [an irreducible Hilbert-space representation of the matrix algebra](hyp:π) and
[a diagonal index](hyp:o), the [corner representation of the coefficient algebra](goal)
acts on the range of the represented diagonal matrix unit by the corner action; it is
nontrivial, nondegenerate, and irreducible. -/
-- @node: amplificationCornerRepresentation
noncomputable def amplificationCornerRepresentation : HilbertRepresentation A where
  H := amplificationCornerSpace π o
  ρ := amplificationCornerAction π o
  nontrivial := amplificationCornerSpace_nontrivial π o
  nondegenerate := by
    apply top_unique
    intro x _
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨(1, x), by simp only [amplificationCornerAction_one, one_apply_eq_self]⟩
  irreducible := amplificationCornerAction_irreducible π o

/-- [The Hilbert-space dimension of an irreducible representation of the matrix algebra
equals the matrix size times the dimension of its corner representation, allowing
infinite dimension](goal). -/
-- @node: amplificationCornerRepresentation_dimension
lemma amplificationCornerRepresentation_dimension :
    hilbertDimension π.H = (d : ℕ∞) * hilbertDimension
      (amplificationCornerRepresentation π o).H := by
  let e : (amplificationCornerRepresentation π o).H ≃ₗ[ℂ]
      amplificationCornerSpace π o :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [hilbertDimension_eq_of_equiv e]
  set_option pp.all true in
   simpa only [Fintype.card_fin] using
    matrixUnits_hilbertDimension (fun i j ↦ (π.ρ (amplificationMatrixUnit i j)).toLinearMap)
      (representation_amplificationMatrixUnit_mul π)
      (representation_amplificationMatrixUnit_sum π) o

/-- If [the coefficient algebra is type I and all its irreducible representations have
finite dimension](hyp:hA) and [the matrix size is positive](hyp:hd), then [the unital
matrix algebra over it is type I and all its irreducible representations have finite
dimension](goal). -/
-- @node: matrixUnital_isPreliminary
lemma matrixUnital_isPreliminary (hA : IsPreliminary A) (hd : 0 < d) :
    IsPreliminary
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1 := by
  have hf : FiniteWeight (dimensionWeight
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) := by
    intro t
    induction t using Quotient.inductionOn with
    | h π =>
      change hilbertDimension π.H ≠ ⊤
      rw [amplificationCornerRepresentation_dimension π ⟨0, hd⟩]
      exact WithTop.mul_ne_top (ENat.natCast_ne_top d)
        (hA.2 (Quotient.mk _ (amplificationCornerRepresentation π ⟨0, hd⟩)))
  exact ⟨isTypeI_of_finiteWeight hf, hf⟩

end Papers.LiminaryCharacterization20261113
