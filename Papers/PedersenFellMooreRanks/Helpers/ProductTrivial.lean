module
public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RingTheory.SimpleModule.Rank

/-!
# The one-dimensional trivial representation and scalar C*-character
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open scoped InnerProductSpace
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- The [trivial representation's Hilbert space](goal) is a one-dimensional complex
Euclidean space. -/
abbrev ProductTrivialHilbert := EuclideanSpace ℂ (ULift.{u} (Fin 1))

/-- For [a group](hyp:G), the [trivial unitary representation](goal) acts on the
one-dimensional complex Hilbert space by assigning the identity operator to every group element. -/
noncomputable def productTrivialRepresentation : GroupUnitaryRepresentation G where
  H := ProductTrivialHilbert.{u}
  op := fun _ ↦ 1
  map_one := rfl
  map_mul := by intro g h; simp
  isUnitary := by intro g; exact ⟨by simp, by simp⟩
  stronglyContinuous := by intro ξ; exact continuous_const

/-- [The Hilbert space used for the trivial representation has complex dimension one](goal). -/
lemma productTrivialHilbert_finrank : Module.finrank ℂ ProductTrivialHilbert.{u} = 1 := by
  simp [ProductTrivialHilbert, finrank_euclideanSpace]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- [The one-dimensional trivial representation is irreducible: its space is nonzero
and has no proper nonzero closed invariant linear subspace](goal). -/
lemma productTrivialRepresentation_irreducible :
    (productTrivialRepresentation G).IsIrreducible := by
  change Nontrivial ProductTrivialHilbert.{u} ∧
    ∀ V : Submodule ℂ ProductTrivialHilbert.{u}, IsClosed (V : Set ProductTrivialHilbert.{u}) →
      (∀ (_g : G) (x : ProductTrivialHilbert.{u}), x ∈ V → x ∈ V) → V = ⊥ ∨ V = ⊤
  let : IsSimpleModule ℂ ProductTrivialHilbert.{u} :=
    isSimpleModule_iff_finrank_eq_one.mpr productTrivialHilbert_finrank
  refine ⟨inferInstance, ?_⟩
  intro V hclosed hV
  exact eq_bot_or_eq_top V

/-- For [a group](hyp:G), the [trivial irreducible representation](goal) is the
one-dimensional identity action together with its irreducibility. -/
noncomputable def productTrivialIrreducible : GroupIrreducibleRepresentation G :=
  ⟨productTrivialRepresentation G, productTrivialRepresentation_irreducible G⟩

/-- The [canonical linear isometric identification of the trivial Hilbert space with the
complex numbers](goal) uses its single orthonormal coordinate. -/
noncomputable def productTrivialHilbertEquiv : ProductTrivialHilbert.{u} ≃ₗᵢ[ℂ] ℂ :=
  (OrthonormalBasis.singleton (ULift.{u} (Fin 1)) ℂ).repr.symm

/-- [A continuous complex-linear operator on the complex numbers sends any number to
that number multiplied by the operator's value at one](goal). -/
lemma complex_operator_eval_one (T : ℂ →L[ℂ] ℂ) (z : ℂ) : T z = z * T 1 := by
  calc
    T z = T (z • (1 : ℂ)) := by simp
    _ = z • T 1 := map_smul T z 1
    _ = z * T 1 := rfl

/-- The [scalar extraction map for continuous complex-linear operators on the complex
numbers](goal) evaluates each operator at one and preserves complex linear combinations,
products and adjoints. -/
noncomputable def complexOperatorScalar : (ℂ →L[ℂ] ℂ) →⋆ₙₐ[ℂ] ℂ where
  toFun T := T 1
  map_zero' := rfl
  map_add' := by intro S T; rfl
  map_mul' := by
    intro S T
    change S (T 1) = S 1 * T 1
    rw [complex_operator_eval_one, mul_comm]
  map_smul' := by intro c S; rfl
  map_star' := by
    intro T
    have h := ContinuousLinearMap.adjoint_inner_right T (1 : ℂ) (1 : ℂ)
    simpa [ContinuousLinearMap.star_eq_adjoint, RCLike.inner_apply] using h

/-- For [a group](hyp:G), the [trivial character of its full group C*-algebra](goal)
assigns to each algebra element the scalar by which its integrated trivial representation acts. -/
noncomputable def productTrivialCharacter : GroupAlgebra G →⋆ₙₐ[ℂ] ℂ :=
  complexOperatorScalar.comp
    (productTrivialHilbertEquiv.conjStarAlgEquiv.toNonUnitalStarAlgHom.comp
      (groupIntegratedRepresentation G (productTrivialRepresentation G)).ρ)

/-- [Every continuous complex-linear operator on the complex numbers is its extracted
scalar times the identity operator](goal). -/
lemma complexOperatorScalar_spec (T : ℂ →L[ℂ] ℂ) :
    T = complexOperatorScalar T • (1 : ℂ →L[ℂ] ℂ) := by
  apply ContinuousLinearMap.ext
  intro z
  change T z = T 1 * z
  rw [complex_operator_eval_one, mul_comm]

/-- [The integrated trivial representation sends every element of the full group
C*-algebra to its trivial-character value times the identity operator](goal). -/
lemma productTrivialCharacter_operator (a : GroupAlgebra G) :
    (show ProductTrivialHilbert.{u} →L[ℂ] ProductTrivialHilbert.{u} from
      (groupIntegratedRepresentation G (productTrivialRepresentation G)).ρ a) =
      productTrivialCharacter G a •
        (1 : ProductTrivialHilbert.{u} →L[ℂ] ProductTrivialHilbert.{u}) := by
  let U : (ProductTrivialHilbert.{u} →L[ℂ] ProductTrivialHilbert.{u}) ≃⋆ₐ[ℂ]
      (ℂ →L[ℂ] ℂ) := productTrivialHilbertEquiv.conjStarAlgEquiv
  have hU : U (productTrivialCharacter G a • (1 : ProductTrivialHilbert.{u} →L[ℂ]
      ProductTrivialHilbert.{u})) = productTrivialCharacter G a • (1 : ℂ →L[ℂ] ℂ) :=
    (map_smul U (productTrivialCharacter G a) 1).trans
      (congrArg (fun T : ℂ →L[ℂ] ℂ ↦ productTrivialCharacter G a • T) (map_one U))
  apply U.injective
  exact (complexOperatorScalar_spec _).trans hU.symm

end Papers.PedersenFellMooreRanks
