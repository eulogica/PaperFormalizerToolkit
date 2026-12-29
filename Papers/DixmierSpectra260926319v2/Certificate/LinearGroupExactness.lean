module

public import Papers.DixmierSpectra260926319v2.Certificate.KernelExactness
public import Papers.DixmierSpectra260926319v2.Certificate.RegularUnitalCrossedClosure
public import Papers.DixmierSpectra260926319v2.Certificate.SpatialTensorEquivalence
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCongruence
public import Toolkit.Foundations.Operator.LinearGroupKernels

/-!
# Exactness of the groups SL(n, ℤ)

By a theorem of Guentner, Higson and Weinberger, the countable linear groups are exact. This is
proved here for the groups SL(n, ℤ): they have finite kernels of positive type, so that their
reduced crossed products preserve exact sequences. The reduced group algebra is the crossed product
of the complex numbers, hence it is exact. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra

universe u v w

section GroupAlgebra

variable (Γ : Type u) [Group Γ]

/-- The complex numbers with the trivial action, represented by multiplication. -/
def scalarRegularSystem : FaithfulRegularSystem.{u, 0, 0} Γ ℂ where
  H := ℂ
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance
  action := 1
  representation := (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).toNonUnitalStarAlgHom
  faithful := (algebraMap ℂ (ℂ →L[ℂ] ℂ)).injective

variable [DecidableEq Γ]

/-- The reduced group algebra is the regular operator closure of the complex numbers. -/
theorem reducedRegularGroupSubalgebra_eq :
    (reducedRegularGroupSubalgebra Γ).toNonUnitalStarSubalgebra =
      regularHilbertOperatorClosure (scalarRegularSystem Γ).action
        (scalarRegularSystem Γ).representation := by
  rw [← regularUnitalCrossedSubalgebra_toNonUnital_eq (scalarRegularSystem Γ).action
    (scalarRegularSystem Γ).representation (fun _ ↦ rfl)
    (map_one (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)))]
  refine congrArg StarSubalgebra.toNonUnitalStarSubalgebra
    (congrArg StarSubalgebra.topologicalClosure (le_antisymm ?_ ?_))
  · refine StarAlgebra.adjoin_le (S := StarAlgebra.adjoin ℂ _) ?_
    rintro _ ⟨g, rfl⟩
    exact StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨g, rfl⟩)
  · refine StarAlgebra.adjoin_le
      (S := StarAlgebra.adjoin ℂ (Set.range (reducedRegularGroupOperator Γ))) ?_
    rintro _ (⟨a, rfl⟩ | ⟨g, rfl⟩)
    · exact algebraMap_mem (StarAlgebra.adjoin ℂ (Set.range (reducedRegularGroupOperator Γ))) a
    · exact StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩

/-- The reduced group algebra is the reduced crossed product of the complex numbers. -/
def reducedRegularGroupAlgebraEquiv :
    (scalarRegularSystem Γ).Algebra ≃⋆ₐ[ℂ] ReducedRegularGroupAlgebra Γ := by
  have h (T : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ) :
      T ∈ reducedRegularGroupSubalgebra Γ ↔ T ∈ regularHilbertOperatorClosure
        (scalarRegularSystem Γ).action (scalarRegularSystem Γ).representation := by
    rw [← reducedRegularGroupSubalgebra_eq]
    rfl
  exact
    { toFun := fun T ↦ ⟨T.val, (h T.val).mpr T.property⟩
      invFun := fun T ↦ ⟨T.val, (h T.val).mp T.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl
      map_star' := fun _ ↦ Subtype.ext rfl }

/-- **The converse of the theorem of Kirchberg and Wassermann**: if the reduced crossed products by
a discrete group preserve exact sequences, then its reduced group algebra is exact. -/
theorem reducedRegularGroupAlgebra_exact (hΓ : RegularDiscreteGroupExact.{u, v, v} Γ) :
    CStarExact.{u, v} (ReducedRegularGroupAlgebra Γ) :=
  ((scalarRegularSystem Γ).cstarExact_algebra hΓ (murphy1990_theorem_6_5_2_exact_of_nuclear
    (murphy1990_theorem_6_4_15_commutative_nuclear ℂ))).of_starAlgEquiv
      (reducedRegularGroupAlgebraEquiv Γ)

end GroupAlgebra

/-- The reduced crossed products by SL(n, ℤ) preserve short exact sequences. -/
theorem specialLinearGroup_int_regularExact (n : ℕ)
    [DecidableEq (Matrix.SpecialLinearGroup (Fin n) ℤ)] :
    RegularDiscreteGroupExact.{0, v, w} (Matrix.SpecialLinearGroup (Fin n) ℤ) :=
  regularDiscreteGroupExact_of_hasFiniteKernels hasFiniteKernels_specialLinearGroup_int

/-- Guentner, Higson, and Weinberger, *The Novikov conjecture for linear groups*, Theorem 6 and the
following remark, for the groups SL(n, ℤ). The proof constructs the kernels of positive type on the
upper triangular real matrices by extensions of abelian groups, and passes to all matrices by the
Gram–Schmidt process. -/
theorem guentnerHigsonWeinberger2005_theorem_6_specialLinearGroup_int (n : ℕ) :
    CStarExact.{0, v} (ReducedRegularGroupAlgebra (Matrix.SpecialLinearGroup (Fin n) ℤ)) := by
  classical
  exact reducedRegularGroupAlgebra_exact _ (specialLinearGroup_int_regularExact n)

theorem sl3Integer_reducedGroupAlgebra_exact :
    CStarExact.{0, 0} (ReducedRegularGroupAlgebra SL3Integer) :=
  guentnerHigsonWeinberger2005_theorem_6_specialLinearGroup_int 3

theorem sl3Integer_regularExact [DecidableEq SL3Integer] :
    RegularDiscreteGroupExact.{0, 0, 0} SL3Integer :=
  regularDiscreteGroupExact_of_hasFiniteKernels hasFiniteKernels_specialLinearGroup_int

#print axioms sl3Integer_reducedGroupAlgebra_exact
#print axioms sl3Integer_regularExact

end Papers.DixmierSpectra260926319v2.Certificate
