module

public import Toolkit.Foundations.Operator.WordToeplitzInduction
public import Toolkit.Foundations.Operator.ToeplitzDenseGenerators

/-!
# Letter generators of the word Toeplitz algebra

Each finite module column is a sum of one-entry columns. Right
covariance expresses the corresponding creation operators using the
unit letter creations and coefficients. Completion gives all creation
generators in the closed generated algebra.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open UniformSpace
open scoped BigOperators

universe u i w

variable {A : Type u} {I : Type i} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "E" => CStarStandardColumn I A
local notation "F" => CStarFiniteColumn I Aᵐᵒᵖ
local notation "L" => HilbertSumL2 I ℂ

theorem wordToeplitzColumn_right_unit (i : I) (a : A) :
    MulOpposite.op a • wordToeplitzColumn i (1 : A) = wordToeplitzColumn i a := by
  let f := WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ)
  have h :
      MulOpposite.op a • f.symm (Finsupp.single i (MulOpposite.op (1 : A))) =
        f.symm (Finsupp.single i (MulOpposite.op a)) := by
    apply f.injective
    change WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ)
        (MulOpposite.op a • (WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ)).symm
          (Finsupp.single i (MulOpposite.op (1 : A)))) =
      WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ)
        ((WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ)).symm (Finsupp.single i (MulOpposite.op a)))
    simp only [WithCStarModule.equiv_smul, Equiv.apply_symm_apply, Finsupp.smul_single,
      smul_eq_mul, MulOpposite.op_one, mul_one]
  simpa only [wordToeplitzColumn, ← Completion.coe_smul] using
    congrArg (fun x : F => (x : E)) h

theorem finiteColumn_coe_sum_wordToeplitzColumn (x : F) :
    let x₀ := WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ) x
    (x : E) = ∑ i ∈ x₀.support, wordToeplitzColumn i (x₀ i).unop := by
  let f := WithCStarModule.linearEquiv ℂ Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ)
  let x₀ := f x
  let T : (I →₀ Aᵐᵒᵖ) →ₗ[ℂ] E := Completion.toComplL.toLinearMap.comp f.symm.toLinearMap
  change (x : E) = ∑ i ∈ x₀.support, wordToeplitzColumn i (x₀ i).unop
  calc
    (x : E) = T x₀ := by
      change (x : E) = ((f.symm (f x) : F) : E)
      rw [f.symm_apply_apply]
    _ = T (∑ i ∈ x₀.support, Finsupp.single i (x₀ i)) :=
      congrArg T (Finsupp.sum_single x₀).symm
    _ = ∑ i ∈ x₀.support, wordToeplitzColumn i (x₀ i).unop := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [wordToeplitzColumn, MulOpposite.op_unop]
      rfl

def wordToeplitzLetterGenerators
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ) :
    Set (UniversalToeplitzAlgebra.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ)) :=
  Set.range (toeplitzCoefficientGenerator.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ)) ∪
    Set.range (fun i : I ↦ toeplitzCreationGenerator.{u, max u i, w}
      (wordToeplitzCorrespondence ρ hρ) (wordToeplitzColumn i (1 : A)))

private theorem dense_adjoin_unit_columns {D : Type*} [CStarAlgebra D]
    (coeff : A → D) (cre : E →L[ℂ] D)
    (hcov : ∀ (a : A) (x : E), cre x * coeff a = cre (MulOpposite.op a • x))
    (hdense : Dense (StarAlgebra.adjoin ℂ (Set.range coeff ∪ Set.range cre) : Set D)) :
    Dense (StarAlgebra.adjoin ℂ (Set.range coeff ∪
      Set.range (fun k : I ↦ cre (wordToeplitzColumn k (1 : A)))) : Set D) := by
  let S : Set D := Set.range coeff ∪ Set.range (fun k : I ↦ cre (wordToeplitzColumn k (1 : A)))
  let K := (StarAlgebra.adjoin ℂ S).topologicalClosure
  have hclosed : IsClosed (K : Set D) := StarSubalgebra.isClosed_topologicalClosure _
  have hcoeff (a : A) : coeff a ∈ K :=
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ S (Or.inl ⟨a, rfl⟩))
  have hunit (k : I) : cre (wordToeplitzColumn k (1 : A)) ∈ K :=
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ S (Or.inr ⟨k, rfl⟩))
  have hcolumn (k : I) (a : A) : cre (wordToeplitzColumn k a) ∈ K := by
    rw [← wordToeplitzColumn_right_unit k a, ← hcov]
    exact K.mul_mem (hunit k) (hcoeff a)
  have hcreate (x : E) : cre x ∈ K := by
    have hF : IsClosed {y : E | cre y ∈ K} := hclosed.preimage cre.continuous
    refine Completion.induction_on x hF ?_
    intro y
    change cre (y : E) ∈ K
    rw [finiteColumn_coe_sum_wordToeplitzColumn y, map_sum]
    exact K.sum_mem (fun k _ ↦ hcolumn k _)
  have hsub : (StarAlgebra.adjoin ℂ (Set.range coeff ∪ Set.range cre) : Set D) ⊆ K := by
    apply StarAlgebra.adjoin_le
    rintro _ (⟨a, rfl⟩ | ⟨x, rfl⟩)
    · exact hcoeff a
    · exact hcreate x
  intro b
  exact closure_minimal hsub hclosed (hdense b)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem dense_adjoin_wordToeplitzLetterGenerators
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ) :
    Dense (StarAlgebra.adjoin ℂ (wordToeplitzLetterGenerators.{u, i, w} ρ hρ) :
      Set (UniversalToeplitzAlgebra.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ))) := by
  let X := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, w} X
  let coeff : A → D := toeplitzCoefficientGenerator.{u, max u i, w} X
  let cre : E →L[ℂ] D := toeplitzCreation.{u, max u i, w} X
  have hcov (a : A) (x : E) : cre x * coeff a = cre (MulOpposite.op a • x) :=
    toeplitzCreationGenerator_coefficient.{u, max u i, w} X a x
  have hdense : Dense (StarAlgebra.adjoin ℂ (Set.range coeff ∪ Set.range cre) : Set D) :=
    dense_adjoin_toeplitzGenerators.{u, max u i, w} X
  exact dense_adjoin_unit_columns (D := D) coeff cre hcov hdense

#print axioms dense_adjoin_wordToeplitzLetterGenerators

end Toolkit.Foundations.Operator

