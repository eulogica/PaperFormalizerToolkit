module

public import Toolkit.Foundations.Operator.CStarStandardColumn
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Extension by zero on Hilbert C*-module columns

An index injection carries a column isometrically into the larger
standard module. For the word index this gives the basis-letter
creation map on the Hilbert C*-module Fock space.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open UniformSpace

variable {I J A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def finiteColumnExtend (e : I ↪ J) : CStarFiniteColumn I A → CStarFiniteColumn J A :=
  fun x => (WithCStarModule.equiv A (J →₀ A)).symm
    (Finsupp.embDomain e (WithCStarModule.equiv A (I →₀ A) x))

theorem finiteColumnInner_extend (e : I ↪ J) (x y : CStarFiniteColumn I A) :
    finiteColumnInner (finiteColumnExtend e x) (finiteColumnExtend e y) =
      finiteColumnInner x y := by
  let x₀ := WithCStarModule.equiv A (I →₀ A) x
  let y₀ := WithCStarModule.equiv A (I →₀ A) y
  change (Finsupp.embDomain e y₀).sum
      (fun j v => v * star (Finsupp.embDomain e x₀ j)) =
    y₀.sum (fun i v => v * star (x₀ i))
  rw [Finsupp.sum_embDomain]
  simp only [Finsupp.embDomain_apply_self]

def finiteColumnExtendLinearIsometry (e : I ↪ J) :
    CStarFiniteColumn I A →ₗᵢ[ℂ] CStarFiniteColumn J A where
  toFun := finiteColumnExtend e
  map_add' x y := by
    apply (WithCStarModule.equiv A (J →₀ A)).injective
    apply Finsupp.ext
    intro j
    let x₀ := WithCStarModule.equiv A (I →₀ A) x
    let y₀ := WithCStarModule.equiv A (I →₀ A) y
    change Finsupp.embDomain e (x₀ + y₀) j =
      Finsupp.embDomain e x₀ j + Finsupp.embDomain e y₀ j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp only [Finsupp.embDomain_apply_self, Finsupp.add_apply]
    · simp only [Finsupp.embDomain_of_notMem_range _ _ _ hj, add_zero]
  map_smul' c x := by
    apply (WithCStarModule.equiv A (J →₀ A)).injective
    apply Finsupp.ext
    intro j
    let x₀ := WithCStarModule.equiv A (I →₀ A) x
    change Finsupp.embDomain e (c • x₀) j = c • Finsupp.embDomain e x₀ j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp only [Finsupp.embDomain_apply_self, Finsupp.smul_apply]
    · simp only [Finsupp.embDomain_of_notMem_range _ _ _ hj, smul_zero]
  norm_map' x := by
    change Real.sqrt ‖finiteColumnInner (finiteColumnExtend e x) (finiteColumnExtend e x)‖ =
      Real.sqrt ‖finiteColumnInner x x‖
    rw [finiteColumnInner_extend]

/-- Extend standard right-module columns along an index injection. -/
def standardColumnExtend (e : I ↪ J) :
    CStarStandardColumn I A →ₗᵢ[ℂ] CStarStandardColumn J A where
  toLinearMap := (finiteColumnExtendLinearIsometry (A := Aᵐᵒᵖ) e).toContinuousLinearMap.completion.toLinearMap
  norm_map' x := by
    let L := (finiteColumnExtendLinearIsometry (A := Aᵐᵒᵖ) e).toContinuousLinearMap
    change ‖L.completion x‖ = ‖x‖
    refine Completion.induction_on x (isClosed_eq L.completion.continuous.norm continuous_norm) ?_
    intro v
    simp only [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe]
    exact (finiteColumnExtendLinearIsometry (A := Aᵐᵒᵖ) e).norm_map v

@[simp]
theorem standardColumnExtend_coe (e : I ↪ J) (x : CStarFiniteColumn I Aᵐᵒᵖ) :
    standardColumnExtend e (x : CStarStandardColumn I A) =
      (finiteColumnExtend e x : CStarStandardColumn J A) :=
  (finiteColumnExtendLinearIsometry (A := Aᵐᵒᵖ) e).toContinuousLinearMap.completion_apply_coe x

theorem standardColumnInner_extend (e : I ↪ J) (x y : CStarStandardColumn I A) :
    inner Aᵐᵒᵖ (standardColumnExtend e x) (standardColumnExtend e y) = inner Aᵐᵒᵖ x y := by
  have hleft : Continuous (fun p : CStarStandardColumn I A × CStarStandardColumn I A =>
      inner Aᵐᵒᵖ (standardColumnExtend e p.1) (standardColumnExtend e p.2)) :=
    continuous_cstarCompletedInner_apply
      ((standardColumnExtend (A := A) e).continuous.comp continuous_fst)
      ((standardColumnExtend (A := A) e).continuous.comp continuous_snd)
  have hright : Continuous (fun p : CStarStandardColumn I A × CStarStandardColumn I A =>
      inner Aᵐᵒᵖ p.1 p.2) :=
    continuous_cstarCompletedInner_apply continuous_fst continuous_snd
  refine Completion.induction_on₂ x y (isClosed_eq hleft hright) ?_
  intro u v
  simp only [standardColumnExtend_coe, cstarCompletedInner_coe]
  exact finiteColumnInner_extend e u v

#print axioms finiteColumnInner_extend
#print axioms standardColumnInner_extend

end Toolkit.Foundations.Operator
