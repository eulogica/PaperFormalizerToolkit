module

public import Toolkit.Foundations.Operator.CStarColumnExtension

/-!
# The adjoint of extension on standard C*-module columns

Restriction along an injection is contractive. It extends to the completed
column spaces and satisfies the adjoint identity for extension by zero.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open UniformSpace
open scoped BigOperators

variable {I J A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def finiteColumnRestrict (e : I ↪ J) (y : CStarFiniteColumn J A) :
    CStarFiniteColumn I A :=
  (WithCStarModule.equiv A (I →₀ A)).symm
    (Finsupp.comapDomain e (WithCStarModule.equiv A (J →₀ A) y) e.injective.injOn)

theorem embDomain_comapDomain_apply_of_mem_range (e : I ↪ J) (y : J →₀ A)
    {j : J} (hj : j ∈ Set.range e) :
    Finsupp.embDomain e (Finsupp.comapDomain e y e.injective.injOn) j = y j := by
  obtain ⟨i, rfl⟩ := hj
  simp only [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]

open scoped Classical in
theorem support_embDomain_comapDomain (e : I ↪ J) (y : J →₀ A) :
    (Finsupp.embDomain e (Finsupp.comapDomain e y e.injective.injOn)).support =
      y.support.filter (fun j => j ∈ Set.range e) := by
  classical
  ext j
  by_cases hj : j ∈ Set.range e
  · simp only [Finset.mem_filter, hj, and_true, Finsupp.mem_support_iff,
      embDomain_comapDomain_apply_of_mem_range e y hj]
  · simp [Finset.mem_filter, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨i, _, he⟩
      exact (hj ⟨i, he⟩).elim
    · rintro ⟨_, i, he⟩
      exact (hj ⟨i, he⟩).elim

theorem finiteColumnInner_extend_right (e : I ↪ J)
    (x : CStarFiniteColumn I A) (y : CStarFiniteColumn J A) :
    finiteColumnInner (finiteColumnExtend e x) y =
      finiteColumnInner x (finiteColumnRestrict e y) := by
  classical
  rw [← finiteColumnInner_extend e x (finiteColumnRestrict e y)]
  let x₀ := WithCStarModule.equiv A (I →₀ A) x
  let y₀ := WithCStarModule.equiv A (J →₀ A) y
  let z := Finsupp.embDomain e (Finsupp.comapDomain e y₀ e.injective.injOn)
  change (∑ j ∈ y₀.support, y₀ j * star (Finsupp.embDomain e x₀ j)) =
    ∑ j ∈ z.support, z j * star (Finsupp.embDomain e x₀ j)
  have hs : z.support = y₀.support.filter (fun j => j ∈ Set.range e) :=
    support_embDomain_comapDomain e y₀
  rw [hs]
  calc
    (∑ j ∈ y₀.support, y₀ j * star (Finsupp.embDomain e x₀ j)) =
        ∑ j ∈ y₀.support.filter (fun j => j ∈ Set.range e),
          y₀ j * star (Finsupp.embDomain e x₀ j) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hnot
      have hnr : j ∉ Set.range e := fun he => hnot (Finset.mem_filter.mpr ⟨hj, he⟩)
      simp only [Finsupp.embDomain_of_notMem_range _ _ _ hnr, star_zero, mul_zero]
    _ = ∑ j ∈ y₀.support.filter (fun j => j ∈ Set.range e),
          z j * star (Finsupp.embDomain e x₀ j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show z j = y₀ j from
        embDomain_comapDomain_apply_of_mem_range e y₀ (Finset.mem_filter.mp hj).2]

theorem norm_finiteColumnRestrict_le (e : I ↪ J) (y : CStarFiniteColumn J A) :
    ‖finiteColumnRestrict e y‖ ≤ ‖y‖ := by
  classical
  rw [← (finiteColumnExtendLinearIsometry e).norm_map (finiteColumnRestrict e y)]
  let y₀ := WithCStarModule.equiv A (J →₀ A) y
  let z := Finsupp.embDomain e (Finsupp.comapDomain e y₀ e.injective.injOn)
  change Real.sqrt ‖∑ j ∈ z.support, z j * star (z j)‖ ≤
    Real.sqrt ‖∑ j ∈ y₀.support, y₀ j * star (y₀ j)‖
  have hs : z.support = y₀.support.filter (fun j => j ∈ Set.range e) :=
    support_embDomain_comapDomain e y₀
  apply Real.sqrt_le_sqrt
  apply CStarAlgebra.norm_le_norm_of_nonneg_of_le
  · exact Finset.sum_nonneg fun j _ => mul_star_self_nonneg (z j)
  · rw [hs]
    calc
      (∑ j ∈ y₀.support.filter (fun j => j ∈ Set.range e), z j * star (z j)) =
          ∑ j ∈ y₀.support.filter (fun j => j ∈ Set.range e), y₀ j * star (y₀ j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [show z j = y₀ j from embDomain_comapDomain_apply_of_mem_range e y₀ (Finset.mem_filter.mp hj).2]
      _ ≤ ∑ j ∈ y₀.support, y₀ j * star (y₀ j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
          mul_star_self_nonneg (y₀ j)

def finiteColumnRestrictCLM (e : I ↪ J) :
    CStarFiniteColumn J A →L[ℂ] CStarFiniteColumn I A := by
  let F : CStarFiniteColumn J A →ₗ[ℂ] CStarFiniteColumn I A :=
    { toFun := finiteColumnRestrict e
      map_add' := by
        intro x y
        apply (WithCStarModule.equiv A (I →₀ A)).injective
        exact Finsupp.comapDomain_add_of_injective e.injective _ _
      map_smul' := by
        intro c x
        apply (WithCStarModule.equiv A (I →₀ A)).injective
        exact Finsupp.comapDomain_smul_of_injective e.injective c _ }
  refine F.mkContinuous 1 fun y => ?_
  change ‖finiteColumnRestrict e y‖ ≤ 1 * ‖y‖
  simpa only [one_mul] using norm_finiteColumnRestrict_le e y

def standardColumnRestrict (e : I ↪ J) :
    CStarStandardColumn J A →L[ℂ] CStarStandardColumn I A :=
  (finiteColumnRestrictCLM (A := Aᵐᵒᵖ) e).completion

@[simp]
theorem standardColumnRestrict_coe (e : I ↪ J) (y : CStarFiniteColumn J Aᵐᵒᵖ) :
    standardColumnRestrict e (y : CStarStandardColumn J A) =
      (finiteColumnRestrict e y : CStarStandardColumn I A) :=
  (finiteColumnRestrictCLM (A := Aᵐᵒᵖ) e).completion_apply_coe y

theorem standardColumnRestrict_adjoint (e : I ↪ J)
    (x : CStarStandardColumn I A) (y : CStarStandardColumn J A) :
    inner Aᵐᵒᵖ (standardColumnExtend e x) y =
      inner Aᵐᵒᵖ x (standardColumnRestrict e y) := by
  have hL : Continuous (fun p : CStarStandardColumn I A × CStarStandardColumn J A =>
      inner Aᵐᵒᵖ (standardColumnExtend e p.1) p.2) :=
    continuous_cstarCompletedInner_apply ((standardColumnExtend (A := A) e).continuous.comp continuous_fst)
      continuous_snd
  have hR : Continuous (fun p : CStarStandardColumn I A × CStarStandardColumn J A =>
      inner Aᵐᵒᵖ p.1 (standardColumnRestrict e p.2)) :=
    continuous_cstarCompletedInner_apply continuous_fst
      ((standardColumnRestrict (A := A) e).continuous.comp continuous_snd)
  refine Completion.induction_on₂ x y (isClosed_eq hL hR) ?_
  intro u v
  simp only [standardColumnExtend_coe, standardColumnRestrict_coe, cstarCompletedInner_coe]
  exact finiteColumnInner_extend_right e u v

#print axioms norm_finiteColumnRestrict_le
#print axioms standardColumnRestrict_adjoint

end Toolkit.Foundations.Operator
