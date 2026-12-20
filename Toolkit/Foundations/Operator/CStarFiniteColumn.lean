module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Finite columns in the standard Hilbert C*-module

Use the same convention as Mathlib's regular C*-module. Applying this
construction to the opposite coefficient algebra gives the usual
right-module inner product, summing `star (x i) * y i`.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open CStarModule
open scoped BigOperators InnerProductSpace

variable {I A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A finitely supported column, with its C*-module norm. -/
abbrev CStarFiniteColumn (I A : Type*) [Zero A] := WithCStarModule A (I →₀ A)

local notation "Col" => CStarFiniteColumn I A

def finiteColumnInner (x y : Col) : A :=
  let x₀ := WithCStarModule.equiv A (I →₀ A) x
  let y₀ := WithCStarModule.equiv A (I →₀ A) y
  y₀.sum fun i yi => yi * star (x₀ i)

instance : Norm Col where
  norm x := √‖finiteColumnInner x x‖

theorem finiteColumnInner_star (x y : Col) :
    star (finiteColumnInner x y) = finiteColumnInner y x := by
  classical
  let x₀ := WithCStarModule.equiv A (I →₀ A) x
  let y₀ := WithCStarModule.equiv A (I →₀ A) y
  change star (y₀.sum fun i yi => yi * star (x₀ i)) =
    x₀.sum fun i xi => xi * star (y₀ i)
  rw [Finsupp.sum_of_support_subset y₀ (s := x₀.support ∪ y₀.support)
      Finset.subset_union_right _ (by simp),
    Finsupp.sum_of_support_subset x₀ (s := x₀.support ∪ y₀.support)
      Finset.subset_union_left _ (by simp)]
  simp only [star_sum, star_mul, star_star]

theorem finiteColumnInner_self_eq_zero (x : Col) :
    finiteColumnInner x x = 0 ↔ x = 0 := by
  classical
  constructor
  · intro h
    let x₀ := WithCStarModule.equiv A (I →₀ A) x
    change ∑ i ∈ x₀.support, x₀ i * star (x₀ i) = 0 at h
    apply (WithCStarModule.equiv A (I →₀ A)).injective
    apply Finsupp.ext
    intro i
    change x₀ i = 0
    by_cases hi : i ∈ x₀.support
    · apply (CStarRing.mul_star_self_eq_zero_iff _).mp
      have hle : x₀ i * star (x₀ i) ≤ ∑ j ∈ x₀.support, x₀ j * star (x₀ j) :=
        Finset.single_le_sum (fun j _ => mul_star_self_nonneg (x₀ j)) hi
      exact le_antisymm (h ▸ hle) (mul_star_self_nonneg _)
    · exact Finsupp.notMem_support_iff.mp hi
  · rintro rfl
    simp [finiteColumnInner]

instance : CStarModule A Col where
  inner := finiteColumnInner
  inner_add_right := by
    intro x y z
    let x₀ := WithCStarModule.equiv A (I →₀ A) x
    let y₀ := WithCStarModule.equiv A (I →₀ A) y
    let z₀ := WithCStarModule.equiv A (I →₀ A) z
    change ((y₀ + z₀).sum fun i t => t * star (x₀ i)) =
      (y₀.sum fun i t => t * star (x₀ i)) + (z₀.sum fun i t => t * star (x₀ i))
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  inner_self_nonneg := by
    intro x
    let x₀ := WithCStarModule.equiv A (I →₀ A) x
    change 0 ≤ ∑ i ∈ x₀.support, x₀ i * star (x₀ i)
    exact Finset.sum_nonneg fun i _ => mul_star_self_nonneg (x₀ i)
  inner_self := by intro x; exact finiteColumnInner_self_eq_zero x
  inner_op_smul_right := by
    intro a x y
    let x₀ := WithCStarModule.equiv A (I →₀ A) x
    let y₀ := WithCStarModule.equiv A (I →₀ A) y
    change ((a • y₀).sum fun i t => t * star (x₀ i)) = a * (y₀.sum fun i t => t * star (x₀ i))
    rw [Finsupp.sum_smul_index (fun _ => zero_mul _)]
    simp only [Finsupp.sum, Finset.mul_sum, mul_assoc]
  inner_smul_right_complex := by
    intro c x y
    let x₀ := WithCStarModule.equiv A (I →₀ A) x
    let y₀ := WithCStarModule.equiv A (I →₀ A) y
    change ((c • y₀).sum fun i t => t * star (x₀ i)) = c • (y₀.sum fun i t => t * star (x₀ i))
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
    simp only [Finsupp.sum, Finset.smul_sum, smul_mul_assoc]
  star_inner := finiteColumnInner_star
  norm_eq_sqrt_norm_inner_self := fun _ => rfl

instance : NormedAddCommGroup Col := NormedAddCommGroup.ofCore (CStarModule.normedSpaceCore A)

instance : NormedSpace ℂ Col := .ofCore (CStarModule.normedSpaceCore A)

theorem norm_finiteColumn_single [DecidableEq I] (i : I) (a : A) :
    ‖(WithCStarModule.equiv A (I →₀ A)).symm (Finsupp.single i a)‖ = ‖a‖ := by
  change √‖(Finsupp.single i a).sum fun j t => t * star (Finsupp.single i a j)‖ = ‖a‖
  rw [Finsupp.sum_single_index (zero_mul _), Finsupp.single_eq_same,
    CStarRing.norm_self_mul_star]
  exact Real.sqrt_mul_self (norm_nonneg a)

theorem finiteColumnInner_unop (x y : CStarFiniteColumn I Aᵐᵒᵖ) :
    (finiteColumnInner x y).unop =
      let x₀ := WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ) x
      let y₀ := WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ) y
      ∑ i ∈ y₀.support, star (x₀ i).unop * (y₀ i).unop := by
  simp only [finiteColumnInner, Finsupp.sum, Finset.unop_sum, MulOpposite.unop_mul,
    MulOpposite.unop_star]

#print axioms norm_finiteColumn_single
#print axioms finiteColumnInner_unop

end Toolkit.Foundations.Operator
