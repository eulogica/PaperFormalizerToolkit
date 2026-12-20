module

public import Toolkit.Foundations.Operator.ToeplitzRepresentation
public import Mathlib.Algebra.Star.Subalgebra

/-!
# Homogeneous products of creation operators

A word of length zero has the coefficient representation as its
operator product. A word of positive length has one creation operator
per entry, followed by a coefficient. Left and right coefficients
preserve word length. The mixed adjoint product of two words of the
same length belongs to the coefficient range.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {A E H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [Module Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass ℂ Aᵐᵒᵖ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : RightHilbertCorrespondence A E}

namespace ToeplitzRepresentation

variable (T : ToeplitzRepresentation X H)

def creationWordProduct : List E → A → (H →L[ℂ] H)
  | [], a => T.coefficient a
  | x :: xs, a => T.creation x * T.creationWordProduct xs a

theorem creationWordProduct_mul_coefficient (xs : List E) (a b : A) :
    T.creationWordProduct xs a * T.coefficient b = T.creationWordProduct xs (a * b) := by
  induction xs with
  | nil =>
    simpa only [creationWordProduct] using (map_mul T.coefficient a b).symm
  | cons x xs ih =>
    simp only [creationWordProduct]
    rw [mul_assoc, ih]

theorem coefficient_mul_creationWordProduct (a b : A) (xs : List E) :
    ∃ ys : List E, ∃ c : A, ys.length = xs.length ∧
      T.coefficient a * T.creationWordProduct xs b = T.creationWordProduct ys c := by
  cases xs with
  | nil =>
    exact ⟨[], a * b, rfl, (map_mul T.coefficient a b).symm⟩
  | cons x xs =>
    refine ⟨X.leftAction a x :: xs, b, rfl, ?_⟩
    simp only [creationWordProduct, ← mul_assoc, T.coefficient_creation]

theorem creationWordProduct_star_mul_mem_range (xs ys : List E) (a b : A)
    (hLength : xs.length = ys.length) :
    star (T.creationWordProduct xs a) * T.creationWordProduct ys b ∈ T.coefficient.range := by
  induction xs generalizing ys a b with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨star a * b, ?_⟩
      simp only [creationWordProduct, map_mul, map_star]
    | cons y ys => simp at hLength
  | cons x xs ih =>
    cases ys with
    | nil => simp at hLength
    | cons y ys =>
      have hTail : xs.length = ys.length := Nat.succ.inj hLength
      obtain ⟨zs, c, hz, heq⟩ := T.coefficient_mul_creationWordProduct
        (inner Aᵐᵒᵖ x y).unop b ys
      have hProd :
          star (T.creationWordProduct (x :: xs) a) * T.creationWordProduct (y :: ys) b =
            star (T.creationWordProduct xs a) * T.creationWordProduct zs c := by
        simp only [creationWordProduct, star_mul]
        calc
          (star (T.creationWordProduct xs a) * star (T.creation x)) *
              (T.creation y * T.creationWordProduct ys b) =
              star (T.creationWordProduct xs a) *
                ((star (T.creation x) * T.creation y) * T.creationWordProduct ys b) := by
            simp only [mul_assoc]
          _ = _ := by rw [T.creation_inner, heq]
      rw [hProd]
      exact ih zs a c (hTail.trans hz.symm)

#print axioms creationWordProduct_mul_coefficient
#print axioms creationWordProduct_star_mul_mem_range

end ToeplitzRepresentation

end Toolkit.Foundations.Operator