module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Algebra.Star.Subalgebra

/-!
# Intertwining densely generated C*-algebras

The equations on a family of generators and their adjoints extend by
algebraic generation and continuity to all operators of a representation.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra Pointwise

variable {A H K : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem intertwines_of_dense_starGenerators
    (P : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Q : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (T : H →L[ℂ] K) {S : Set A} (hS : Dense (StarAlgebra.adjoin ℂ S : Set A))
    (h : ∀ a ∈ S, ∀ v, T (P a v) = Q a (T v))
    (hstar : ∀ a ∈ S, ∀ v, T (P (star a) v) = Q (star a) (T v))
    (a : A) (v : H) : T (P a v) = Q a (T v) := by
  let Z : Set A := {b | ∀ w, T (P b w) = Q b (T w)}
  have hclosed : IsClosed Z := by
    have hZ : Z = ⋂ w : H, {b : A | T (P b w) = Q b (T w)} := by
      ext b
      simp only [Z, Set.mem_setOf_eq, Set.mem_iInter]
    rw [hZ]
    apply isClosed_iInter
    intro w
    exact isClosed_eq
      (T.continuous.comp ((ContinuousLinearMap.apply ℂ H w).continuous.comp (map_continuous P)))
      ((ContinuousLinearMap.apply ℂ K (T w)).continuous.comp (map_continuous Q))
  have hinclusion : (StarAlgebra.adjoin ℂ S : Set A) ⊆ Z := by
    intro b hb
    change b ∈ Algebra.adjoin ℂ (S ∪ star S) at hb
    change ∀ w, T (P b w) = Q b (T w)
    induction hb using Algebra.adjoin_induction with
    | mem c hc =>
      rcases hc with hc | hc
      · exact h c hc
      · intro w
        have hmem : star c ∈ S := by simpa using hc
        simpa only [star_star] using hstar (star c) hmem w
    | algebraMap c =>
      intro w
      simp only [AlgHomClass.commutes, ContinuousLinearMap.algebraMap_apply, map_smul]
    | add c d hc hd hc' hd' =>
      intro w
      simp only [map_add, add_apply, hc', hd']
    | mul c d hc hd hc' hd' =>
      intro w
      simp only [map_mul, mul_apply_eq_comp, hc', hd']
  have ha : a ∈ Z := by
    apply closure_minimal hinclusion hclosed
    rw [hS.closure_eq]
    exact Set.mem_univ _
  exact ha v

#print axioms intertwines_of_dense_starGenerators

end Toolkit.Foundations.Operator

