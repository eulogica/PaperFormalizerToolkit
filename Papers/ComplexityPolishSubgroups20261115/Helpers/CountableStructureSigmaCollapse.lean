module

public import Papers.ComplexityPolishSubgroups20261115.CountableStructureCodes
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OrbitPointclassRestriction
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PotentialReductionBridge
public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetSigmaTwoCriterion

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

namespace PotentialComplexity

open Set
open scoped Ordinal

theorem sigma_of_measurable_reduction_to_potential {X Y : Type*}
    [tX : TopologicalSpace X] [pX : PolishSpace X] [tY : TopologicalSpace Y] [PolishSpace Y]
    (α : Ordinal.{0}) (R : Set (X × X)) (S : Set (Y × Y)) (hS : Sigma α S)
    (f : X → Y) (hf : @Measurable X Y (@borel X tX) (@borel Y tY) f)
    (hRed : ∀ x y, (x, y) ∈ R ↔ (f x, f y) ∈ S) : Sigma α R := by
  obtain ⟨t, hPolish, hBorel, hClass⟩ := hS
  have hf' : @Measurable X Y (@borel X tX) (@borel Y t) f := by
    rw [hBorel]
    exact hf
  exact @sigma_of_measurable_reduction X Y tX pX t hPolish α R S hClass f hf' hRed

end PotentialComplexity

namespace Literature

open PotentialOrbitComplexity

universe u v

/-- The equivalence of clauses (i) and (ii) of Gao, Theorem 12.5.7, pp. 296–297,
for the checked pointwise convergence topology on the full permutation group of `ℕ`. -/
def Gao1257SigmaCollapseStatement : Prop :=
  ∀ (X : Type v) [TopologicalSpace X] [PolishSpace X] [MulAction (Equiv.Perm ℕ) X]
    [ContinuousSMul (Equiv.Perm ℕ) X],
    PotentialComplexity.Sigma 2 (orbitRelation (G := Equiv.Perm ℕ) (X := X)) ↔
      PotentialComplexity.Sigma 3 (orbitRelation (G := Equiv.Perm ℕ) (X := X))

end Literature

namespace CosetComplexity

open Set BorelHierarchy PotentialOrbitComplexity

universe u v

/-- The last pointclass step in the relative collapse. The source theorem and the two actual
reductions to the same continuous permutation action are explicit premises. -/
theorem isSigma_two_of_sigma_three_and_bireduction_to_permOrbit
    (collapse : Literature.Gao1257SigmaCollapseStatement.{v})
    {K : Type u} {X : Type v} [Group K] [tK : TopologicalSpace K] [IsTopologicalGroup K] [PolishSpace K]
    [tX : TopologicalSpace X] [PolishSpace X] [MulAction (Equiv.Perm ℕ) X]
    [ContinuousSMul (Equiv.Perm ℕ) X] (N : Subgroup K)
    (f : K → X) (g : X → K)
    (hf : @Measurable K X (@borel K tK) (@borel X tX) f)
    (hg : @Measurable X K (@borel X tX) (@borel K tK) g)
    (hF : ∀ x y, (x, y) ∈ relation N ↔
      (f x, f y) ∈ orbitRelation (G := Equiv.Perm ℕ))
    (hG : ∀ x y, (x, y) ∈ orbitRelation (G := Equiv.Perm ℕ) ↔
      (g x, g y) ∈ relation N)
    (hN : IsSigma K 3 (N : Set K)) : IsSigma K 2 (N : Set K) := by
  have hThree : PotentialComplexity.Sigma 3 (orbitRelation (G := Equiv.Perm ℕ) (X := X)) :=
    PotentialComplexity.sigma_of_measurable_reduction 3 _ _
      ((isSigma_relation_iff N 3).mpr hN) g hg hG
  have hTwo := (collapse X).mpr hThree
  exact isSigma_two_of_potentialSigma N
    (PotentialComplexity.sigma_of_measurable_reduction_to_potential 2 _ _ hTwo f hf hF)

end CosetComplexity
end Papers.ComplexityPolishSubgroups20261115
