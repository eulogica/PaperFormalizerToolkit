module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorConsequences

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels
open scoped Ordinal Uniformity

universe u

/-- The two range assertions over separable Fréchet spaces, with the relative
inverse taken on the literal range in the ambient topology. -/
def FrechetRangeInverseClauses : Prop :=
  ∀ {E F : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [BanachTree.FrechetSpace E] [SeparableSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [BanachTree.FrechetSpace F] [SeparableSpace F]
    (A : E →L[ℝ] F), Function.Injective A → ∀ a : CountableOrdinal,
    (IsPi F (1 + a.val + 1) (range A) ↔
      InverseBorelClassLE (modelRangeInverse (A : E → F)) a) ∧
    (a.val = 0 ∨ Order.IsSuccLimit a.val →
      IsPi F (1 + a.val + 1) (range A) → IsPi F (1 + a.val) (range A))

/-- The additional adjoint equivalences in the separable Banach-domain case. -/
def BanachRangeAdjointClauses : Prop :=
  ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [BanachTree.FrechetSpace F] [SeparableSpace F]
    (A : E →L[ℝ] F), Function.Injective A → ∀ a : CountableOrdinal,
    let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
    let full := WeakStarDerivative.transfinite (WeakStarDerivative.adjointImage A) a = univ
    (IsPi F (1 + a.val + 1) (range A) ↔ full) ∧
    (InverseBorelClassLE (modelRangeInverse (A : E → F)) a ↔ full)

-- @node: thm:range-inverse-adjoint-criterion
theorem range_inverse_adjoint_criterion :
    FrechetRangeInverseClauses.{u} ∧ BanachRangeAdjointClauses.{u} := by
  have hFrechet : FrechetRangeInverseClauses.{u} := by
    intro E F _ _ _ _ _ _ _ _ _ _ A hA a
    let _ : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    let _ : (𝓤 F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    let _ : PolishSpace E := inferInstance
    let _ : PolishSpace F := inferInstance
    exact operator_range_inverse_criterion A hA a
  refine ⟨hFrechet, ?_⟩
  intro E F _ _ _ _ _ _ _ _ _ A hA a
  let _ : BanachTree.FrechetSpace E := realBanachFrechet E
  have hInv := range_adjoint_derived_set_criterion A hA a
  exact ⟨(hFrechet A hA a).1.trans hInv, hInv⟩

end Papers.ComplexityPolishSubgroups20261115
