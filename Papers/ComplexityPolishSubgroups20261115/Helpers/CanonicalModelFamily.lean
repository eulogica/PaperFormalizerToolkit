module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SaintRaymondCanonicalFamilyProof

/-!
# The canonical models of an operator

Saint-Raymond's canonical family for a Banach domain, proved from the Solecki stages of the
operator range, and the family chosen for the range of a given injective operator.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open CanonicalModels

universe u

namespace Literature

/-- Saint-Raymond's joint existence theorem (Ann. Inst. Fourier 26 (1976), Theorems 31, 36 and
the first clause of Theorem 38), proved from the Solecki stages of the operator range. -/
theorem saintRaymondCanonicalFamily : saintRaymondCanonicalFamilyStatement.{u} := by
  intro E V _ _ _ _ _ _ _ _ _ _ _ f hf
  have : BanachTree.FrechetSpace E := realBanachFrechet E
  exact saintRaymondCanonicalFamily_proof E V f hf

end Literature

namespace CanonicalModels

/-- Choose a single source family on the operator's actual range. The auxiliary Lean instances
are derived from the stated Banach and Fréchet hypotheses. The local operator theorems give all
the model outputs from this witness at every countable ordinal. -/
-- @node: def:canonical-models
noncomputable def canonicalModel {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [BanachTree.FrechetSpace F] [TopologicalSpace.SeparableSpace F]
    (A : E →L[ℝ] F) (hA : Function.Injective A) :
    letI : BanachTree.FrechetSpace E := realBanachFrechet E
    letI : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
    OperatorSaintRaymondPackage A hA := by
  letI : BanachTree.FrechetSpace E := realBanachFrechet E
  letI : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
  let V := LinearMap.range A.toLinearMap
  letI : TopologicalSpace.MetrizableSpace V :=
    TopologicalSpace.MetrizableSpace.subtype (V : Set F)
  exact Classical.choice (Literature.saintRaymondCanonicalFamily E V A.rangeRestrict
    (rangeRestrict_bijective_of_injective A hA))

end CanonicalModels

end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.Literature.saintRaymondCanonicalFamily
#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.canonicalModel
