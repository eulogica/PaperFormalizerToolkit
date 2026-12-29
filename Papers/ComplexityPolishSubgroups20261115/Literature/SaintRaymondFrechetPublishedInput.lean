module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiFrechetTower

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.Literature

open CanonicalModels TopologicalSpace

universe u

/-- Saint Raymond, *Annales de l'Institut Fourier* 26 (1976), Theorem 31 and
Corollary 53. The least-image assertion concerns the same Fréchet family
with its zero model canonically identified with the completion. It is proved from the
Solecki stages of the image in the completion. -/
theorem saintRaymondFrechetLeastFamily : saintRaymondFrechetLeastFamilyStatement.{u} :=
  saintRaymondFrechetLeastFamily_proof

/-- The coherent family and its least images in the published completion. -/
-- @node: thm:saint-raymond-frechet-least-canonical-family
theorem saint_raymond_frechet_least_canonical_family : saintRaymondFrechetLeastFamilyStatement.{u} :=
  saintRaymondFrechetLeastFamily

/-- The manuscript's canonical-image equality in the original Fréchet target,
using the single family whose completion images satisfy the published leastness. -/
theorem saint_raymond_frechet_canonical_image_eq_solecki_stage {E F : Type u}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [BanachTree.FrechetSpace E] [SeparableSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F] [SeparableSpace F]
    (A : E →L[ℝ] F) (hA : Function.Injective A) :
    let : PolishSpace E := polishSpace_of_separableFrechet E
    let : PolishSpace (Multiplicative F) := polishSpace_of_separableFrechet F
    ∃ M : FrechetCanonicalFamily A.rangeRestrict (rangeRestrict_bijective_of_injective A hA),
      M.HasLeastModelImages ∧ ∀ a : CountableOrdinal,
        Set.range (M.toAmbient A hA a) = fun x : F ↦ Multiplicative.ofAdd x ∈
          (soleckiStage (PolishSubgroup.ofContinuousInjectiveLinearMap A.toLinearMap A.continuous hA) a).subgroup := by
  let : PolishSpace E := polishSpace_of_separableFrechet E
  let : PolishSpace (Multiplicative F) := polishSpace_of_separableFrechet F
  let V := LinearMap.range A.toLinearMap
  let : MetrizableSpace V := MetrizableSpace.subtype (V : Set F)
  obtain ⟨M, hM⟩ := saint_raymond_frechet_least_canonical_family E V A.rangeRestrict
    (rangeRestrict_bijective_of_injective A hA)
  exact ⟨M, hM, M.ambientImage_eq_soleckiStage A hA hM⟩

end Papers.ComplexityPolishSubgroups20261115.Literature
