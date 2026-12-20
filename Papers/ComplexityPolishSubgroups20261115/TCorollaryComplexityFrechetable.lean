module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetClosedQuotient
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetIntrinsicLinearRanges
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetOperatorRealization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalPointclass
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy FractionalOrdinal CosetComplexity
open scoped Uniformity

/-- Theorem 1.3 with the least index and the exact nonselfdual pointclass for
every nonsurjective continuous linear operator between separable real Fréchet spaces. -/
-- @node: thm:corollary-complexity-frechetable
theorem corollary_complexity_frechetable :
    (∀ {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
      [BanachTree.FrechetSpace E] [SeparableSpace E]
      [AddCommGroup F] [Module ℝ F] [UniformSpace F]
      [BanachTree.FrechetSpace F] [SeparableSpace F] (T : E →L[ℝ] F),
      ¬ Function.Surjective T →
      let : MeasurableSpace F := borel F
      let : BorelSpace F := ⟨rfl⟩
      ∃ hBorel : MeasurableSet (range T), IsDeltaIndex (borelIndex F (range T) hBorel) ∧
        ExactFractionalPointclass F (range T) (borelIndex F (range T) hBorel)) ∧
    (∀ ξ : FractionalOrdinal, IsDeltaIndex ξ → FrechetOperatorIndexRealization ξ) := by
  refine ⟨?_, frechetOperatorIndexRealization_of_isDeltaIndex⟩
  intro E F _ _ _ _ _ _ _ _ _ _ T hProper
  let : (𝓤 F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PolishSpace F := inferInstance
  let : PolishSpace (Multiplicative F) := inferInstanceAs (PolishSpace F)
  let : IsTopologicalGroup (Multiplicative F) := inferInstance
  let : PathConnectedSpace F := IsTopologicalAddGroup.pathConnectedSpace
  let : PreconnectedSpace (Multiplicative F) := inferInstanceAs (PreconnectedSpace F)
  let K := T.ker
  let : IsClosed (K : Set E) := T.isClosed_ker
  let : UniformSpace (E ⧸ K) := IsTopologicalAddGroup.rightUniformSpace (E ⧸ K)
  let : BanachTree.FrechetSpace (E ⧸ K) := frechetSpace_closedQuotient K T.isClosed_ker
  let : SeparableSpace (E ⧸ K) := K.isQuotientMap_mkQL.separableSpace
  let : (𝓤 (E ⧸ K)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PolishSpace (E ⧸ K) := inferInstance
  let J : E ⧸ K →L[ℝ] F := K.liftQL T le_rfl
  have hJ : Function.Injective J := (LinearMap.ker_eq_bot (f := J.toLinearMap)).mp
    (K.ker_liftQ_eq_bot T.toLinearMap le_rfl le_rfl)
  let H := PolishSubgroup.ofContinuousInjectiveLinearMap J.toLinearMap J.continuous hJ
  have hRange : (H.subgroup : Set (Multiplicative F)) = range T :=
    congrArg (fun S : Submodule ℝ F ↦ (S : Set F)) (K.range_liftQ T.toLinearMap le_rfl)
  have hNotOpen : ¬ IsOpen (H.subgroup : Set (Multiplicative F)) := by
    intro hOpen
    have hClopen : IsClopen (H.subgroup : Set (Multiplicative F)) :=
      ⟨H.subgroup.isClosed_of_isOpen hOpen, hOpen⟩
    exact hProper (range_eq_univ.mp (hRange.symm.trans (hClopen.eq_univ ⟨1, H.subgroup.one_mem⟩)))
  obtain ⟨hDelta, hExact⟩ := exactFractionalPointclass_cosetBorelIndex H hNotOpen
  rw [← hRange]
  exact ⟨H.borel_carrier, hDelta, hExact⟩

end Papers.ComplexityPolishSubgroups20261115
