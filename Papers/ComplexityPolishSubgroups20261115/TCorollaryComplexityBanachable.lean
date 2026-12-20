module

public import Papers.ComplexityPolishSubgroups20261115.TTheoremComplexityBanachable

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy FractionalOrdinal
open CanonicalModels BanachRealizations

/-- Theorem 1.4, for all nonsurjective continuous real-linear operators between
separable Banach spaces, together with the table and compact realizations. -/
-- @node: thm:corollary-complexity-banachable
theorem corollary_complexity_banachable :
    (∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [SeparableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] [SeparableSpace F] (T : E →L[ℝ] F),
      ¬ Function.Surjective T →
      letI : MeasurableSpace F := borel F
      letI : BorelSpace F := ⟨rfl⟩
      ∃ hBorel : MeasurableSet (range T),
      IsBanachIndex (borelIndex F (range T) hBorel) ∧
        ExactFractionalPointclass F (range T) (borelIndex F (range T) hBorel)) ∧
    (∀ ξ : FractionalOrdinal, IsBanachIndex ξ → Nonempty (CompactRealization ξ)) := by
  refine ⟨?_, cor_banach_realizations⟩
  intro E F _ _ _ _ _ _ _ _ T hProper
  let : BanachTree.FrechetSpace F := realBanachFrechet F
  let K := T.ker
  let : IsClosed (K : Set E) := T.isClosed_ker
  let : SeparableSpace (E ⧸ K) := K.isQuotientMap_mkQL.separableSpace
  let J : E ⧸ K →L[ℝ] F := K.liftQL T le_rfl
  have hJ : Function.Injective J := (LinearMap.ker_eq_bot (f := J.toLinearMap)).mp
    (K.ker_liftQ_eq_bot T.toLinearMap le_rfl le_rfl)
  have hRange : range J = range T := congrArg (fun S : Submodule ℝ F ↦ (S : Set F))
    (K.range_liftQ T.toLinearMap le_rfl)
  exact properBanachInjection_exactClass J hJ hRange (fun h ↦ hProper (Set.range_eq_univ.mp h))

end Papers.ComplexityPolishSubgroups20261115
