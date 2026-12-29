module

public import Papers.DixmierSpectra260926319v2.Certificate.ActiveSuccessorTopology
public import Papers.DixmierSpectra260926319v2.Certificate.AmbientActiveSuccessor

/-!
# Choosing the retained topology for the active successor

The whole active presentation is refined for the new test and the old
label. The assembled active side uses the good closures of the induced
residual topology and keeps the exact sequence of closed cover pieces.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

variable {G X T : Type*} [Group G] [MulAction G X]
  [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [SeparableSpace G] [MeasurableSpace G] [BorelSpace G]
  [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
  [mX : MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]

local notation "P₀" => parametrizedEventualEqualityPresentation

/-- The active successor exists with the manuscript's retained topology
and its actual nonempty good-closure parameter space. -/
theorem exists_refinedActiveSuccessor
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hSmul : ∀ (g : G) (x : X), P.relation.r x (g • x))
    {H A : Set (Quotient P.relation)} (hH : MeasurableSet H) (hA : MeasurableSet A)
    (oldLabel : (Hᶜ : Set (Quotient P.relation)) → T) (hOldLabel : Measurable oldLabel)
    (V : ClasswiseBorelEmbedding (P₀ T) P) (hVOut : ∀ q, V.map q ∉ H)
    (hVLabel : ∀ q, oldLabel ⟨V.map q, hVOut q⟩ = parametrizedE0Label T q) :
    ∃ t' : TopologicalSpace X,
      t' ≤ tX ∧ @PolishSpace X t' ∧ @BorelSpace X t' mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG t' ∧
      ∃ K' : @ClosedOrbitCover G X _ _ t',
        @ClosedOrbitCover.piece G X _ _ t' K' = @ClosedOrbitCover.piece G X _ _ tX K ∧
        let U := activeResidualSubMulAction P H hSmul
        let D := GoodOrbitClosure G (TopologicalSpace.induced (Subtype.val : U → X) t')
        ∃ hD : StandardBorelSpace D,
          letI := hD
          Nonempty D ∧ Nonempty (ActiveAmbientSuccessorData (D := D) P H A oldLabel) := by
  obtain ⟨tT, hBorelT, hPolishT⟩ := (inferInstance : StandardBorelSpace T).polish
  letI : TopologicalSpace T := tT
  letI : BorelSpace T := hBorelT
  letI : PolishSpace T := hPolishT
  obtain ⟨t', hLe, hPolish, hBorel, hAction, hResidual, hTest, hContinuous, K', hPieces⟩ :=
    exists_activeSuccessorTopology P K hSmul hH hA oldLabel hOldLabel
  refine ⟨t', hLe, hPolish, hBorel, hAction, K', hPieces, ?_⟩
  letI : TopologicalSpace X := t'
  letI : PolishSpace X := hPolish
  letI : BorelSpace X := hBorel
  letI : ContinuousSMul G X := hAction
  let U := activeResidualSubMulAction P H hSmul
  letI : PolishSpace U := activeResidual_polish P H hSmul hResidual
  letI : ContinuousSMul G U := continuousSMul_subMulAction U
  obtain ⟨data⟩ := activeAmbientSuccessor_of_clopenResidual P K' hOrbit hSmul hH hA hResidual hTest
    oldLabel hOldLabel hContinuous V hVOut hVLabel
  have hD := standardBorelSpace_goodOrbitClosure (K'.restrictToSubMulAction U)
  exact ⟨hD, ⟨data.s (Classical.choice ‹Nonempty T›)⟩, ⟨data⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
