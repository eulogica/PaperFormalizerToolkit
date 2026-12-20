module

public import Papers.DixmierSpectra260926319v2.Certificate.CompactSL3DenseTranslation
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicQuotientLimit

/-!
# The dyadic completion and its normalized Haar action

The closure model carries the topology of the actual limit of the
congruence quotients. The compact translation facts therefore apply
to the concrete group in the paper.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace

local instance (n : ℕ) : TopologicalSpace (SL3DyadicFactor n) := ⊥
local instance (n : ℕ) : DiscreteTopology (SL3DyadicFactor n) :=
  discreteTopology_bot (SL3DyadicFactor n)

local instance (n : ℕ) : TopologicalSpace (SL3DyadicQuotient n) := ⊥
local instance (n : ℕ) : DiscreteTopology (SL3DyadicQuotient n) :=
  discreteTopology_bot (SL3DyadicQuotient n)

/-- The group isomorphism to the actual inverse limit is a homeomorphism
for the product topology of the finite discrete quotient levels. -/
noncomputable def sl3DyadicCompletionQuotientLimitHomeomorph :
    SL3DyadicCompletion ≃ₜ ↥sl3DyadicQuotientLimit where
  toEquiv := sl3DyadicCompletionQuotientLimitEquiv.toEquiv
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    have hCoord : Continuous (fun x : SL3DyadicCompletion => x.val n) :=
      (continuous_apply n).comp continuous_subtype_val
    have hRange (x : SL3DyadicCompletion) : x.val n ∈ (sl3DyadicReduce n).range :=
      ((mem_sl3DyadicProductClosure_iff x.val).mp x.property).1 n
    exact continuous_of_discreteTopology.comp (hCoord.subtype_mk hRange)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    let f : SL3DyadicQuotient n → SL3DyadicFactor n :=
      fun y => (sl3DyadicQuotientImageEquiv n y).val
    have hCoord : Continuous (fun q : ↥sl3DyadicQuotientLimit => q.val n) :=
      (continuous_apply n).comp continuous_subtype_val
    change Continuous (fun q : ↥sl3DyadicQuotientLimit => f (q.val n))
    exact (continuous_of_discreteTopology : Continuous f).comp hCoord

local instance : MeasurableSpace SL3DyadicCompletion := borel SL3DyadicCompletion
local instance : BorelSpace SL3DyadicCompletion := ⟨rfl⟩

/-- The lemma on the compact action, on the concrete dyadic completion. -/
theorem sl3DyadicCompactAction :
    letI : MulAction SL3Integer SL3DyadicCompletion :=
      compactDenseTranslationAction sl3DyadicCompletionMap
    let μ := compactNormalizedHaar SL3DyadicCompletion
    (∀ (g : SL3Integer) (x : SL3DyadicCompletion), g • x = x → g = 1) ∧
      MulAction.IsMinimal SL3Integer SL3DyadicCompletion ∧
      IsProbabilityMeasure μ ∧ μ.IsHaarMeasure ∧
      (∀ g : SL3Integer, MeasurePreserving (fun x : SL3DyadicCompletion => g • x) μ μ) ∧
      ErgodicSMul SL3Integer SL3DyadicCompletion μ ∧ NullSingletonClass μ ∧
      DiscretePropertyT.{0, 0} SL3Integer := by
  obtain ⟨hFree, hMinimal, hProb, hHaar, hPres, hErg, hNull⟩ :=
    compactDenseTranslation_facts sl3DyadicCompletionMap sl3DyadicCompletionMap_injective
      sl3DyadicCompletionMap_denseRange
  exact ⟨hFree, hMinimal, hProb, hHaar, hPres, hErg, hNull, bhv2008_example_1_7_4_i_SL3Z⟩

end Papers.DixmierSpectra260926319v2.Certificate
