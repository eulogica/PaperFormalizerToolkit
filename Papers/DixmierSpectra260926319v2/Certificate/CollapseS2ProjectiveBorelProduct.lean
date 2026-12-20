module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelAction

/-!
PF-029 candidate: identify the Borel sigma algebra of the product topology on the projective
unitary quotient and a Hilbert--Schmidt space with the product of their separate Borel sigma
algebras. The quotient factor is shown second countable by determining the strong topology on
unitaries from evaluations on a countable dense subset of the separable Hilbert space, then using
the open quotient map from PF-028.

The generic Borel-product result is stated for any Hilbert--Schmidt space supplied with an explicit
second-countability instance. This file does not yet prove second countability of canonical
`Schatten2 H`; the existing interface supplies no such instance. No quotient Borel cocycle over X
or induced L² representation is asserted here.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelProduct

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveAction
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelAction
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotientGroup
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology
open Toolkit.Foundations.Operator.Schatten
open Topology

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

local instance strongTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

/-- Evaluation of a unitary on a fixed countable dense subset of `H`. -/
def evalOnDense (D : Set H) (U : H ≃ₗᵢ[ℂ] H) : D → H := fun x => U x.1

/-- The topology induced by evaluations on the chosen dense subset. -/
@[instance_reducible]
def countableEvalTopology (D : Set H) : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (evalOnDense D) inferInstance

/-- The evaluation map into the countable product is continuous for the strong operator
topology. -/
theorem continuous_evalOnDense (D : Set H) :
    Continuous (evalOnDense D : (H ≃ₗᵢ[ℂ] H) → D → H) := by
  apply continuous_pi
  intro x
  exact strongUnitary_eval_continuous x.1

/-- If evaluations on a dense set converge, then evaluations at every vector are continuous on
the unitary space. The estimate uses that both operators are isometries. -/
theorem continuous_unitary_eval_of_dense (D : Set H) (hD : Dense D) (x : H) :
    @Continuous (H ≃ₗᵢ[ℂ] H) H (countableEvalTopology D) inferInstance
      (fun U => U x) := by
  letI : TopologicalSpace (H ≃ₗᵢ[ℂ] H) := countableEvalTopology D
  apply continuous_iff_continuousAt.2
  intro U₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨d, hd, hxd⟩ := hD.exists_dist_lt x hε3
  have heval : Continuous (evalOnDense D : (H ≃ₗᵢ[ℂ] H) → D → H) :=
    continuous_induced_dom (f := evalOnDense D)
  have hdEval : Continuous (fun U : H ≃ₗᵢ[ℂ] H => U d) := by
    change Continuous (fun U : H ≃ₗᵢ[ℂ] H =>
      (evalOnDense D U) (⟨d, hd⟩ : D))
    exact (continuous_apply (⟨d, hd⟩ : D)).comp heval
  have hclose : ∀ᶠ U in 𝓝 U₀, dist (U d) (U₀ d) < ε / 3 := by
    have ht := hdEval.tendsto U₀
    exact (Metric.tendsto_nhds.1 ht) (ε / 3) hε3
  filter_upwards [hclose] with U hU
  have hfirst : dist (U x) (U d) = dist x d := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, U.norm_map]
  have hlast : dist (U₀ d) (U₀ x) = dist d x := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, U₀.norm_map]
  calc
    dist (U x) (U₀ x) ≤
        dist (U x) (U d) + (dist (U d) (U₀ d) + dist (U₀ d) (U₀ x)) := by
      simpa [add_assoc] using dist_triangle4 (U x) (U d) (U₀ d) (U₀ x)
    _ < ε := by
      rw [hfirst, hlast]
      have hdx : dist d x < ε / 3 := by simpa [dist_comm] using hxd
      nlinarith [hxd, hdx, hU]

/-- The SOT topology on unitaries equals the topology induced by evaluations on a dense subset. -/
theorem strongTopology_eq_countableEvalTopology (D : Set H) (hD : Dense D) :
    strongTopology = countableEvalTopology D := by
  have hle : strongTopology ≤ countableEvalTopology D :=
    continuous_iff_le_induced.1 (continuous_evalOnDense D)
  have hge : countableEvalTopology D ≤ strongTopology := by
    letI : TopologicalSpace (H ≃ₗᵢ[ℂ] H) := countableEvalTopology D
    have hcont : Continuous (fun U : H ≃ₗᵢ[ℂ] H => strongUnitaryToPointwise U) := by
      apply PointwiseConvergenceCLM.continuous_of_continuous_eval
      intro x
      have hx := continuous_unitary_eval_of_dense D hD x
      convert hx using 1
      funext U
      change U x = U.toContinuousLinearEquiv x
      exact (congrFun (LinearIsometryEquiv.coe_toContinuousLinearEquiv (e := U)) x).symm
    exact continuous_iff_le_induced.1 hcont
  apply TopologicalSpace.ext
  funext s
  exact propext ⟨hge s, hle s⟩

/-- The strong topology on the unitary group is second countable when `H` is separable. -/
theorem secondCountable_strongUnitaryTopology (D : Set H) (hD : D.Countable)
    (hDense : Dense D) :
    @SecondCountableTopology (H ≃ₗᵢ[ℂ] H) strongTopology := by
  rw [strongTopology_eq_countableEvalTopology D hDense]
  letI : Countable D := hD.to_subtype
  exact TopologicalSpace.secondCountableTopology_induced
    (H ≃ₗᵢ[ℂ] H) (D → H) (evalOnDense D)

/-- The strong topology on unitaries is second countable for separable `H`. -/
theorem secondCountable_strongUnitaryTopology_of_separable :
    @SecondCountableTopology (H ≃ₗᵢ[ℂ] H) strongTopology := by
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense H
  exact secondCountable_strongUnitaryTopology D hD hDense

/-- The quotient topology on scalar-phase classes is second countable, since the quotient map is
open and the strong-topology unitary space is second countable. -/
theorem secondCountable_projectiveUnitary :
    SecondCountableTopology (ProjectiveUnitary (H := H)) := by
  letI : SecondCountableTopology (H ≃ₗᵢ[ℂ] H) :=
    secondCountable_strongUnitaryTopology_of_separable
  have hquot : Topology.IsQuotientMap
      (Quotient.mk (scalarPhaseSetoid (H := H)) :
        (H ≃ₗᵢ[ℂ] H) → ProjectiveUnitary (H := H)) :=
    isOpenQuotientMap_projectiveQuotientMk.isQuotientMap
  exact Topology.IsQuotientMap.secondCountableTopology hquot
    isOpenMap_projectiveQuotientMk

/-- The Borel sigma algebra on the product topology of projective unitaries and an S₂ space is
the product of the separate Borel sigma algebras. The projective factor is second countable; the
Hilbert--Schmidt factor is explicitly assumed second countable as a conservative generic interface.
Mathlib's `Prod.borelSpace` in fact only needs one factor to be second countable. -/
theorem borelProduct_eq (hs : HilbertSchmidtIdeal H)
    [SecondCountableTopology hs.Space] :
    MeasurableSpace.prod (borel (ProjectiveUnitary (H := H))) (borel hs.Space) =
      borel (ProjectiveUnitary (H := H) × hs.Space) := by
  letI : SecondCountableTopology (ProjectiveUnitary (H := H)) :=
    secondCountable_projectiveUnitary
  letI : MeasurableSpace (ProjectiveUnitary (H := H)) := borel _
  letI : MeasurableSpace hs.Space := borel _
  letI : BorelSpace (ProjectiveUnitary (H := H)) := ⟨rfl⟩
  letI : BorelSpace hs.Space := ⟨rfl⟩
  letI : MeasurableSpace (ProjectiveUnitary (H := H) × hs.Space) :=
    MeasurableSpace.prod (borel (ProjectiveUnitary (H := H))) (borel hs.Space)
  letI : SecondCountableTopologyEither (ProjectiveUnitary (H := H)) hs.Space :=
    ⟨Or.inl inferInstance⟩
  letI : BorelSpace (ProjectiveUnitary (H := H) × hs.Space) := Prod.borelSpace
  exact BorelSpace.measurable_eq

/-- Separately Borel maps into the projective quotient and S₂ space can be composed with the
projective conjugation action. The source uses the product of their separate Borel sigma
algebras, identified above with the Borel sigma algebra of the product topology. -/
theorem measurable_projectiveConjugation_of_separatelyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (hs : HilbertSchmidtIdeal H)
    [SecondCountableTopology hs.Space]
    (q : Ω → ProjectiveUnitary (H := H)) (v : Ω → hs.Space)
    (hq : @Measurable Ω (ProjectiveUnitary (H := H)) ‹MeasurableSpace Ω›
      (borel (ProjectiveUnitary (H := H))) q)
    (hv : @Measurable Ω hs.Space ‹MeasurableSpace Ω› (borel hs.Space) v) :
    @Measurable Ω hs.Space ‹MeasurableSpace Ω› (borel hs.Space)
      (fun ω => projectiveConjugationIsometryEquiv hs (q ω) (v ω)) := by
  have haction : @Measurable (ProjectiveUnitary (H := H) × hs.Space) hs.Space
      (MeasurableSpace.prod (borel (ProjectiveUnitary (H := H))) (borel hs.Space))
      (borel hs.Space)
      (fun p : ProjectiveUnitary (H := H) × hs.Space =>
        projectiveConjugationIsometryEquiv hs p.1 p.2) := by
    rw [borelProduct_eq hs]
    exact measurable_projectiveConjugation_hs hs
  exact haction.comp (hq.prodMk hv)

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelProduct

end
