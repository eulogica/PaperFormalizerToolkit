module

public import Papers.DixmierSpectra260926319v2.Certificate.IdealisticEmbedding
public import Papers.DixmierSpectra260926319v2.Certificate.NuclearCollapse
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateOrbitPublishedResults
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedSeparability
public import Papers.DixmierSpectra260926319v2.Certificate.SacksIncidence

/-!
# The negative solution under the reading principle of the Sacks model

Theorem A of the paper says that the question whether all simple separable C*-algebras that are not
of type I have isomorphic spectra, as measurable spaces, is independent of ZFC. The continuum
hypothesis gives a positive answer. This file proves the negative half in the following form. The
reading principle `SacksReading` implies that the spectrum of the full C*-algebra of the free group
on countably many generators is not isomorphic to the spectrum of any separable nuclear C*-algebra
(`SacksReading.not_spectrumMeasurableEquiv_nuclear`). So the CAR algebra and the simple algebra U
with a universal spectrum have different spectra, although they are separable, unital, simple and
not of type I (`SacksReading.not_spectrumMeasurableEquiv_universalSimpleAlgebra_car`). A model of
ZFC in which the reading principle holds is constructed in
`Toolkit.Foundations.SetTheory.SacksModel`, see `SacksConsistency`.

The proof is `isEmpty_quotientEquiv_of_sacksReading` for the free action of SL₃(ℤ) on its dyadic
completion K. The product of the equality of the Cantor space C and the orbit relation reduces to
the equivalence of pure states of the crossed product of C(C × K), hence to that of the free group
C*-algebra. The orbit relation doesn't reduce to the equivalence of pure states of a nuclear
algebra, by property (T). -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Foundations.Topology Toolkit.Foundations.Operator.Nuclearity
open Toolkit.Tricks.Analysis.Normed DiscreteFullGroupCStar

universe u

attribute [local instance] weakDualBorel borelSpace_weakDualBorel polishSpace_pureStateWeakStar

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- Let a countable group act on a compact metrizable space K by homeomorphisms, and
[freely](hyp:hFree). [The product of the equality of the Cantor space and the orbit relation is
Borel reducible to the equivalence of the pure states of C*(F)](goal), for the free group F on
countably many generators. -/
theorem exists_reduction_prod_orbit_freeCStar {Γ K : Type} [Group Γ] [Countable Γ]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] [MulAction Γ K] [ContinuousConstSMul Γ K]
    (hFree : ∀ (g : Γ) (x : K), g • x = x → g = 1) :
    ∃ a : (ℕ → Bool) × K → {p : WeakDual ℂ FreeCStar.{0} // IsPureState p}, Measurable a ∧
      ∀ p q, pureStateGNSEquivalent (a p) (a q) ↔ p.1 = q.1 ∧ ∃ g : Γ, g • p.2 = q.2 := by
  classical
  let _ : MulAction Γ ((ℕ → Bool) × K) :=
    { smul := fun g p ↦ (p.1, g • p.2)
      one_smul := fun p ↦ Prod.ext rfl (one_smul Γ p.2)
      mul_smul := fun g g' p ↦ Prod.ext rfl (mul_smul g g' p.2) }
  have : ContinuousConstSMul Γ ((ℕ → Bool) × K) :=
    ⟨fun g ↦ continuous_fst.prodMk ((continuous_const_smul g).comp continuous_snd)⟩
  have hFree' (x : (ℕ → Bool) × K) (g : Γ) (h : g • x = x) : g = 1 :=
    hFree g x.2 (congrArg Prod.snd h)
  have : SeparableSpace (ReducedPointCrossedProduct Γ ((ℕ → Bool) × K)) :=
    reducedPointCrossedProduct_separableSpace
  obtain ⟨f, hf, hfE⟩ :=
    (spectrumBorelEmbeds_freeCStar (ReducedPointCrossedProduct Γ ((ℕ → Bool) × K))).borelReduces
  refine ⟨fun x ↦ f (reducedPointCrossedPureState x (hFree' x)),
    hf.comp (continuous_reducedPointCrossedPureState hFree').measurable, fun p q ↦ ?_⟩
  rw [← hfE, reducedPointCrossedPureState_gnsEquivalent_iff_orbit, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨show (g • p).1 = q.1 from congrArg Prod.fst hg, g, congrArg Prod.snd hg⟩,
    fun ⟨h, g, hg⟩ ↦ ⟨g, Prod.ext h hg⟩⟩

attribute [local instance] sl3DyadicCollapseAction sl3DyadicCollapseContinuousAction
  sl3DyadicCollapseGroupCountable

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- **The negative half of Theorem A**: under [the reading principle of the iterated Sacks
model](hyp:hR), [the spectrum of C*(F), for the free group F on countably many generators, is not
isomorphic, as a measurable space, to the spectrum of a separable C*-algebra D](goal) such that [the
equivalence of the pure states of D is Borel reducible to that of the pure states of the CAR
algebra](hyp:hD). -/
theorem _root_.Toolkit.Foundations.Topology.SacksReading.not_spectrumMeasurableEquiv
    (hR : SacksReading) {D : Type u} [NonUnitalCStarAlgebra D] [SeparableSpace D]
    (hD : BorelReduces (pureStateGNSEquivalent (A := D))
      (pureStateGNSEquivalent (A := CARAlgebra))) :
    ¬ SpectrumMeasurableEquiv FreeCStar.{0} D := by
  let K := SL3DyadicCompletion
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace K := inferInstance
  obtain ⟨a, ha, haE⟩ := exists_reduction_prod_orbit_freeCStar
    (fun g x ↦ sl3DyadicCompactAction.1 g x : ∀ (g : SL3Integer) (x : K), g • x = x → g = 1)
  obtain ⟨C, hC, hCE⟩ := farah_proposition_7_pure_state_equivalence_closed_cover (B := D)
  obtain ⟨_, _, hProb, _⟩ := sl3DyadicCompactAction
  let _ : IsProbabilityMeasure (compactNormalizedHaar K) := hProb
  have hnot : ¬ BorelReduces (fun x y : K ↦ y ∈ MulAction.orbit SL3Integer x)
      (pureStateGNSEquivalent (A := D)) :=
    ((sl3Dyadic_collapsingMeasure hasTraceAveraging_car).of_borelReduces hD
      pureStateGNSEquivalent_equivalence).not_borelReduces pureStateGNSEquivalent_equivalence
  rintro ⟨h⟩
  exact (isEmpty_quotientEquiv_of_sacksReading (F := pureStateGNSSetoid D) hR
    (fun g : SL3Integer ↦ (continuous_const_smul g).measurable)
    (pureStateGNSBorelPresentation FreeCStar.{0}) hC
    (fun y y' ↦ by
      have h1 := Set.ext_iff.1 hCE (y, y')
      rw [mem_iUnion] at h1
      exact h1)
    (stronglyIdealistic_pureStateGNSSetoid_nonUnital D) ha haE hnot).false h

namespace SacksReading

open Toolkit.Foundations.Topology.SacksReading

variable (hR : SacksReading)

include hR

/-- **Nuclear algebras**: under [the reading principle of the iterated Sacks model](hyp:hR), [the
spectrum of C*(F) is not isomorphic to the spectrum of any separable C*-algebra](goal) [with the
completely positive approximation property](hyp:hD). -/
theorem not_spectrumMeasurableEquiv_nuclear {D : Type u} [NonUnitalCStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [SeparableSpace D] (hD : CompletelyPositiveApproximationProperty D) :
    ¬ SpectrumMeasurableEquiv FreeCStar.{0} D :=
  hR.not_spectrumMeasurableEquiv (borelReduces_car_of_nuclear hD)

/-- Under [the reading principle](hyp:hR), [the spectra of C*(F) and of the CAR algebra are not
isomorphic](goal). -/
theorem not_spectrumMeasurableEquiv_freeCStar_car :
    ¬ SpectrumMeasurableEquiv FreeCStar.{0} CARAlgebra :=
  hR.not_spectrumMeasurableEquiv ⟨id, measurable_id, fun _ _ ↦ Iff.rfl⟩

/-- **A negative answer to the question of Dixmier for measurable spectra**: under [the reading
principle](hyp:hR), [the simple algebra U with a universal spectrum and the CAR algebra have
different spectra](goal). -/
theorem not_spectrumMeasurableEquiv_universalSimpleAlgebra_car :
    ¬ SpectrumMeasurableEquiv UniversalSimpleAlgebra CARAlgebra := fun h ↦
  not_spectrumMeasurableEquiv_freeCStar_car hR ((measurable_dixmier_tfae.out 4 3).1 h)

/-- Under [the reading principle](hyp:hR), [there are separable unital simple C*-algebras not of
type I whose spectra are not isomorphic as measurable spaces](goal). -/
theorem exists_simple_not_spectrumMeasurableEquiv :
    ∃ (A B : Type) (_ : CStarAlgebra A) (_ : CStarAlgebra B), SeparableSpace A ∧ SeparableSpace B ∧
      IsTopologicallySimpleCStarAlgebra A ∧ IsTopologicallySimpleCStarAlgebra B ∧
      ¬ IsTypeI A ∧ ¬ IsTypeI B ∧ ¬ SpectrumMeasurableEquiv A B :=
  ⟨UniversalSimpleAlgebra, CARAlgebra, inferInstance, inferInstance, inferInstance, inferInstance,
    universalSimpleAlgebra_simple, carAlgebra_simple, universalSimpleAlgebra_not_isTypeI,
    carAlgebra_not_isTypeI, not_spectrumMeasurableEquiv_universalSimpleAlgebra_car hR⟩

end SacksReading

end Papers.DixmierSpectra260926319v2.Certificate
