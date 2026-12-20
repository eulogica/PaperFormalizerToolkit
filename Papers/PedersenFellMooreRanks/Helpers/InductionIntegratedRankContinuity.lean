module
public import Papers.PedersenFellMooreRanks.Helpers.InductionContinuity
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedOperatorContinuity
public import Papers.PedersenFellMooreRanks.Helpers.OperatorRankLowerSemicontinuity
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Integrated operator convergence for fixed stabilizers

Paper-owned checked proof helpers. No literature axiom is introduced.
-/

@[expose] public section


namespace Papers.PedersenFellMooreRanks.FiniteOperatorCoefficientConvergence
open Filter
open scoped Topology InnerProductSpace

/-- On a finite-dimensional complex Hilbert space, if [every matrix coefficient of a family
of operators converges along a filter to the corresponding coefficient of a fixed
operator](hyp:hcoeff), [the operators converge in operator norm to that fixed operator](goal). -/
lemma tendsto_clm_of_inner_tendsto
    {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (l : Filter J) (S : J → E →L[ℂ] E) (T : E →L[ℂ] E)
    (hcoeff : ∀ ξ η, Tendsto (fun j ↦ ⟪η, S j ξ⟫_ℂ) l (𝓝 ⟪η, T ξ⟫_ℂ)) :
    Tendsto S l (𝓝 T) := by
  let K : (E →L[ℂ] E) →ₗ[ℂ] (E → E → ℂ) := {
    toFun U ξ η := ⟪η, U ξ⟫_ℂ
    map_add' U V := by funext ξ η; exact inner_add_right _ _ _
    map_smul' c U := by funext ξ η; exact inner_smul_right _ _ _ }
  have hK : Function.Injective K := by
    intro U V hUV
    apply ContinuousLinearMap.ext
    intro ξ
    apply ext_inner_left ℂ
    intro η
    exact congrFun (congrFun hUV ξ) η
  have hemb := LinearMap.isClosedEmbedding_of_injective (f := K)
    (LinearMap.ker_eq_bot.mpr hK)
  apply hemb.isEmbedding.isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro ξ
  apply tendsto_pi_nhds.mpr
  exact hcoeff ξ

end Papers.PedersenFellMooreRanks.FiniteOperatorCoefficientConvergence



universe u v
namespace Papers.PedersenFellMooreRanks
open Filter
open scoped Topology InnerProductSpace
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- Suppose a sequence of operator homomorphisms and a limiting homomorphism on a
finite-dimensional Hilbert space [are unitary](hyp:hU), [act continuously on every
vector](hyp:hcont), and [converge on every vector at each group element](hyp:hR).
Then [their integrated operators at any fixed element of the full group C*-algebra converge
in operator norm to the limiting integrated operator](goal). -/
lemma integratedOperatorOn_full_opTendsto
    (R : Option ℕ → G →* (E →L[ℂ] E))
    (hU : ∀ i g, star (R i g) * R i g = 1 ∧ R i g * star (R i g) = 1)
    (hcont : ∀ i ξ, Continuous (fun g ↦ R i g ξ))
    (hR : ∀ g ξ, Tendsto (fun n ↦ R (some n) g ξ) atTop (𝓝 (R none g ξ)))
    (a : FullGroupCStarAlgebra G) :
    Tendsto (fun n ↦ integratedForm G
      (operatorRepresentationOn G E (R (some n)) (hU (some n)) (hcont (some n))) a)
      atTop (𝓝 (integratedForm G
        (operatorRepresentationOn G E (R none) (hU none) (hcont none)) a)) := by
  apply FiniteOperatorCoefficientConvergence.tendsto_clm_of_inner_tendsto
  exact integratedOperatorOn_full_coefficient_tendsto G E R hU hcont hR a

-- keep: Preserve the verified public integratedOperatorOn_eventually_finrank_range interface in InductionIntegratedRankContinuity from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- Suppose a sequence of operator homomorphisms and its limit on a finite-dimensional
Hilbert space [are unitary](hyp:hU), [act continuously on each vector](hyp:hcont), and
[converge on every vector at each group element](hyp:hR). Then [for any fixed full group
C*-algebra element, the rank of the limiting integrated operator is at most the ranks of
the sequence's integrated operators for all sufficiently large indices](goal). -/
lemma integratedOperatorOn_eventually_finrank_range
    (R : Option ℕ → G →* (E →L[ℂ] E))
    (hU : ∀ i g, star (R i g) * R i g = 1 ∧ R i g * star (R i g) = 1)
    (hcont : ∀ i ξ, Continuous (fun g ↦ R i g ξ))
    (hR : ∀ g ξ, Tendsto (fun n ↦ R (some n) g ξ) atTop (𝓝 (R none g ξ)))
    (a : FullGroupCStarAlgebra G) :
    ∀ᶠ n in atTop,
      Module.finrank ℂ (LinearMap.range (integratedForm G
        (operatorRepresentationOn G E (R none) (hU none) (hcont none)) a).toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range (integratedForm G
        (operatorRepresentationOn G E (R (some n)) (hU (some n))
          (hcont (some n))) a).toLinearMap) := by
  exact eventually_finrank_range_ge_of_tendsto (E := E) (F := E) atTop _ _
    (integratedOperatorOn_full_opTendsto G E R hU hcont hR a)

end Papers.PedersenFellMooreRanks




namespace Papers.PedersenFellMooreRanks
open Filter
open scoped Topology
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F) (H : Subgroup F) (σ : GroupUnitaryRepresentation H)
  [FiniteDimensional ℂ σ.H]

/-- If [characters fixed by a subgroup converge to another such character](hyp:hz), then,
for a finite-dimensional inducing representation, [the integrated induced operators at
each fixed group-algebra element converge in operator norm to the integrated operator
induced by the limiting character](goal). -/
lemma littleGroupInduction_integratedOpTendsto
    {z : ℕ → fixedStabilizerCharacters B F φ H} {x : fixedStabilizerCharacters B F φ H}
    (hz : Tendsto z atTop (𝓝 x)) (a : GroupAlgebra (SemidirectGroup B F φ)) :
    Tendsto (fun n ↦ (groupIntegratedRepresentation (SemidirectGroup B F φ)
      (littleGroupInduction B F φ (z n).1 H σ (z n).2)).ρ a)
      atTop (𝓝 ((groupIntegratedRepresentation (SemidirectGroup B F φ)
        (littleGroupInduction B F φ x.1 H σ x.2)).ρ a)) := by
  let G := SemidirectGroup B F φ
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let E := inducedCovariantSpace F H σ
  let : FiniteDimensional ℂ E := inductionContinuity_carrier_finiteDimensional F H σ
  let c : Option ℕ → fixedStabilizerCharacters B F φ H := fun i ↦ i.elim x z
  let rep (i : Option ℕ) : GroupUnitaryRepresentation G :=
    littleGroupInduction B F φ (c i).1 H σ (c i).2
  let R (i : Option ℕ) : G →* (E →L[ℂ] E) := {
    toFun := (rep i).op
    map_one' := (rep i).map_one
    map_mul' := (rep i).map_mul }
  have hU (i : Option ℕ) (g : G) :
      star (R i g) * R i g = 1 ∧ R i g * star (R i g) = 1 := (rep i).isUnitary g
  have hcont (i : Option ℕ) (ξ : E) : Continuous (fun g ↦ R i g ξ) :=
    (rep i).stronglyContinuous ξ
  have hR (g : G) (ξ : E) :
      Tendsto (fun n ↦ R (some n) g ξ) atTop (𝓝 (R none g ξ)) := by
    exact ((littleGroupInduction_character_strongContinuous B F φ H σ g ξ).tendsto x).comp hz
  have ht := integratedOperatorOn_full_opTendsto G E R hU hcont hR a
  change Tendsto (fun n ↦ integratedForm G (rep (some n)) a) atTop
    (𝓝 (integratedForm G (rep none) a))
  dsimp only [operatorRepresentationOn, R, rep, c] at ht ⊢
  exact ht

/-- If [characters fixed by a subgroup converge](hyp:hz) and the inducing representation is
finite-dimensional, [the rank of the limiting integrated induced operator at a fixed
group-algebra element is at most the ranks along the sequence for all sufficiently large
indices](goal). -/
lemma littleGroupInduction_eventually_finrank_range
    {z : ℕ → fixedStabilizerCharacters B F φ H} {x : fixedStabilizerCharacters B F φ H}
    (hz : Tendsto z atTop (𝓝 x)) (a : GroupAlgebra (SemidirectGroup B F φ)) :
    ∀ᶠ n in atTop,
      Module.finrank ℂ (LinearMap.range ((groupIntegratedRepresentation (SemidirectGroup B F φ)
        (littleGroupInduction B F φ x.1 H σ x.2)).ρ a).toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range ((groupIntegratedRepresentation (SemidirectGroup B F φ)
        (littleGroupInduction B F φ (z n).1 H σ (z n).2)).ρ a).toLinearMap) := by
  let E := inducedCovariantSpace F H σ
  let : FiniteDimensional ℂ E := inductionContinuity_carrier_finiteDimensional F H σ
  exact eventually_finrank_range_ge_of_tendsto (E := E) (F := E) atTop _ _
    (littleGroupInduction_integratedOpTendsto B F φ H σ hz a)

end Papers.PedersenFellMooreRanks





