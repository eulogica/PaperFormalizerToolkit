module
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectTopology
public import Papers.PedersenFellMooreRanks.Helpers.CircleCharacterRepresentation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuity of actual little-group induction on a fixed stabilizer stratum

The covariant Hilbert carrier is fixed while the character varies. Its finite coordinate
formula proves strong continuity, and a finite-dimensional inducing carrier gives continuity
in operator norm. These are proved operator facts, separate from dual convergence.
-/

@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
universe u
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F) (H : Subgroup F) (σ : GroupUnitaryRepresentation H)

/-- For [an abelian group](hyp:B), [a finite acting group](hyp:F), [a continuous action](hyp:φ),
and [a subgroup of the acting group](hyp:H), the [fixed-subgroup character space](goal)
consists of characters fixed by every element of that subgroup. -/
abbrev fixedStabilizerCharacters :=
  {x : SemidirectCharacters B F φ // H ≤ semidirectStabilizer B F φ x}

/-- For [an abelian group](hyp:B), [a finite acting group](hyp:F), [a continuous action](hyp:φ),
[a subgroup](hyp:H), [a unitary subgroup representation](hyp:σ), [a character fixed by the
subgroup](hyp:x), and [a semidirect-product element](hyp:g), the [induction operator](goal)
is the action of that element on the covariant function space. -/
noncomputable def fixedStabilizerInductionOperator
    (x : fixedStabilizerCharacters B F φ H) (g : SemidirectGroup B F φ) :
    inducedCovariantSpace F H σ →L[ℂ] inducedCovariantSpace F H σ :=
  Classical.choose (littleGroupAction_exists B F φ x.1 H σ x.2) g

omit [DiscreteTopology F] in
/-- If [every coordinate of a map into the square-summable function space on a finite group
is continuous](hyp:hf), [the map itself is continuous](goal). -/
lemma induction_continuous_lp_coordinates {Y : Type*} [TopologicalSpace Y]
    (f : Y → lp (fun _ : F ↦ σ.H) 2) (hf : ∀ a : F, Continuous (fun y ↦ f y a)) :
    Continuous f := by
  classical
  let := Fintype.ofFinite F
  have hsum : f = fun y ↦ ∑ a : F, lp.single 2 a (f y a) := by
    funext y
    symm
    simpa only [tsum_fintype] using (lp.hasSum_single (by norm_num) (f y)).tsum_eq
  rw [hsum]
  exact continuous_finsetSum Finset.univ fun a _ ↦
    (lp.singleContinuousLinearMap ℂ (fun _ : F ↦ σ.H) 2 a).continuous.comp (hf a)

/-- [Applying a fixed semidirect-product element to a fixed covariant vector in the induced
representation varies continuously as the inducing character varies among characters fixed
by the subgroup](goal). -/
lemma littleGroupInduction_character_strongContinuous
    (g : SemidirectGroup B F φ) (ξ : inducedCovariantSpace F H σ) :
    Continuous (fun x : fixedStabilizerCharacters B F φ H ↦
      (littleGroupInduction B F φ x.1 H σ x.2).op g ξ) := by
  apply continuous_induced_rng.mpr
  apply induction_continuous_lp_coordinates F H σ
  intro a
  change Continuous (fun x : fixedStabilizerCharacters B F φ H ↦
    ((littleGroupInduction B F φ x.1 H σ x.2).op g ξ).1 a)
  have heq : (fun x : fixedStabilizerCharacters B F φ H ↦
      ((littleGroupInduction B F φ x.1 H σ x.2).op g ξ).1 a) =
      (fun x : fixedStabilizerCharacters B F φ H ↦
        (x.1 (φ.1 a⁻¹ g.left) : ℂ) • ξ.1 (g.right⁻¹ * a)) := by
    funext x
    exact (Classical.choose_spec (littleGroupAction_exists B F φ x.1 H σ x.2)).2.2 g ξ a
  rw [heq]
  exact ((semidirectCharacterEval_continuous B F φ _).comp continuous_subtype_val).smul
    continuous_const

/-- When the inducing representation space is finite-dimensional, [the covariant function
space on the finite group is also finite-dimensional](goal). -/
lemma inductionContinuity_carrier_finiteDimensional [FiniteDimensional ℂ σ.H] :
    FiniteDimensional ℂ (inducedCovariantSpace F H σ) := by
  classical
  let := Fintype.ofFinite F
  let : FiniteDimensional ℂ (F → σ.H) := inferInstance
  let inc : lp (fun _ : F ↦ σ.H) 2 →ₗ[ℂ] (F → σ.H) :=
    { toFun := fun ξ ↦ ξ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let : FiniteDimensional ℂ (lp (fun _ : F ↦ σ.H) 2) :=
    FiniteDimensional.of_injective inc (fun _ _ h ↦ Subtype.ext h)
  infer_instance

/-- With a finite-dimensional inducing space, [the operator representing a fixed group element
depends continuously in operator norm on the character, among characters fixed by the
subgroup](goal). -/
lemma littleGroupInduction_character_opContinuous [FiniteDimensional ℂ σ.H]
    (g : SemidirectGroup B F φ) :
    Continuous (fun x : fixedStabilizerCharacters B F φ H ↦
      (show inducedCovariantSpace F H σ →L[ℂ] inducedCovariantSpace F H σ from
        (littleGroupInduction B F φ x.1 H σ x.2).op g)) := by
  let := inductionContinuity_carrier_finiteDimensional F H σ
  apply continuous_clm_apply.mpr
  exact littleGroupInduction_character_strongContinuous B F φ H σ g

/-- If [a sequence of characters fixed by the subgroup converges to another such character](hyp:hz),
then, for a finite-dimensional inducing space, [the induction operators at any fixed group
element converge in operator norm to the operator induced by the limiting character](goal). -/
lemma littleGroupInduction_character_opTendsto [FiniteDimensional ℂ σ.H]
    {z : ℕ → fixedStabilizerCharacters B F φ H} {x : fixedStabilizerCharacters B F φ H}
    (hz : Tendsto z atTop (𝓝 x))
    (g : SemidirectGroup B F φ) :
    Tendsto (fun i ↦ fixedStabilizerInductionOperator B F φ H σ (z i) g) atTop
      (𝓝 (fixedStabilizerInductionOperator B F φ H σ x g)) := by
  exact ((littleGroupInduction_character_opContinuous B F φ H σ g).tendsto x).comp hz

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology


universe v

set_option maxHeartbeats 1200000 in
/-- If [a sequence of characters converges](hyp:hz) and [every character in the sequence has
the same full stabilizer subgroup](hyp:hstab), [that subgroup fixes the limiting character,
and the induced operators converge on every covariant vector at every group element](goal). -/
-- @node: helper:fixed-subgroup-induction-retains-domain
lemma fixedSubgroupInduction_retains_domain
    (B F : Type v) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
    [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (φ : ContinuousFiniteAction B F) (H : Subgroup F)
    (σ : GroupUnitaryRepresentation H)
    {z : ℕ → SemidirectCharacters B F φ} {x : SemidirectCharacters B F φ}
    (hz : Tendsto z atTop (𝓝 x))
    (hstab : ∀ i, semidirectStabilizer B F φ (z i) = H) :
    ∃ hH : H ≤ semidirectStabilizer B F φ x,
      ∀ (g : SemidirectGroup B F φ) (ξ : inducedCovariantSpace F H σ),
      Tendsto (fun i ↦ (littleGroupInduction B F φ (z i) H σ
        (le_of_eq (hstab i).symm)).op g ξ) atTop
        (𝓝 ((littleGroupInduction B F φ x H σ hH).op g ξ)) := by
  obtain ⟨i, hi⟩ := (semidirectStabilizer_eventually_le B F φ hz).exists
  have hH : H ≤ semidirectStabilizer B F φ x := by
    simpa only [hstab i] using hi
  let zH : ℕ → fixedStabilizerCharacters B F φ H :=
    fun i ↦ ⟨z i, le_of_eq (hstab i).symm⟩
  let xH : fixedStabilizerCharacters B F φ H := ⟨x, hH⟩
  have hzH : Tendsto zH atTop (𝓝 xH) := tendsto_subtype_rng.mpr hz
  refine ⟨hH, ?_⟩
  intro g ξ
  have ht := ((littleGroupInduction_character_strongContinuous B F φ H σ g ξ).tendsto xH).comp hzH
  refine Filter.Tendsto.congr' ?_ ht
  exact Filter.Eventually.of_forall fun i ↦ rfl

/-- If [a sequence of characters converges](hyp:hz) and [all its stabilizers equal the fixed
subgroup](hyp:hstab), then, for a character of that subgroup, [the subgroup fixes the limiting
character and the corresponding induced operators converge on every vector of the same
covariant Hilbert space at every group element](goal). -/
-- @node: fixedCharacterInduction_retains_domain
lemma fixedCharacterInduction_retains_domain
    (B F : Type) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
    [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (φ : ContinuousFiniteAction B F) (H : Subgroup F)
    (χ_C : PontryaginDual H) -- @realizes \chi_C(character on the fixed subgroup H)
    {z : ℕ → SemidirectCharacters B F φ} {x : SemidirectCharacters B F φ}
    (hz : Tendsto z atTop (𝓝 x))
    (hstab : ∀ i, semidirectStabilizer B F φ (z i) = H) :
    ∃ hH : H ≤ semidirectStabilizer B F φ x, -- @realizes H(fixed subgroup lies in limit stabilizer)
      ∀ (g : SemidirectGroup B F φ)
        (ξ : inducedCovariantSpace F H (circleCharacterUnitaryRepresentation χ_C)),
      Tendsto (fun i ↦
        (littleGroupInduction B F φ (z i) H (circleCharacterUnitaryRepresentation χ_C)
          (by rw [hstab i])).op g ξ) atTop
        (𝓝 ((littleGroupInduction B F φ x H
          (circleCharacterUnitaryRepresentation χ_C) hH).op g ξ)) := by
  exact fixedSubgroupInduction_retains_domain B F φ H
    (circleCharacterUnitaryRepresentation χ_C) hz hstab

end Papers.PedersenFellMooreRanks
