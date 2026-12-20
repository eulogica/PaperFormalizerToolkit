module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeOmegaSpikeBounded

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology TopologicalSpace
open scoped Ordinal ENNReal

noncomputable section

local notation "sω" => spikeCofinalSystem

/-- The simplified spaces with uniform boundedness of the actual earlier norms. -/
def OmegaBoundedSummable :=
  {x : OmegaBoundedBefore // x.val ∈ omegaSpikeSummableRows}

def OmegaBoundedVariation :=
  {x : OmegaBoundedBefore // x.val ∈ omegaSpikeVariationRows}

abbrev OmegaRealL1 := lp (fun _ : ℕ ↦ ℝ) 1

def omegaTopSummable (x : OmegaBoundedSummable) : OmegaRealL1 :=
  ⟨omegaSpikeTopRow x.val.val, memℓp_gen (by
    have h : Summable (fun i ↦ ‖omegaSpikeTopRow x.val.val i‖) := x.property
    simpa using h)⟩

def omegaTopIncrement (x : OmegaSpikeBefore) (i : ℕ) : ℝ :=
  omegaSpikeTopRow x (i + 1) - omegaSpikeTopRow x i

def omegaTopVariation (x : OmegaBoundedVariation) : OmegaRealL1 :=
  ⟨omegaTopIncrement x.val.val, memℓp_gen (by simpa [omegaTopIncrement] using x.property.2)⟩

/-- The two proposed maximum metrics, induced by the uniform predecessor
coordinates and the corresponding summability or variation coordinates. -/
instance : MetricSpace OmegaBoundedSummable :=
  MetricSpace.induced
    (fun x ↦ (omegaBoundedStages x.val, omegaTopSummable x))
    (fun _ _ h ↦ Subtype.ext (omegaBoundedStages_injective (congrArg Prod.fst h)))
    inferInstance

instance : MetricSpace OmegaBoundedVariation :=
  MetricSpace.induced
    (fun x ↦ (omegaBoundedStages x.val, omegaTopVariation x))
    (fun _ _ h ↦ Subtype.ext (omegaBoundedStages_injective (congrArg Prod.fst h)))
    inferInstance

theorem omegaL1Dist (x y : OmegaRealL1) :
    dist x y = ∑' i, ‖x i - y i‖ := by
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp

theorem omegaSummable_dist_eq (x y : OmegaBoundedSummable) :
    dist x y = max
      (⨆ δ : OmegaLowerRank, prescribedNorm sω
        (differenceTree sω (beforeInclusion sω δ x.val.val) (beforeInclusion sω δ y.val.val)))
      (∑' i, ‖omegaSpikeTopRow x.val.val i - omegaSpikeTopRow y.val.val i‖) := by
  change max (dist (omegaBoundedStages x.val) (omegaBoundedStages y.val))
    (dist (omegaTopSummable x) (omegaTopSummable y)) = _
  rw [omegaBoundedStages_dist, omegaL1Dist]
  rfl

theorem omegaVariation_dist_eq (x y : OmegaBoundedVariation) :
    dist x y = max
      (⨆ δ : OmegaLowerRank, prescribedNorm sω
        (differenceTree sω (beforeInclusion sω δ x.val.val) (beforeInclusion sω δ y.val.val)))
      (∑' i, ‖omegaTopIncrement x.val.val i - omegaTopIncrement y.val.val i‖) := by
  change max (dist (omegaBoundedStages x.val) (omegaBoundedStages y.val))
    (dist (omegaTopVariation x) (omegaTopVariation y)) = _
  rw [omegaBoundedStages_dist, omegaL1Dist]
  rfl

/-- The weighted spike representations of bounded scalar sequences in both spaces. -/
def omegaBoundedSpikeSummable (a : OmegaBoundedScalars) : OmegaBoundedSummable :=
  ⟨omegaBoundedSpikeMap a, by
    change Summable (fun i ↦ ‖omegaSpikeTopRow (omegaBoundedSpikeMap a).val i‖)
    simp [omegaBoundedSpikeTop_zero]⟩

def omegaBoundedSpikeVariation (a : OmegaBoundedScalars) : OmegaBoundedVariation :=
  ⟨omegaBoundedSpikeMap a, by
    change Tendsto (omegaSpikeTopRow (omegaBoundedSpikeMap a).val) atTop (𝓝 0) ∧
      Summable (fun i ↦ ‖omegaTopIncrement (omegaBoundedSpikeMap a).val i‖)
    rw [omegaBoundedSpikeTop_zero]
    exact ⟨tendsto_const_nhds, by simp [omegaTopIncrement, omegaBoundedSpikeTop_zero]⟩⟩

theorem omegaBoundedSpikeSummable_isometry : Isometry omegaBoundedSpikeSummable := by
  apply Isometry.of_dist_eq
  intro a b
  rw [omegaSummable_dist_eq]
  rw [← omegaBoundedStages_dist]
  change max (dist (omegaBoundedStages (omegaBoundedSpikeMap a))
    (omegaBoundedStages (omegaBoundedSpikeMap b))) (∑' i, ‖omegaSpikeTopRow (omegaBoundedSpikeMap a).val i -
    omegaSpikeTopRow (omegaBoundedSpikeMap b).val i‖) = _
  rw [omegaBoundedSpike_dist]
  simp [omegaBoundedSpikeTop_zero, dist_nonneg]

theorem omegaBoundedSpikeVariation_isometry : Isometry omegaBoundedSpikeVariation := by
  apply Isometry.of_dist_eq
  intro a b
  rw [omegaVariation_dist_eq]
  rw [← omegaBoundedStages_dist]
  change max (dist (omegaBoundedStages (omegaBoundedSpikeMap a))
    (omegaBoundedStages (omegaBoundedSpikeMap b))) (∑' i, ‖omegaTopIncrement (omegaBoundedSpikeMap a).val i -
    omegaTopIncrement (omegaBoundedSpikeMap b).val i‖) = _
  rw [omegaBoundedSpike_dist]
  simp [omegaTopIncrement, omegaBoundedSpikeTop_zero, dist_nonneg]

/-- The binary sequences form an uncountable 1-separated family in real ℓ∞. -/
def omegaBooleanScalars (b : ℕ → Bool) : OmegaBoundedScalars :=
  BoundedContinuousFunction.mkOfDiscrete (fun i ↦ if b i then 1 else 0) 1 (by
    intro i j
    cases b i <;> cases b j <;> simp [Real.dist_eq])

theorem omegaBooleanScalars_separated {b c : ℕ → Bool} (h : b ≠ c) :
    1 ≤ dist (omegaBooleanScalars b) (omegaBooleanScalars c) := by
  have hDiff : ∃ k, b k ≠ c k := by
    by_contra! hEq
    exact h (funext hEq)
  obtain ⟨k, hk⟩ := hDiff
  refine le_trans ?_ (BoundedContinuousFunction.dist_coe_le_dist k)
  change 1 ≤ dist (if b k then (1 : ℝ) else 0) (if c k then (1 : ℝ) else 0)
  cases hb : b k <;> cases hc : c k <;> simp [hb, hc, Real.dist_eq] at hk ⊢

theorem not_separableSpace_omegaBoundedScalars : ¬ SeparableSpace OmegaBoundedScalars := by
  intro h
  let : SeparableSpace OmegaBoundedScalars := h
  let R := range omegaBooleanScalars
  let : DiscreteTopology R := DiscreteTopology.of_forall_le_dist (r := 1) zero_lt_one (by
    intro x y hxy
    obtain ⟨b, hb⟩ := x.property
    obtain ⟨c, hc⟩ := y.property
    have hbc : b ≠ c := by
      intro he
      exact hxy (Subtype.ext (hb.symm.trans ((congrArg omegaBooleanScalars he).trans hc)))
    change 1 ≤ dist x.val y.val
    rw [← hb, ← hc]
    exact omegaBooleanScalars_separated hbc)
  let : Countable R := separableSpace_iff_countable.mp inferInstance
  let e (b : ℕ → Bool) : R := ⟨omegaBooleanScalars b, mem_range_self b⟩
  have hE : Function.Injective e := by
    intro b c he
    by_contra hbc
    have hEq : omegaBooleanScalars b = omegaBooleanScalars c := congrArg Subtype.val he
    have hDist := omegaBooleanScalars_separated hbc
    rw [hEq, dist_self] at hDist
    norm_num at hDist
  let : Countable (ℕ → Bool) := hE.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun i ↦ !(f i i))
  have hContra : f n n = !(f n n) := congrFun hn n
  cases hv : f n n <;> simp [hv] at hContra

/-- With the proposed norm, each simplified top-row space has an isometric
copy of real ℓ∞ and consequently fails separability. -/
theorem omegaSpike_simplified_spaces_nonseparable :
    (∃ f : OmegaBoundedScalars → OmegaBoundedSummable, Isometry f) ∧
      (∃ f : OmegaBoundedScalars → OmegaBoundedVariation, Isometry f) ∧
      ¬ SeparableSpace OmegaBoundedSummable ∧ ¬ SeparableSpace OmegaBoundedVariation := by
  refine ⟨⟨_, omegaBoundedSpikeSummable_isometry⟩, ⟨_, omegaBoundedSpikeVariation_isometry⟩, ?_, ?_⟩
  · intro h
    let : SeparableSpace OmegaBoundedSummable := h
    exact not_separableSpace_omegaBoundedScalars
      omegaBoundedSpikeSummable_isometry.isEmbedding.separableSpace
  · intro h
    let : SeparableSpace OmegaBoundedVariation := h
    exact not_separableSpace_omegaBoundedScalars
      omegaBoundedSpikeVariation_isometry.isEmbedding.separableSpace

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
