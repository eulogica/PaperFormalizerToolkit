module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFrechetStageModels

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology CanonicalModels

universe u

variable (s : CofinalSystem) {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α γ : CountableOrdinal}

abbrev SmallLowerRank (γ : CountableOrdinal) := Shrink.{0} (LowerRank γ)

noncomputable def lowerRankOfSmall {γ : CountableOrdinal} (δ : SmallLowerRank γ) : LowerRank γ :=
  (equivShrink (LowerRank γ)).symm δ

local instance (γ : CountableOrdinal) : Countable (SmallLowerRank γ) :=
  (equivShrink (LowerRank γ)).symm.injective.countable

/-- A leaf assignment and an actual compatible row model at each stage below γ. -/
abbrev LinearBeforeCoordinates :=
  s.Ambient α Z ×
    ((δ : SmallLowerRank γ) → s.linearStageModel (Z := Z) (α := α) (γ := (lowerRankOfSmall δ).val))

/-- The strict projective intersection is presented by the closed linear equations
equating each lower coordinate's projected leaf assignment with the common one. -/
noncomputable def linearBeforeModel : Submodule ℝ (s.LinearBeforeCoordinates (Z := Z) (α := α) (γ := γ)) where
  carrier := {z | ∀ δ : SmallLowerRank γ, s.linearStageLeaf (z.2 δ) = z.1}
  zero_mem' := by
    intro δ
    exact (s.linearStageLeaf (Z := Z) (α := α) (γ := (lowerRankOfSmall δ).val)).map_zero
  add_mem' := by
    intro x y hx hy δ
    change s.linearStageLeaf (x.2 δ + y.2 δ) = x.1 + y.1
    rw [map_add, hx δ, hy δ]
  smul_mem' := by
    intro t x hx δ
    change s.linearStageLeaf (t • x.2 δ) = t • x.1
    rw [map_smul, hx δ]

theorem isClosed_linearBeforeModel :
    IsClosed (s.linearBeforeModel (Z := Z) (α := α) (γ := γ) :
      Set (s.LinearBeforeCoordinates (Z := Z) (α := α) (γ := γ))) := by
  change IsClosed {z : s.LinearBeforeCoordinates (Z := Z) (α := α) (γ := γ) |
    ∀ δ : SmallLowerRank γ, s.linearStageLeaf (z.2 δ) = z.1}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun δ ↦ isClosed_eq
    ((s.linearStageLeaf (γ := (lowerRankOfSmall δ).val)).continuous.comp
      ((continuous_apply δ).comp continuous_snd))
    continuous_fst

def linearBeforeLeaf : s.linearBeforeModel (Z := Z) (α := α) (γ := γ) →L[ℝ] s.Ambient α Z where
  toFun z := z.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp continuous_subtype_val

theorem linearBeforeLeaf_injective :
    Function.Injective (s.linearBeforeLeaf (Z := Z) (α := α) (γ := γ)) := by
  intro x y h
  change x.val.1 = y.val.1 at h
  apply Subtype.ext
  refine Prod.ext h (funext fun δ ↦ s.linearStageLeaf_injective ?_)
  exact (x.property δ).trans (h.trans (y.property δ).symm)

/-- This is the literal P-before carrier, including γ = 0. -/
theorem range_linearBeforeLeaf :
    Set.range (s.linearBeforeLeaf (Z := Z) (α := α) (γ := γ)) =
      s.beforeCarrier (G := Multiplicative Z) γ.val := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine (s.mem_beforeCarrier_iff _ γ.val).mpr fun δ hδ ↦ ?_
    change z.val.1 ∈ s.stageCarrier (G := Multiplicative Z) δ
    let d : SmallLowerRank γ := equivShrink (LowerRank γ) ⟨δ, hδ⟩
    have hStage : z.val.1 ∈ s.stageCarrier (G := Multiplicative Z) (lowerRankOfSmall d).val := by
      rw [← s.range_linearStageLeaf (Z := Z) (α := α)]
      exact ⟨z.val.2 d, z.property d⟩
    simpa only [d, lowerRankOfSmall, Equiv.symm_apply_apply] using hStage
  · intro hx
    let z : s.LinearBeforeCoordinates (Z := Z) (α := α) (γ := γ) :=
      (x, fun δ ↦ s.stageToCompatible (G := Multiplicative Z) ⟨x,
        (s.mem_stageSubgroup (G := Multiplicative Z) x _).mpr
          ((s.mem_beforeCarrier_iff (G := Multiplicative Z) x γ.val).mp hx _
            (lowerRankOfSmall δ).property)⟩)
    exact ⟨⟨z, fun _ ↦ rfl⟩, rfl⟩

/-- The Fréchet structure uses the original lower-stage product uniformity. -/
noncomputable def separableFrechetBeforeModel [CompleteSpace Z] [SecondCountableTopology Z] :
    SeparableFrechetSpace.{u} := by
  letI (δ : SmallLowerRank γ) : IsUniformAddGroup
      (s.linearStageModel (Z := Z) (α := α) (γ := (lowerRankOfSmall δ).val)) :=
    IsUniformInducing.isUniformAddGroup (s.linearStageModel (Z := Z) (α := α)
      (γ := (lowerRankOfSmall δ).val)).subtype.toAddMonoidHom ⟨rfl⟩
  letI (δ : SmallLowerRank γ) : CompleteSpace
      (s.linearStageModel (Z := Z) (α := α) (γ := (lowerRankOfSmall δ).val)) :=
    (s.isClosed_linearStageModel (Z := Z) (α := α) (γ := (lowerRankOfSmall δ).val)).completeSpace_coe
  letI (δ : SmallLowerRank γ) : PolishSpace
      (s.linearStageModel (Z := Z) (α := α) (γ := (lowerRankOfSmall δ).val)) :=
    (s.isClosed_linearStageModel (Z := Z) (α := α) (γ := (lowerRankOfSmall δ).val)).polishSpace
  exact closedSubmoduleFrechetModel
    (E := s.LinearBeforeCoordinates (Z := Z) (α := α) (γ := γ))
    (s.linearBeforeModel (Z := Z) (α := α) (γ := γ))
    (s.isClosed_linearBeforeModel (Z := Z) (α := α) (γ := γ))

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
