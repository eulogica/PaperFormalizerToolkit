module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStagePolish

/-!
# The actual closed projective model of P_<gamma

A point is an ambient leaf assignment together with one compatible closed stage-row
model for every delta < gamma. Every stage leaf projection must equal that same
ambient assignment. Countability of the full lower ordinal interval is proved;
completeness refers to the inherited product uniformity, not a chosen replacement.
The source projective/q_u topology and CLI bridges are separate obligations.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Cardinal
open scoped Cardinal Ordinal

/-- The full set of lower ranks, with no cofinal subset substituted for the source family. -/
abbrev LowerRank (γ : CountableOrdinal) := Set.Iio γ.val

instance lowerRankCountable (γ : CountableOrdinal) : Countable (LowerRank γ) := by
  have hc := γ.property
  rw [Cardinal.lt_omega_iff_card_lt, Cardinal.lt_aleph_one_iff] at hc
  apply Cardinal.mk_le_aleph0_iff.mp
  rw [Cardinal.mk_Iio_ordinal]
  exact Cardinal.lift_le_aleph0.mpr hc

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α γ : CountableOrdinal}

/-- Original ambient coordinate and all actual closed stage-row coordinates below gamma. -/
abbrev BeforeModel (α γ : CountableOrdinal) :=
  s.Ambient α G ×
    ((δ : LowerRank γ) → s.compatibleSubgroup (G := G) (α := α) (γ := δ.val))

/-- Every coordinate has the same literal leaf projection. -/
def BeforeCompatible (z : s.BeforeModel (G := G) α γ) : Prop :=
  ∀ δ : LowerRank γ, s.leafProjection (z.2 δ) = z.1

theorem isClosed_beforeCompatible :
    IsClosed {z : s.BeforeModel (G := G) α γ | s.BeforeCompatible z} := by
  simp only [BeforeCompatible, Set.ofPred_forall]
  apply isClosed_iInter
  intro δ
  exact isClosed_eq
    (s.continuous_leafProjection.comp ((continuous_apply δ).comp continuous_snd))
    continuous_fst

/-- The compatibility equalities are actual homomorphism equalities. -/
def beforeProjectiveGroup : Subgroup (s.BeforeModel (G := G) α γ) where
  carrier := {z | s.BeforeCompatible z}
  one_mem' := by intro δ; simp
  mul_mem' := by
    intro x y hx hy δ
    change s.leafProjection (x.2 δ * y.2 δ) = x.1 * y.1
    rw [map_mul, hx δ, hy δ]
  inv_mem' := by
    intro x hx δ
    change s.leafProjection ((x.2 δ)⁻¹) = x.1⁻¹
    rw [map_inv, hx δ]

instance closedStageComplete [CompleteSpace G] {β : Ordinal} :
    CompleteSpace (s.compatibleSubgroup (G := G) (α := α) (γ := β)) := by
  change CompleteSpace {z : s.RowModel α β G // s.Compatible z}
  infer_instance

/-- Completeness is for the actual inherited closed-subgroup product uniformity. -/
instance beforeProjectiveComplete [CompleteSpace G] :
    CompleteSpace (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) := by
  change CompleteSpace {z : s.BeforeModel (G := G) α γ // s.BeforeCompatible z}
  exact s.isClosed_beforeCompatible.completeSpace_coe

instance beforeProjectivePolish [CompleteSpace G] [SecondCountableTopology G] :
    PolishSpace (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) := by
  change PolishSpace {z : s.BeforeModel (G := G) α γ // s.BeforeCompatible z}
  exact s.isClosed_beforeCompatible.polishSpace

/-- The common ambient leaf assignment, with the actual inherited group operation. -/
def beforeProjection : s.beforeProjectiveGroup (G := G) (α := α) (γ := γ) →*
    s.Ambient α G where
  toFun z := z.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_beforeProjection :
    Continuous (s.beforeProjection (G := G) (α := α) (γ := γ)) :=
  continuous_fst.comp continuous_subtype_val

theorem beforeProjection_injective :
    Function.Injective (s.beforeProjection (G := G) (α := α) (γ := γ)) := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext h
  funext δ
  apply s.leafProjection_injective
  exact (x.property δ).trans (h.trans (y.property δ).symm)

/-- The range is the literal intersection carrier, including the zero-rank empty family. -/
theorem range_beforeProjection :
    Set.range (s.beforeProjection (G := G) (α := α) (γ := γ)) =
      s.beforeCarrier γ.val := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    apply (s.mem_beforeCarrier_iff _ γ.val).2
    intro δ hδ
    have hz := z.property (⟨δ, hδ⟩ : LowerRank γ)
    change z.val.1 ∈ s.stageCarrier δ
    rw [← hz]
    exact s.leafProjection_mem_stage (z.val.2 ⟨δ, hδ⟩)
  · intro hx
    let z : s.BeforeModel (G := G) α γ :=
      (x, fun δ : LowerRank γ ↦ s.stageToCompatible
        ⟨x, (s.mem_stageSubgroup x δ.val).2
          ((s.mem_beforeCarrier_iff x γ.val).1 hx δ.val δ.property)⟩)
    have hz : s.BeforeCompatible z := fun _ ↦ rfl
    exact ⟨⟨z, hz⟩, rfl⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
