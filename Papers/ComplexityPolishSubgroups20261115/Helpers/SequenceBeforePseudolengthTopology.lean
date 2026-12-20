module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforeTopology

/-!
# Exact strict-rank q_u topology on P_<gamma

The initial uniform-row topology uses every leaf and every positive node of rank
strictly below gamma. It is proved equal to the all-lower-stage projective topology.
The independently generated topology of all translated real q_u balls is then
identified through actual stage inclusions at each node's rank.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology TopologicalSpace
open scoped ENNReal Uniformity

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α γ : CountableOrdinal}

abbrev BeforeActiveNode (α γ : CountableOrdinal) :=
  {u : s.Node α // (s.level u).val ≠ 0 ∧ (s.level u).val < γ.val}

/-- The literal strict-rank initial uniform-row topology. -/
@[instance_reducible]
noncomputable def beforeUniformRowTopology :
    TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
  (⨅ z : s.Leaf α, induced
    (fun x : s.beforeSubgroup (G := G) (α := α) γ.val ↦ x.val z) inferInstance) ⊓
    ⨅ u : s.BeforeActiveNode α γ, induced
      (fun x : s.beforeSubgroup (G := G) (α := α) γ.val ↦
        UniformFun.ofFun (s.row x.val u.val u.property.1)) inferInstance

theorem continuous_beforeUniformLeaf (z : s.Leaf α) :
    @Continuous (s.beforeSubgroup (G := G) (α := α) γ.val) G
      s.beforeUniformRowTopology inferInstance (fun x ↦ x.val z) :=
  continuous_iff_le_induced.2 (inf_le_left.trans (iInf_le _ z))

theorem continuous_beforeUniformRow (u : s.BeforeActiveNode α γ) :
    @Continuous (s.beforeSubgroup (G := G) (α := α) γ.val) (UniformFun ℕ G)
      s.beforeUniformRowTopology inferInstance
      (fun x ↦ UniformFun.ofFun (s.row x.val u.val u.property.1)) :=
  continuous_iff_le_induced.2 (inf_le_right.trans (iInf_le _ u))

theorem continuous_beforeUniformAmbient :
    @Continuous (s.beforeSubgroup (G := G) (α := α) γ.val) (s.Ambient α G)
      s.beforeUniformRowTopology inferInstance (fun x ↦ x.val) := by
  let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
    s.beforeUniformRowTopology
  exact continuous_pi fun z ↦ s.continuous_beforeUniformLeaf z

theorem continuous_beforeUniformInclusion (δ : LowerRank γ) :
    @Continuous (s.beforeSubgroup (G := G) (α := α) γ.val)
      (s.stageSubgroup (G := G) (α := α) δ.val)
      s.beforeUniformRowTopology (s.stageTopology (G := G) (α := α) δ.val)
      (s.beforeInclusion (G := G) (α := α) δ) := by
  let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
    s.beforeUniformRowTopology
  change Continuous[inferInstance, s.stageTopology δ.val] (s.beforeInclusion δ)
  unfold stageTopology
  apply continuous_iff_coinduced_le.2
  apply le_inf
  · apply le_iInf
    intro z
    apply continuous_iff_coinduced_le.1
    apply continuous_induced_rng.2
    exact s.continuous_beforeUniformLeaf z
  · apply le_iInf
    intro u
    apply continuous_iff_coinduced_le.1
    apply continuous_induced_rng.2
    exact s.continuous_beforeUniformRow
      ⟨u.val, u.property.1, u.property.2.trans_lt δ.property⟩

/-- Every lower-stage row occurs in the strict-rank family, and conversely. -/
theorem beforeUniformRowTopology_eq_projective :
    s.beforeUniformRowTopology (G := G) (α := α) (γ := γ) =
      s.beforeProjectiveTopology := by
  apply le_antisymm
  · let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
      s.beforeUniformRowTopology
    apply le_inf
    · exact continuous_iff_le_induced.1 s.continuous_beforeUniformAmbient
    · apply le_iInf
      intro δ
      let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) δ.val) :=
        s.stageTopology δ.val
      exact continuous_iff_le_induced.1 (s.continuous_beforeUniformInclusion δ)
  · let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
      s.beforeProjectiveTopology
    apply le_inf
    · apply le_iInf
      intro z
      exact continuous_iff_le_induced.1
        ((continuous_apply z).comp s.continuous_beforeAmbient)
    · apply le_iInf
      intro u
      apply continuous_iff_le_induced.1
      let δ : LowerRank γ := ⟨(s.level u.val).val, u.property.2⟩
      let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) δ.val) :=
        s.stageTopology δ.val
      exact (s.continuous_stageRow (⟨u.val, u.property.1, le_rfl⟩ : s.ActiveNode α δ.val)).comp
        (s.continuous_beforeInclusion δ)

noncomputable def translatedBeforeNodeBalls (L : GroupNorm G) (u : s.Node α) :
    Set (Set (s.beforeSubgroup (G := G) (α := α) γ.val)) :=
  {U | ∃ c : s.beforeSubgroup (G := G) (α := α) γ.val, ∃ r : ℝ,
    0 < r ∧ U = {x | (s.nodePseudolength L (c⁻¹ * x).val u).toReal < r}}

/-- The topology defined independently by the source's translated strict-rank real q_u balls. -/
@[instance_reducible]
noncomputable def beforePseudolengthTopology (L : GroupNorm G) :
    TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
  generateFrom
    ((⋃ z : s.Leaf α, s.translatedBeforeNodeBalls L z.val) ∪
      ⋃ u : s.BeforeActiveNode α γ, s.translatedBeforeNodeBalls L u.val)

variable (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y))
include hL

theorem translatedBeforeLeafBall_eq_distanceBall
    (c : s.beforeSubgroup (G := G) (α := α) γ.val) (z : s.Leaf α) (r : ℝ) :
    {x : s.beforeSubgroup (G := G) (α := α) γ.val |
      (s.nodePseudolength L (c⁻¹ * x).val z.val).toReal < r} =
      {x | edist (x.val z) (c.val z) < ENNReal.ofReal r} := by
  ext x
  change (s.nodePseudolength L (c⁻¹ * x).val z.val).toReal < r ↔
    edist (x.val z) (c.val z) < ENNReal.ofReal r
  rw [s.nodePseudolength_leaf]
  have hd : ENNReal.ofReal (L ((c.val z)⁻¹ * x.val z)) =
      edist (x.val z) (c.val z) := by rw [edist_dist, dist_comm, hL]
  change (ENNReal.ofReal (L ((c.val z)⁻¹ * x.val z))).toReal < r ↔ _
  rw [hd]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top _ _)).symm

theorem translatedBeforeRowBall_eq_distanceBall
    (c : s.beforeSubgroup (G := G) (α := α) γ.val) (u : s.BeforeActiveNode α γ) (r : ℝ) :
    {x : s.beforeSubgroup (G := G) (α := α) γ.val |
      (s.nodePseudolength L (c⁻¹ * x).val u.val).toReal < r} =
      {x | edist (UniformFun.ofFun (s.row x.val u.val u.property.1))
        (UniformFun.ofFun (s.row c.val u.val u.property.1)) < ENNReal.ofReal r} := by
  ext x
  let δ : LowerRank γ := ⟨(s.level u.val).val, u.property.2⟩
  let a : s.ActiveNode α δ.val := ⟨u.val, u.property.1, le_rfl⟩
  let c' := s.beforeInclusion δ c
  let x' := s.beforeInclusion δ x
  change (s.nodePseudolength L (c'⁻¹ * x').val u.val).toReal < r ↔
    edist (UniformFun.ofFun (s.row x'.val u.val u.property.1))
      (UniformFun.ofFun (s.row c'.val u.val u.property.1)) < ENNReal.ofReal r
  exact (s.nodePseudolength_toReal_lt_iff L hL (c'⁻¹ * x') u.val le_rfl r).trans
    (by rw [s.rowPseudolength_difference_eq_edist L hL c' x' a])

theorem translatedBeforeNodeBalls_leaf_eq (z : s.Leaf α) :
    s.translatedBeforeNodeBalls (γ := γ) L z.val =
      imageBallSets (fun x : s.beforeSubgroup (G := G) (α := α) γ.val ↦ x.val z) := by
  ext U
  change (∃ c, ∃ r : ℝ, 0 < r ∧ U = _) ↔ (∃ c, ∃ r : ℝ, 0 < r ∧ U = _)
  apply exists_congr
  intro c
  apply exists_congr
  intro r
  rw [s.translatedBeforeLeafBall_eq_distanceBall L hL c z r]

theorem translatedBeforeNodeBalls_row_eq (u : s.BeforeActiveNode α γ) :
    s.translatedBeforeNodeBalls L u.val =
      imageBallSets (fun x : s.beforeSubgroup (G := G) (α := α) γ.val ↦
        UniformFun.ofFun (s.row x.val u.val u.property.1)) := by
  ext U
  change (∃ c, ∃ r : ℝ, 0 < r ∧ U = _) ↔ (∃ c, ∃ r : ℝ, 0 < r ∧ U = _)
  apply exists_congr
  intro c
  apply exists_congr
  intro r
  rw [s.translatedBeforeRowBall_eq_distanceBall L hL c u r]

/-- Full equality with the source's translated strict-rank q_u topology. -/
theorem beforePseudolengthTopology_eq_projective :
    s.beforePseudolengthTopology (α := α) (γ := γ) L = s.beforeProjectiveTopology := by
  rw [← s.beforeUniformRowTopology_eq_projective]
  unfold beforePseudolengthTopology
  rw [generateFrom_union, generateFrom_iUnion, generateFrom_iUnion]
  simp_rw [s.translatedBeforeNodeBalls_leaf_eq L hL, s.translatedBeforeNodeBalls_row_eq L hL,
    ← induced_eq_generate_imageBalls]
  rfl

/-- The actual complete projective uniformity has precisely the source strict-q_u topology. -/
theorem beforeProjectiveUniformity_pseudolengthTopology :
    (s.beforeProjectiveUniformity (G := G) (α := α) (γ := γ)).toTopologicalSpace =
      s.beforePseudolengthTopology L :=
  s.beforeProjectiveUniformity_topology.trans
    (s.beforePseudolengthTopology_eq_projective L hL).symm

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
