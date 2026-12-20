module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStageTopology
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthBase
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Literal fixed-length pseudolengths for the recursive sequence stages

The supremum is initially taken in the extended nonnegative reals, avoiding the
conditionally complete real supremum outside bounded rows. On stage carriers the
rows converge, and finiteness/real conversion are separate bridge obligations.
The neighborhood-filter theorem identifies the actual initial topology with the
literal leaf-length and uniform child-length conditions at the identity.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology
open scoped ENNReal Uniformity

/-- Finite extended lengths generate the same filter as their literal real values. -/
theorem finiteLengthFilter_eq_real {X : Type*} (f : X → ℝ≥0∞)
    (hf : ∀ x, f x ≠ ⊤) :
    (⨅ ε : ℝ≥0∞, ⨅ _ : 0 < ε, 𝓟 {x | f x < ε}) =
      ⨅ r : ℝ, ⨅ _ : 0 < r, 𝓟 {x | (f x).toReal < r} := by
  apply le_antisymm
  · refine le_iInf fun r ↦ le_iInf fun hr ↦ ?_
    apply (iInf_le_of_le (ENNReal.ofReal r)
      (iInf_le _ (ENNReal.ofReal_pos.mpr hr))).trans
    exact principal_mono.mpr fun x hx ↦ (ENNReal.lt_ofReal_iff_toReal_lt (hf x)).1 hx
  · refine le_iInf fun ε ↦ le_iInf fun hε ↦ ?_
    obtain ⟨r, _, hr, hre⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    apply (iInf_le_of_le r (iInf_le _ (ENNReal.ofReal_pos.mp hr))).trans
    exact principal_mono.mpr fun x hx ↦
      ((ENNReal.lt_ofReal_iff_toReal_lt (hf x)).2 hx).trans hre

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α : CountableOrdinal} {γ : Ordinal}

/-- The source q_u, encoded in ENNReal before proving that an active row is bounded. -/
noncomputable def nodePseudolength (L : GroupNorm G) (x : s.Ambient α G)
    (u : s.Node α) : ℝ≥0∞ :=
  if hu : (s.level u).val = 0 then ENNReal.ofReal (L (s.nodeValue x u))
  else ⨆ n : ℕ, ENNReal.ofReal (L (s.row x u hu n))

omit [IsTopologicalGroup G] in
@[simp] theorem nodePseudolength_leaf (L : GroupNorm G) (x : s.Ambient α G)
    (u : s.Leaf α) :
    s.nodePseudolength L x u.val = ENNReal.ofReal (L (x u)) := by
  simp only [nodePseudolength, dif_pos u.property, nodeValue_leaf]

omit [IsTopologicalGroup G] in
theorem nodePseudolength_positive (L : GroupNorm G) (x : s.Ambient α G)
    (u : s.Node α) (hu : (s.level u).val ≠ 0) :
    s.nodePseudolength L x u = ⨆ n : ℕ, ENNReal.ofReal (L (s.row x u hu n)) := by
  simp only [nodePseudolength, dif_neg hu]

variable (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y))

include hL

omit [IsTopologicalGroup G] in
theorem length_eq_edist_one (x : G) : ENNReal.ofReal (L x) = edist x 1 := by
  rw [edist_dist, dist_comm, hL]
  simp only [inv_one, one_mul]

omit [IsTopologicalGroup G] in
theorem rowPseudolength_eq_edist (x : s.Ambient α G) (u : s.Node α)
    (hu : (s.level u).val ≠ 0) :
    s.nodePseudolength L x u =
      edist (UniformFun.ofFun (s.row x u hu)) (UniformFun.ofFun (fun _ : ℕ ↦ (1 : G))) := by
  rw [s.nodePseudolength_positive L x u hu, UniformFun.edist_def]
  congr 1
  funext n
  exact length_eq_edist_one L hL _

/-- Actual neighborhood filters, so the equality states generation by the source q_u. -/
theorem stage_nhds_one_eq_pseudolengths :
    @nhds {x : s.Ambient α G // x ∈ s.stageCarrier γ} (s.stageTopology γ)
      ⟨1, (s.mem_stageSubgroup (1 : s.Ambient α G) γ).mp (s.stageSubgroup γ).one_mem⟩ =
      (⨅ z : s.Leaf α, ⨅ ε : ℝ≥0∞, ⨅ _ : 0 < ε,
        𝓟 {x : {x : s.Ambient α G // x ∈ s.stageCarrier γ} |
          s.nodePseudolength L x.val z.val < ε}) ⊓
      ⨅ u : s.ActiveNode α γ, ⨅ ε : ℝ≥0∞, ⨅ _ : 0 < ε,
        𝓟 {x : {x : s.Ambient α G // x ∈ s.stageCarrier γ} |
          s.nodePseudolength L x.val u.val < ε} := by
  let X := {x : s.Ambient α G // x ∈ s.stageCarrier γ}
  let e : X :=
    ⟨1, (s.mem_stageSubgroup (1 : s.Ambient α G) γ).mp (s.stageSubgroup γ).one_mem⟩
  let tLeaf : TopologicalSpace X :=
    ⨅ z : s.Leaf α, TopologicalSpace.induced (fun x : X ↦ x.val z) inferInstance
  let tRow : TopologicalSpace X :=
    ⨅ u : s.ActiveNode α γ,
      TopologicalSpace.induced
        (fun x : X ↦ UniformFun.ofFun (s.row x.val u.val u.property.1)) inferInstance
  change @nhds X (tLeaf ⊓ tRow) e = _
  rw [@_root_.nhds_inf X tLeaf tRow e]
  simp only [_root_.nhds_iInf, _root_.nhds_induced]
  congr 1
  · congr 1
    funext z
    rw [EMetric.nhds_eq]
    simp only [comap_iInf, comap_principal]
    congr 1
    funext ε
    congr 1
    funext hε
    congr 1
    ext x
    change edist (x.val z) 1 < ε ↔ s.nodePseudolength L x.val z.val < ε
    rw [s.nodePseudolength_leaf, ← length_eq_edist_one L hL]
  · congr 1
    funext u
    have hone :
        UniformFun.ofFun (s.row (1 : s.Ambient α G) u.val u.property.1) =
          UniformFun.ofFun (fun _ : ℕ ↦ (1 : G)) := by
      congr 1
      funext n
      exact s.nodeValue_one _
    rw [hone, EMetric.nhds_eq]
    simp only [comap_iInf, comap_principal]
    congr 1
    funext ε
    congr 1
    funext hε
    congr 1
    ext x
    change edist (UniformFun.ofFun (s.row x.val u.val u.property.1))
      (UniformFun.ofFun (fun _ : ℕ ↦ (1 : G))) < ε ↔
        s.nodePseudolength L x.val u.val < ε
    rw [← s.rowPseudolength_eq_edist L hL x.val u.val u.property.1]

/-- Every q_u active at a genuine stage is finite, because its child row converges. -/
theorem nodePseudolength_ne_top (x : s.stageSubgroup (G := G) (α := α) γ)
    (u : s.Node α) (hu : (s.level u).val ≤ γ) :
    s.nodePseudolength L x.val u ≠ ⊤ := by
  by_cases hz : (s.level u).val = 0
  · rw [nodePseudolength, dif_pos hz]
    exact ENNReal.ofReal_ne_top
  · rw [s.nodePseudolength_positive L x.val u hz]
    let v : s.ActiveNode α γ := ⟨u, hz, hu⟩
    let f : C(OnePoint ℕ, G) := (s.stageToCompatible x).val.2 v
    apply ne_top_of_le_ne_top (edist_ne_top f (1 : C(OnePoint ℕ, G)))
    apply iSup_le
    intro n
    calc
      ENNReal.ofReal (L (s.row x.val u hz n)) = edist (f n) 1 :=
        length_eq_edist_one L hL _
      _ ≤ edist f (1 : C(OnePoint ℕ, G)) := by
        rw [edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal
          (ContinuousMap.dist_apply_le_dist (f := f) (g := 1) (n : OnePoint ℕ))

/-- A convergent active child row has bounded real lengths, without bounding L on G. -/
theorem rowLength_bddAbove (x : s.stageSubgroup (G := G) (α := α) γ)
    (u : s.ActiveNode α γ) :
    BddAbove (Set.range (fun n : ℕ ↦ L (s.row x.val u.val u.property.1 n))) := by
  let f : C(OnePoint ℕ, G) := (s.stageToCompatible x).val.2 u
  refine ⟨dist f (1 : C(OnePoint ℕ, G)), ?_⟩
  rintro a ⟨n, rfl⟩
  calc
    L (s.row x.val u.val u.property.1 n) = dist 1 (f n) := by
      change L (f n) = dist 1 (f n)
      simpa only [inv_one, one_mul] using (hL 1 (f n)).symm
    _ = dist (f n) 1 := dist_comm _ _
    _ ≤ dist f (1 : C(OnePoint ℕ, G)) :=
      ContinuousMap.dist_apply_le_dist (f := f) (g := 1) (n : OnePoint ℕ)

/-- The real supremum is genuine on a stage row, using its actual upper bound. -/
theorem nodePseudolength_toReal_positive (x : s.stageSubgroup (G := G) (α := α) γ)
    (u : s.Node α) (hu : (s.level u).val ≠ 0) (hγ : (s.level u).val ≤ γ) :
    (s.nodePseudolength L x.val u).toReal = ⨆ n : ℕ, L (s.row x.val u hu n) := by
  have hb := s.rowLength_bddAbove L hL x (⟨u, hu, hγ⟩ : s.ActiveNode α γ)
  have hpos (n : ℕ) : 0 ≤ L (s.row x.val u hu n) := by
    simpa only [hL, inv_one, one_mul] using
      (dist_nonneg : 0 ≤ dist (1 : G) (s.row x.val u hu n))
  have hsup : 0 ≤ ⨆ n : ℕ, L (s.row x.val u hu n) := (hpos 0).trans (le_ciSup hb 0)
  have hfinite : (⨆ n : ℕ, ENNReal.ofReal (L (s.row x.val u hu n))) ≠ ⊤ := by
    simpa only [s.nodePseudolength_positive L x.val u hu] using
      s.nodePseudolength_ne_top L hL x u hγ
  rw [s.nodePseudolength_positive L x.val u hu]
  apply le_antisymm
  · apply ENNReal.toReal_le_of_le_ofReal hsup
    exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_ciSup hb n)
  · apply ciSup_le
    intro n
    exact (ENNReal.ofReal_le_iff_le_toReal hfinite).1
      (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (L (s.row x.val u hu n))) n)

/-- Finite ENNReal q-balls and the literal real q-balls agree. -/
theorem nodePseudolength_toReal_lt_iff (x : s.stageSubgroup (G := G) (α := α) γ)
    (u : s.Node α) (hu : (s.level u).val ≤ γ) (r : ℝ) :
    (s.nodePseudolength L x.val u).toReal < r ↔
      s.nodePseudolength L x.val u < ENNReal.ofReal r :=
  (ENNReal.lt_ofReal_iff_toReal_lt (s.nodePseudolength_ne_top L hL x u hu)).symm

/-- Identity neighborhoods are generated by the source's real q_u pseudolengths. -/
theorem stage_nhds_one_eq_realPseudolengths :
    @nhds {x : s.Ambient α G // x ∈ s.stageCarrier γ} (s.stageTopology γ)
      ⟨1, (s.mem_stageSubgroup (1 : s.Ambient α G) γ).mp (s.stageSubgroup γ).one_mem⟩ =
      (⨅ z : s.Leaf α, ⨅ r : ℝ, ⨅ _ : 0 < r,
        𝓟 {x : {x : s.Ambient α G // x ∈ s.stageCarrier γ} |
          (s.nodePseudolength L x.val z.val).toReal < r}) ⊓
      ⨅ u : s.ActiveNode α γ, ⨅ r : ℝ, ⨅ _ : 0 < r,
        𝓟 {x : {x : s.Ambient α G // x ∈ s.stageCarrier γ} |
          (s.nodePseudolength L x.val u.val).toReal < r} := by
  rw [s.stage_nhds_one_eq_pseudolengths L hL]
  congr 1
  · congr 1
    funext z
    apply finiteLengthFilter_eq_real
    intro x
    exact s.nodePseudolength_ne_top L hL
      ⟨x.val, (s.mem_stageSubgroup x.val γ).2 x.property⟩ z.val
      (by simpa only [z.property] using (zero_le : (0 : Ordinal) ≤ γ))
  · congr 1
    funext u
    apply finiteLengthFilter_eq_real
    intro x
    exact s.nodePseudolength_ne_top L hL
      ⟨x.val, (s.mem_stageSubgroup x.val γ).2 x.property⟩ u.val u.property.2

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
