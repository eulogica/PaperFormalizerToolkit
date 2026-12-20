module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.ConvergentRowsBinaryReduction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRealizationRootRelative
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequencePseudolength
public import Mathlib.Order.Filter.AtTopBot.Map
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Positive child indices in the non-Archimedean sequence construction

The paper's positive label `k` is the implementation index `k.natPred`. Transporting the
child schedule by this order isomorphism preserves finite tails, all actual limits, and
the supremum in the pseudolength formula. The graph model consequently uses exactly the
positive-index first-column condition of the manuscript.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Filter Set Topology
open scoped ENNReal

/-- Reindex rows by the literal positive child labels, with their product topology. -/
def positiveRowsHomeomorph (H : Type*) [TopologicalSpace H] : (ℕ → H) ≃ₜ (ℕ+ → H) :=
  Homeomorph.piCongrLeft (Y := fun _ : ℕ+ ↦ H) Equiv.pnatEquivNat.symm

@[simp] theorem positiveRowsHomeomorph_apply {H : Type*} [TopologicalSpace H]
    (r : ℕ → H) (k : ℕ+) : positiveRowsHomeomorph H r k = r k.natPred := by
  change Homeomorph.piCongrLeft (Y := fun _ : ℕ+ ↦ H) Equiv.pnatEquivNat.symm r k =
    r (Equiv.pnatEquivNat k)
  simpa only [Equiv.symm_apply_apply] using
    Homeomorph.piCongrLeft_apply_apply (Y := fun _ : ℕ+ ↦ H) Equiv.pnatEquivNat.symm r
      (Equiv.pnatEquivNat k)

/-- Positive relabeling preserves the eventual truth of every row condition. -/
theorem eventually_positiveRows_iff (p : ℕ → Prop) :
    (∀ᶠ k : ℕ+ in atTop, p k.natPred) ↔ ∀ᶠ n : ℕ in atTop, p n := by
  calc
    (∀ᶠ k : ℕ+ in atTop, p k.natPred) ↔
        ∀ᶠ n in Filter.map (OrderIso.pnatIsoNat : ℕ+ → ℕ) atTop, p n :=
      Filter.eventually_map.symm
    _ ↔ ∀ᶠ n : ℕ in atTop, p n := by rw [OrderIso.pnatIsoNat.map_atTop]

/-- Positive relabeling preserves convergence to each specified value. -/
theorem tendsto_positiveRows_iff {H : Type*} (r : ℕ → H) (l : Filter H) :
    Tendsto (fun k : ℕ+ ↦ r k.natPred) atTop l ↔ Tendsto r atTop l := by
  change Filter.map (r ∘ (OrderIso.pnatIsoNat : ℕ+ → ℕ)) atTop ≤ l ↔
    Filter.map r atTop ≤ l
  rw [← Filter.map_map, OrderIso.pnatIsoNat.map_atTop]

/-- The product homeomorphism preserves the same row limits. -/
theorem tendsto_positiveRowsHomeomorph_iff {H : Type*} [TopologicalSpace H]
    (r : ℕ → H) (l : Filter H) :
    Tendsto (positiveRowsHomeomorph H r) atTop l ↔ Tendsto r atTop l := by
  have hRow : positiveRowsHomeomorph H r = fun k ↦ r k.natPred :=
    funext (positiveRowsHomeomorph_apply r)
  rw [hRow, tendsto_positiveRows_iff]

/-- Positive relabeling preserves the finite support of a column. -/
theorem finite_positiveRows_iff (p : ℕ → Prop) :
    {k : ℕ+ | p k.natPred}.Finite ↔ {n : ℕ | p n}.Finite := by
  change (Equiv.pnatEquivNat ⁻¹' {n : ℕ | p n}).Finite ↔ {n : ℕ | p n}.Finite
  exact ⟨fun h ↦ h.of_preimage Equiv.pnatEquivNat.surjective,
    fun h ↦ h.preimage_embedding Equiv.pnatEquivNat.toEmbedding⟩

namespace CofinalSystem

variable (s : CofinalSystem) {α : CountableOrdinal}

/-- The child of `u` at its positive manuscript label `k`. -/
def positiveChild (u : s.Node α) (hu : (s.level u).val ≠ 0) (k : ℕ+) : s.Node α :=
  s.child u hu k.natPred

/-- On paths with positive labels the child step appends precisely the paper's label. -/
theorem positiveChild_path (u : s.Node α) (hu : (s.level u).val ≠ 0) (k : ℕ+) :
    (s.positiveChild u hu k).val.map Nat.succPNat = u.val.map Nat.succPNat ++ [k] := by
  change (u.val ++ [k.natPred]).map Nat.succPNat = u.val.map Nat.succPNat ++ [k]
  simp only [List.map_append, List.map_singleton, PNat.succPNat_natPred]

/-- The rank schedule transfers along the same reindexing as the child labels. -/
theorem positiveChild_level (u : s.Node α) (hu : (s.level u).val ≠ 0) (k : ℕ+) :
    s.level (s.positiveChild u hu k) = s.childLevel (s.level u) k.natPred :=
  s.level_child u hu k.natPred

/-- The child ranks, indexed by positive labels, remain strictly increasing and cofinal at limits. -/
theorem positiveChildLevels_increasing_cofinal (a : CountableOrdinal)
    (ha : Order.IsSuccLimit a.val) :
    StrictMono (fun k : ℕ+ ↦ s.childLevel a k.natPred) ∧
      ∀ β : Ordinal, β < a.val → ∃ k : ℕ+, β ≤ (s.childLevel a k.natPred).val := by
  refine ⟨(s.increasing a ha).comp PNat.natPred_strictMono, fun β hβ ↦ ?_⟩
  obtain ⟨n, hn⟩ := s.cofinal a ha β hβ
  exact ⟨n.succPNat, by simpa only [Nat.natPred_succPNat] using hn⟩

/-- The actual node values read along the positive manuscript child labels. -/
noncomputable def positiveNodeRow {G : Type*} [Group G] [TopologicalSpace G]
    (x : s.Ambient α G) (u : s.Node α) (hu : (s.level u).val ≠ 0) : ℕ+ → G :=
  fun k ↦ s.nodeValue x (s.positiveChild u hu k)

/-- Reindexing gives exactly the row limit condition used by the recursive carrier. -/
theorem positiveNodeRowConverges_iff {G : Type*} [Group G] [TopologicalSpace G]
    (x : s.Ambient α G) (u : s.Node α) (hu : (s.level u).val ≠ 0) :
    (∃ y : G, Tendsto (s.positiveNodeRow x u hu) atTop (𝓝 y)) ↔ s.RowConverges x u hu :=
  exists_congr fun y ↦ tendsto_positiveRows_iff (s.row x u hu) (𝓝 y)

/-- For the fixed group length, the manuscript's positive labels give the same child supremum. -/
theorem nodePseudolength_positiveRows {G : Type*} [CommGroup G] [MetricSpace G]
    (L : GroupNorm G) (x : s.Ambient α G) (u : s.Node α) (hu : (s.level u).val ≠ 0) :
    s.nodePseudolength L x u = ⨆ k : ℕ+, ENNReal.ofReal (L (s.positiveNodeRow x u hu k)) := by
  rw [s.nodePseudolength_positive L x u hu]
  exact (Equiv.pnatEquivNat.iSup_comp
    (g := fun n ↦ ENNReal.ofReal (L (s.row x u hu n)))).symm

section RootRow

variable {H : Type*} [NormedCommGroup H] (hα : α.val ≠ 0)

/-- The root sequence of the graph model reindexed as in the manuscript. -/
noncomputable def positiveNonarchRootRow (x : s.NonarchBefore H α) : ℕ+ → H :=
  positiveRowsHomeomorph H (s.nonarchRootRowHom hα x)

@[simp] theorem positiveNonarchRootRow_apply (x : s.NonarchBefore H α) (k : ℕ+) :
    s.positiveNonarchRootRow hα x k = s.nonarchRootRowHom hα x k.natPred :=
  positiveRowsHomeomorph_apply (s.nonarchRootRowHom hα x) k

/-- The positive root row is continuous into the actual countable product. -/
theorem continuous_positiveNonarchRootRow :
    Continuous (s.positiveNonarchRootRow (H := H) hα) :=
  (positiveRowsHomeomorph H).continuous.comp (s.nonarchRootRowHom_continuous hα)

/-- The convergent terminal stage is the preimage of convergent positive root rows. -/
theorem mem_nonarchRelativeConvergentStage_iff_positiveRootRow (x : s.NonarchBefore H α) :
    s.beforeProjection x ∈ s.stageCarrier α.val ↔
      ∃ y : H, Tendsto (s.positiveNonarchRootRow hα x) atTop (𝓝 y) := by
  rw [s.mem_nonarchRelativeConvergentStage_iff hα x]
  exact exists_congr fun y ↦
    (tendsto_positiveRowsHomeomorph_iff (s.nonarchRootRowHom hα x) (𝓝 y)).symm

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
  [CompleteSpace H] [SecondCountableTopology H]
  (eH : H ≃* (PNat → G)) (heHsymm : Continuous eH.symm)

omit [TopologicalSpace G] [DiscreteTopology G] [Countable G] [CompleteSpace H]
    [SecondCountableTopology H] in
/-- The graph membership equation is unchanged when both rows use positive labels. -/
theorem mem_graphSubgroup_iff_positiveRows_eq (p : s.NonarchBefore H α × NonarchSigma G) :
    p ∈ s.graphSubgroup hα eH ↔
      s.positiveNonarchRootRow hα p.1 =
        positiveRowsHomeomorph H (nonarchSigmaRowHomInto G eH p.2) := by
  change s.nonarchRootRowHom hα p.1 = nonarchSigmaRowHomInto G eH p.2 ↔
    positiveRowsHomeomorph H (s.nonarchRootRowHom hα p.1) =
      positiveRowsHomeomorph H (nonarchSigmaRowHomInto G eH p.2)
  exact (positiveRowsHomeomorph H).injective.eq_iff.symm

/-- On the positive root labels the relative graph stage has exactly the finite
nonidentity first-column test. -/
theorem mem_nonarchRelativeStage_iff_finite_positive_first_column (x : s.NonarchBefore H α) :
    x ∈ s.nonarchRelativeStage hα eH heHsymm ↔
      {k : ℕ+ | eH (s.positiveNonarchRootRow hα x k) 1 ≠ 1}.Finite := by
  rw [s.mem_nonarchRelativeStage_iff_finite_first_column hα eH heHsymm x]
  simpa only [positiveNonarchRootRow_apply] using
    (finite_positiveRows_iff (fun n ↦ eH (s.nonarchRootRowHom hα x n) 1 ≠ 1)).symm

end RootRow

end CofinalSystem

/-- For a nontrivial coefficient group, the first column can be identically one
while the second column alternates and the row fails to converge. -/
theorem exists_nonarchSigma_row_not_convergent {G : Type*}
    [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Nontrivial G] :
    ∃ r : ℕ → PNat → G, (∀ n, r n 1 = 1) ∧
      r ∈ Set.range (nonarchSigmaRowHom G) ∧ ¬ (∃ y, Tendsto r atTop (𝓝 y)) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let b : ℕ → ℕ → Bool := fun i _ ↦ decide (i = 1)
  have hfirst : ∀ n, binaryRowPulse g b n 1 = 1 := by
    intro n
    have hzero : (1 : PNat).natPred = 0 := rfl
    simp [binaryRowPulse, b, hzero]
  refine ⟨binaryRowPulse g b, hfirst, ?_, ?_⟩
  · rw [range_nonarchSigmaRowHom]
    exact Eventually.of_forall hfirst
  · intro h
    have hb := (binaryRowPulse_converges_iff g hg b).mp h
    rw [mem_eventuallyZeroBoolRows] at hb
    obtain ⟨N, hN⟩ := hb 1
    have hf := hN N le_rfl
    simp [b] at hf

/-- The positive-index sigma carrier fails containment in the convergent rows. -/
theorem nonarchSigma_positiveRows_not_subset_convergentRows {G : Type*}
    [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Nontrivial G] :
    ¬ (positiveRowsHomeomorph (PNat → G) '' Set.range (nonarchSigmaRowHom G)) ⊆
      {r : ℕ+ → PNat → G | ∃ y, Tendsto r atTop (𝓝 y)} := by
  intro h
  obtain ⟨r, _, hr, hn⟩ := exists_nonarchSigma_row_not_convergent (G := G)
  obtain ⟨y, hy⟩ := h ⟨r, hr, rfl⟩
  exact hn ⟨y, (tendsto_positiveRowsHomeomorph_iff r (𝓝 y)).mp hy⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
