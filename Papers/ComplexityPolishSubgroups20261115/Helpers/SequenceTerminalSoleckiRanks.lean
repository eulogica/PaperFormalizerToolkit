module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceSoleckiRankAtRoot
public import Papers.ComplexityPolishSubgroups20261115.TCorollaryBasicComplexity

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Filter Topology BorelHierarchy
open scoped ENNReal
open CofinalSystem

/-- An absolutely summable row vanishes and has finite variation. -/
theorem finiteLengthRows_le_finiteVariationRows {G : Type*} [NormedCommGroup G] :
    finiteLengthRows (normGroupNorm G) ≤ finiteVariationRows (normGroupNorm G) := by
  intro r hr
  let L := normGroupNorm G
  refine ⟨?_, ?_⟩
  · have hRange : r ∈ range (l1RowHom G) := by
      rw [l1RowHom_range_fixedLength G L fun _ ↦ rfl]
      exact hr
    obtain ⟨w, hw⟩ := hRange
    exact hw ▸ l1Row_tendsto_one G w
  · change (∑' n : ℕ, extendedLength L ((r (n + 1))⁻¹ * r n)) < ⊤
    have hTotal : (∑' n : ℕ, extendedLength L (r n)) < ⊤ := hr
    have hShift : (∑' n : ℕ, extendedLength L (r (n + 1))) ≤
        ∑' n : ℕ, extendedLength L (r n) :=
      ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
        (fun n ↦ extendedLength L (r n))
    calc
      _ ≤ ∑' n : ℕ, (extendedLength L (r (n + 1)) + extendedLength L (r n)) :=
        ENNReal.tsum_le_tsum fun n ↦ by
          simpa only [extendedLength_inv] using extendedLength_mul_le L ((r (n + 1))⁻¹) (r n)
      _ < ⊤ := by
        rw [ENNReal.tsum_add, ENNReal.add_lt_top]
        exact ⟨hShift.trans_lt hTotal, hTotal⟩

namespace CofinalSystem

variable {G : Type*} [NormedCommGroup G] [CompleteSpace G] [SecondCountableTopology G]
  (s : CofinalSystem) {α : CountableOrdinal} (hα : α.val ≠ 0)

/-- Literal containment of the summable root subgroup in the
vanishing finite-variation root subgroup. -/
theorem summableRoot_subgroup_le_variationRoot :
    (s.summableRootPolishSubgroup (G := G) hα).subgroup ≤
      (s.variationRootPolishSubgroup (G := G) hα).subgroup := by
  intro x hx
  change x ∈ ((s.summableRootPolishSubgroup (G := G) hα).subgroup : Set (s.Ambient α G)) at hx
  change x ∈ ((s.variationRootPolishSubgroup (G := G) hα).subgroup : Set (s.Ambient α G))
  rw [s.summableRootPolishSubgroup_carrier] at hx
  rw [s.variationRootPolishSubgroup_carrier]
  have hRow : s.rootRow x hα ∈ finiteVariationRows (normGroupNorm G) :=
    finiteLengthRows_le_finiteVariationRows hx.2
  exact ⟨hx.1, hRow.1, hRow.2⟩

theorem variationRoot_subgroup_le_final_stage :
    (s.variationRootPolishSubgroup (G := G) hα).subgroup ≤ s.stageSubgroup α.val := by
  intro x hx
  change x ∈ ((s.variationRootPolishSubgroup (G := G) hα).subgroup : Set (s.Ambient α G)) at hx
  rw [s.variationRootPolishSubgroup_carrier] at hx
  exact (s.mem_stageSubgroup x α.val).mpr hx.1

omit [CompleteSpace G] [SecondCountableTopology G] in
private theorem ne_finalBefore_of_le_finalStage
    (N : Subgroup (s.Ambient α G)) (hN : N ≤ s.stageSubgroup α.val)
    (hProper : s.stageCarrier (G := G) (α := α) α.val ⊂ s.beforeCarrier α.val) :
    N ≠ s.beforeSubgroup α.val := by
  intro hEq
  rw [hEq] at hN
  apply (not_le_of_gt hProper)
  intro x hx
  exact (s.mem_stageSubgroup x α.val).mp (hN ((s.mem_beforeSubgroup x α.val).mpr hx))

/-- The literal summable terminal subgroup has its first stabilization
at the successor of the root's preceding Solecki stage. -/
theorem soleckiRank_summableRoot (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val)
    (hND : ¬ DiscreteTopology G) :
    soleckiRank (s.summableRootPolishSubgroup (G := G) hα) = ρ.val + 1 := by
  let N := s.summableRootPolishSubgroup (G := G) hα
  let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := α)
  let : TopologicalSpace B.subgroup := B.topology
  have hBasic := basic_complexity (G := G) s hND hα
  have hSigma : IsSigma B.subgroup 2 {x | x.val ∈ N.subgroup} := by
    change IsSigma B.subgroup 2 {x | x.val ∈ (N.subgroup : Set (s.Ambient α G))}
    rw [show (N.subgroup : Set (s.Ambient α G)) =
      s.summableCarrier (extendedLength (normGroupNorm G)) hα from s.summableRootPolishSubgroup_carrier hα]
    exact hBasic.2.1.1
  have hPi : IsPi B.subgroup 3 {x | x.val ∈ N.subgroup} := by
    simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using
      hSigma.to_pi_succ (show (0 : Ordinal.{0}) < 2 by norm_num)
  exact s.soleckiRank_eq_succ_of_root_sandwich hα ρ hIndex N le_rfl
    (s.summableRoot_subgroup_le_final_before hα) hPi
    (s.ne_finalBefore_of_le_finalStage N.subgroup (s.summableRoot_subgroup_le_final_stage hα)
      (hBasic.1 α (pos_of_ne_zero hα) le_rfl))

/-- The literal vanishing finite-variation terminal subgroup has that
same exact successor rank. -/
theorem soleckiRank_variationRoot (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val)
    (hND : ¬ DiscreteTopology G) :
    soleckiRank (s.variationRootPolishSubgroup (G := G) hα) = ρ.val + 1 := by
  let N := s.variationRootPolishSubgroup (G := G) hα
  let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := α)
  let : TopologicalSpace B.subgroup := B.topology
  let : PolishSpace B.subgroup := B.polish
  let : PseudoMetricSpace B.subgroup := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  have hBasic := basic_complexity (G := G) s hND hα
  have hDiff : IsDifferencePi B.subgroup 2 {x | x.val ∈ N.subgroup} := by
    change IsDifferencePi B.subgroup 2 {x | x.val ∈ (N.subgroup : Set (s.Ambient α G))}
    rw [show (N.subgroup : Set (s.Ambient α G)) =
      s.variationCarrier (extendedLength (normGroupNorm G)) hα from s.variationRootPolishSubgroup_carrier hα]
    exact hBasic.2.2.1.1
  have hPi : IsPi B.subgroup 3 {x | x.val ∈ N.subgroup} := by
    simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using
      hDiff.to_pi_succ (show (0 : Ordinal.{0}) < 2 by norm_num)
  have hStage : N.subgroup ≤ s.stageSubgroup α.val := s.variationRoot_subgroup_le_final_stage hα
  exact s.soleckiRank_eq_succ_of_root_sandwich hα ρ hIndex N
    (s.summableRoot_subgroup_le_variationRoot hα) (hStage.trans s.stage_subgroup_le_before) hPi
    (s.ne_finalBefore_of_le_finalStage N.subgroup hStage
      (hBasic.1 α (pos_of_ne_zero hα) le_rfl))

end CofinalSystem

private theorem soleckiRank_transportAmbientTopology {A : Type*} [Group A]
    {t u : TopologicalSpace A} [ht : @IsTopologicalGroup A t inferInstance]
    [hp : @PolishSpace A t] [hu : @IsTopologicalGroup A u inferInstance]
    [hpu : @PolishSpace A u] (e : u = t) (K : @PolishSubgroup A _ u hu hpu) :
    @soleckiRank A _ t ht hp (PolishSubgroup.transportAmbientTopology e K) =
      @soleckiRank A _ u hu hpu K := by
  cases e
  rfl

namespace CofinalSystem

variable {G : Type*} [CommGroup G] [t : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  (s : CofinalSystem) (L : GroupNorm G) (h : CompatibleCompleteGroupNorm L)
  {α : CountableOrdinal} (hα : α.val ≠ 0)

/-- The same literal containment for the paper's original fixed length
and original ambient topology. -/
theorem lengthSummableRoot_subgroup_le_lengthVariationRoot :
    (s.lengthSummableRootPolishSubgroup L h hα).subgroup ≤
      (s.lengthVariationRootPolishSubgroup L h hα).subgroup := by
  unfold lengthSummableRootPolishSubgroup lengthVariationRootPolishSubgroup
  simp only [PolishSubgroup.transportAmbientTopology_subgroup]
  exact @summableRoot_subgroup_le_variationRoot G (lengthNormedGroup G L h)
    (lengthNormedGroup_complete G L h)
    (lengthNormedGroup_polish G L h).toSecondCountableTopology s α hα

/-- Exact ranks of both literal terminal groups for the original fixed
compatible complete length, with the ambient topology transported along equality. -/
theorem soleckiRanks_lengthTerminal (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val)
    (hND : ¬ DiscreteTopology G) :
    soleckiRank (s.lengthSummableRootPolishSubgroup L h hα) = ρ.val + 1 ∧
      soleckiRank (s.lengthVariationRootPolishSubgroup L h hα) = ρ.val + 1 := by
  have hND' : ¬ @DiscreteTopology G
      (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace := by
    rw [lengthNormedGroup_topology G L h]
    exact hND
  let m := lengthNormedGroup G L h
  let tProd := @Pi.topologicalSpace (s.Leaf α) (fun _ ↦ G) (fun _ ↦ t)
  let uProd := @Pi.topologicalSpace (s.Leaf α) (fun _ ↦ G)
    (fun _ ↦ m.toMetricSpace.toUniformSpace.toTopologicalSpace)
  have htG : @IsTopologicalGroup (s.Ambient α G) tProd inferInstance := inferInstance
  have htP : @PolishSpace (s.Ambient α G) tProd := inferInstance
  have huG : @IsTopologicalGroup (s.Ambient α G) uProd inferInstance := by
    let : TopologicalSpace G := m.toMetricSpace.toUniformSpace.toTopologicalSpace
    let : IsTopologicalGroup G := @SeminormedCommGroup.toIsTopologicalGroup G
      m.toSeminormedCommGroup
    exact inferInstanceAs (IsTopologicalGroup ((s.Leaf α) → G))
  have huP : @PolishSpace (s.Ambient α G) uProd := by
    let : TopologicalSpace G := m.toMetricSpace.toUniformSpace.toTopologicalSpace
    let : PolishSpace G := lengthNormedGroup_polish (t := t) G L h
    exact inferInstanceAs (PolishSpace ((s.Leaf α) → G))
  have e : uProd = tProd := s.lengthAmbientTopology_eq L h
  constructor
  · unfold lengthSummableRootPolishSubgroup
    rw [@soleckiRank_transportAmbientTopology (s.Ambient α G) _ tProd uProd htG htP huG huP e]
    exact @soleckiRank_summableRoot G (lengthNormedGroup G L h)
      (lengthNormedGroup_complete G L h)
      (lengthNormedGroup_polish G L h).toSecondCountableTopology s α hα ρ hIndex hND'
  · unfold lengthVariationRootPolishSubgroup
    rw [@soleckiRank_transportAmbientTopology (s.Ambient α G) _ tProd uProd htG htP huG huP e]
    exact @soleckiRank_variationRoot G (lengthNormedGroup G L h)
      (lengthNormedGroup_complete G L h)
      (lengthNormedGroup_polish G L h).toSecondCountableTopology s α hα ρ hIndex hND'

end CofinalSystem
end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
