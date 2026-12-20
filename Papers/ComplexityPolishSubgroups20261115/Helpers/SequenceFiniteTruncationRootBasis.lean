module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncationBasis

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Filter Set Topology TopologicalSpace
open scoped ENNReal

variable (s : CofinalSystem) {G : Type*} [NormedCommGroup G]
  {α : CountableOrdinal} (hα : α.val ≠ 0)

private theorem exists_rootGraph_tests
    (U : Set (s.rootGraphSubgroup hα (l1RowHom G)))
    (hU : U ∈ 𝓝 (1 : s.rootGraphSubgroup hα (l1RowHom G))) :
    ∃ (F : Finset (s.Node α)) (ε : ℝ≥0∞), 0 < ε ∧
      ∀ z : s.rootGraphSubgroup hα (l1RowHom G),
        (∑' n : ℕ, extendedLength (normGroupNorm G)
          (s.rootRow (s.rootGraphProjection hα (l1RowHom G) z) hα n)) < ε →
        (∀ u ∈ F, s.nodePseudolength (normGroupNorm G)
          (s.rootGraphProjection hα (l1RowHom G) z) u < ε) → z ∈ U := by
  let K := s.rootGraphSubgroup hα (l1RowHom G)
  let tOriginal : TopologicalSpace K := inferInstance
  have hUoriginal : U ∈ @nhds K tOriginal 1 := hU
  let L := normGroupNorm G
  let X := {x : s.Ambient α G // x ∈ s.stageCarrier α.val}
  let fst (z : K) : X := s.rootGraphToStage hα (l1RowHom G) z
  let oneX : X :=
    ⟨1, (s.mem_stageSubgroup (1 : s.Ambient α G) α.val).mp (s.stageSubgroup α.val).one_mem⟩
  let rowProjection := s.rootGraphRowProjection hα (l1RowHom G)
  let snd : K → L1Rows G := rowProjection
  let tStage : TopologicalSpace X := s.stageTopology (G := G) (α := α) α.val
  let tLeft : TopologicalSpace K := induced fst tStage
  let tRight : TopologicalSpace K := induced snd inferInstance
  have hL : ∀ a b : G, dist a b = L (a⁻¹ * b) := dist_eq_norm_inv_mul
  have hTop : tOriginal = tLeft ⊓ tRight := by
    have ht := s.rootGraphFullSourceTopology_eq_graph hα (l1RowHom G) L hL
    rw [rootGraphFullSourceTopology, s.pseudolengthTopology_eq_stageTopology L hL,
      s.translatedRootLengthBalls_eq_imageBalls, ← induced_eq_generate_imageBalls] at ht
    exact ht.symm
  have hU' : U ∈ @nhds K (tLeft ⊓ tRight) 1 := hTop ▸ hUoriginal
  have hfst : fst 1 = oneX := rfl
  have hsnd : snd 1 = 1 := rowProjection.map_one
  have hNear : @nhds K (tLeft ⊓ tRight) 1 =
      comap fst (@nhds X tStage oneX) ⊓ comap snd (𝓝 (1 : L1Rows G)) := by
    calc
      _ = @nhds K tLeft 1 ⊓ @nhds K tRight 1 := @_root_.nhds_inf K tLeft tRight 1
      _ = comap fst (@nhds X tStage (fst 1)) ⊓ comap snd (𝓝 (snd 1)) :=
        congrArg₂ (· ⊓ ·) (@_root_.nhds_induced X K tStage fst 1) (_root_.nhds_induced snd 1)
      _ = _ := by rw [hfst, hsnd]
  have hU'' : U ∈ comap fst (@nhds X tStage oneX) ⊓ comap snd (𝓝 (1 : L1Rows G)) :=
    hNear ▸ hU'
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_inf_iff_superset.mp hU''
  obtain ⟨C, hC, hCA⟩ := mem_comap.mp hA
  obtain ⟨D, hD, hDB⟩ := mem_comap.mp hB
  obtain ⟨F, δ, hδ, hF⟩ := s.exists_finite_stageNodeTests_subset_nhds_one L hL C hC
  obtain ⟨r, hr, hrD⟩ := EMetric.mem_nhds_iff.mp hD
  refine ⟨F, min δ r, lt_min hδ hr, ?_⟩
  intro z hzLen hzTests
  apply hAB
  constructor
  · apply hCA
    apply hF
    intro u hu
    exact (hzTests u hu).trans_le (min_le_left _ _)
  · apply hDB
    apply hrD
    have hLen : edist (snd z) 1 = ∑' n : ℕ, extendedLength L
        (s.rootRow (s.rootGraphProjection hα (l1RowHom G) z) hα n) := by
      have hRow := s.rootGraphToStage_rootRow hα (l1RowHom G) z
      change s.rootRow (s.rootGraphProjection hα (l1RowHom G) z) hα = l1RowHom G (snd z) at hRow
      have hSum := congrArg (fun r : ℕ → G ↦ ∑' n : ℕ, extendedLength L (r n)) hRow
      calc
        _ = ENNReal.ofReal (dist (snd z) 1) := edist_dist _ _
        _ = ENNReal.ofReal ‖snd z‖ := congrArg ENNReal.ofReal (dist_one_right (snd z))
        _ = _ := (l1_extended_norm_sum G (snd z)).symm.trans hSum.symm
    change edist (snd z) 1 < r
    rw [hLen]
    exact hzLen.trans_le (min_le_right _ _)

/-- Extract the actual root length and finitely many q_u tests from any
intrinsic identity neighborhood of the real S_alpha subgroup. -/
theorem exists_finite_summableRootTests_subset_nhds_one [CompleteSpace G] [SeparableSpace G]
    (V : Set (s.summableRootPolishSubgroup (G := G) hα).subgroup)
    (hV : V ∈ @nhds _ (s.summableRootPolishSubgroup (G := G) hα).topology 1) :
    ∃ (F : Finset (s.Node α)) (ε : ℝ≥0∞), 0 < ε ∧
      ∀ x : (s.summableRootPolishSubgroup (G := G) hα).subgroup,
        (∑' n : ℕ, extendedLength (normGroupNorm G) (s.rootRow x.val hα n)) < ε →
        (∀ u ∈ F, s.nodePseudolength (normGroupNorm G) x.val u < ε) → x ∈ V := by
  let K := s.rootGraphSubgroup hα (l1RowHom G)
  let f := s.rootGraphProjection hα (l1RowHom G)
  let hi := s.rootGraphProjection_injective hα (l1RowHom G) (l1RowHom_injective G)
  let e : K ≃* f.range := MonoidHom.ofInjective hi
  let T : TopologicalSpace f.range := induced e.symm inferInstance
  have hV' : V ∈ @nhds f.range T 1 := hV
  have hMap : @Continuous K f.range inferInstance T e := by
    apply continuous_induced_rng.2
    change Continuous (fun z : K ↦ e.symm (e z))
    rw [show (fun z : K ↦ e.symm (e z)) = id from funext e.symm_apply_apply]
    exact continuous_id
  have hPre : ((e : K → f.range) ⁻¹' V) ∈ 𝓝 (1 : K) := by
    have ht : Tendsto (e : K → f.range) (𝓝 (1 : K)) (@nhds _ T (e 1)) :=
      hMap.tendsto 1
    rw [e.map_one] at ht
    exact ht hV'
  obtain ⟨F, ε, hε, hTests⟩ := s.exists_rootGraph_tests hα ((e : K → f.range) ⁻¹' V) hPre
  refine ⟨F, ε, hε, ?_⟩
  intro x hxLen hxTests
  let z := e.symm x
  have hz : f z = x.val := MonoidHom.apply_ofInjective_symm hi x
  have hzz : z ∈ (e : K → f.range) ⁻¹' V := by
    apply hTests z
    · change (∑' n : ℕ, extendedLength (normGroupNorm G) (s.rootRow (f z) hα n)) < ε
      rwa [hz]
    · intro u hu
      change s.nodePseudolength (normGroupNorm G) (f z) u < ε
      rw [hz]
      exact hxTests u hu
  exact (e.apply_symm_apply x) ▸ (show e z ∈ V from hzz)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
