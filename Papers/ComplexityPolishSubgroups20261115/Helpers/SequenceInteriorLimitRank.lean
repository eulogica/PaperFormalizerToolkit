module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLimitAmbientPointclass
public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSolecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology Order BorelHierarchy
open scoped Ordinal Cardinal

variable {G : Type*} [NormedCommGroup G] [CompleteSpace G] [SecondCountableTopology G]
  (s : CofinalSystem) {α μ : CountableOrdinal}

/-- The upper comparison in the actual first-stage recursion, when the
source lies in the inclusive group and that group is relatively Pi₃. -/
private theorem firstInIntermediate_le_stage {γ : CountableOrdinal}
    (N : PolishSubgroup (s.Ambient α G))
    (hNP : N.subgroup ≤ s.stageSubgroup γ.val) :
    let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)
    firstInIntermediate N B (hNP.trans s.stage_subgroup_le_before) ≤
      s.stageSubgroup γ.val := by
  let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)
  let _ : TopologicalSpace B.subgroup := B.topology
  let _ : IsTopologicalGroup B.subgroup := B.topologicalGroup
  let _ : PolishSpace B.subgroup := B.polish
  let hNB : N.subgroup ≤ B.subgroup := hNP.trans s.stage_subgroup_le_before
  let Q := N.inIntermediate B hNB
  let P : Subgroup B.subgroup := (s.stageSubgroup γ.val).comap B.subgroup.subtype
  have hQP : Q.subgroup ≤ P := fun x hx ↦ hNP ((N.mem_inIntermediate B hNB x).1 hx)
  have hPi : IsPi B.subgroup 3 (P : Set B.subgroup) :=
    s.isPi_three_stage_in_exactBefore
  have hS := soleckiFirstPolishSubgroup_le_of_isPi_three Q P hQP hPi
  change firstInIntermediate N B hNB ≤ s.stageSubgroup γ.val
  intro x hx
  change x ∈ (soleckiFirstPolishSubgroup Q).subgroup.map B.subgroup.subtype at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact hS hy

/-- The universal comparison needs containment in the strict-before group
at the target level only. All later stages can be left out. -/
theorem soleckiStage_eq_before_of_interior_sandwich
    (hα : α.val ≠ 0) (N : PolishSubgroup (s.Ambient α G))
    (hSN : (s.summableRootPolishSubgroup (G := G) hα).subgroup ≤ N.subgroup)
    (hNb : N.subgroup ≤ s.beforeSubgroup μ.val) (hμα : μ.val ≤ α.val)
    (a : CountableOrdinal) (ha : 1 + a.val ≤ μ.val) :
    soleckiStage N a = s.exactBeforePolishSubgroup (G := G) (α := α)
      (γ := ⟨1 + a.val, (ha.trans hμα).trans_lt α.property⟩) := by
  apply PolishSubgroup.eq_of_subgroup_eq
  have hLower (c : CountableOrdinal) (hc : 1 + c.val ≤ μ.val) :
      s.beforeSubgroup (G := G) (α := α) (1 + c.val) ≤ (soleckiStage N c).subgroup := by
    have h := soleckiStage_mono_source hSN c
    rwa [solecki_subgroups_P0 (G := G) s c (hc.trans hμα)] at h
  apply le_antisymm _ (hLower a ha)
  refine (@Ordinal.limitRecOn
    (fun ξ : Ordinal.{0} ↦ ∀ (hξ : ξ < ω₁), 1 + ξ ≤ μ.val →
      (soleckiStage N ⟨ξ, hξ⟩).subgroup ≤ s.beforeSubgroup (1 + ξ))
    a.val ?_ ?_ ?_) a.property ha
  · intro _ _
    have hZero : s.beforeSubgroup (G := G) (α := α) 1 = s.stageSubgroup 0 := by
      simpa only [zero_add] using s.beforeSubgroup_add_one_eq_stageSubgroup (G := G) (α := α) 0
    rw [add_zero, hZero]
    intro x _
    rw [s.mem_stageSubgroup, s.stageCarrier_zero]
    exact mem_univ x
  · intro b ih hCount hBound
    have hbCount : b < ω₁ := (lt_add_one b).trans hCount
    let prev : CountableOrdinal := ⟨b, hbCount⟩
    have hbμ : 1 + b < μ.val := (lt_add_one (1 + b)).trans_le (by
      rwa [add_assoc])
    let γ : CountableOrdinal := ⟨1 + b, (hbμ.trans_le hμα).trans α.property⟩
    let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)
    have hB : soleckiStage N prev = B := PolishSubgroup.eq_of_subgroup_eq _ _
      (le_antisymm (ih hbCount hbμ.le) (hLower prev hbμ.le))
    have hN := soleckiStage_contains N prev
    have hNB : N.subgroup ≤ B.subgroup := by rwa [← hB]
    have hNP : N.subgroup ≤ s.stageSubgroup γ.val := fun x hx ↦
      (s.mem_stageSubgroup x γ.val).2
        ((s.mem_beforeCarrier_iff x μ.val).1 ((s.mem_beforeSubgroup x μ.val).1 (hNb hx)) γ.val hbμ)
    change (soleckiStage N prev.succ).subgroup ≤ s.beforeSubgroup (1 + (b + 1))
    rw [← add_assoc, s.beforeSubgroup_add_one_eq_stageSubgroup,
      soleckiStage_succ_subgroup_eq_firstInIntermediate N prev hN,
      firstInIntermediate_congr N _ _ hB hN hNB]
    exact s.firstInIntermediate_le_stage N hNP
  · intro l hLim ih hCount hBound
    let lim : CountableOrdinal := ⟨l, hCount⟩
    let sys := chosenCofinalSystem
    have hOne : (1 : Ordinal.{0}) + l = l :=
      Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)
    have hne : l ≠ 0 := hLim.ne_bot
    rw [soleckiStage_limit_stage N lim hLim, PolishSubgroup.intersection_subgroup, hOne]
    intro x hx
    apply (s.mem_beforeSubgroup x l).2
    rw [s.mem_beforeCarrier_iff]
    intro δ hδ
    have hδNext : δ + 1 < l := by simpa only [succ_eq_add_one] using hLim.succ_lt hδ
    obtain ⟨n, hn⟩ := sys.cofinal lim hLim _ hδNext
    have hChild := sys.childLevel_lt lim hne n
    have hLeft : 1 + (sys.childLevel lim n).val < l :=
      (add_lt_add_right hChild 1).trans_le hOne.le
    have hxN : x ∈ (soleckiStage N (sys.childLevel lim n)).subgroup :=
      (Subgroup.mem_iInf.mp hx) n
    have hxB := ih _ hChild (sys.childLevel lim n).property
      (hLeft.trans_le (hOne ▸ hBound)).le hxN
    exact (s.mem_beforeCarrier_iff x _).1 ((s.mem_beforeSubgroup x _).1 hxB) δ
      ((lt_add_one δ).trans_le (hn.trans le_add_self))

theorem summableRoot_subgroup_le_before_of_le (hα : α.val ≠ 0) (hμα : μ.val ≤ α.val) :
    (s.summableRootPolishSubgroup (G := G) hα).subgroup ≤
      s.beforeSubgroup μ.val := by
  intro x hx
  have hBefore := (s.mem_beforeSubgroup x α.val).1 (s.summableRoot_subgroup_le_final_before hα hx)
  apply (s.mem_beforeSubgroup x μ.val).2
  rw [s.mem_beforeCarrier_iff] at hBefore ⊢
  exact fun c hc ↦ hBefore c (hc.trans_le hμα)

/-- The exact positive-limit rank holds for every level in the same ambient
leaf product, including limits strictly below the tree height. -/
theorem soleckiRank_exactBefore_of_interior_limit [Nontrivial G] (hLim : IsSuccLimit μ.val)
    (hμα : μ.val ≤ α.val) :
    soleckiRank (s.exactBeforePolishSubgroup (G := G) (α := α) (γ := μ)) = μ.val := by
  let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := μ)
  have hα : α.val ≠ 0 := ne_of_gt ((bot_lt_iff_ne_bot.mpr hLim.ne_bot).trans_le hμα)
  have hOne : (1 : Ordinal.{0}) + μ.val = μ.val :=
    Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)
  have hSB : (s.summableRootPolishSubgroup (G := G) hα).subgroup ≤ B.subgroup :=
    s.summableRoot_subgroup_le_before_of_le hα hμα
  have hEq : soleckiStage B μ = B := by
    have h := s.soleckiStage_eq_before_of_interior_sandwich hα B hSB le_rfl hμα μ hOne.le
    have hId : (⟨1 + μ.val, (hOne ▸ hμα).trans_lt α.property⟩ : CountableOrdinal) = μ :=
      Subtype.ext hOne
    rwa [hId] at h
  change soleckiRank B = μ.val
  unfold soleckiRank
  apply IsLeast.csInf_eq
  refine ⟨⟨μ, rfl, hEq⟩, ?_⟩
  rintro _ ⟨a, rfl, ha⟩
  apply le_of_not_gt
  intro haμ
  have hγlt : (1 : Ordinal.{0}) + a.val < μ.val :=
    (add_lt_add_right haμ 1).trans_le hOne.le
  let γ : CountableOrdinal := ⟨1 + a.val, (hγlt.trans_le hμα).trans α.property⟩
  have hγpos : 0 < γ.val := (show (0 : Ordinal.{0}) < 1 from zero_lt_one).trans_le le_self_add
  have hS := s.soleckiStage_eq_before_of_interior_sandwich hα B hSB le_rfl hμα a hγlt.le
  have hB : s.beforeSubgroup (G := G) (α := α) γ.val = B.subgroup :=
    congrArg PolishSubgroup.subgroup (hS.symm.trans ha)
  apply not_le_of_gt (s.stageCarrier_ssubset_beforeCarrier (H := G) (α := α) (γ := γ)
    hγpos (hγlt.le.trans hμα))
  intro x hx
  have hxB : x ∈ B.subgroup := hB ▸ (s.mem_beforeSubgroup x γ.val).2 hx
  exact (s.mem_beforeCarrier_iff x μ.val).1 ((s.mem_beforeSubgroup x μ.val).1 hxB) γ.val hγlt

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
