module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePolishStageModel
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeRelativePiThreeUpper
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiIntermediateCriterion

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Function Topology TopologicalSpace BorelHierarchy
open SequenceGroups
open scoped Ordinal

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace Z] [SeparableSpace Z] {α γ : CountableOrdinal}

local notation "A" => TreeAmbient s (Z := Z) (α := α)

/-- The ambient zero-stage element's original leaf assignment. -/
def treeAmbientLeaf (x : A) : s.Ambient α Z :=
  (show treeSpace s 0 from Multiplicative.toAdd x).val

omit [CompleteSpace Z] [SeparableSpace Z] in
theorem treeAmbientLeaf_injective : Injective (treeAmbientLeaf (Z := Z) (α := α) s) :=
  fun _ _ h ↦ Subtype.ext h

theorem treePolishStage_antitone {δ ε : Ordinal} (h : δ ≤ ε) :
    (treePolishStage s (Z := Z) (α := α) ε).subgroup ≤ (treePolishStage s δ).subgroup := by
  intro x hx
  rw [mem_treePolishStage] at hx ⊢
  exact (treeInclusion s h ⟨_, hx⟩).property

theorem treePolishStage_le_before {δ : Ordinal} (hγ : γ.val ≠ 0) (h : γ.val ≤ δ) :
    (treePolishStage s (Z := Z) (α := α) δ).subgroup ≤ (treePolishBefore s hγ).subgroup := by
  intro x hx
  rw [mem_treePolishStage] at hx
  rw [mem_treePolishBefore]
  exact (treeIntoBefore s h ⟨_, hx⟩).property

theorem treePolishBefore_le_stage {δ : Ordinal} (hγ : γ.val ≠ 0) (h : δ < γ.val) :
    (treePolishBefore s (Z := Z) (α := α) hγ).subgroup ≤ (treePolishStage s δ).subgroup := by
  intro x hx
  rw [mem_treePolishBefore] at hx
  rw [mem_treePolishStage]
  exact hx _ h

theorem treePolishBefore_antitone {δ : CountableOrdinal} (hγ : γ.val ≠ 0)
    (hδ : δ.val ≠ 0) (h : γ.val ≤ δ.val) :
    (treePolishBefore s (Z := Z) (α := α) hδ).subgroup ≤ (treePolishBefore s hγ).subgroup := by
  intro x hx
  rw [mem_treePolishBefore] at hx ⊢
  exact fun o ho ↦ hx o (ho.trans_le h)

theorem treePolishStageHomeomorph_zero (δ : Ordinal) :
    treePolishStageHomeomorph s (Z := Z) (α := α) δ 0 = 1 := by
  apply Subtype.ext
  apply treeAmbientLeaf_injective s
  exact (treePolishStageHomeomorph_val s δ
    (show treeSpace s (Z := Z) (α := α) δ from
      (0 : NormedTreeStage s (Z := Z) (α := α) δ))).trans
      ((allStage_zero_val s (Z := Z) (α := α) δ).trans
        (allStage_zero_val s (Z := Z) (α := α) 0).symm)

theorem treePolishStage_dense_in_stage {δ : Ordinal} (hδα : δ ≤ α.val) :
    @Dense _ (treePolishStage s (Z := Z) (α := α) δ).topology
      {x | (x : A) ∈ (treePolishStage s α.val).subgroup} := by
  let P := treePolishStage s (Z := Z) (α := α) δ
  let : TopologicalSpace P.subgroup := P.topology
  let e := treePolishStageHomeomorph s (Z := Z) (α := α) δ
  let inc : NormedTreeStage s (Z := Z) (α := α) α.val →
      NormedTreeStage s (Z := Z) (α := α) δ := treeInclusion s hδα
  have h : DenseRange inc := denseRange_treeInclusion s hδα
  apply (e.surjective.denseRange.comp h e.continuous).mono
  rintro _ ⟨x, rfl⟩
  change (e (inc x) : A) ∈ (treePolishStage s α.val).subgroup
  rw [mem_treePolishStage]
  exact (treePolishStageHomeomorph_val s δ (treeInclusion s hδα x)).symm ▸
    (show treeSpace s α.val from x).property

/-- The literal Π₃ relative bound transported to the canonical subgroup topology. -/
theorem treePolishStage_in_before_isPi_three (hγ : 0 < γ.val) :
    @IsPi _ (treePolishBefore s (Z := Z) (α := α) hγ.ne').topology 3
      {x | (x : A) ∈ (treePolishStage s γ.val).subgroup} := by
  let B := treePolishBefore s (Z := Z) (α := α) hγ.ne'
  let : TopologicalSpace B.subgroup := B.topology
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  let e := treePolishBeforeHomeomorph s (Z := Z) (α := α) hγ.ne'
  have h := (printedRelativeStage_isPi_three s (Z := Z) (α := α) hγ).preimage e.symm.continuous
  have heq : e.symm ⁻¹' printedRelativeStage (Z := Z) (α := α) s γ =
      {x : B.subgroup | (x : A) ∈ (treePolishStage s γ.val).subgroup} := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [mem_preimage, e.symm_apply_apply]
    change y.val ∈ treeCarrier s γ.val ↔ (e y : A) ∈ (treePolishStage s γ.val).subgroup
    rw [mem_treePolishStage, treePolishBeforeHomeomorph_val s hγ.ne' y]
  rwa [heq] at h

omit [CompleteSpace Z] [SeparableSpace Z] in
theorem treeStage_norm_eq (δ : Ordinal) (x : NormedTreeStage s (Z := Z) (α := α) δ) :
    ‖x‖ = prescribedNorm s (show treeSpace s δ from x) :=
  allStage_norm s δ x

/-- The ball comparison in the intrinsic subgroups is the literal comparison
of finite truncations in the weighted Banach and projective stages. -/
theorem treePolishClosureNeighborhood (hγ : 0 < γ.val) (hγα : γ.val ≤ α.val)
    (U : Set (treePolishStage s (Z := Z) (α := α) α.val).subgroup)
    (hU : @IsOpen _ (treePolishStage s (Z := Z) (α := α) α.val).topology U) (hOne : 1 ∈ U) :
    let P := treePolishStage s (Z := Z) (α := α) γ.val
    let B := treePolishBefore s (Z := Z) (α := α) hγ.ne'
    let hP := treePolishStage_le_before (Z := Z) (α := α) s hγ.ne' le_rfl
    let hNB := treePolishStage_le_before (Z := Z) (α := α) s hγ.ne' hγα
    ∃ W : Set P.subgroup, @IsOpen _ P.topology W ∧ 1 ∈ W ∧
      ∀ x ∈ W, PolishSubgroup.inclusion hP x ∈
        @closure B.subgroup B.topology (PolishSubgroup.inclusion hNB '' U) := by
  let N := treePolishStage s (Z := Z) (α := α) α.val
  let P := treePolishStage s (Z := Z) (α := α) γ.val
  let B := treePolishBefore s (Z := Z) (α := α) hγ.ne'
  let hP := treePolishStage_le_before (Z := Z) (α := α) s hγ.ne' le_rfl
  let hNB := treePolishStage_le_before (Z := Z) (α := α) s hγ.ne' hγα
  let : TopologicalSpace N.subgroup := N.topology
  let : TopologicalSpace P.subgroup := P.topology
  let : TopologicalSpace B.subgroup := B.topology
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  let eN := treePolishStageHomeomorph s (Z := Z) (α := α) α.val
  let eP := treePolishStageHomeomorph s (Z := Z) (α := α) γ.val
  let eB := treePolishBeforeHomeomorph s (Z := Z) (α := α) hγ.ne'
  have hOpen : IsOpen (eN ⁻¹' U) := hU.preimage eN.continuous
  have hZero : (0 : NormedTreeStage s (Z := Z) (α := α) α.val) ∈ eN ⁻¹' U := by
    change eN 0 ∈ U
    rwa [treePolishStageHomeomorph_zero]
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hZero)
  let W := eP '' Metric.ball 0 (r / 2)
  have hWOpen : IsOpen W := eP.isOpenMap _ Metric.isOpen_ball
  have hWOne : (1 : P.subgroup) ∈ W := by
    refine ⟨0, Metric.mem_ball_self (half_pos hr), treePolishStageHomeomorph_zero s γ.val⟩
  change ∃ W : Set P.subgroup, IsOpen W ∧ 1 ∈ W ∧
    ∀ x ∈ W, PolishSubgroup.inclusion hP x ∈ closure (PolishSubgroup.inclusion hNB '' U)
  refine ⟨W, hWOpen, hWOne, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxNorm : prescribedNorm s (show treeSpace s γ.val from x) ≤ r / 2 := by
    rw [← treeStage_norm_eq s γ.val x]
    exact (mem_ball_zero_iff.mp hx).le
  have hCl := treeBall_subset_closure s hγ hγα x hxNorm
  have hImg : eB (treeIntoBefore s le_rfl x) ∈ closure
      (eB '' (treeIntoBefore s hγα '' {z | prescribedNorm s z ≤ r / 2})) :=
    image_closure_subset_closure_image eB.continuous ⟨_, hCl, rfl⟩
  have hComm : eB (treeIntoBefore s le_rfl x) = PolishSubgroup.inclusion hP (eP x) := by
    apply Subtype.ext
    apply treeAmbientLeaf_injective s
    exact (treePolishBeforeHomeomorph_val s hγ.ne' (treeIntoBefore s le_rfl x)).trans
      (treePolishStageHomeomorph_val s γ.val x).symm
  rw [← hComm]
  apply closure_mono _ hImg
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hzMem : eN z ∈ U := by
    apply hBall
    apply mem_ball_zero_iff.mpr
    rw [treeStage_norm_eq s α.val z]
    exact hz.trans_lt (half_lt_self hr)
  refine ⟨eN z, hzMem, ?_⟩
  apply Subtype.ext
  apply treeAmbientLeaf_injective s
  exact (treePolishStageHomeomorph_val s α.val z).trans
    (treePolishBeforeHomeomorph_val s hγ.ne' (treeIntoBefore s hγα z)).symm

/-- The first step is exactly the inclusive stage for both top sources. -/
theorem treeFirstInIntermediate_eq (hγ : 0 < γ.val) (hγα : γ.val < α.val)
    (hα : α.val ≠ 0) (N : PolishSubgroup A)
    (hTN : (treePolishStage s α.val).subgroup ≤ N.subgroup)
    (hNT : N.subgroup ≤ (treePolishBefore s hα).subgroup)
    (hNB : N.subgroup ≤ (treePolishBefore s hγ.ne').subgroup) :
    firstInIntermediate N (treePolishBefore s hγ.ne') hNB = (treePolishStage s γ.val).subgroup := by
  let T := treePolishStage s (Z := Z) (α := α) α.val
  let P := treePolishStage s (Z := Z) (α := α) γ.val
  let B := treePolishBefore s (Z := Z) (α := α) hγ.ne'
  let : TopologicalSpace T.subgroup := T.topology
  let : TopologicalSpace P.subgroup := P.topology
  let : TopologicalSpace B.subgroup := B.topology
  let : TopologicalSpace N.subgroup := N.topology
  have hNP : N.subgroup ≤ P.subgroup := hNT.trans (treePolishBefore_le_stage s hα hγα)
  have hPB : P.subgroup ≤ B.subgroup := treePolishStage_le_before s hγ.ne' le_rfl
  apply firstInIntermediate_eq_of_closure_neighborhoods N P B hNP hPB
  · exact (treePolishStage_dense_in_stage s hγα.le).mono fun _ hx ↦ hTN hx
  · intro V hV hOne
    let U := PolishSubgroup.inclusion hTN ⁻¹' V
    have hOpen : IsOpen U := hV.preimage (PolishSubgroup.continuous_subgroup_inclusion hTN)
    have hUOne : (1 : T.subgroup) ∈ U := by
      change PolishSubgroup.inclusion hTN 1 ∈ V
      rwa [map_one]
    obtain ⟨W, hW, hWOne, hCl⟩ := treePolishClosureNeighborhood s hγ hγα.le U hOpen hUOne
    refine ⟨W, hW, hWOne, fun x hx ↦ closure_mono ?_ (hCl x hx)⟩
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨PolishSubgroup.inclusion hTN z, hz, Subtype.ext rfl⟩
  · exact treePolishStage_in_before_isPi_three s hγ

end Papers.ComplexityPolishSubgroups20261115.BanachTree
