module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeTruncationTheorem

/-!
# Norm-controlled finite-subtree approximation

The first layer proves actual node-value subtraction and constructs the literal
difference element. These are prerequisites for the finite-row/crossing error
estimate, not assumptions of density or ball closure.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped OnePoint
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- Weighted recursive node values subtract on their actual convergence carriers. -/
theorem nodeValue_sub_of_treeSpace {γ : Ordinal}
    (x y : treeSpace s (Z := Z) (α := α) γ) (u : s.Node α)
    (hu : (s.level u).val ≤ γ) :
    nodeValue s (x.val - y.val) u = nodeValue s x.val u - nodeValue s y.val u := by
  revert hu
  refine (s.node_wellFounded α).induction
    (C := fun v ↦ ∀ hv : (s.level v).val ≤ γ,
      nodeValue s (x.val - y.val) v = nodeValue s x.val v - nodeValue s y.val v) u ?_
  intro u ih hu
  by_cases hz : (s.level u).val = 0
  · rw [nodeValue_leaf s (x.val - y.val) ⟨u, hz⟩,
      nodeValue_leaf s x.val ⟨u, hz⟩, nodeValue_leaf s y.val ⟨u, hz⟩]
    rfl
  · rw [nodeValue_positive s _ u hz]
    have he : row s (x.val - y.val) u = fun n ↦ row s x.val u n - row s y.val u n := by
      funext n
      rw [row_positive s _ u hz n, row_positive s x.val u hz n,
        row_positive s y.val u hz n,
        ih (s.child u hz n) (s.child_lt u hz n) ((s.child_lt u hz n).le.trans hu)]
      exact smul_sub _ _ _
    have hx := (OnePoint.continuous_iff_from_nat (rowFunction s x.val u)).1
      (continuous_rowFunction_of_treeSpace s x u hu)
    have hy := (OnePoint.continuous_iff_from_nat (rowFunction s y.val u)).1
      (continuous_rowFunction_of_treeSpace s y u hu)
    change Tendsto (row s x.val u) atTop (𝓝 (nodeValue s x.val u)) at hx
    change Tendsto (row s y.val u) atTop (𝓝 (nodeValue s y.val u)) at hy
    rw [he]
    exact (hx.sub hy).limUnder_eq

/-- Row subtraction is literal, at every node defined through the input stage. -/
theorem row_sub_of_treeSpace {γ : Ordinal}
    (x y : treeSpace s (Z := Z) (α := α) γ) (u : s.Node α)
    (hu : (s.level u).val ≤ γ) (n : ℕ) :
    row s (x.val - y.val) u n = row s x.val u n - row s y.val u n := by
  by_cases hz : (s.level u).val = 0
  · rw [row_leaf s _ ⟨u, hz⟩ n, row_leaf s x.val ⟨u, hz⟩ n,
      row_leaf s y.val ⟨u, hz⟩ n]
    rfl
  · rw [row_positive s _ u hz n, row_positive s x.val u hz n,
      row_positive s y.val u hz n,
      nodeValue_sub_of_treeSpace s x y (s.child u hz n) ((s.child_lt u hz n).le.trans hu)]
    exact smul_sub _ _ _

/-- Actual pointwise subtraction preserves the stage carrier, including rank zero. -/
theorem treeCarrier_sub_of_treeSpace {γ : Ordinal}
    (x y : treeSpace s (Z := Z) (α := α) γ) : x.val - y.val ∈ treeCarrier s γ := by
  by_cases hγ : γ = 0
  · subst γ
    apply (mem_treeCarrier_zero s _).2
    refine ⟨leafRepresentative s x - leafRepresentative s y, ?_⟩
    intro u
    change leafRepresentative s x u - leafRepresentative s y u = x.val u - y.val u
    rw [leafRepresentative_eval, leafRepresentative_eval]
  · have hx : x.val ∈ treeSubmodule s hγ := (mem_treeSubmodule s hγ x.val).2 x.property
    have hy : y.val ∈ treeSubmodule s hγ := (mem_treeSubmodule s hγ y.val).2 y.property
    change x.val - y.val ∈ treeSubmodule s hγ
    exact Submodule.sub_mem (R := ℝ) (M := s.Ambient α Z)
      (module_M := inferInstance) (treeSubmodule s hγ) hx hy

/-- The literal difference vector, without an assumed normed-space proxy. -/
noncomputable def differenceTree {γ : Ordinal}
    (x y : treeSpace s (Z := Z) (α := α) γ) : treeSpace s (Z := Z) (α := α) γ :=
  ⟨x.val - y.val, treeCarrier_sub_of_treeSpace s x y⟩

@[simp] theorem differenceTree_val {γ : Ordinal}
    (x y : treeSpace s (Z := Z) (α := α) γ) :
    (differenceTree s x y).val = x.val - y.val := rfl

/-- Every positive threshold leaves only finitely many large c0 coordinates. -/
theorem finite_large_c0_norm {I V : Type*} [NormedAddCommGroup V]
    (f : DiscreteC0 I V) {ε : ℝ} (hε : 0 < ε) :
    Set.Finite {i : I | ε ≤ ‖f i‖} := by
  have ht := (hasC0Representative_iff_tendsto_cofinite (fun i ↦ f i)).1
    ⟨f, fun _ ↦ rfl⟩
  have he : ∀ᶠ i in cofinite, ‖f i‖ < ε := by
    simpa only [dist_zero_right] using Metric.tendsto_nhds.1 ht ε hε
  exact (Filter.eventually_cofinite.1 he).subset fun i hi ↦ not_lt_of_ge hi

/-- Deletion gives a constant-one bound on every finite row entry of the error. -/
theorem norm_row_difference_truncated_le {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (u : s.Node α)
    (hu : (s.level u).val ≤ γ) (n : ℕ) :
    ‖row s (differenceTree s x (truncatedTree s F x hF γ)).val u n‖ ≤
      ‖row s x.val u n‖ := by
  classical
  rw [differenceTree_val, row_sub_of_treeSpace s x (truncatedTree s F x hF γ) u hu n]
  by_cases hz : (s.level u).val = 0
  · simp only [row_leaf s x.val ⟨u, hz⟩ n,
      row_leaf s (truncatedTree s F x hF γ).val ⟨u, hz⟩ n]
    change ‖x.val ⟨u, hz⟩ - s.truncateLeaves F x.val ⟨u, hz⟩‖ ≤ _
    rw [s.truncateLeaves_apply]
    split_ifs
    · simpa only [sub_self, norm_zero] using norm_nonneg (x.val ⟨u, hz⟩)
    · simp only [sub_zero, le_refl]
  · change ‖row s x.val u n - row s (s.truncateLeaves F x.val) u n‖ ≤ _
    rw [row_truncateLeaves s F x.val u hz n]
    split_ifs
    · simpa only [sub_self, norm_zero] using norm_nonneg (row s x.val u n)
    · simp only [sub_zero, le_refl]

/-- Every retained row has identically zero approximation error. -/
theorem row_difference_truncated_zero_of_mem {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (u : s.Node α)
    (hu : u ∈ s.finiteForest F) (n : ℕ) :
    row s (differenceTree s x (truncatedTree s F x hF γ)).val u n = 0 := by
  rw [differenceTree_val, row_sub_of_treeSpace s x (truncatedTree s F x hF γ) u
    (s.finiteForest_level_le hF hu) n]
  have he := congrFun (rowFunction_truncateLeaves_of_mem s F x.val u hu) (n : OnePoint ℕ)
  change row s (s.truncateLeaves F x.val) u n = row s x.val u n at he
  change row s x.val u n - row s (s.truncateLeaves F x.val) u n = 0
  rw [he, sub_self]

/-- Crossing-error coordinates are also unchanged or zero. -/
theorem norm_crossing_difference_truncated_le {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (p : Crossing s (α := α) γ) :
    ‖crossingValue s (differenceTree s x (truncatedTree s F x hF γ)).val p‖ ≤
      ‖crossingValue s x.val p‖ := by
  classical
  rw [crossingValue, differenceTree_val,
    nodeValue_sub_of_treeSpace s x (truncatedTree s F x hF γ)
      (s.child p.val.1 (crossing_parent_positive s p) p.val.2)
      (by rw [s.level_child]; exact p.property.1.le), truncatedTree_val, nodeValue_truncateLeaves]
  split_ifs
  · simpa only [sub_self, smul_zero, norm_zero] using norm_nonneg (crossingValue s x.val p)
  · simp only [sub_zero]
    exact le_rfl

/-- Retaining a crossing child makes that crossing-error coordinate zero. -/
theorem crossing_difference_truncated_zero_of_mem {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (p : Crossing s (α := α) γ)
    (hp : s.child p.val.1 (crossing_parent_positive s p) p.val.2 ∈ s.finiteForest F) :
    crossingValue s (differenceTree s x (truncatedTree s F x hF γ)).val p = 0 := by
  classical
  rw [crossingValue, differenceTree_val,
    nodeValue_sub_of_treeSpace s x (truncatedTree s F x hF γ)
      (s.child p.val.1 (crossing_parent_positive s p) p.val.2)
      (by rw [s.level_child]; exact p.property.1.le), truncatedTree_val, nodeValue_truncateLeaves,
    if_pos hp, sub_self, smul_zero]

/-- Concrete finite truncations approximate in the full positive-stage max norm. -/
theorem exists_truncation_error_le_positive {γ : Ordinal} (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (s.Node α)) (hF : ∀ v ∈ F, (s.level v).val ≤ γ),
      prescribedNorm s (differenceTree s x (truncatedTree s F x hF γ)) ≤ ε := by
  classical
  have hE := finite_large_c0_norm (rowRepresentative s hγ x) hε
  have hA := finite_large_c0_norm (crossingRepresentative s hγ x) hε
  let E := hE.toFinset
  let A := hA.toFinset
  let child : Crossing s (α := α) γ → s.Node α :=
    fun p ↦ s.child p.val.1 (crossing_parent_positive s p) p.val.2
  let F := E.image Subtype.val ∪ A.image child
  have hF : ∀ v ∈ F, (s.level v).val ≤ γ := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      exact u.property
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      simpa only [child, s.level_child] using p.property.1.le
  refine ⟨F, hF, ?_⟩
  rw [prescribedNorm, dif_neg hγ]
  apply max_le
  · apply (norm_discreteC0_le_iff _ hε.le).2
    intro u
    apply (convergentRow_norm_le_iff _ _).2
    intro n
    rw [rowRepresentative_apply, rowFunction_nat]
    by_cases hu : u ∈ E
    · have huF : u.val ∈ F := Finset.mem_union.2
        (Or.inl (Finset.mem_image.2 ⟨u, hu, rfl⟩))
      rw [row_difference_truncated_zero_of_mem s F x hF u.val
        (s.mem_finiteForest_self huF) n, norm_zero]
      exact hε.le
    · have hsmall : ‖rowRepresentative s hγ x u‖ < ε := by
        apply lt_of_not_ge
        intro h
        exact hu (by simpa only [E, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using h)
      refine (norm_row_difference_truncated_le s F x hF u.val u.property n).trans ?_
      have he : row s x.val u.val n = rowRepresentative s hγ x u n := by
        rw [rowRepresentative_apply, rowFunction_nat]
      rw [he]
      exact ((rowRepresentative s hγ x u).norm_coe_le_norm n).trans hsmall.le
  · apply (norm_discreteC0_le_iff _ hε.le).2
    intro p
    rw [crossingRepresentative_eval]
    by_cases hp : p ∈ A
    · have hpF : child p ∈ F := Finset.mem_union.2
        (Or.inr (Finset.mem_image.2 ⟨p, hp, rfl⟩))
      rw [crossing_difference_truncated_zero_of_mem s F x hF p
        (s.mem_finiteForest_self hpF), norm_zero]
      exact hε.le
    · have hsmall : ‖crossingRepresentative s hγ x p‖ < ε := by
        apply lt_of_not_ge
        intro h
        exact hp (by simpa only [A, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using h)
      refine (norm_crossing_difference_truncated_le s F x hF p).trans ?_
      rw [← crossingRepresentative_eval s hγ x p]
      exact hsmall.le

/-- Rank-zero approximation uses its genuine leaf c0 norm, not a positive-stage substitute. -/
theorem exists_truncation_error_le_zero
    (x : treeSpace s (Z := Z) (α := α) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (s.Node α)) (hF : ∀ v ∈ F, (s.level v).val ≤ 0),
      prescribedNorm s (differenceTree s x (truncatedTree s F x hF 0)) ≤ ε := by
  classical
  have hE := finite_large_c0_norm (leafRepresentative s x) hε
  let E := hE.toFinset
  let F := E.image Subtype.val
  have hF : ∀ v ∈ F, (s.level v).val ≤ 0 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact u.property.le
  refine ⟨F, hF, ?_⟩
  rw [prescribedNorm, dif_pos rfl]
  apply (norm_discreteC0_le_iff _ hε.le).2
  intro u
  rw [leafRepresentative_eval, differenceTree_val]
  change ‖x.val u - s.truncateLeaves F x.val u‖ ≤ ε
  rw [s.truncateLeaves_apply]
  split_ifs with hu
  · simpa only [sub_self, norm_zero] using hε.le
  · have huE : u ∉ E := by
      intro huE
      exact hu (s.mem_finiteForest_self (Finset.mem_image.2 ⟨u, huE, rfl⟩))
    have hsmall : ‖leafRepresentative s x u‖ < ε := by
      apply lt_of_not_ge
      intro h
      exact huE (by simpa only [E, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using h)
    simpa only [sub_zero, leafRepresentative_eval] using hsmall.le

/-- Uniform exact approximation statement for every stage, with zero handled explicitly. -/
theorem exists_truncation_error_le {γ : Ordinal}
    (x : treeSpace s (Z := Z) (α := α) γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (s.Node α)) (hF : ∀ v ∈ F, (s.level v).val ≤ γ),
      prescribedNorm s (differenceTree s x (truncatedTree s F x hF γ)) ≤ ε := by
  by_cases hγ : γ = 0
  · subst γ
    exact exists_truncation_error_le_zero s x hε
  · exact exists_truncation_error_le_positive s hγ x hε

/-- The actual selected stage algebra maps additively to the leaf assignment space. -/
noncomputable def stageLeafAddHom (γ : Ordinal) :
    letI := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
    treeSpace s (Z := Z) (α := α) γ →+ s.Ambient α Z := by
  letI := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
  exact { toFun := Subtype.val
          map_zero' := allStage_zero_val s γ
          map_add' := allStage_add_val s γ }

/-- Distance is exactly the prescribed norm of the actual pointwise difference. -/
theorem allStage_dist_eq_difference (γ : Ordinal)
    (x y : treeSpace s (Z := Z) (α := α) γ) :
    letI := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
    dist x y = prescribedNorm s (differenceTree s x y) := by
  let := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
  have he : x - y = differenceTree s x y :=
    Subtype.ext ((stageLeafAddHom s γ).map_sub x y)
  rw [dist_eq_norm, he]
  exact allStage_norm s γ (differenceTree s x y)

/-- Genuine density for the actual norm topology, obtained from the finite truncations. -/
theorem denseRange_treeInclusion {γ δ : Ordinal} (hγδ : γ ≤ δ) :
    @DenseRange (treeSpace s (Z := Z) (α := α) γ)
      (allStageNormedAddCommGroup s γ).toMetricSpace.toUniformSpace.toTopologicalSpace
      (treeSpace s (Z := Z) (α := α) δ) (treeInclusion s hγδ) := by
  let := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
  apply Metric.denseRange_iff.2
  intro x ε hε
  obtain ⟨F, hF, herr⟩ := exists_truncation_error_le s x (half_pos hε)
  refine ⟨truncatedTree s F x hF δ, ?_⟩
  rw [allStage_dist_eq_difference]
  have he : treeInclusion s hγδ (truncatedTree s F x hF δ) =
      truncatedTree s F x hF γ := Subtype.ext rfl
  rw [he]
  exact herr.trans_lt (half_lt_self hε)

end Papers.ComplexityPolishSubgroups20261115.BanachTree
