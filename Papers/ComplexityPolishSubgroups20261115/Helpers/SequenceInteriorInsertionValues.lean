module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionTree

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Filter Topology

variable (s : CofinalSystem) {α γ : CountableOrdinal} {G : Type*} [Group G]

/-- Use the unique branch input when the node is in a selected subtree,
and the identity when the path skips that family of subtrees. -/
noncomputable def interiorInsertionValue (hγ : 0 < γ.val)
    (z : s.InteriorInsertionIndex α γ → G) (u : s.Node α) : G := by
  classical
  exact if h : ∃ b, s.InteriorInsertionBranchFor hγ u b then z h.choose else 1

theorem interiorInsertionValue_eq_of_branch (hγ : 0 < γ.val)
    (z : s.InteriorInsertionIndex α γ → G) {u : s.Node α}
    {b : s.InteriorInsertionIndex α γ} (hb : s.InteriorInsertionBranchFor hγ u b) :
    s.interiorInsertionValue hγ z u = z b := by
  classical
  have h : ∃ a, s.InteriorInsertionBranchFor hγ u a := ⟨b, hb⟩
  rw [interiorInsertionValue, dif_pos h, s.interiorInsertionBranch_unique hγ h.choose_spec hb]

theorem interiorInsertionValue_eq_one_of_no_branch (hγ : 0 < γ.val)
    (z : s.InteriorInsertionIndex α γ → G) {u : s.Node α}
    (hu : ¬ ∃ b, s.InteriorInsertionBranchFor hγ u b) :
    s.interiorInsertionValue hγ z u = 1 := by
  classical
  rw [interiorInsertionValue, dif_neg hu]

theorem interiorInsertionValue_child_eq (hγ : 0 < γ.val)
    (z : s.InteriorInsertionIndex α γ → G) {u : s.Node α}
    (hu : (s.level u).val ≠ 0) (hlt : (s.level u).val < γ.val) (i : ℕ) :
    s.interiorInsertionValue hγ z (s.child u hu i) = s.interiorInsertionValue hγ z u := by
  by_cases hs : ∃ b, s.InteriorInsertionBranchFor hγ u b
  · obtain ⟨b, hb⟩ := hs
    rw [s.interiorInsertionValue_eq_of_branch hγ z
      ((s.interiorInsertionBranchFor_child_iff hγ hu hlt i b).mpr hb),
      s.interiorInsertionValue_eq_of_branch hγ z hb]
  · have hc : ¬ ∃ b, s.InteriorInsertionBranchFor hγ (s.child u hu i) b := by
      rintro ⟨b, hb⟩
      exact hs ⟨b, (s.interiorInsertionBranchFor_child_iff hγ hu hlt i b).mp hb⟩
    rw [s.interiorInsertionValue_eq_one_of_no_branch hγ z hs,
      s.interiorInsertionValue_eq_one_of_no_branch hγ z hc]

/-- The leaf assignment in the manuscript, as a homomorphism into the ambient product. -/
noncomputable def interiorInsertionLeaves (hγ : 0 < γ.val) :
    (s.InteriorInsertionIndex α γ → G) →* s.Ambient α G where
  toFun z l := s.interiorInsertionValue hγ z l.val
  map_one' := by
    classical
    funext l
    by_cases hs : ∃ b, s.InteriorInsertionBranchFor hγ l.val b
    · obtain ⟨b, hb⟩ := hs
      exact s.interiorInsertionValue_eq_of_branch hγ 1 hb
    · exact s.interiorInsertionValue_eq_one_of_no_branch hγ 1 hs
  map_mul' z w := by
    classical
    funext l
    change s.interiorInsertionValue hγ (z * w) l.val =
      s.interiorInsertionValue hγ z l.val * s.interiorInsertionValue hγ w l.val
    by_cases hs : ∃ b, s.InteriorInsertionBranchFor hγ l.val b
    · obtain ⟨b, hb⟩ := hs
      rw [s.interiorInsertionValue_eq_of_branch hγ (z * w) hb,
        s.interiorInsertionValue_eq_of_branch hγ z hb, s.interiorInsertionValue_eq_of_branch hγ w hb]
      rfl
    · rw [s.interiorInsertionValue_eq_one_of_no_branch hγ (z * w) hs,
        s.interiorInsertionValue_eq_one_of_no_branch hγ z hs,
        s.interiorInsertionValue_eq_one_of_no_branch hγ w hs, mul_one]

variable [TopologicalSpace G]

theorem continuous_interiorInsertionValue (hγ : 0 < γ.val) (u : s.Node α) :
    Continuous (fun z : s.InteriorInsertionIndex α γ → G ↦ s.interiorInsertionValue hγ z u) := by
  by_cases hs : ∃ b, s.InteriorInsertionBranchFor hγ u b
  · obtain ⟨b, hb⟩ := hs
    simpa only [s.interiorInsertionValue_eq_of_branch hγ _ hb] using
      (continuous_apply b : Continuous (fun z : s.InteriorInsertionIndex α γ → G ↦ z b))
  · simpa only [s.interiorInsertionValue_eq_one_of_no_branch hγ _ hs] using
      (continuous_const : Continuous (fun _ : s.InteriorInsertionIndex α γ → G ↦ (1 : G)))

theorem continuous_interiorInsertionLeaves (hγ : 0 < γ.val) :
    Continuous (s.interiorInsertionLeaves (G := G) (α := α) hγ) :=
  continuous_pi fun l ↦ s.continuous_interiorInsertionValue hγ l.val

variable [T2Space G]

/-- The source's transfinite induction computes the actual recursive value
at every node of every stage strictly below gamma. -/
theorem nodeValue_interiorInsertionLeaves (hγ : 0 < γ.val)
    (z : s.InteriorInsertionIndex α γ → G) (u : s.Node α) (hlt : (s.level u).val < γ.val) :
    s.nodeValue (s.interiorInsertionLeaves hγ z) u = s.interiorInsertionValue hγ z u := by
  induction u using (s.node_wellFounded α).induction with
  | h u ih =>
    by_cases hzero : (s.level u).val = 0
    · exact s.nodeValue_leaf _ ⟨u, hzero⟩
    · rw [s.nodeValue_positive _ u hzero]
      have hrow : s.row (s.interiorInsertionLeaves hγ z) u hzero =
          fun _ ↦ s.interiorInsertionValue hγ z u := by
        funext i
        exact (ih (s.child u hzero i) (s.child_lt u hzero i) ((s.child_lt u hzero i).trans hlt)).trans
          (s.interiorInsertionValue_child_eq hγ z hzero hlt i)
      rw [hrow]
      exact tendsto_const_nhds.limUnder_eq

theorem row_interiorInsertionLeaves_of_lt (hγ : 0 < γ.val)
    (z : s.InteriorInsertionIndex α γ → G) (u : s.Node α)
    (hu : (s.level u).val ≠ 0) (hlt : (s.level u).val < γ.val) :
    s.row (s.interiorInsertionLeaves hγ z) u hu = fun _ ↦ s.interiorInsertionValue hγ z u := by
  funext i
  exact (s.nodeValue_interiorInsertionLeaves hγ z (s.child u hu i)
    ((s.child_lt u hu i).trans hlt)).trans (s.interiorInsertionValue_child_eq hγ z hu hlt i)

theorem interiorInsertionLeaves_mem_before (hγ : 0 < γ.val) (z : s.InteriorInsertionIndex α γ → G) :
    s.interiorInsertionLeaves hγ z ∈ s.beforeCarrier γ.val := by
  intro u hu hlt
  change ∃ g, Tendsto (s.row (s.interiorInsertionLeaves hγ z) u hu) atTop (𝓝 g)
  rw [s.row_interiorInsertionLeaves_of_lt hγ z u hu hlt]
  exact ⟨_, tendsto_const_nhds⟩

theorem nodeValue_interiorInsertionChild (hγ : 0 < γ.val)
    (z : s.InteriorInsertionIndex α γ → G) (u : s.Node α) (hu : (s.level u).val = γ.val) (i : ℕ) :
    s.nodeValue (s.interiorInsertionLeaves hγ z) (s.interiorInsertionChild hγ u hu i).val =
      z (s.interiorInsertionChild hγ u hu i) :=
  (s.nodeValue_interiorInsertionLeaves hγ z _ (s.interiorInsertionChild hγ u hu i).property).trans
    (s.interiorInsertionValue_eq_of_branch hγ z (s.interiorInsertionBranchFor_child_self hγ u hu i))

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
