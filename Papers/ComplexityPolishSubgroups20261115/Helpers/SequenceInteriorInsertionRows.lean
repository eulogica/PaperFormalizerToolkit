module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionTopology
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeCofinal

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Filter Topology

variable (s : CofinalSystem) {α γ : CountableOrdinal}

/-- Every rank below a node is attained by one of its actual descendants.
At a larger rank, cofinality or the predecessor rule gives a child whose
rank remains above the target. -/
theorem exists_descendant_level (u : s.Node α) {δ : Ordinal.{0}}
    (hδ : δ ≤ (s.level u).val) :
    ∃ v : s.Node α, u.val <+: v.val ∧ (s.level v).val = δ := by
  induction u using (s.node_wellFounded α).induction with
  | h u ih =>
    rcases lt_or_eq_of_le hδ with hlt | he
    · have hu : (s.level u).val ≠ 0 := ne_of_gt (zero_le.trans_lt hlt)
      obtain ⟨i, hi⟩ := BanachTree.childLevel_eventually_ge s (s.level u) hlt
      obtain ⟨v, hp, hv⟩ := ih (s.child u hu i) (s.child_lt u hu i)
        ((hi i le_rfl).trans_eq (congrArg Subtype.val (s.level_child u hu i)).symm)
      exact ⟨v, (u.val.prefix_append [i]).trans hp, hv⟩
    · exact ⟨u, ⟨[], List.append_nil _⟩, he.symm⟩

theorem exists_node_level (hγα : γ.val ≤ α.val) : ∃ u : s.Node α, (s.level u).val = γ.val := by
  obtain ⟨u, _, hu⟩ := s.exists_descendant_level (s.root α) hγα
  exact ⟨u, hu⟩

variable {G : Type*} [Group G]

/-- Prescribe one row and put the identity on every other input coordinate. -/
noncomputable def singleInteriorRowInput (hγ : 0 < γ.val) (u : s.Node α)
    (hu : (s.level u).val = γ.val) (r : ℕ → G) (b : s.InteriorInsertionIndex α γ) : G := by
  classical
  exact if h : ∃ i : ℕ, b = s.interiorInsertionChild hγ u hu i then r h.choose else 1

theorem singleInteriorRowInput_self (hγ : 0 < γ.val) (u : s.Node α)
    (hu : (s.level u).val = γ.val) (r : ℕ → G) (i : ℕ) :
    s.singleInteriorRowInput hγ u hu r (s.interiorInsertionChild hγ u hu i) = r i := by
  classical
  have h : ∃ j : ℕ, s.interiorInsertionChild hγ u hu i = s.interiorInsertionChild hγ u hu j :=
    ⟨i, rfl⟩
  have he : i = h.choose := s.child_index_injective u (ne_of_gt (hu.symm ▸ hγ))
    (congrArg Subtype.val h.choose_spec)
  rw [singleInteriorRowInput, dif_pos h, ← he]

theorem singleInteriorRowInput_other (hγ : 0 < γ.val) (u v : s.Node α)
    (hu : (s.level u).val = γ.val) (hv : (s.level v).val = γ.val) (hvne : v ≠ u)
    (r : ℕ → G) (i : ℕ) :
    s.singleInteriorRowInput hγ u hu r (s.interiorInsertionChild hγ v hv i) = 1 := by
  classical
  apply dif_neg
  rintro ⟨j, hj⟩
  have hPaths : v.val ++ [i] = u.val ++ [j] := congrArg (fun b ↦ b.val.val) hj
  exact hvne (Subtype.ext (List.append_inj_left' hPaths rfl))

variable [TopologicalSpace G]

theorem continuous_singleInteriorRowInput (hγ : 0 < γ.val) (u : s.Node α)
    (hu : (s.level u).val = γ.val) :
    Continuous (s.singleInteriorRowInput (G := G) hγ u hu) := by
  apply continuous_pi
  intro b
  by_cases h : ∃ i : ℕ, b = s.interiorInsertionChild hγ u hu i
  · simpa only [singleInteriorRowInput, dif_pos h] using (continuous_apply h.choose :
      Continuous (fun r : ℕ → G ↦ r h.choose))
  · simpa only [singleInteriorRowInput, dif_neg h] using
      (continuous_const : Continuous (fun _ : ℕ → G ↦ (1 : G)))

section Stage

variable {H : Type*} [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]

/-- Prescribe just one row of rank gamma in the actual before subgroup. -/
noncomputable def isolatedInteriorRow (hγ : 0 < γ.val) (u : s.Node α)
    (hu : (s.level u).val = γ.val) (r : ℕ → H) :
    s.beforeSubgroup (G := H) (α := α) γ.val :=
  s.interiorInsertion hγ (s.singleInteriorRowInput hγ u hu r)

theorem continuous_isolatedInteriorRow (hγ : 0 < γ.val) (u : s.Node α)
    (hu : (s.level u).val = γ.val) :
    @Continuous (ℕ → H) (s.beforeSubgroup (G := H) (α := α) γ.val) inferInstance
      s.beforeProjectiveTopology (s.isolatedInteriorRow hγ u hu) := by
  let : TopologicalSpace (s.beforeSubgroup (G := H) (α := α) γ.val) :=
    s.beforeProjectiveTopology
  exact (s.continuous_interiorInsertion hγ).comp (s.continuous_singleInteriorRowInput hγ u hu)

theorem row_isolatedInteriorRow_self (hγ : 0 < γ.val) (u : s.Node α)
    (hu : (s.level u).val = γ.val) (r : ℕ → H) :
    s.row (s.isolatedInteriorRow hγ u hu r).val u (ne_of_gt (hu.symm ▸ hγ)) = r := by
  funext i
  exact (s.nodeValue_interiorInsertion hγ (s.singleInteriorRowInput hγ u hu r) u hu i).trans
    (s.singleInteriorRowInput_self hγ u hu r i)

theorem row_isolatedInteriorRow_other (hγ : 0 < γ.val) (u v : s.Node α)
    (hu : (s.level u).val = γ.val) (hv : (s.level v).val = γ.val) (hvne : v ≠ u)
    (r : ℕ → H) :
    s.row (s.isolatedInteriorRow hγ u hu r).val v (ne_of_gt (hv.symm ▸ hγ)) = fun _ ↦ 1 := by
  funext i
  exact (s.nodeValue_interiorInsertion hγ (s.singleInteriorRowInput hγ u hu r) v hv i).trans
    (s.singleInteriorRowInput_other hγ u v hu hv hvne r i)

/-- Membership in the next intrinsic stage is equivalent to convergence
of the prescribed sequence. All other rows of that rank are constant. -/
theorem isolatedInteriorRow_mem_stageCarrier_iff (hγ : 0 < γ.val) (u : s.Node α)
    (hu : (s.level u).val = γ.val) (r : ℕ → H) :
    (s.isolatedInteriorRow hγ u hu r).val ∈ s.stageCarrier γ.val ↔
      ∃ a, Tendsto r atTop (𝓝 a) := by
  rw [s.mem_stageCarrier_iff]
  constructor
  · intro h
    rw [← s.row_isolatedInteriorRow_self hγ u hu r]
    exact h.2 u (ne_of_gt (hu.symm ▸ hγ)) hu
  · intro hr
    refine ⟨(s.mem_beforeSubgroup _ _).mp (s.isolatedInteriorRow hγ u hu r).property, ?_⟩
    intro v hv hvRank
    change ∃ a, Tendsto (s.row (s.isolatedInteriorRow hγ u hu r).val v hv) atTop (𝓝 a)
    by_cases heq : v = u
    · subst v
      rw [s.row_isolatedInteriorRow_self hγ u hu r]
      exact hr
    · rw [s.row_isolatedInteriorRow_other hγ u v hu hvRank heq r]
      exact ⟨1, tendsto_const_nhds⟩

/-- The first sentence of Corollary 9.9, on the actual stage carriers. -/
theorem stageCarrier_ssubset_beforeCarrier [Nontrivial H]
    (hγ : 0 < γ.val) (hγα : γ.val ≤ α.val) :
    s.stageCarrier (G := H) (α := α) γ.val ⊂ s.beforeCarrier γ.val := by
  obtain ⟨u, hu⟩ := s.exists_node_level hγα
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  let r (n : ℕ) : H := if n % 2 = 0 then a else 1
  have hDiverges : ¬ ∃ b, Tendsto r atTop (𝓝 b) := by
    rintro ⟨b, hb⟩
    have hEven : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun k ↦ ⟨k, fun n hn ↦ by omega⟩
    have hOdd : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun k ↦ ⟨k, fun n hn ↦ by omega⟩
    have hEvenConst : (fun n : ℕ ↦ r (2 * n)) = fun _ ↦ a := by
      funext n
      have h : (2 * n) % 2 = 0 := by omega
      exact if_pos h
    have hOddConst : (fun n : ℕ ↦ r (2 * n + 1)) = fun _ ↦ (1 : H) := by
      funext n
      have h : (2 * n + 1) % 2 ≠ 0 := by omega
      exact if_neg h
    have hA : Tendsto (fun _ : ℕ ↦ a) atTop (𝓝 b) := hEvenConst ▸ hb.comp hEven
    have hOne : Tendsto (fun _ : ℕ ↦ (1 : H)) atTop (𝓝 b) := hOddConst ▸ hb.comp hOdd
    exact ha ((tendsto_nhds_unique tendsto_const_nhds hA).trans
      (tendsto_nhds_unique hOne tendsto_const_nhds))
  let y := s.isolatedInteriorRow hγ u hu r
  exact (Set.ssubset_iff_of_subset (s.stageCarrier_subset_before γ.val)).mpr
    ⟨y.val, (s.mem_beforeSubgroup _ _).mp y.property,
      fun hy ↦ hDiverges ((s.isolatedInteriorRow_mem_stageCarrier_iff hγ u hu r).mp hy)⟩

end Stage

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
