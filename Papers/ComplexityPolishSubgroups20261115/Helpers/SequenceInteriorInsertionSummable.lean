module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionRows
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootSubgroups

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Filter Set Topology
open scoped ENNReal

variable (s : CofinalSystem)

theorem eq_root_of_level_eq_height {α : CountableOrdinal} (hα : α.val ≠ 0) (u : s.Node α)
    (hu : (s.level u).val = α.val) : u = s.root α := by
  cases hp : u.val with
  | nil => exact Subtype.ext hp
  | cons i p =>
    let v := s.child (s.root α) hα i
    have hpv : v.val <+: u.val := ⟨p, hp.symm⟩
    have hlt := (s.level_le_of_path_prefix hpv).trans_lt (s.child_lt (s.root α) hα i)
    exact (ne_of_lt hlt hu).elim

variable {H : Type*} [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
  {α γ : CountableOrdinal}

omit [IsTopologicalGroup H] in
/-- At the height of the tree, only the root convergence condition is new. -/
theorem mem_stageCarrier_height_iff (hα : α.val ≠ 0) (x : s.Ambient α H) :
    x ∈ s.stageCarrier α.val ↔
      x ∈ s.beforeCarrier α.val ∧ ∃ a, Tendsto (s.rootRow x hα) atTop (𝓝 a) := by
  rw [s.mem_stageCarrier_iff]
  constructor
  · rintro ⟨hBefore, hRoot⟩
    exact ⟨hBefore, hRoot (s.root α) hα rfl⟩
  · rintro ⟨hBefore, hRoot⟩
    refine ⟨hBefore, fun u hu hRank ↦ ?_⟩
    have hEq := s.eq_root_of_level_eq_height hα u hRank
    subst u
    exact hRoot

theorem level_successor_root_child (hα : γ.succ.val ≠ 0) (i : ℕ) :
    (s.level (s.child (s.root γ.succ) hα i)).val = γ.val := by
  change (s.pathLevel γ.succ [i]).val = γ.val
  rw [pathLevel_cons, pathLevel_nil, s.child_succ]

/-- Insert one prescribed row below the chosen child of a successor root. -/
noncomputable def successorRootChildInsertion (hγ : 0 < γ.val)
    (hα : γ.succ.val ≠ 0) (k : ℕ) (r : ℕ → H) :
    s.beforeSubgroup (G := H) (α := γ.succ) γ.val :=
  s.isolatedInteriorRow hγ (s.child (s.root γ.succ) hα k) (s.level_successor_root_child hα k) r

theorem continuous_successorRootChildInsertion (hγ : 0 < γ.val)
    (hα : γ.succ.val ≠ 0) (k : ℕ) :
    @Continuous (ℕ → H) (s.beforeSubgroup (G := H) (α := γ.succ) γ.val)
      inferInstance s.beforeProjectiveTopology (s.successorRootChildInsertion hγ hα k) :=
  s.continuous_isolatedInteriorRow hγ (s.child (s.root γ.succ) hα k)
    (s.level_successor_root_child hα k)

/-- The successor root row is supported on the one chosen child. The
possibly nonidentity value is the actual limit when the prescribed row converges. -/
theorem rootRow_successorRootChildInsertion (hγ : 0 < γ.val)
    (hα : γ.succ.val ≠ 0) (k : ℕ) (r : ℕ → H) (i : ℕ) :
    s.rootRow (s.successorRootChildInsertion hγ hα k r).val hα i =
      if i = k then limUnder atTop r else 1 := by
  let u := s.child (s.root γ.succ) hα k
  let v := s.child (s.root γ.succ) hα i
  let hu := s.level_successor_root_child hα k
  let hv := s.level_successor_root_child hα i
  change s.nodeValue (s.isolatedInteriorRow hγ u hu r).val v = _
  rw [s.nodeValue_positive _ v (ne_of_gt (hv.symm ▸ hγ))]
  by_cases hi : i = k
  · subst i
    rw [if_pos rfl, s.row_isolatedInteriorRow_self hγ u hu]
  · rw [if_neg hi, s.row_isolatedInteriorRow_other hγ u v hu hv
      (fun hEq ↦ hi (s.child_index_injective (s.root γ.succ) hα hEq)) r]
    exact tendsto_const_nhds.limUnder_eq

/-- The exact reduction used for successor-height summable groups in the
manuscript's proof of the difference-class case. -/
theorem successorRootChildInsertion_mem_summableCarrier_iff (hγ : 0 < γ.val)
    (hα : γ.succ.val ≠ 0) (k : ℕ) (r : ℕ → H) (L : GroupNorm H) :
    (s.successorRootChildInsertion hγ hα k r).val ∈ s.summableCarrier (extendedLength L) hα ↔
      ∃ a, Tendsto r atTop (𝓝 a) := by
  let u := s.child (s.root γ.succ) hα k
  let hu := s.level_successor_root_child hα k
  let x := (s.successorRootChildInsertion hγ hα k r).val
  have hStage : x ∈ s.stageCarrier γ.val ↔ ∃ a, Tendsto r atTop (𝓝 a) :=
    s.isolatedInteriorRow_mem_stageCarrier_iff hγ u hu r
  change (x ∈ s.stageCarrier γ.succ.val ∧
    (∑' n : ℕ, extendedLength L (s.rootRow x hα n)) < ⊤) ↔ _
  constructor
  · rintro ⟨hx, _⟩
    exact hStage.mp (s.stageCarrier_antitone (by rw [CountableOrdinal.succ_val]; exact (lt_add_one _).le) hx)
  · intro hr
    have hStageγ := hStage.mpr hr
    have hBefore : x ∈ s.beforeCarrier γ.succ.val := by
      intro v hv hlt
      rw [CountableOrdinal.succ_val] at hlt
      exact hStageγ v hv (Order.lt_add_one_iff.mp hlt)
    have hOutside (i : ℕ) (hi : i ≠ k) : s.rootRow x hα i = 1 := by
      rw [s.rootRow_successorRootChildInsertion hγ hα k r i, if_neg hi]
    have hEventually : ∀ᶠ i : ℕ in atTop, s.rootRow x hα i = 1 :=
      eventually_atTop.mpr ⟨k + 1, fun i hi ↦ hOutside i (by omega)⟩
    have hRoot : Tendsto (s.rootRow x hα) atTop (𝓝 (1 : H)) :=
      tendsto_const_nhds.congr' (hEventually.mono (fun _ h ↦ h.symm))
    refine ⟨(s.mem_stageCarrier_height_iff hα x).mpr ⟨hBefore, 1, hRoot⟩, ?_⟩
    rw [tsum_eq_sum (s := {k}) (fun i hi ↦ by
      rw [hOutside i (fun he ↦ hi (Finset.mem_singleton.mpr he)), extendedLength_one])]
    rw [Finset.sum_singleton]
    exact ENNReal.ofReal_lt_top

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
