module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceSoleckiSuccessorComparison
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceSummableAmbientDensity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology SequenceGroups
open scoped Ordinal

variable {G : Type*} [NormedCommGroup G] [CompleteSpace G] [SecondCountableTopology G]
  (s : CofinalSystem) {α : CountableOrdinal}

namespace SequenceGroups.CofinalSystem

theorem summableRoot_subgroup_le_final_before (hα : α.val ≠ 0) :
    (s.summableRootPolishSubgroup (G := G) hα).subgroup ≤ s.beforeSubgroup α.val := by
  intro x hx
  have hx' : x ∈ ((s.summableRootPolishSubgroup (G := G) hα).subgroup : Set (s.Ambient α G)) := hx
  rw [s.summableRootPolishSubgroup_carrier] at hx'
  exact (s.mem_beforeSubgroup x α.val).2 (s.stageCarrier_subset_before α.val hx'.1)

/-- Proposition 9.6 for a Polish subgroup that contains the summable subgroup and is contained in
the strict-before subgroup of a level `δ`: its Solecki stages up to `δ` are the strict-before
subgroups. Equality is of Polish subgroups, including topology. -/
theorem soleckiStage_eq_before_of_sandwich_below {δ : Ordinal.{0}} (hδ : δ ≤ α.val)
    (hα : α.val ≠ 0) (N : PolishSubgroup (s.Ambient α G))
    (hSN : (s.summableRootPolishSubgroup (G := G) hα).subgroup ≤ N.subgroup)
    (hNb : N.subgroup ≤ s.beforeSubgroup δ)
    (a : CountableOrdinal) (ha : 1 + a.val ≤ δ) :
    soleckiStage N a = s.exactBeforePolishSubgroup (G := G) (α := α)
      (γ := ⟨1 + a.val, (ha.trans hδ).trans_lt α.property⟩) := by
  apply PolishSubgroup.eq_of_subgroup_eq
  have hDense : Dense (N.subgroup : Set (s.Ambient α G)) :=
    (s.dense_summableRootPolishSubgroup_ambient hα).mono hSN
  apply s.soleckiStage_subgroup_eq_before_of_successor_step N hDense _ a ha
  intro b hb hPrev
  let γ : CountableOrdinal := ⟨1 + b.val, (hb.trans_le hδ).trans α.property⟩
  let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)
  have hB : soleckiStage N b = B :=
    PolishSubgroup.eq_of_subgroup_eq _ _ hPrev
  have hN := soleckiStage_contains N b
  have hNB : N.subgroup ≤ B.subgroup := by rwa [← hB]
  have hγ : 0 < γ.val := (show (0 : Ordinal) < 1 from zero_lt_one).trans_le le_self_add
  calc
    (soleckiStage N b.succ).subgroup = firstInIntermediate N (soleckiStage N b) hN :=
      soleckiStage_succ_subgroup_eq_firstInIntermediate N b hN
    _ = firstInIntermediate N B hNB := firstInIntermediate_congr N _ _ hB hN hNB
    _ = s.stageSubgroup γ.val :=
      s.firstInIntermediate_eq_inclusive_of_summable_sandwich hγ (hb.trans_le hδ) hb hα N hSN hNb
        hNB

/-- For the displayed range of ranks, the same before stages arise for every
Polish source containing the summable subgroup and contained in the final
strict-before subgroup. Equality is of Polish subgroups, including topology. -/
theorem soleckiStage_eq_before_of_summable_sandwich
    (hα : α.val ≠ 0) (N : PolishSubgroup (s.Ambient α G))
    (hSN : (s.summableRootPolishSubgroup (G := G) hα).subgroup ≤ N.subgroup)
    (hNb : N.subgroup ≤ s.beforeSubgroup α.val)
    (a : CountableOrdinal) (ha : 1 + a.val ≤ α.val) :
    soleckiStage N a = s.exactBeforePolishSubgroup (G := G) (α := α)
      (γ := ⟨1 + a.val, ha.trans_lt α.property⟩) :=
  s.soleckiStage_eq_before_of_sandwich_below le_rfl hα N hSN hNb a ha

/-- Proposition 9.6 for the strict-before subgroup of a positive limit level `μ`: its Solecki stages
of index at most `μ` are the strict-before subgroups. -/
theorem soleckiStage_exactBefore_limit {μ : CountableOrdinal} (hμ : Order.IsSuccLimit μ.val)
    (hμα : μ.val ≤ α.val) (a : CountableOrdinal) (ha : a.val ≤ μ.val) :
    have ha' : 1 + a.val ≤ μ.val := (add_le_add_right ha 1).trans_eq
      (Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hμ))
    soleckiStage (s.exactBeforePolishSubgroup (G := G) (α := α) (γ := μ)) a =
      s.exactBeforePolishSubgroup (G := G) (α := α)
        (γ := ⟨1 + a.val, (ha'.trans hμα).trans_lt α.property⟩) := by
  intro ha'
  have hα : α.val ≠ 0 := (hμ.pos.trans_le hμα).ne'
  refine s.soleckiStage_eq_before_of_sandwich_below hμα hα _ (fun x hx ↦ ?_) le_rfl a ha'
  have h1 := (s.mem_beforeSubgroup x α.val).1 (s.summableRoot_subgroup_le_final_before hα hx)
  exact (s.mem_beforeSubgroup x μ.val).2 fun u hu hlt ↦ h1 u hu (hlt.trans_le hμα)

end SequenceGroups.CofinalSystem

/-- The complete summable-source identity of Proposition 9.6. -/
-- @node: prop:proposition-solecki-subgroups-p0
lemma solecki_subgroups_P0 (a : CountableOrdinal) (ha : 1 + a.val ≤ α.val) :
    let hα : α.val ≠ 0 := ne_of_gt
      ((show (0 : Ordinal) < 1 from zero_lt_one).trans_le (le_self_add.trans ha))
    soleckiStage (s.summableRootPolishSubgroup (G := G) hα) a =
      s.exactBeforePolishSubgroup (G := G) (α := α) (γ := ⟨1 + a.val, ha.trans_lt α.property⟩) := by
  dsimp only
  exact s.soleckiStage_eq_before_of_summable_sandwich _ _ le_rfl
    (s.summableRoot_subgroup_le_final_before _) a ha

end Papers.ComplexityPolishSubgroups20261115
