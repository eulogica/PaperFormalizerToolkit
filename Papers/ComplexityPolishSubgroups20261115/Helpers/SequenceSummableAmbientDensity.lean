module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceSoleckiTowerAssembly
public import Papers.ComplexityPolishSubgroups20261115.TLemmaConstructElement

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology
open scoped Ordinal

variable {G : Type*} [NormedCommGroup G] [CompleteSpace G] [SecondCountableTopology G]
  (s : CofinalSystem) {α : CountableOrdinal} (hα : α.val ≠ 0)

/-- The actual summable subgroup is dense in the ambient leaf product. This
is the zero case of the construction, using the entire density clause of Lemma 9.4. -/
theorem dense_summableRootPolishSubgroup_ambient :
    Dense ((s.summableRootPolishSubgroup (G := G) hα).subgroup : Set (s.Ambient α G)) := by
  let A := s.Ambient α G
  let S := s.summableRootPolishSubgroup (G := G) hα
  let P : PolishSubgroup A := s.exactStagePolishSubgroup (γ := 0)
  let _ : TopologicalSpace P.subgroup := P.topology
  have hD : Dense {x : P.subgroup | (x : A) ∈ S.subgroup} :=
    (construct_element (G := G) s (lt_of_le_of_ne zero_le hα.symm)).2
  have hSurj : Function.Surjective (fun x : P.subgroup ↦ (x : A)) := by
    intro x
    have hx : x ∈ P.subgroup := by
      change x ∈ s.stageSubgroup 0
      rw [s.mem_stageSubgroup, s.stageCarrier_zero]
      exact mem_univ _
    exact ⟨⟨x, hx⟩, rfl⟩
  apply (hSurj.denseRange.dense_image P.continuous_inclusion hD).mono
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- The zero and limit clauses of the summable carrier comparison are
assembled. The successor clause is the comparison for the actual source. -/
theorem soleckiStage_summableRoot_eq_before_of_successor_step
    (hStep :
      let S := s.summableRootPolishSubgroup (G := G) hα
      ∀ a : CountableOrdinal, 1 + a.val < α.val →
        (soleckiStage S a).subgroup = s.beforeSubgroup (1 + a.val) →
        (soleckiStage S a.succ).subgroup = s.stageSubgroup (1 + a.val))
    (a : CountableOrdinal) (ha : 1 + a.val ≤ α.val) :
    (soleckiStage (s.summableRootPolishSubgroup (G := G) hα) a).subgroup =
      s.beforeSubgroup (1 + a.val) :=
  s.soleckiStage_subgroup_eq_before_of_successor_step _
    (s.dense_summableRootPolishSubgroup_ambient hα) hStep a ha

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
