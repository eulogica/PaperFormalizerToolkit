module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchSequence

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology
open scoped OnePoint

variable (s : CofinalSystem) {H : Type*} [NormedCommGroup H]
  {α : CountableOrdinal}

/-- Put the prescribed value on every leaf in each immediate root branch. -/
def rootInsertLeaves (r : ℕ → H) : s.Ambient α H :=
  fun l ↦ r (l.val.val.headD 0)

theorem headD_child_of_level_lt (u : s.Node α) (hu : (s.level u).val ≠ 0)
    (hlt : (s.level u).val < α.val) (n : ℕ) :
    (s.child u hu n).val.headD 0 = u.val.headD 0 := by
  change (u.val ++ [n]).headD 0 = u.val.headD 0
  cases hp : u.val with
  | nil =>
    change (s.pathLevel α u.val).val < α.val at hlt
    rw [hp, pathLevel_nil] at hlt
    exact (lt_irrefl _ hlt).elim
  | cons _ _ => rfl

/-- At each lower stage, every stored row is the constant value
on the corresponding root branch. -/
noncomputable def rootInsertStageModel (δ : LowerRank α) (r : ℕ → H) :
    s.compatibleSubgroup (G := H) (α := α) (γ := δ.val) := by
  let z : s.RowModel α δ.val H :=
    (s.rootInsertLeaves r, fun u ↦ ContinuousMap.const (OnePoint ℕ) (r (u.val.val.headD 0)))
  refine ⟨z, ?_⟩
  intro u n
  let child := s.child u.val u.property.1 n
  have hFirst : child.val.headD 0 = u.val.val.headD 0 :=
    headD_child_of_level_lt s u.val u.property.1 (u.property.2.trans_lt δ.property) n
  change r (u.val.val.headD 0) = s.modelValue z child _
  unfold modelValue
  split_ifs <;> exact congrArg r hFirst.symm

theorem rootInsertStageModel_modelValue (δ : LowerRank α) (r : ℕ → H)
    (u : s.Node α) (hu : (s.level u).val ≤ δ.val) :
    s.modelValue (s.rootInsertStageModel δ r).val u hu = r (u.val.headD 0) := by
  unfold modelValue
  split_ifs <;> rfl

theorem continuous_rootInsertLeaves : Continuous (s.rootInsertLeaves (α := α) (H := H)) :=
  continuous_pi fun l ↦ continuous_apply (l.val.val.headD 0)

theorem continuous_rootInsertStageModel (δ : LowerRank α) :
    Continuous (s.rootInsertStageModel (H := H) δ) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun r : ℕ → H ↦
    (s.rootInsertLeaves r, fun u : s.ActiveNode α δ.val ↦
      ContinuousMap.const (OnePoint ℕ) (r (u.val.val.headD 0))))
  exact s.continuous_rootInsertLeaves.prodMk (continuous_pi fun u ↦
    (ContinuousMap.continuous_const' (X := OnePoint ℕ)).comp
      (continuous_apply (u.val.val.headD 0)))

/-- The root case of the manuscript's insertion map into the literal
strict-before topology, using the existing closed projective model. -/
noncomputable def rootInsert : (ℕ → H) →* s.NonarchBefore H α where
  toFun r := ⟨(s.rootInsertLeaves r, fun δ ↦ s.rootInsertStageModel δ r), fun _ ↦ rfl⟩
  map_one' := s.beforeProjection_injective rfl
  map_mul' _ _ := s.beforeProjection_injective rfl

theorem continuous_rootInsert : Continuous (s.rootInsert (H := H) (α := α)) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun r : ℕ → H ↦
    (s.rootInsertLeaves r, fun δ : LowerRank α ↦ s.rootInsertStageModel δ r))
  exact s.continuous_rootInsertLeaves.prodMk (continuous_pi fun δ ↦ s.continuous_rootInsertStageModel δ)

/-- The insertion realizes an arbitrary prescribed row at the distinguished root. -/
theorem nonarchRootRowHom_rootInsert (hα : α.val ≠ 0) (r : ℕ → H) :
    s.nonarchRootRowHom hα (s.rootInsert r) = r := by
  funext n
  change s.rootRow (s.beforeProjection (s.rootInsert r)) hα n = r n
  rw [s.nonarchRootRow_eq_modelValue]
  change s.modelValue (s.rootInsertStageModel _ r).val (s.nonarchRootChild hα n) _ = r n
  rw [s.rootInsertStageModel_modelValue]
  rfl

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
