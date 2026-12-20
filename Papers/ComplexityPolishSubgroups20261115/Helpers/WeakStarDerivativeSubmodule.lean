module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges

@[expose] public section

namespace WeakStarDerivative

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]

/-- The submodule whose carrier is the first bounded weak-star derivative of `L`. -/
def firstSubmodule (L : Submodule ℝ (WeakDual ℝ E)) : Submodule ℝ (WeakDual ℝ E) where
  carrier := first (L : Set (WeakDual ℝ E))
  zero_mem' := by
    rw [first_eq_sequentialClosure]
    exact ⟨fun _ ↦ 0, fun _ ↦ L.zero_mem, tendsto_const_nhds⟩
  add_mem' := by
    intro φ ψ hφ hψ
    rw [first_eq_sequentialClosure] at hφ hψ ⊢
    obtain ⟨u, hu, hlimu⟩ := hφ
    obtain ⟨v, hv, hlimv⟩ := hψ
    exact ⟨fun n ↦ u n + v n, fun n ↦ L.add_mem (hu n) (hv n), hlimu.add hlimv⟩
  smul_mem' := by
    intro c φ hφ
    rw [first_eq_sequentialClosure] at hφ ⊢
    obtain ⟨u, hu, hlimu⟩ := hφ
    exact ⟨fun n ↦ c • u n, fun n ↦ L.smul_mem c (hu n), hlimu.const_smul c⟩

@[simp] theorem coe_firstSubmodule (L : Submodule ℝ (WeakDual ℝ E)) :
    (firstSubmodule L : Set (WeakDual ℝ E)) = first (L : Set (WeakDual ℝ E)) := rfl

/-- Every stage of the literal cumulative bounded weak-star recursion is a linear subspace. -/
theorem exists_submodule_transfinite (L : Submodule ℝ (WeakDual ℝ E)) (ξ : CountableOrdinal) :
    ∃ S : Submodule ℝ (WeakDual ℝ E),
      (S : Set (WeakDual ℝ E)) = transfinite (L : Set (WeakDual ℝ E)) ξ := by
  classical
  have hmono : Monotone (transfinite (L : Set (WeakDual ℝ E))) := by
    intro α β hαβ
    rw [← sourceStyleTransfinite_eq_transfinite _ α, ← sourceStyleTransfinite_eq_transfinite _ β]
    exact sourceStyleTransfinite_mono _ hαβ
  refine WellFoundedLT.induction (motive := fun α ↦ ∃ S : Submodule ℝ (WeakDual ℝ E),
    (S : Set (WeakDual ℝ E)) = transfinite (L : Set (WeakDual ℝ E)) α) ξ ?_
  intro α ih
  by_cases hα : α.val = 0
  · exact ⟨L, by rw [transfinite_eq, if_pos hα]⟩
  let I := {β : CountableOrdinal // β < α}
  let : Nonempty I := ⟨⟨Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.zero, by
    change (0 : Ordinal) < α.val
    exact pos_iff_ne_zero.mpr hα⟩⟩
  let S (i : I) := firstSubmodule (ih i.val i.property).choose
  have hS (i : I) :
      (S i : Set (WeakDual ℝ E)) = first (transfinite (L : Set (WeakDual ℝ E)) i.val) := by
    change (firstSubmodule (ih i.val i.property).choose : Set (WeakDual ℝ E)) = _
    rw [coe_firstSubmodule, (ih i.val i.property).choose_spec]
  have hSmono (i j : I) (hij : i.val ≤ j.val) : S i ≤ S j := by
    change (S i : Set (WeakDual ℝ E)) ⊆ (S j : Set (WeakDual ℝ E))
    rw [hS i, hS j, first_eq_sequentialClosure, first_eq_sequentialClosure]
    exact sequentialClosure_mono (hmono hij)
  have hdir : Directed (· ≤ ·) S := by
    intro i j
    rcases le_total i.val j.val with hij | hji
    · exact ⟨j, hSmono i j hij, le_rfl⟩
    · exact ⟨i, le_rfl, hSmono j i hji⟩
  refine ⟨⨆ i, S i, ?_⟩
  rw [Submodule.coe_iSup_of_directed S hdir, transfinite_eq, if_neg hα]
  exact Set.iUnion_congr hS

#print axioms firstSubmodule
#print axioms coe_firstSubmodule
#print axioms exists_submodule_transfinite

end WeakStarDerivative
