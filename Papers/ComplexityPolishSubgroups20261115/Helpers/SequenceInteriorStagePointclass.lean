module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.ConvergingSequencePointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforeModel
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Relativize

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Filter Topology BorelHierarchy
open scoped Ordinal

private theorem isPi_three_has_all_limits {X Y I : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] [CompleteSpace Y] [Countable I]
    {row : I → X → ℕ → Y} (hrow : ∀ i n, Continuous (fun x ↦ row i x n)) :
    IsPi X 3 {x | ∀ i, ∃ y, Tendsto (row i x) atTop (𝓝 y)} := by
  classical
  let A (i : I) : Set X := {x | ∃ y, Tendsto (row i x) atTop (𝓝 y)}
  have hA : ∀ i, IsSigma X 3 (A i)ᶜ := fun i ↦
    isPi_three_convergent_sequence (hrow i)
  have hOneThree : (1 : Ordinal.{0}) < 3 := by
    exact_mod_cast (show (1 : ℕ) < 3 by decide)
  choose S q hSq hEq using fun i ↦ (hA i).exists_iUnion_lowerPi hOneThree
  have heq : ({x | ∀ i, ∃ y, Tendsto (row i x) atTop (𝓝 y)} : Set X)ᶜ =
      ⋃ z : I × ℕ, S z.1 z.2 := by
    have hItems : {x | ∀ i, ∃ y, Tendsto (row i x) atTop (𝓝 y)} = ⋂ i, A i := by
      ext x
      exact ⟨fun hx ↦ mem_iInter.mpr fun i ↦ hx i, fun hx i ↦ mem_iInter.mp hx i⟩
    rw [hItems, compl_iInter]
    simp_rw [hEq]
    ext x
    simp only [mem_iUnion, Prod.exists]
  change IsSigma X 3 _
  rw [heq]
  exact IsSigma.iUnion_lowerPi (by norm_num) (fun z : I × ℕ ↦ S z.1 z.2)
    (fun z ↦ q z.1 z.2) (fun z ↦ hSq z.1 z.2)

namespace CofinalSystem

variable {G : Type*} [NormedCommGroup G] (s : CofinalSystem) {α γ : CountableOrdinal}

/-- Any row that starts at or below the given level can be read continuously
from the strict-before model. Its child is read from its own lower stage. -/
theorem continuous_rowCoordinate_before (u : s.ActiveNode α γ.val) (n : ℕ) :
    Continuous (fun x : s.beforeProjectiveGroup (G := G) (α := α) (γ := γ) ↦
      s.row (s.beforeProjection x) u.val u.property.1 n) := by
  let v := s.child u.val u.property.1 n
  have hv : (s.level v).val < γ.val := (s.child_lt u.val u.property.1 n).trans_le u.property.2
  let δ : LowerRank γ := ⟨(s.level v).val, hv⟩
  have huv : (s.level v).val ≤ δ.val := le_rfl
  have hcoord : Continuous
      (fun x : s.beforeProjectiveGroup (G := G) (α := α) (γ := γ) ↦ (x.val.2 δ).val) :=
    continuous_subtype_val.comp
      ((continuous_apply δ).comp (continuous_snd.comp continuous_subtype_val))
  have h := (s.continuous_modelValue v huv).comp hcoord
  convert h using 1
  funext x
  have hValue := s.modelValue_eq_nodeValue (x.val.2 δ).val (x.val.2 δ).property v huv
  change s.nodeValue x.val.1 v = s.modelValue (x.val.2 δ).val v huv
  rw [hValue]
  have hEq : (x.val.2 δ).val.1 = x.val.1 := x.property δ
  rw [hEq]

/-- The whole level is third multiplicative in the original intrinsic
strict-before topology, including levels below the root. -/
theorem isPi_three_stageCarrier_in_beforeProjective [CompleteSpace G] :
    IsPi (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) 3
      {x | s.beforeProjection x ∈ s.stageCarrier γ.val} := by
  have heq :
      {x : s.beforeProjectiveGroup (G := G) (α := α) (γ := γ) |
        s.beforeProjection x ∈ s.stageCarrier γ.val} =
      {x | ∀ u : s.ActiveNode α γ.val,
        ∃ y, Tendsto (s.row (s.beforeProjection x) u.val u.property.1) atTop (𝓝 y)} := by
    ext x
    exact ⟨fun hx u ↦ hx u.val u.property.1 u.property.2,
      fun hx u hu hle ↦ hx ⟨u, hu, hle⟩⟩
  rw [heq]
  exact isPi_three_has_all_limits s.continuous_rowCoordinate_before

end CofinalSystem

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
