module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetPointclasses

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.AddCosetSwap

open Set

variable {G : Type*} [AddCommGroup G]

/-- Exchange two cosets by translation and leave the other points fixed. -/
noncomputable def swap (N : AddSubgroup G) (a b x : G) : G := by
  classical
  exact if x - a ∈ N then x - a + b else if x - b ∈ N then x - b + a else x

theorem mem_coset_sub_of_mem {N : AddSubgroup G} {a b x : G}
    (ha : x - a ∈ N) (hb : x - b ∈ N) : b - a ∈ N := by
  have h := N.sub_mem ha hb
  rw [show (x - a) - (x - b) = b - a by abel] at h
  exact h

theorem swap_left {N : AddSubgroup G} {a b x : G} (hx : x - a ∈ N) :
    swap N a b x = x - a + b := by classical simp [swap, hx]

theorem swap_right {N : AddSubgroup G} {a b x : G} (hab : b - a ∉ N) (hx : x - b ∈ N) :
    swap N a b x = x - b + a := by
  classical
  have hOther : x - a ∉ N := fun ha ↦ hab (mem_coset_sub_of_mem ha hx)
  simp [swap, hx, hOther]

theorem swap_of_outside {N : AddSubgroup G} {a b x : G} (ha : x - a ∉ N) (hb : x - b ∉ N) :
    swap N a b x = x := by classical simp [swap, ha, hb]

theorem swap_involutive {N : AddSubgroup G} {a b : G} (hab : b - a ∉ N) :
    Function.Involutive (swap N a b) := by
  intro x
  by_cases ha : x - a ∈ N
  · rw [swap_left ha, swap_right hab (by rwa [add_sub_cancel_right])]
    abel
  · by_cases hb : x - b ∈ N
    · rw [swap_right hab hb, swap_left (by rwa [add_sub_cancel_right])]
      abel
    · rw [swap_of_outside ha hb, swap_of_outside ha hb]

theorem swap_fixes {N : AddSubgroup G} {a b x : G} (ha : a ∉ N) (hb : b ∉ N) (hx : x ∈ N) :
    swap N a b x = x := by
  apply swap_of_outside
  · intro h
    exact ha (by simpa only [sub_sub_cancel] using N.sub_mem hx h)
  · intro h
    exact hb (by simpa only [sub_sub_cancel] using N.sub_mem hx h)

theorem coset_shift_iff {N : AddSubgroup G} {a x n : G} (hn : n ∈ N) :
    x + n - a ∈ N ↔ x - a ∈ N := by
  rw [show x + n - a = (x - a) + n by abel]
  exact ⟨fun h ↦ by simpa only [add_sub_cancel_right] using N.sub_mem h hn,
    fun h ↦ N.add_mem h hn⟩

theorem swap_add_subgroup (N : AddSubgroup G) (a b x : G) {n : G} (hn : n ∈ N) :
    swap N a b (x + n) = swap N a b x + n := by
  classical
  unfold swap
  rw [coset_shift_iff hn, coset_shift_iff hn]
  split_ifs <;> abel

theorem swap_coset_iff {N : AddSubgroup G} {a b : G} (hab : b - a ∉ N) (x y : G) :
    swap N a b y - swap N a b x ∈ N ↔ y - x ∈ N := by
  have h (u v : G) (hv : v - u ∈ N) : swap N a b v - swap N a b u ∈ N := by
    have he : u + (v - u) = v := by abel
    have hdiff : swap N a b v - swap N a b u = v - u := calc
      _ = swap N a b (u + (v - u)) - swap N a b u := by rw [he]
      _ = v - u := by rw [swap_add_subgroup N a b u hv]; abel
    rwa [hdiff]
  exact ⟨fun hxy ↦ by
    simpa only [swap_involutive hab x, swap_involutive hab y] using h _ _ hxy, h x y⟩

section Measurability

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]

theorem measurable_swap (N : AddSubgroup G) (a b : G) (hN : MeasurableSet (N : Set G)) :
    Measurable (swap N a b) := by
  classical
  have ha : MeasurableSet {x : G | x - a ∈ N} := hN.preimage ((continuous_id.sub continuous_const).measurable)
  have hb : MeasurableSet {x : G | x - b ∈ N} := hN.preimage ((continuous_id.sub continuous_const).measurable)
  have h₁ : Measurable (fun x : G ↦ x - a + b) :=
    ((continuous_id.sub continuous_const).add continuous_const).measurable
  have h₂ : Measurable (fun x : G ↦ x - b + a) :=
    ((continuous_id.sub continuous_const).add continuous_const).measurable
  exact h₁.piecewise ha (h₂.piecewise hb measurable_id)

end Measurability
end Papers.ComplexityPolishSubgroups20261115.AddCosetSwap
