module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetPointclasses
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Tactic.Group

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LeftCosetSwap

open Function Set
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Left translations exchange the two designated left cosets. -/
noncomputable def swap (N : Subgroup G) (a b x : G) : G := by
  classical
  exact if a⁻¹ * x ∈ N then (b * a⁻¹) * x else
    if b⁻¹ * x ∈ N then (a * b⁻¹) * x else x

theorem swap_left {N : Subgroup G} {a b x : G} (hx : a⁻¹ * x ∈ N) :
    swap N a b x = (b * a⁻¹) * x := by
  classical
  simp [swap, hx]

theorem not_mem_other {N : Subgroup G} {a b x : G} (hab : a⁻¹ * b ∉ N)
    (hb : b⁻¹ * x ∈ N) : a⁻¹ * x ∉ N := by
  intro ha
  exact hab (by simpa only [show (a⁻¹ * x) * (b⁻¹ * x)⁻¹ = a⁻¹ * b by group]
    using N.mul_mem ha (N.inv_mem hb))

theorem swap_right {N : Subgroup G} {a b x : G} (hab : a⁻¹ * b ∉ N)
    (hx : b⁻¹ * x ∈ N) : swap N a b x = (a * b⁻¹) * x := by
  classical
  simp [swap, hx, not_mem_other hab hx]

theorem swap_outside {N : Subgroup G} {a b x : G} (ha : a⁻¹ * x ∉ N)
    (hb : b⁻¹ * x ∉ N) : swap N a b x = x := by
  classical
  simp [swap, ha, hb]

theorem swap_involutive {N : Subgroup G} {a b : G} (hab : a⁻¹ * b ∉ N) :
    Involutive (swap N a b) := by
  intro x
  by_cases ha : a⁻¹ * x ∈ N
  · have h : b⁻¹ * ((b * a⁻¹) * x) ∈ N := by
      rwa [show b⁻¹ * ((b * a⁻¹) * x) = a⁻¹ * x by group]
    rw [swap_left ha, swap_right hab h]
    group
  · by_cases hb : b⁻¹ * x ∈ N
    · have h : a⁻¹ * ((a * b⁻¹) * x) ∈ N := by
        rwa [show a⁻¹ * ((a * b⁻¹) * x) = b⁻¹ * x by group]
      rw [swap_right hab hb, swap_left h]
      group
    · rw [swap_outside ha hb, swap_outside ha hb]

theorem swap_fixes {N : Subgroup G} {a b : G} (ha : a ∉ N) (hb : b ∉ N)
    {x : G} (hx : x ∈ N) : swap N a b x = x := by
  have h (c : G) (hc : c ∉ N) : c⁻¹ * x ∉ N := by
    intro hcx
    apply hc
    simpa only [show x * (c⁻¹ * x)⁻¹ = c by group] using N.mul_mem hx (N.inv_mem hcx)
  exact swap_outside (h a ha) (h b hb)

theorem shift_iff {N : Subgroup G} {a x n : G} (hn : n ∈ N) :
    a⁻¹ * (x * n) ∈ N ↔ a⁻¹ * x ∈ N := by
  rw [← mul_assoc]
  exact ⟨fun h ↦ by simpa only [mul_inv_cancel_right] using N.mul_mem h (N.inv_mem hn),
    fun h ↦ N.mul_mem h hn⟩

/-- The swap commutes with the right action underlying the left-coset relation. -/
theorem swap_mul_right (N : Subgroup G) (a b x : G) {n : G} (hn : n ∈ N) :
    swap N a b (x * n) = swap N a b x * n := by
  classical
  unfold swap
  rw [shift_iff hn, shift_iff hn]
  split_ifs <;> simp only [mul_assoc]

theorem swap_coset_iff {N : Subgroup G} {a b : G} (hab : a⁻¹ * b ∉ N) (x y : G) :
    (swap N a b x)⁻¹ * swap N a b y ∈ N ↔ x⁻¹ * y ∈ N := by
  have h (u v : G) (huv : u⁻¹ * v ∈ N) : (swap N a b u)⁻¹ * swap N a b v ∈ N := by
    have hv : swap N a b v = swap N a b u * (u⁻¹ * v) := by
      simpa only [mul_inv_cancel_left] using swap_mul_right N a b u huv
    simpa only [hv, inv_mul_cancel_left] using huv
  exact ⟨fun hxy ↦ by
    simpa only [swap_involutive hab x, swap_involutive hab y] using h _ _ hxy, h x y⟩

noncomputable def cosetMap (N : Subgroup G) (a b : G) (hab : a⁻¹ * b ∉ N) :
    G ⧸ N → G ⧸ N :=
  Quotient.lift (QuotientGroup.mk ∘ swap N a b) fun x y hxy ↦
    QuotientGroup.eq.mpr ((swap_coset_iff hab x y).mpr ((QuotientGroup.leftRel_apply).mp hxy))

@[simp] theorem cosetMap_apply {N : Subgroup G} {a b : G} (hab : a⁻¹ * b ∉ N) (x : G) :
    cosetMap N a b hab (QuotientGroup.mk x) = QuotientGroup.mk (swap N a b x) := rfl

theorem cosetMap_involutive {N : Subgroup G} {a b : G} (hab : a⁻¹ * b ∉ N) :
    Involutive (cosetMap N a b hab) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [cosetMap_apply, cosetMap_apply, swap_involutive hab]

/-- The induced permutation of the left coset space. -/
noncomputable def cosetPerm {N : Subgroup G} {a b : G} (hab : a⁻¹ * b ∉ N) :
    Equiv.Perm (G ⧸ N) :=
  (cosetMap_involutive hab).toPerm (cosetMap N a b hab)

@[simp] theorem cosetPerm_apply {N : Subgroup G} {a b : G} (hab : a⁻¹ * b ∉ N) (x : G) :
    cosetPerm hab (QuotientGroup.mk x) = QuotientGroup.mk (swap N a b x) := rfl

section Measurability

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem measurable_swap (N : Subgroup G) (a b : G) (hN : MeasurableSet (N : Set G)) :
    Measurable (swap N a b) := by
  classical
  have ha : MeasurableSet {x : G | a⁻¹ * x ∈ N} :=
    hN.preimage ((continuous_const.mul continuous_id).measurable)
  have hb : MeasurableSet {x : G | b⁻¹ * x ∈ N} :=
    hN.preimage ((continuous_const.mul continuous_id).measurable)
  have h₁ : Measurable (fun x : G ↦ (b * a⁻¹) * x) :=
    (continuous_const.mul continuous_id).measurable
  have h₂ : Measurable (fun x : G ↦ (a * b⁻¹) * x) :=
    (continuous_const.mul continuous_id).measurable
  exact h₁.piecewise ha (h₂.piecewise hb measurable_id)

end Measurability

end Papers.ComplexityPolishSubgroups20261115.LeftCosetSwap
