module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LeftCosetSwap
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Solecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LeftCosetSwap

open Function Set Topology
open scoped Pointwise

variable {G : Type*} [Group G]

theorem leftCoset_subset {N S : Subgroup G} (hNS : N ≤ S) {a : G} (ha : a ∈ S) :
    a • (N : Set G) ⊆ (S : Set G) := by
  intro x hx
  have h := S.mul_mem ha (hNS ((mem_leftCoset_iff a).mp hx))
  change x ∈ S
  simpa only [mul_inv_cancel_left] using h

private theorem not_mem_leftCoset_of_mem_intermediate {N S : Subgroup G}
    (hNS : N ≤ S) {b x : G} (hb : b ∉ S) (hx : x ∈ S) : b⁻¹ * x ∉ N := by
  intro h
  apply hb
  have hb' := S.mul_mem hx (S.inv_mem (hNS h))
  rwa [show x * (b⁻¹ * x)⁻¹ = b by group] at hb'

/-- The precise change of a subgroup's carrier when an internal left coset
is exchanged with an external one. -/
theorem swap_image_intermediate {N S : Subgroup G} (hNS : N ≤ S) {a b : G}
    (ha : a ∈ S) (hb : b ∉ S) (hab : a⁻¹ * b ∉ N) :
    swap N a b '' (S : Set G) = ((S : Set G) \ (a • (N : Set G))) ∪ (b • (N : Set G)) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hax : a⁻¹ * x ∈ N
    · apply Or.inr
      apply (mem_leftCoset_iff b).mpr
      rw [swap_left hax, show b⁻¹ * ((b * a⁻¹) * x) = a⁻¹ * x by group]
      exact hax
    · rw [swap_outside hax (not_mem_leftCoset_of_mem_intermediate hNS hb hx)]
      exact Or.inl ⟨hx, fun h ↦ hax ((mem_leftCoset_iff a).mp h)⟩
  · rintro y (hy | hy)
    · have hay : a⁻¹ * y ∉ N := fun h ↦ hy.2 ((mem_leftCoset_iff a).mpr h)
      exact ⟨y, hy.1, swap_outside hay (not_mem_leftCoset_of_mem_intermediate hNS hb hy.1)⟩
    · have hby := (mem_leftCoset_iff b).mp hy
      refine ⟨swap N a b y, leftCoset_subset hNS ha ((mem_leftCoset_iff a).mpr ?_),
        swap_involutive hab y⟩
      rw [swap_right hab hby, show a⁻¹ * ((a * b⁻¹) * y) = b⁻¹ * y by group]
      exact hby

theorem swap_image_intermediate_saturated {N S : Subgroup G} (hNS : N ≤ S) (a b : G) :
    (swap N a b '' (S : Set G)) * (N : Set G) = swap N a b '' (S : Set G) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, n, hn, rfl⟩
    exact ⟨x * n, S.mul_mem hx (hNS hn), swap_mul_right N a b x hn⟩
  · intro y hy
    exact ⟨y, hy, 1, N.one_mem, mul_one y⟩

/-- The action is `n • x = x * n⁻¹`. The cocycle is the subgroup element
whose inverse moves the image of `x` to the image of `n • x`. -/
noncomputable def actionCocycle (N : Subgroup G) (a b : G) (p : N × G) : N :=
  ⟨(swap N a b (p.2 * (p.1.val)⁻¹))⁻¹ * swap N a b p.2, by
    rw [swap_mul_right N a b p.2 (N.inv_mem p.1.property),
      show (swap N a b p.2 * (p.1.val)⁻¹)⁻¹ * swap N a b p.2 = p.1.val by group]
    exact p.1.property⟩

theorem actionCocycle_eq_fst (N : Subgroup G) (a b : G) : actionCocycle N a b = Prod.fst := by
  funext p
  apply Subtype.ext
  change (swap N a b (p.2 * (p.1.val)⁻¹))⁻¹ * swap N a b p.2 = p.1.val
  rw [swap_mul_right N a b p.2 (N.inv_mem p.1.property)]
  group

section PolishGroup

variable [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Every strict intermediate subgroup admits the specified Borel swap. Its
image and quotient image move, and the image is already right saturated. -/
theorem strictIntermediate_coset_swap (N : PolishSubgroup G) (S : Subgroup G)
    (hNS : N.subgroup < S) (hSG : S < ⊤) :
    ∃ (a b : G) (hab : a⁻¹ * b ∉ N.subgroup),
      let f := swap N.subgroup a b
      let e := cosetPerm hab
      let A : Set G := S
      let C := a • (N.subgroup : Set G)
      let D := b • (N.subgroup : Set G)
      a ∈ S ∧ a ∉ N.subgroup ∧ b ∉ S ∧
      @Measurable G G (borel G) (borel G) f ∧ Involutive f ∧
      (∀ x ∈ N.subgroup, f x = x) ∧
      (∀ x ∈ C, f x = (b * a⁻¹) * x) ∧ (∀ x ∈ D, f x = (a * b⁻¹) * x) ∧
      (∀ x, x ∉ C → x ∉ D → f x = x) ∧
      (∀ x, e (QuotientGroup.mk x) = QuotientGroup.mk (f x)) ∧
      f '' A = (A \ C) ∪ D ∧ f '' A ≠ A ∧
      (f '' A) * (N.subgroup : Set G) = f '' A ∧
      (f '' A) * (N.subgroup : Set G) ≠ A ∧
      e '' (QuotientGroup.mk '' A) ≠ QuotientGroup.mk '' A ∧
      (∀ (x : G) (n : N.subgroup), f (x * (n.val)⁻¹) = f x * (n.val)⁻¹) ∧
      (let : TopologicalSpace N.subgroup := N.topology;
        Continuous (actionCocycle N.subgroup a b)) := by
  obtain ⟨a, ha, haN⟩ := SetLike.exists_of_lt hNS
  obtain ⟨b, _, hb⟩ := SetLike.exists_of_lt hSG
  have hbN : b ∉ N.subgroup := fun h ↦ hb (hNS.le h)
  have hab : a⁻¹ * b ∉ N.subgroup := by
    intro h
    apply hb
    simpa only [mul_inv_cancel_left] using S.mul_mem ha (hNS.le h)
  let f := swap N.subgroup a b
  let e := cosetPerm hab
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hBorel : Measurable f := measurable_swap N.subgroup a b N.borel_carrier
  have hab' : f a = b := by
    change swap N.subgroup a b a = b
    have haOne : a⁻¹ * a ∈ N.subgroup := by rw [inv_mul_cancel]; exact N.subgroup.one_mem
    rw [swap_left haOne]
    group
  have hB : b ∈ f '' (S : Set G) := ⟨a, ha, hab'⟩
  have hNe : f '' (S : Set G) ≠ (S : Set G) := by
    intro h
    apply hb
    change b ∈ (S : Set G)
    rwa [h] at hB
  have hSat := swap_image_intermediate_saturated hNS.le a b
  have hSatNe : (f '' (S : Set G)) * (N.subgroup : Set G) ≠ (S : Set G) := by
    rw [hSat]
    exact hNe
  have hQuotNe : e '' (QuotientGroup.mk '' (S : Set G)) ≠ QuotientGroup.mk '' (S : Set G) := by
    have hqb : QuotientGroup.mk b ∈ e '' (QuotientGroup.mk '' (S : Set G)) :=
      ⟨QuotientGroup.mk a, ⟨a, ha, rfl⟩, (cosetPerm_apply hab a).trans (congrArg QuotientGroup.mk hab')⟩
    intro he
    obtain ⟨x, hx, hxb⟩ := he ▸ hqb
    apply hb
    simpa only [mul_inv_cancel_left] using S.mul_mem hx (hNS.le (QuotientGroup.eq.mp hxb))
  refine ⟨a, b, hab, ha, haN, hb, hBorel, swap_involutive hab,
    fun _ hx ↦ swap_fixes haN hbN hx,
    fun x hx ↦ swap_left ((mem_leftCoset_iff a).mp hx),
    fun x hx ↦ swap_right hab ((mem_leftCoset_iff b).mp hx),
    fun x hx hy ↦ swap_outside (fun h ↦ hx ((mem_leftCoset_iff a).mpr h))
      (fun h ↦ hy ((mem_leftCoset_iff b).mpr h)),
    cosetPerm_apply hab, swap_image_intermediate hNS.le ha hb hab, hNe, hSat, hSatNe, hQuotNe,
    fun x n ↦ swap_mul_right N.subgroup a b x (N.subgroup.inv_mem n.property), ?_⟩
  let : TopologicalSpace N.subgroup := N.topology
  rw [actionCocycle_eq_fst]
  exact continuous_fst

/-- The same nonabelian Borel left-coset swap applies to any strict
intermediate stage of the actual canonical Solecki tower. -/
theorem soleckiStage_coset_swap_general (N : PolishSubgroup G) (α : CountableOrdinal)
    (hN : N.subgroup < (soleckiStage N α).subgroup) (hG : (soleckiStage N α).subgroup < ⊤) :
    ∃ (a b : G) (hab : a⁻¹ * b ∉ N.subgroup),
      let f := swap N.subgroup a b
      let e := cosetPerm hab
      let S := (soleckiStage N α).subgroup
      let A : Set G := S
      let C := a • (N.subgroup : Set G)
      let D := b • (N.subgroup : Set G)
      a ∈ S ∧ a ∉ N.subgroup ∧ b ∉ S ∧
      @Measurable G G (borel G) (borel G) f ∧ Involutive f ∧
      (∀ x ∈ N.subgroup, f x = x) ∧
      (∀ x ∈ C, f x = (b * a⁻¹) * x) ∧ (∀ x ∈ D, f x = (a * b⁻¹) * x) ∧
      (∀ x, x ∉ C → x ∉ D → f x = x) ∧
      (∀ x, e (QuotientGroup.mk x) = QuotientGroup.mk (f x)) ∧
      f '' A = (A \ C) ∪ D ∧ f '' A ≠ A ∧
      (f '' A) * (N.subgroup : Set G) = f '' A ∧
      (f '' A) * (N.subgroup : Set G) ≠ A ∧
      e '' (QuotientGroup.mk '' A) ≠ QuotientGroup.mk '' A ∧
      (∀ (x : G) (n : N.subgroup), f (x * (n.val)⁻¹) = f x * (n.val)⁻¹) ∧
      (let : TopologicalSpace N.subgroup := N.topology;
        Continuous (actionCocycle N.subgroup a b)) :=
  strictIntermediate_coset_swap N (soleckiStage N α).subgroup hN hG

end PolishGroup

end Papers.ComplexityPolishSubgroups20261115.LeftCosetSwap
