module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OrbitTraceTransforms
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitAction
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelMonotonicity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBounds

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order Topology BorelHierarchy VaughtTransforms
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

omit [Group G] [IsTopologicalGroup G] [PolishSpace G] in
private theorem exists_lowerPi_cover {a : Ordinal.{0}} {A : Set G}
    (ha : IsSuccLimit a) (hA : IsSigma G a A) :
    ∃ (b : ℕ → Ordinal.{0}) (E : ℕ → Set G),
      (∀ n, 0 < b n ∧ b n < a ∧ IsPi G (b n) (E n)) ∧ A = ⋃ n, E n := by
  cases hA with
  | openSet _ => exact (not_isSuccLimit_succ (a := (0 : Ordinal.{0}))
      (by simpa only [succ_eq_add_one, zero_add] using ha)).elim
  | lowerUnion b E hb hE =>
    exact ⟨b, E, fun n ↦ ⟨(hb n).1, (hb n).2, hE n⟩, rfl⟩

/-- At a positive countable limit, a Polish subgroup in the additive class
has a strictly lower multiplicative rank. -/
-- @node: lem:lemma-limit-complexity
lemma limit_complexity (H : PolishSubgroup G) (a : CountableOrdinal)
    (ha : IsSuccLimit a.val) (hA : IsSigma G a.val (H.subgroup : Set G)) :
    ∃ b : CountableOrdinal, b.val < a.val ∧ IsPi G b.val (H.subgroup : Set G) := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : PolishSpace H.subgroup := H.polish
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ := CosetComplexity.rightCosetAction H.subgroup.subtype
  let _ : ContinuousSMul H.subgroup G :=
    ⟨CosetComplexity.continuous_rightCosetAction_smul _ H.continuous_inclusion⟩
  obtain ⟨b, E, hb, hUnion⟩ := exists_lowerPi_cover ha hA
  have hOrbit : MulAction.orbit H.subgroup (1 : G) = (H.subgroup : Set G) := by
    ext x
    rw [MulAction.mem_orbit_iff]
    change (∃ g : H.subgroup, (1 : G) * (g : G)⁻¹ = x) ↔ x ∈ H.subgroup
    constructor
    · rintro ⟨g, rfl⟩
      simp [H.subgroup.inv_mem g.property]
    · intro hx
      exact ⟨⟨x⁻¹, H.subgroup.inv_mem hx⟩, by simp⟩
  let F (n : ℕ) : Set H.subgroup := {g | g • (1 : G) ∈ E n}
  have hCover : (⋃ n, F n) = univ := by
    apply eq_univ_of_forall
    intro x
    rw [mem_iUnion]
    have hX : x • (1 : G) ∈ ⋃ n, E n := by
      rw [← hUnion, ← hOrbit]
      exact ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hX
    exact ⟨n, hn⟩
  have hNot : ∃ n, ¬ IsMeagre (F n) := by
    by_contra! hAll
    have hMeagre := isMeagre_iUnion hAll
    rw [hCover] at hMeagre
    exact (not_isMeagre_of_isOpen isOpen_univ univ_nonempty) hMeagre
  obtain ⟨n, hn⟩ := hNot
  have hEn : E n ⊆ MulAction.orbit H.subgroup (1 : G) := by
    rw [hOrbit, hUnion]
    exact subset_iUnion E n
  have hMem : (1 : G) ∈ delta (univ : Set H.subgroup) (E n) := by
    change ¬ IsMeagre {g : H.subgroup | g ∈ (univ : Set H.subgroup) ∧ g • (1 : G) ∈ E n}
    simpa only [mem_univ, true_and] using hn
  have hDelta := (delta_univ_eq_orbit hEn hMem).trans hOrbit
  have hS : b n + 1 < a.val := by
    simpa only [succ_eq_add_one] using ha.succ_lt (hb n).2.1
  let c : CountableOrdinal := ⟨b n + 1, hS.trans a.property⟩
  have hE : IsSigma G c.val (E n) := IsPi.to_sigma_succ (hb n).1 (hb n).2.2
  have hc : 1 ≤ c.val := by
    change (1 : Ordinal.{0}) ≤ b n + 1
    simpa only [zero_add] using add_le_add_left (show (0 : Ordinal.{0}) ≤ b n from bot_le) 1
  have hD := isSigma_delta c hc (univ : Set H.subgroup) isOpen_univ univ_nonempty (E n) hE
  rw [hDelta] at hD
  have hcNext : c.val + 1 < a.val := by
    simpa only [succ_eq_add_one] using ha.succ_lt hS
  exact ⟨⟨c.val + 1, hcNext.trans a.property⟩, hcNext, hD.to_pi_succ (lt_of_lt_of_le zero_lt_one hc)⟩

end Papers.ComplexityPolishSubgroups20261115
