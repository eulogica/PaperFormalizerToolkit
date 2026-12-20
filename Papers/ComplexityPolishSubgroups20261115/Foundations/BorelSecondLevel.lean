module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelHierarchy
public import Mathlib.Topology.ContinuousOn

/-!
# The actual second additive level and relative closed pieces

The genuine inductive Sigma_2 class consists of countable unions of closed sets. A map
continuous on a subset pulls a Sigma_2 target back to closed ambient pieces on that subset.
This proves the relative-closed-piece extension needed by source Proposition 3.4.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BorelHierarchy

open Set

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem isSigma_two_iff_exists_closed {S : Set X} :
    IsSigma X 2 S ↔ ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ S = ⋃ n, F n := by
  have aux : ∀ {α : Ordinal.{0}} {A : Set X}, IsSigma X α A → α = 2 →
      ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ A = ⋃ n, F n := by
    intro α A h
    induction h with
    | openSet hA =>
      intro h12
      have hn : (1 : Ordinal.{0}) ≠ 2 := by norm_num
      exact (hn h12).elim
    | @lowerUnion α β A hβ hA _ =>
      intro hα
      subst α
      refine ⟨A, fun n ↦ ?_, rfl⟩
      have hge : (1 : Ordinal.{0}) ≤ β n :=
        Order.one_le_iff_ne_zero.mpr (ne_of_gt (hβ n).1)
      have hnot : ¬(1 : Ordinal.{0}) < β n := by
        intro hgt
        have htwo : (2 : Ordinal.{0}) ≤ β n := by
          have hstep : (1 : Ordinal.{0}) + 1 ≤ β n := Order.add_one_le_of_lt hgt
          have heTwo : (1 : Ordinal.{0}) + 1 = 2 := by norm_num
          rw [heTwo] at hstep
          exact hstep
        exact (not_lt_of_ge htwo) (hβ n).2
      have he : β n = 1 := le_antisymm (le_of_not_gt hnot) hge
      apply (isPi_one_iff X).mp
      change IsSigma X 1 ((A n)ᶜ)
      simpa only [he] using hA n
  constructor
  · intro h
    exact aux h rfl
  · rintro ⟨F, hF, rfl⟩
    exact IsSigma.lowerUnion (fun _ ↦ 1) F
      (fun _ ↦ ⟨zero_lt_one, by norm_num⟩)
      (fun n ↦ IsSigma.openSet (hF n).isOpen_compl)

/-- Continuous restriction pulls target closed pieces back to genuinely closed ambient sets.
The equality is asserted only on the actual restriction subset, with no extension of f assumed. -/
-- @node: helper:sigma-two-continuous-restriction-closed-cover
theorem exists_closed_cover_of_continuousOn {f : X → Y} {C : Set X} {B : Set Y}
    (hf : ContinuousOn f C) (hB : IsSigma Y 2 B) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧
      ∀ x ∈ C, f x ∈ B ↔ ∃ n, x ∈ F n := by
  classical
  obtain ⟨D, hD, hEq⟩ := isSigma_two_iff_exists_closed.mp hB
  choose F hF hFEq using fun n ↦ (continuousOn_iff_isClosed.mp hf) (D n) (hD n)
  refine ⟨F, hF, fun x hx ↦ ?_⟩
  rw [hEq]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hm : x ∈ f ⁻¹' D n ∩ C := ⟨hn, hx⟩
    rw [hFEq n] at hm
    exact hm.1
  · rintro ⟨n, hn⟩
    have hm : x ∈ F n ∩ C := ⟨hn, hx⟩
    rw [← hFEq n] at hm
    exact ⟨n, hm.1⟩

#check isSigma_two_iff_exists_closed
#check exists_closed_cover_of_continuousOn
#print axioms isSigma_two_iff_exists_closed
#print axioms exists_closed_cover_of_continuousOn

end Papers.ComplexityPolishSubgroups20261115.BorelHierarchy
