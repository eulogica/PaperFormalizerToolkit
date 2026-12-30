module

public import Toolkit.Foundations.Topology.ProjectionKeepingAnalytic

/-!
# Restriction of projection-keeping maps to lower sets

A projection-keeping map of C^K has a restriction to C^I for each lower set I in K, and a
projection-keeping map of C^I extends to one of C^K that is the identity outside of I. If I has a
least element, then the coordinate of p(u) at the least element is a function of the coordinate of u
there. -/

@[expose] public section

open Set Topology MeasureTheory

namespace Toolkit.Foundations.Topology

namespace ProjectionKeeping

universe u v

section Restrict

variable {I : Type u} {K : Type v} [Preorder I] [Preorder K] (φ : I ↪o K)

/-- [The point of C^K with the coordinates of v on I and zeros elsewhere](goal). -/
noncomputable def extendPoint (v : CantorPower I) : CantorPower K :=
  Function.extend φ v fun _ _ ↦ false

@[simp] theorem extendPoint_apply (v : CantorPower I) (i : I) : extendPoint φ v (φ i) = v i :=
  φ.injective.extend_apply _ _ _

theorem continuous_extendPoint : Continuous (extendPoint φ) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : ∃ i, φ i = k
  · obtain ⟨i, rfl⟩ := hk
    simp only [extendPoint_apply]
    exact continuous_apply i
  · simp only [extendPoint, Function.extend_apply' _ _ _ hk]
    exact continuous_const

variable {φ} (hφ : IsLowerSet (range φ))

include hφ in
theorem agree_range_iff (i : I) (x y : CantorPower K) :
    (∀ j ≤ φ i, x j = y j) ↔ ∀ j ≤ i, x (φ j) = y (φ j) :=
  ⟨fun h j hj ↦ h _ (φ.le_iff_le.2 hj), fun h j hj ↦ by
    obtain ⟨j', rfl⟩ := hφ hj (mem_range_self i)
    exact h j' (φ.le_iff_le.1 hj)⟩

/-- [The restriction of a projection-keeping map to a lower set](goal). -/
noncomputable def restrict (q : ProjectionKeeping K) : ProjectionKeeping I where
  toFun v i := q (extendPoint φ v) (φ i)
  continuous_toFun := continuous_pi fun i ↦
    (continuous_apply (φ i)).comp (q.continuous.comp (continuous_extendPoint φ))
  agree_iff' i u v := by
    have h := q.agree_iff (φ i) (extendPoint φ u) (extendPoint φ v)
    rw [agree_range_iff hφ, agree_range_iff hφ] at h
    simpa only [extendPoint_apply] using h

theorem restrict_apply (q : ProjectionKeeping K) (u : CantorPower K) :
    restrict hφ q (u ∘ φ) = q u ∘ φ := by
  funext i
  refine (q.agree_on_iff hφ (extendPoint φ (u ∘ φ)) u).2 ?_ (φ i) (mem_range_self i)
  rintro _ ⟨j, rfl⟩
  exact extendPoint_apply φ _ j

/-- [The extension of a projection-keeping map of C^I to C^K that is the identity outside of
I](goal). -/
noncomputable def lift (m : ProjectionKeeping I) : ProjectionKeeping K where
  toFun u := Function.extend φ (m (u ∘ φ)) u
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : ∃ i, φ i = k
    · obtain ⟨i, rfl⟩ := hk
      simp only [φ.injective.extend_apply]
      exact (continuous_apply i).comp (m.continuous.comp
        (continuous_pi fun j ↦ continuous_apply (φ j)))
    · simp only [Function.extend_apply' _ _ _ hk]
      exact continuous_apply k
  agree_iff' k u v := by
    have hA : IsLowerSet {i | φ i ≤ k} := fun a b hab ha ↦ (φ.le_iff_le.2 hab).trans ha
    have hm := m.agree_on_iff hA (u ∘ φ) (v ∘ φ)
    constructor
    · intro h j hj
      by_cases hk : ∃ i, φ i = j
      · obtain ⟨i, rfl⟩ := hk
        refine hm.1 (fun l hl ↦ ?_) i hj
        have := h (φ l) hl
        rwa [φ.injective.extend_apply, φ.injective.extend_apply] at this
      · have := h j hj
        rwa [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk] at this
    · intro h j hj
      by_cases hk : ∃ i, φ i = j
      · obtain ⟨i, rfl⟩ := hk
        rw [φ.injective.extend_apply, φ.injective.extend_apply]
        exact hm.2 (fun l hl ↦ h _ hl) i hj
      · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
        exact h j hj

theorem lift_comp (m : ProjectionKeeping I) (u : CantorPower K) :
    lift (φ := φ) m u ∘ φ = m (u ∘ φ) := funext fun _ ↦ φ.injective.extend_apply _ _ _

include hφ in
/-- If [the range of each projection-keeping map of C^I leaves the analytic set N](hyp:hN'), then
[each projection-keeping map p of C^K has a refinement p ∘ q such that the restrictions to I of the
points in its range are not in N](goal). -/
theorem exists_forall_comp_notMem [Countable I] {N : Set (CantorPower I)} (hN : AnalyticSet N)
    (hN' : ∀ q : ProjectionKeeping I, ∃ u, q u ∉ N) (p : ProjectionKeeping K) :
    ∃ q : ProjectionKeeping K, ∀ u, p (q u) ∘ φ ∉ N := by
  obtain ⟨m, hm⟩ := exists_forall_notMem_of_forall_exists hN (restrict hφ p)
    fun q ↦ hN' ((restrict hφ p).comp q)
  refine ⟨lift (φ := φ) m, fun u ↦ ?_⟩
  rw [← restrict_apply hφ, lift_comp]
  exact hm _

end Restrict

section Root

variable {I : Type u} [PartialOrder I] [OrderBot I]

/-- [The map that p induces on the coordinate at the least element](goal). -/
def root (p : ProjectionKeeping I) (τ : ℕ → Bool) : ℕ → Bool := p (fun _ ↦ τ) ⊥

theorem root_apply (p : ProjectionKeeping I) (u : CantorPower I) : p u ⊥ = p.root (u ⊥) :=
  (p.agree_iff ⊥ u fun _ ↦ u ⊥).2 (fun j hj ↦ by rw [le_bot_iff.1 hj]) ⊥ le_rfl

theorem continuous_root (p : ProjectionKeeping I) : Continuous p.root :=
  (continuous_apply ⊥).comp (p.continuous.comp (continuous_pi fun _ ↦ continuous_id))

theorem injective_root (p : ProjectionKeeping I) : Function.Injective p.root := fun σ τ h ↦
  (p.agree_iff ⊥ (fun _ ↦ σ) fun _ ↦ τ).1 (fun j hj ↦ by rw [le_bot_iff.1 hj]; exact h) ⊥ le_rfl

end Root

end ProjectionKeeping

end Toolkit.Foundations.Topology
