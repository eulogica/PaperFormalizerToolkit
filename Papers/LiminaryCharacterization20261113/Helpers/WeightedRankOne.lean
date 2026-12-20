module

public import Papers.LiminaryCharacterization20261113.Helpers.WeightedLocality

/-! # Rank-one modifications on a closed derivative

Changing a weight on a closed set cannot introduce new derivative points outside
that set when the original derivative is already contained in it. If the new
weight equals one on the remaining derivative, its rank is at most `ωα + 1`.
-/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

-- @node: weightDerivative_subset_of_eq_off_closed
/-- If [the modification set is closed](hyp:hF), [the original stage-α derivative lies in
that set](hyp:hD), and [the new and original weights agree outside it](hyp:heq), then
[the new stage-α derivative also lies in the modification set](goal). -/
lemma weightDerivative_subset_of_eq_off_closed (w v : X → ℕ∞) (F : Set X)
    (hF : IsClosed F) (α : Ordinal.{u}) (hD : weightDerivative w α ⊆ F)
    (heq : ∀ x, x ∉ F → v x = w x) : weightDerivative v α ⊆ F := by
  intro x hx
  by_contra hxF
  let y : ↥(Fᶜ) := ⟨x, hxF⟩
  have hv : y ∈ weightDerivative (fun z : ↥(Fᶜ) ↦ v z.1) α := by
    rw [weightDerivative_open_preimage v Fᶜ hF.isOpen_compl]
    exact hx
  have hweights : (fun z : ↥(Fᶜ) ↦ v z.1) = (fun z : ↥(Fᶜ) ↦ w z.1) :=
    funext fun z ↦ heq z.1 z.2
  rw [hweights, weightDerivative_open_preimage w Fᶜ hF.isOpen_compl] at hv
  exact hxF (hD hv)

-- @node: weightDerivative_succ_eq_empty_of_eq_one
/-- If [the weight equals one at every point of the stage-α derivative](hyp:hone), then
[the derivative at stage α + 1 is empty](goal). -/
lemma weightDerivative_succ_eq_empty_of_eq_one (w : X → ℕ∞) (α : Ordinal.{u})
    (hone : ∀ x ∈ weightDerivative w α, w x = 1) :
    weightDerivative w (α + 1) = ∅ := by
  rw [weightDerivative_succ]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  apply hx.2
  apply (localConstancyLocus_iff w _ x).mpr
  refine ⟨hx.1, Set.univ, isOpen_univ, Set.mem_univ x, ?_⟩
  intro y hy
  exact (hone y hy.2).trans (hone x hx.1).symm

-- @node: spaceRank_le_omegaMul_add_one_of_derivative_eq_one
/-- If [every weight is strictly positive](hyp:hpos) and [the weight equals one throughout
the stage-α derivative](hyp:hone), then [the space's rank is at most ω · α + 1](goal). -/
lemma spaceRank_le_omegaMul_add_one_of_derivative_eq_one (w : X → ℕ∞)
    (hpos : ∀ x, 0 < w x) (α : Ordinal.{u})
    (hone : ∀ x ∈ weightDerivative w α, w x = 1) :
    spaceRank w ≤ omegaMul α + 1 := by
  have hempty := weightDerivative_succ_eq_empty_of_eq_one w α hone
  rw [spaceRank_eq_iSup_of_positive w hpos]
  apply Ordinal.iSup_le
  intro x
  obtain ⟨β, hβ, hxβ⟩ := exists_stratum_of_notMem_derivative w (α + 1) x
    (by rw [hempty]; exact Set.notMem_empty x)
  rw [pointRank, pointOrder_eq_of_mem_stratum w hxβ]
  rcases lt_or_eq_of_le (Order.lt_succ_iff.mp hβ) with hlt | rfl
  · have hstep : omegaMul β + ((w x).toNat : Ordinal.{u}) < omegaMul (β + 1) := by
      unfold omegaMul
      rw [mul_add, mul_one]
      exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
    have hmono : omegaMul (β + 1) ≤ omegaMul α :=
      mul_le_mul_right (Order.add_one_le_of_lt hlt) _
    exact (hstep.le.trans hmono).trans le_self_add
  · rw [hone x hxβ.1]
    simp

-- @node: spaceRank_le_of_rank_one_patch
/-- Suppose [the map into the original space is continuous](hyp:hf), [the new weight is
strictly positive everywhere](hyp:hpos), [it agrees with the original weight along the map
outside the original stage-α derivative](hyp:heq), and [it equals one at points mapped into
that derivative](hyp:hone). Then [the new weighted space has rank at most ω · α + 1](goal). -/
lemma spaceRank_le_of_rank_one_patch (w : X → ℕ∞) (v : Z → ℕ∞)
    (f : Z → X) (hf : Continuous f) (α : Ordinal.{u}) (hpos : ∀ z, 0 < v z)
    (heq : ∀ z, f z ∉ weightDerivative w α → v z = w (f z))
    (hone : ∀ z, f z ∈ weightDerivative w α → v z = 1) :
    spaceRank v ≤ omegaMul α + 1 := by
  have hclosed : IsClosed (f ⁻¹' weightDerivative w α) :=
    (weightDerivative_isClosed w α).preimage hf
  have hsubset : weightDerivative v α ⊆ f ⁻¹' weightDerivative w α :=
    weightDerivative_subset_of_eq_off_closed (w ∘ f) v _ hclosed α
      (weightDerivative_pullback_subset w f hf α) heq
  exact spaceRank_le_omegaMul_add_one_of_derivative_eq_one v hpos α
    (fun z hz ↦ hone z (hsubset hz))

end Papers.LiminaryCharacterization20261113
