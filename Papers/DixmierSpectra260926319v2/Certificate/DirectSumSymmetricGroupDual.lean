module

public import Papers.DixmierSpectra260926319v2.Certificate.UnitaryDualStrictComparison
public import Toolkit.Foundations.Operator.InvariantMean

/-!
# The direct sum of symmetric groups

A group in which every finite set generates a finite subgroup is amenable. The direct sum G₀ of
countably many copies of the symmetric group Sym(3) is such a group. Hence the unitary dual of G₀ is
strictly below that of the free group on countably many generators, which answers a question of
Thomas.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set
open Toolkit.Foundations.Operator

/-- [A group in which every finite set lies in a finite subgroup](hyp:h) [is amenable](goal). -/
theorem discreteGroupAmenable_of_locallyFinite {G : Type*} [Group G]
    (h : ∀ Q : Finset G, ∃ F : Subgroup G, Finite F ∧ ∀ g ∈ Q, g ∈ F) :
    DiscreteGroupAmenable G := by
  classical
  refine exists_invariant_mean fun Q ε hε ↦ ?_
  obtain ⟨F, hF, hQ⟩ := h Q
  let _ : Fintype F := Fintype.ofFinite F
  -- The indicator function of the finite subgroup is invariant under the subgroup.
  let η : lp (fun _ : G ↦ ℂ) 2 := ∑ x : F, lp.single 2 (x : G) (1 : ℂ)
  have hη (t : G) : η t = if t ∈ F then 1 else 0 := by
    have h1 : η t = ∑ x : F, (lp.single 2 (x : G) (1 : ℂ) : lp (fun _ : G ↦ ℂ) 2) t := by
      change (η : G → ℂ) t = _
      rw [lp.coeFn_sum, Finset.sum_apply]
    have h2 (x : F) : (lp.single 2 (x : G) (1 : ℂ) : lp (fun _ : G ↦ ℂ) 2) t =
        if (x : G) = t then 1 else 0 := by
      by_cases hx : (x : G) = t
      · subst hx
        rw [lp.single_apply_self, if_pos rfl]
      · rw [lp.single_apply_ne _ _ _ (Ne.symm hx), if_neg hx]
    rw [h1, Finset.sum_congr rfl fun x _ ↦ h2 x]
    by_cases ht : t ∈ F
    · rw [if_pos ht, Finset.sum_eq_single (⟨t, ht⟩ : F)
        (fun x _ hx ↦ if_neg fun h3 ↦ hx (Subtype.ext h3))
        (fun h3 ↦ (h3 (Finset.mem_univ _)).elim), if_pos rfl]
    · rw [if_neg ht]
      exact Finset.sum_eq_zero fun x _ ↦ if_neg fun (h3 : (x : G) = t) ↦ ht (h3 ▸ x.property)
  have h0 : η ≠ 0 := fun h1 ↦ by
    have h2 := hη 1
    rw [h1, if_pos F.one_mem] at h2
    exact zero_ne_one h2
  refine ⟨((‖η‖⁻¹ : ℝ) : ℂ) • η, ?_, fun g hg ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  · have h1 : lTwoRegular G g η = η := by
      refine lp.ext (funext fun t ↦ ?_)
      rw [lTwoRegular_apply, hη, hη]
      simp only [F.mul_mem_cancel_left (F.inv_mem (hQ g hg))]
    rw [map_smul, h1, sub_self, norm_zero]
    exact hε

/-- [The direct sum G₀ of countably many copies of Sym(3)](goal), as the group of the sequences in
Sym(3) that are trivial from some index on. -/
def directSumSymThree : Subgroup (ℕ → Equiv.Perm (Fin 3)) where
  carrier := {f | ∃ n, ∀ m, n ≤ m → f m = 1}
  one_mem' := ⟨0, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro f g ⟨n, hn⟩ ⟨k, hk⟩
    exact ⟨max n k, fun m hm ↦ by
      rw [Pi.mul_apply, hn m (le_of_max_le_left hm), hk m (le_of_max_le_right hm), one_mul]⟩
  inv_mem' := by
    rintro f ⟨n, hn⟩
    exact ⟨n, fun m hm ↦ by rw [Pi.inv_apply, hn m hm, inv_one]⟩

/-- [The finite subgroup Sym(3)ⁿ](goal) of G₀. -/
def directSumSymThreeStage (n : ℕ) : Subgroup directSumSymThree where
  carrier := {f | ∀ m, n ≤ m → f.val m = 1}
  one_mem' _ _ := rfl
  mul_mem' {f g} hf hg m hm := by
    change f.val m * g.val m = 1
    rw [hf m hm, hg m hm, one_mul]
  inv_mem' {f} hf m hm := by
    change (f.val m)⁻¹ = 1
    rw [hf m hm, inv_one]

instance directSumSymThreeStage_finite (n : ℕ) : Finite (directSumSymThreeStage n) := by
  refine Finite.of_injective (β := Fin n → Equiv.Perm (Fin 3)) (fun f i ↦ f.val.val i) ?_
  intro f g h
  refine Subtype.ext (Subtype.ext (funext fun m ↦ ?_))
  by_cases hm : m < n
  · exact congrFun h ⟨m, hm⟩
  · rw [f.property m (not_lt.mp hm), g.property m (not_lt.mp hm)]

theorem directSumSymThree_exists_stage (f : directSumSymThree) :
    ∃ n, f ∈ directSumSymThreeStage n :=
  f.property

theorem directSumSymThreeStage_mono {n k : ℕ} (h : n ≤ k) :
    directSumSymThreeStage n ≤ directSumSymThreeStage k :=
  fun _ hf m hm ↦ hf m (h.trans hm)

instance directSumSymThree_countable : Countable directSumSymThree := by
  have h : (⋃ n, (directSumSymThreeStage n : Set directSumSymThree)) = univ :=
    eq_univ_of_forall fun f ↦ mem_iUnion.mpr (directSumSymThree_exists_stage f)
  refine countable_univ_iff.mp (h ▸ countable_iUnion fun n ↦ ?_)
  exact (inferInstance : Countable (directSumSymThreeStage n)).to_set

/-- [The group G₀ is amenable](goal). -/
theorem directSumSymThree_amenable : DiscreteGroupAmenable directSumSymThree := by
  refine discreteGroupAmenable_of_locallyFinite fun Q ↦ ?_
  choose n hn using directSumSymThree_exists_stage
  exact ⟨directSumSymThreeStage (Q.sup n), inferInstance,
    fun g hg ↦ directSumSymThreeStage_mono (Finset.le_sup hg) (hn g)⟩

/-- **The question of Thomas**: [the unitary dual of G₀, the direct sum of countably many copies of
Sym(3), is strictly below the unitary dual of the free group on countably many generators, and the
same holds for the representations of infinite dimension](goal). -/
theorem directSumSymThree_strictBorelReduces_free :
    StrictBorelReduces (UnitaryDualEquivalent (G := directSumSymThree))
        (UnitaryDualEquivalent (G := FreeGroup ℕ)) ∧
      StrictBorelReduces (UnitaryDualEquivalentInfinite directSumSymThree)
        (UnitaryDualEquivalentInfinite (FreeGroup ℕ)) :=
  ⟨unitaryDual_strictBorelReduces_free directSumSymThree_amenable,
    unitaryDual_infinite_strictBorelReduces_free directSumSymThree_amenable⟩

end Papers.DixmierSpectra260926319v2.Certificate
