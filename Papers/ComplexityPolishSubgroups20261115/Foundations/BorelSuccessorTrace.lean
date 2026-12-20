module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelLowLevelTrace
public import Mathlib.Logic.Equiv.Nat

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BorelHierarchy

open Set
open scoped Ordinal

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- An intrinsic open set with a relative Fσ trace on an intermediate space gets its exact
ambient additive trace from the rank bound for opens of the intermediate space. -/
theorem OpenHasTrace.comp_sigma_two {f : X → Y} {g : Y → Z} {r : Ordinal.{0}} (hr : 0 < r)
    (hMid : OpenHasTrace f 2) (hOuter : OpenHasTrace g r) : OpenHasTrace (g ∘ f) (r + 1) := by
  intro U hU
  obtain ⟨B, hB, heB⟩ := hMid U hU
  obtain ⟨A, hA, heA⟩ := exists_isSigma_preimage_of_isSigma_two hr hOuter hB
  refine ⟨A, hA, ?_⟩
  rw [Set.preimage_comp, heA, heB]

/-- Finite intersections stay in the same positive successor multiplicative class. -/
theorem IsPi.inter_at_successor {Y : Type*} [PseudoMetricSpace Y] {r : Ordinal.{0}} {L M : Set Y}
    (hr : 0 < r) (hL : IsPi Y (r + 1) L) (hM : IsPi Y (r + 1) M) :
    IsPi Y (r + 1) (L ∩ M) := by
  obtain ⟨D, hD, hRegD⟩ := hL.exists_iInter_isSigma hr
  obtain ⟨E, hE, hRegE⟩ := hM.exists_iInter_isSigma hr
  let e := Equiv.natSumNatEquivNat.symm
  let F : ℕ ⊕ ℕ → Set Y := Sum.elim (fun n ↦ (D n)ᶜ) (fun n ↦ (E n)ᶜ)
  have hTerm (n : ℕ) : IsSigma Y r (F (e n))ᶜ := by
    cases hn : e n with
    | inl k => simpa only [F, hn, Sum.elim_inl, compl_compl] using hD k
    | inr k => simpa only [F, hn, Sum.elim_inr, compl_compl] using hE k
  have hUnion := IsSigma.lowerUnion (fun _ ↦ r) (fun n ↦ F (e n))
    (fun _ ↦ ⟨hr, lt_add_one _⟩) hTerm
  rw [e.surjective.iUnion_comp F] at hUnion
  change IsSigma Y (r + 1) (L ∩ M)ᶜ
  simpa only [F, iUnion_sumElim, compl_inter, hRegD, hRegE, compl_iInter] using hUnion

end Papers.ComplexityPolishSubgroups20261115.BorelHierarchy
