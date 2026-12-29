module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.DavisJohnsonRowSystem
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OstrovskiiDerivedOrderSource
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OstrovskiiRowSystemOrder
public import Papers.ComplexityPolishSubgroups20261115.Helpers.WeakStarDerivativeRestriction

/-!
# Ostrovskii's theorem on the orders of weak-star derived sets

Every separable real Banach space whose canonical image has infinite codimension in the bidual has,
for every countable ordinal `a`, a subspace of the dual whose derived set of order `a` is proper and
whose derived set of order `a + 1` is the whole dual. The proof uses the row system that the
Davis–Johnson construction gives in a closed subspace, a tree of finite sequences with an ordinal
rank, and the behaviour of derived sets under restriction to a closed subspace.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set TopologicalSpace CanonicalModels BidualImages
open scoped Ordinal

universe u

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm
attribute [local instance] Classical.propDecidable

namespace Ostrovskii2023

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem predecessor_lt {a b : CountableOrdinal} (h : b.succ = a) : b < a := by
  rw [← h]
  change b.val < b.succ.val
  rw [CountableOrdinal.succ_val]
  exact lt_add_one _

/-- Ostrovskii's recursion on printed p. 291. It starts with the given set,
applies the bounded-ball first derivative at a successor, and takes the union
of previous stages at a nonzero limit. -/
noncomputable def derivedStage (L : Set (WeakDual ℝ E)) :
    CountableOrdinal → Set (WeakDual ℝ E) :=
  WellFoundedLT.fix (α := CountableOrdinal) fun a prev ↦
    if a.val = 0 then L
    else if h : ∃ b : CountableOrdinal, b.succ = a then
      WeakStarDerivative.first (prev h.choose (predecessor_lt h.choose_spec))
    else ⋃ b : {b : CountableOrdinal // b < a}, prev b.val b.property

theorem derivedStage_eq (L : Set (WeakDual ℝ E)) (a : CountableOrdinal) :
    derivedStage L a =
      if a.val = 0 then L
      else if h : ∃ b : CountableOrdinal, b.succ = a then
        WeakStarDerivative.first (derivedStage L h.choose)
      else ⋃ b : {b : CountableOrdinal // b < a}, derivedStage L b.val := by
  rw [derivedStage, WellFoundedLT.fix_eq]

/-- The source's successor/limit recursion computes the manuscript's cumulative stages. -/
theorem derivedStage_eq_transfinite [CompleteSpace E] [SeparableSpace E]
    (L : Set (WeakDual ℝ E)) (a : CountableOrdinal) :
    derivedStage L a = WeakStarDerivative.transfinite L a := by
  refine WellFoundedLT.induction
    (motive := fun b ↦ derivedStage L b = WeakStarDerivative.transfinite L b) a ?_
  intro b ih
  rw [derivedStage_eq]
  by_cases hZero : b.val = 0
  · rw [if_pos hZero, WeakStarDerivative.transfinite_eq L b, if_pos hZero]
  · rw [if_neg hZero]
    by_cases hSucc : ∃ c : CountableOrdinal, c.succ = b
    · rw [dif_pos hSucc, ih hSucc.choose (predecessor_lt hSucc.choose_spec),
        ← WeakStarDerivative.transfinite_succ_eq_first, hSucc.choose_spec]
    · have hLim (c : CountableOrdinal) (hc : c < b) :
          ∃ d : CountableOrdinal, c < d ∧ d < b := by
        have hlt : c.val < b.val := hc
        have hle : c.succ.val ≤ b.val := by
          rw [CountableOrdinal.succ_val, ← Order.succ_eq_add_one]
          exact Order.succ_le_of_lt hlt
        have hne : c.succ.val ≠ b.val := fun h ↦ hSucc ⟨c, Subtype.ext h⟩
        have hUpper : c.succ.val < b.val := lt_of_le_of_ne hle hne
        exact ⟨c.succ, predecessor_lt rfl, hUpper⟩
      rw [dif_neg hSucc, WeakStarDerivative.transfinite_limit_eq_iUnion L b hZero hLim]
      exact iUnion_congr fun c ↦ ih c.val c.property

end Ostrovskii2023

namespace Literature

/-- Ostrovskii, *Studia Mathematica* 268 (2023), the restatement of [29] on
printed p. 293 with the derived sets of p. 291. This is the real specialization
on a separable Banach space whose canonical bidual image has infinite codimension. -/
theorem ostrovskiiPublishedAdjacentStages {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (h : ¬ FiniteDimensional ℝ (StrongBidual E ⧸
      (NormedSpace.inclusionInDoubleDual ℝ E).range)) (a : CountableOrdinal) :
    ∃ Γ : Submodule ℝ (StrongDual ℝ E),
      Ostrovskii2023.derivedStage (pMWeakSubspace Γ) a ≠ univ ∧
      Ostrovskii2023.derivedStage (pMWeakSubspace Γ) a.succ = univ := by
  obtain ⟨Z, hZ, ⟨R⟩⟩ := DavisJohnson.exists_rowSystem h
  have : CompleteSpace Z := hZ.completeSpace_coe
  obtain ⟨L, hproper, hfull⟩ := OstrovskiiTree.exists_submodule_adjacent_stages R a
  let ρ : StrongDual ℝ E →ₗ[ℝ] WeakDual ℝ Z :=
    { toFun := fun f ↦ WeakStarDerivative.restrictWeak Z (StrongDual.toWeakDual f)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨L.comap ρ, ?_⟩
  have hset : pMWeakSubspace (L.comap ρ) =
      WeakStarDerivative.restrictWeak Z ⁻¹' (L : Set (WeakDual ℝ Z)) := rfl
  rw [hset, Ostrovskii2023.derivedStage_eq_transfinite, Ostrovskii2023.derivedStage_eq_transfinite,
    WeakStarDerivative.transfinite_preimage_restrictWeak,
    WeakStarDerivative.transfinite_preimage_restrictWeak]
  constructor
  · intro huniv
    apply hproper
    rw [eq_univ_iff_forall] at huniv ⊢
    intro g
    obtain ⟨f, rfl⟩ := WeakStarDerivative.restrictWeak_surjective Z g
    exact huniv f
  · rw [hfull, preimage_univ]

/-- The published statement, with its own successor/limit recursion. -/
-- @node: thm:ostrovskii-2023-published-restatement
theorem ostrovskii_published_restatement {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (h : ¬ FiniteDimensional ℝ (StrongBidual E ⧸
      (NormedSpace.inclusionInDoubleDual ℝ E).range)) (a : CountableOrdinal) :
    ∃ Γ : Submodule ℝ (StrongDual ℝ E),
      Ostrovskii2023.derivedStage (pMWeakSubspace Γ) a ≠ univ ∧
      Ostrovskii2023.derivedStage (pMWeakSubspace Γ) a.succ = univ :=
  ostrovskiiPublishedAdjacentStages h a

end Literature
end Papers.ComplexityPolishSubgroups20261115
