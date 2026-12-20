module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelOperations
public import Mathlib.Logic.Equiv.Nat
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Relative pointclasses and closed subspaces

This is the subspace extension used in the manuscript's HKL and local-coset arguments.
The extension remains in the same actual Sigma, Pi or D(Pi) class; in particular a Pi1
extension is not intersected with an open ambient parameter, which would lose that class.
For a closed subspace of a pseudometric space, a relative Pi set has the same class as a
subset of the whole space. This applies when moving a canonical model range out of the
closure of the original operator range.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BorelHierarchy

open Set
open scoped Ordinal

universe u

variable {X : Type u} [TopologicalSpace X] {S : Set X}

/-- A relative additive-class set is the literal pullback of an ambient set of the same class. -/
theorem IsSigma.exists_ambient {α : Ordinal.{0}} {A : Set S} (hA : IsSigma S α A) :
    ∃ B : Set X, IsSigma X α B ∧ Subtype.val ⁻¹' B = A := by
  classical
  induction hA with
  | openSet hA =>
    obtain ⟨B, hB, hEq⟩ := isOpen_induced_iff.mp hA
    exact ⟨B, IsSigma.openSet hB, hEq⟩
  | lowerUnion β A hβ hA ih =>
    choose B hB hEq using ih
    refine ⟨⋃ n, (B n)ᶜ, ?_, ?_⟩
    · exact IsSigma.lowerUnion β (fun n ↦ (B n)ᶜ) hβ
        (fun n ↦ by simpa only [compl_compl] using hB n)
    · simp only [preimage_iUnion, preimage_compl, hEq, compl_compl]

theorem IsPi.exists_ambient {α : Ordinal.{0}} {A : Set S} (hA : IsPi S α A) :
    ∃ B : Set X, IsPi X α B ∧ Subtype.val ⁻¹' B = A := by
  obtain ⟨B, hB, hEq⟩ := IsSigma.exists_ambient hA
  refine ⟨Bᶜ, ?_, ?_⟩
  · simpa only [IsPi, compl_compl] using hB
  · simpa only [preimage_compl, hEq, compl_compl]

theorem IsDifferencePi.exists_ambient {α : Ordinal.{0}} {A : Set S}
    (hA : IsDifferencePi S α A) :
    ∃ B : Set X, IsDifferencePi X α B ∧ Subtype.val ⁻¹' B = A := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := hA
  obtain ⟨B, hB, hBEq⟩ := hP.exists_ambient
  obtain ⟨C, hC, hCEq⟩ := hQ.exists_ambient
  refine ⟨B \ C, ⟨B, C, hB, hC, rfl⟩, ?_⟩
  rw [preimage_sdiff, hBEq, hCEq]

/-- An open set can be added to an actual additive-class set at the same ordinal. -/
theorem IsSigma.union_isOpen {Y : Type u} [PseudoMetricSpace Y] {α : Ordinal.{0}}
    {A U : Set Y} (hA : IsSigma Y α A) (hU : IsOpen U) : IsSigma Y α (A ∪ U) := by
  cases hA with
  | openSet hA => exact IsSigma.openSet (hA.union hU)
  | @lowerUnion α β A hβ hA =>
    obtain ⟨C, hC, _, hUnion, _⟩ := hU.exists_iUnion_isClosed
    have hOne : (1 : Ordinal.{0}) < α :=
      (Order.one_le_iff_ne_zero.mpr (ne_of_gt (hβ 0).1)).trans_lt (hβ 0).2
    let e := Equiv.natSumNatEquivNat.symm
    let rank : ℕ ⊕ ℕ → Ordinal.{0} := Sum.elim β (fun _ => 1)
    let sets : ℕ ⊕ ℕ → Set Y := Sum.elim A C
    have hRank (n : ℕ) : 0 < rank (e n) ∧ rank (e n) < α := by
      cases hn : e n with
      | inl k => simpa [rank, hn] using hβ k
      | inr _ =>
        simp only [rank, hn, Sum.elim_inr]
        exact ⟨zero_lt_one, hOne⟩
    have hComplement (n : ℕ) : IsSigma Y (rank (e n)) (sets (e n))ᶜ := by
      cases hn : e n with
      | inl k => simpa [rank, sets, hn] using hA k
      | inr k => simpa [rank, sets, hn] using IsSigma.openSet (hC k).isOpen_compl
    have h := IsSigma.lowerUnion (fun n => rank (e n)) (fun n => sets (e n)) hRank hComplement
    rw [e.surjective.iUnion_comp sets] at h
    simpa [sets, iUnion_sumElim, hUnion] using h

/-- A relative multiplicative-class set in a closed subspace has the same ambient class. -/
theorem IsPi.image_closedSubtype {Y : Type u} [PseudoMetricSpace Y] {α : Ordinal.{0}}
    {S : Set Y} {A : Set S} (hA : IsPi S α A) (hS : IsClosed S) : IsPi Y α (Subtype.val '' A) := by
  obtain ⟨B, hB, hEq⟩ := hA.exists_ambient
  have hImage : Subtype.val '' A = B ∩ S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hEq] at hy
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hxs⟩
      refine ⟨⟨x, hxs⟩, ?_, rfl⟩
      rwa [← hEq]
  rw [hImage]
  change IsSigma Y α Bᶜ at hB
  change IsSigma Y α (B ∩ S)ᶜ
  simpa only [compl_inter] using hB.union_isOpen hS.isOpen_compl

end Papers.ComplexityPolishSubgroups20261115.BorelHierarchy
