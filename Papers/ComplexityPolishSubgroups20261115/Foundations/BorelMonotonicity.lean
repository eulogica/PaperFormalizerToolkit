module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRankExistence
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelOperations
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Actual monotonicity and elementary inclusions in the Borel hierarchy

This module proves monotonicity from the inductive pointclass definitions. The open-set base
uses the genuine metric-space fact that open sets are countable unions of closed sets. It does
not add hierarchy monotonicity or closure properties as fields or axioms.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BorelHierarchy

open Set
open scoped Ordinal

universe u

variable {X : Type u}

/-- The successor-level ordinal used by the cumulative pointclass table. -/
def successorRank (α : Ordinal.{0}) : Ordinal.{0} := 1 + α + 1

/-- Moving to a strictly larger base moves past the previous successor rank. -/
theorem successorRank_step {α β : Ordinal.{0}} (hαβ : α < β) :
    successorRank α + 1 ≤ successorRank β := by
  have hα1 : α + 1 ≤ β := Order.add_one_le_of_lt hαβ
  have h := add_le_add_left (add_le_add_right hα1 1) 1
  simpa [successorRank, add_assoc] using h

/-- At a nonsuccessor target base there is room for one additional level. -/
theorem successorRank_step_two {α β : Ordinal.{0}} (hαβ : α < β)
    (hβ : ¬∃ γ : Ordinal.{0}, β = γ + 1) : successorRank α + 2 ≤ successorRank β := by
  have hα1le : α + 1 ≤ β := Order.add_one_le_of_lt hαβ
  have hα1lt : α + 1 < β :=
    lt_of_le_of_ne hα1le (fun heq ↦ hβ ⟨α, heq.symm⟩)
  have hα2 : α + 1 + 1 ≤ β := Order.add_one_le_of_lt hα1lt
  have h := add_le_add_left (add_le_add_right hα2 1) 1
  have hNum : (1 : Ordinal.{0}) + 2 = 1 + (1 + 1) := by norm_num
  simpa [successorRank, add_assoc, hNum] using h

/-- The actual additive classes are monotone on a pseudometrizable space. -/
theorem IsSigma.mono [PseudoMetricSpace X] {α β : Ordinal.{0}} {A : Set X}
    (hA : IsSigma X α A) (hα : 0 < α) (hαβ : α ≤ β) : IsSigma X β A := by
  induction hA with
  | openSet hOpen =>
      by_cases hEq : β = 1
      · subst β
        exact IsSigma.openSet hOpen
      · have h1β : (1 : Ordinal.{0}) < β := lt_of_le_of_ne hαβ (Ne.symm hEq)
        obtain ⟨F, hClosed, _, hUnion, _⟩ := hOpen.exists_iUnion_isClosed
        rw [← hUnion]
        exact IsSigma.lowerUnion (fun _ ↦ 1) F
          (fun _ ↦ ⟨zero_lt_one, h1β⟩)
          (fun n ↦ IsSigma.openSet (hClosed n).isOpen_compl)
  | lowerUnion γ A hγ hA _ =>
      exact IsSigma.lowerUnion γ A
        (fun n ↦ ⟨(hγ n).1, (hγ n).2.trans_le hαβ⟩) hA

/-- Every positive level contains the empty set. -/
theorem IsSigma.empty_of_pos [TopologicalSpace X] {α : Ordinal.{0}} (hα : 0 < α) :
    IsSigma X α ∅ := by
  by_cases hEq : α = 1
  · subst α
    exact IsSigma.openSet isOpen_empty
  · have h1α : (1 : Ordinal.{0}) ≤ α :=
      Order.one_le_iff_ne_zero.mpr (ne_of_gt hα)
    have h1αlt : (1 : Ordinal.{0}) < α := lt_of_le_of_ne h1α (Ne.symm hEq)
    simpa only [iUnion_const] using IsSigma.lowerUnion (fun _ ↦ 1)
      (fun _ ↦ (∅ : Set X))
      (fun _ ↦ ⟨zero_lt_one, h1αlt⟩)
      (fun _ ↦ by
        simpa only [compl_empty] using
          (IsSigma.openSet (X := X) (A := (univ : Set X)) isOpen_univ))

/-- Every positive level contains the whole space. -/
theorem IsSigma.univ_of_pos [TopologicalSpace X] {α : Ordinal.{0}} (hα : 0 < α) :
    IsSigma X α univ := by
  by_cases hEq : α = 1
  · subst α
    exact IsSigma.openSet isOpen_univ
  · have h1α : (1 : Ordinal.{0}) ≤ α :=
      Order.one_le_iff_ne_zero.mpr (ne_of_gt hα)
    have h1αlt : (1 : Ordinal.{0}) < α := lt_of_le_of_ne h1α (Ne.symm hEq)
    simpa only [iUnion_const] using IsSigma.lowerUnion (fun _ ↦ 1) (fun _ ↦ univ)
      (fun _ ↦ ⟨zero_lt_one, h1αlt⟩)
      (fun _ ↦ by
        simpa only [compl_univ] using
          (IsSigma.openSet (X := X) (A := (∅ : Set X)) isOpen_empty))

/-- The actual multiplicative classes are monotone on a pseudometrizable space. -/
theorem IsPi.mono [PseudoMetricSpace X] {α β : Ordinal.{0}} {A : Set X}
    (hA : IsPi X α A) (hα : 0 < α) (hαβ : α ≤ β) : IsPi X β A := by
  change IsSigma X α Aᶜ at hA
  change IsSigma X β Aᶜ
  exact hA.mono hα hαβ

/-- A Sigma set belongs to the next multiplicative level. -/
theorem IsSigma.to_pi_succ [TopologicalSpace X] {α : Ordinal.{0}} {A : Set X}
    (hα : 0 < α) (hA : IsSigma X α A) : IsPi X (α + 1) A := by
  change IsSigma X (α + 1) Aᶜ
  exact IsSigma.compl_at X hA hα (lt_add_one α)

/-- A Pi set belongs to the next additive level. -/
theorem IsPi.to_sigma_succ [TopologicalSpace X] {α : Ordinal.{0}} {A : Set X}
    (hα : 0 < α) (hA : IsPi X α A) : IsSigma X (α + 1) A := by
  simpa only [IsPi, compl_compl] using
    IsSigma.compl_at X hA hα (lt_add_one α)

/-- The first-difference multiplicative classes inherit monotonicity from Pi. -/
theorem IsDifferencePi.mono [PseudoMetricSpace X] {α β : Ordinal.{0}} {A : Set X}
    (hA : IsDifferencePi X α A) (hα : 0 < α) (hαβ : α ≤ β) :
    IsDifferencePi X β A := by
  obtain ⟨B, C, hB, hC, hEq⟩ := hA
  exact ⟨B, C, hB.mono hα hαβ, hC.mono hα hαβ, hEq⟩

/-- A Sigma set is a difference of two Pi sets at the same positive level. -/
theorem IsSigma.toDifferencePi [TopologicalSpace X] {α : Ordinal.{0}} {A : Set X}
    (hα : 0 < α) (hA : IsSigma X α A) : IsDifferencePi X α A := by
  refine ⟨univ, Aᶜ, ?_, ?_, ?_⟩
  · simpa only [IsPi, compl_univ] using IsSigma.empty_of_pos hα
  · simpa only [IsPi, compl_compl] using hA
  · ext x
    simp

/-- A Pi set is a difference of two Pi sets at the same positive level. -/
theorem IsPi.toDifferencePi [TopologicalSpace X] {α : Ordinal.{0}} {A : Set X}
    (hα : 0 < α) (hA : IsPi X α A) : IsDifferencePi X α A := by
  refine ⟨A, ∅, hA, ?_, ?_⟩
  · simpa only [IsPi, compl_empty] using IsSigma.univ_of_pos hα
  · ext x
    simp

/-- Add one complement term to a genuine lower-union representation. -/
theorem IsSigma.union_compl_term [PseudoMetricSpace X]
    {α β δ : Ordinal.{0}} {A B : Set X}
    (hA : IsSigma X α A) (hB : IsSigma X β Bᶜ)
    (hα : 0 < α) (hβ : 0 < β) (hαδ : α < δ) (hβδ : β < δ) :
    IsSigma X δ (A ∪ B) := by
  cases hA with
  | openSet hOpen =>
      obtain ⟨F, hClosed, _, hUnion, _⟩ := hOpen.exists_iUnion_isClosed
      let G : ℕ → Set X := fun n ↦ Nat.casesOn n B F
      have hG : (⋃ n, G n) = (⋃ n, F n) ∪ B := by
        ext x
        simp only [mem_iUnion, mem_union, G]
        constructor
        · rintro ⟨n, hx⟩
          cases n with
          | zero => exact Or.inr hx
          | succ n => exact Or.inl ⟨n, hx⟩
        · rintro (⟨n, hx⟩ | hx)
          · exact ⟨n + 1, hx⟩
          · exact ⟨0, hx⟩
      have hSigma := IsSigma.lowerUnion (fun n ↦ Nat.casesOn n β (fun _ ↦ 1)) G
        (fun n ↦ by
          cases n with
          | zero => exact ⟨hβ, hβδ⟩
          | succ n => exact ⟨zero_lt_one, hαδ⟩)
        (fun n ↦ by
          cases n with
          | zero => simpa [G] using hB
          | succ n => simpa [G] using IsSigma.openSet (hClosed n).isOpen_compl)
      simpa only [hG, hUnion] using hSigma
  | lowerUnion γ C hγ hC =>
      let G : ℕ → Set X := fun n ↦ Nat.casesOn n B C
      have hG : (⋃ n, G n) = (⋃ n, C n) ∪ B := by
        ext x
        simp only [mem_iUnion, mem_union, G]
        constructor
        · rintro ⟨n, hx⟩
          cases n with
          | zero => exact Or.inr hx
          | succ n => exact Or.inl ⟨n, hx⟩
        · rintro (⟨n, hx⟩ | hx)
          · exact ⟨n + 1, hx⟩
          · exact ⟨0, hx⟩
      have hSigma := IsSigma.lowerUnion (fun n ↦ Nat.casesOn n β γ) G
        (fun n ↦ by
          cases n with
          | zero => exact ⟨hβ, hβδ⟩
          | succ n => exact ⟨(hγ n).1, (hγ n).2.trans hαδ⟩)
        (fun n ↦ by
          cases n with
          | zero => simpa [G] using hB
          | succ n => simpa [G] using hC n)
      simpa only [hG] using hSigma

/-- A first difference of Pi sets at level alpha belongs to Pi at the next level. -/
theorem IsDifferencePi.to_pi_succ [PseudoMetricSpace X]
    {α : Ordinal.{0}} {A : Set X} (hα : 0 < α) (hA : IsDifferencePi X α A) :
    IsPi X (α + 1) A := by
  obtain ⟨B, C, hB, hC, rfl⟩ := hA
  change IsSigma X (α + 1) (B \ C)ᶜ
  have hUnion : IsSigma X (α + 1) (Bᶜ ∪ C) :=
    IsSigma.union_compl_term hB hC hα hα (lt_add_one α) (lt_add_one α)
  simpa only [compl_sdiff, union_comm] using hUnion

#print axioms IsSigma.mono
#print axioms IsPi.mono
#print axioms IsDifferencePi.mono
#print axioms IsSigma.toDifferencePi
#print axioms IsPi.toDifferencePi
#print axioms IsSigma.union_compl_term
#print axioms IsDifferencePi.to_pi_succ

end Papers.ComplexityPolishSubgroups20261115.BorelHierarchy
