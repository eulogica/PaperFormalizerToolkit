module
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupMultiplicity
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Constructions
/-! # Exact finite-coset dimension of the actual induction carrier

Evaluation on chosen representatives identifies the covariant lp carrier with
functions on F/H. Covariance reconstructs each function and proves both inverse laws.
The resulting finite-dimensional dimension formula is the draft's index formula.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set
universe u
variable (F : Type u) [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (H : Subgroup F) (σ : GroupUnitaryRepresentation H)

/-- For [a group](hyp:F), [a subgroup](hyp:H), and [a group element](hyp:a), the
[coset coefficient](goal) is the subgroup element obtained by multiplying the
inverse chosen representative of the element's left coset by the element itself. -/
noncomputable def inductionCosetCoefficient (a : F) : H :=
  ⟨(a : F ⧸ H).out⁻¹ * a, QuotientGroup.eq.mp (QuotientGroup.out_eq' (a : F ⧸ H))⟩

omit [TopologicalSpace F] [DiscreteTopology F] [Finite F] in
/-- For [an element of the subgroup](hyp:h), [right multiplication by that element
multiplies the coset coefficient on the right by the same element](goal). -/
lemma inductionCosetCoefficient_mul (a : F) (h : H) :
    inductionCosetCoefficient F H (a * h.1) = inductionCosetCoefficient F H a * h := by
  apply Subtype.ext
  change ((a * h.1 : F) : F ⧸ H).out⁻¹ * (a * h.1) = _
  rw [QuotientGroup.mk_mul_of_mem a h.2]
  exact (mul_assoc _ _ _).symm

omit [TopologicalSpace F] [DiscreteTopology F] [Finite F] in
/-- [The coset coefficient of the chosen representative of any left coset is
the identity subgroup element](goal). -/
lemma inductionCosetCoefficient_out (q : F ⧸ H) :
    inductionCosetCoefficient F H q.out = 1 := by
  apply Subtype.ext
  change ((q.out : F ⧸ H).out)⁻¹ * q.out = 1
  rw [QuotientGroup.out_eq']
  exact inv_mul_cancel _

/-- For [a finite discrete group](hyp:F), [a subgroup](hyp:H), and [a unitary
representation of that subgroup](hyp:σ), the [linear identification of the induced
covariant space with functions from left cosets to representation vectors](goal)
evaluates covariant functions at chosen coset representatives and reconstructs
them using the inverse coset coefficients acting in the representation. -/
noncomputable def inductionCosetLinearEquiv :
    inducedCovariantSpace F H σ ≃ₗ[ℂ] ((F ⧸ H) → σ.H) where
  toFun ξ q := ξ.1 q.out
  invFun v := ⟨⟨fun a ↦ σ.op (inductionCosetCoefficient F H a)⁻¹ (v (a : F ⧸ H)),
    Memℓp.all _⟩, (mem_inducedCovariantSpace_iff F H σ _).mpr (by
      intro a h
      change σ.op (inductionCosetCoefficient F H (a*h.1))⁻¹ (v ((a*h.1 : F) : F ⧸ H)) = _
      rw [inductionCosetCoefficient_mul, mul_inv_rev, σ.map_mul,
        QuotientGroup.mk_mul_of_mem a h.2]
      rfl)⟩
  left_inv ξ := by
    apply Subtype.ext
    apply lp.ext
    funext a
    have hc := (mem_inducedCovariantSpace_iff F H σ ξ.1).mp ξ.2
      (a : F ⧸ H).out (inductionCosetCoefficient F H a)
    have heq : (a : F ⧸ H).out * (inductionCosetCoefficient F H a).1 = a := by
      change (a : F ⧸ H).out * ((a : F ⧸ H).out⁻¹ * a) = a
      exact mul_inv_cancel_left _ _
    change σ.op (inductionCosetCoefficient F H a)⁻¹ (ξ.1 (a : F ⧸ H).out) = ξ.1 a
    exact hc.symm.trans (congrArg ξ.1 heq)
  right_inv v := by
    funext q
    change σ.op (inductionCosetCoefficient F H q.out)⁻¹ (v (q.out : F ⧸ H)) = v q
    rw [inductionCosetCoefficient_out, inv_one, σ.map_one, QuotientGroup.out_eq']
    rfl
  map_add' ξ η := rfl
  map_smul' c ξ := rfl

/-- For a finite-dimensional subgroup representation, [the complex dimension of
its induced covariant space equals the subgroup index times the complex dimension
of the original representation](goal). -/
lemma inducedCovariantSpace_finrank [FiniteDimensional ℂ σ.H] :
    Module.finrank ℂ (inducedCovariantSpace F H σ) = H.index * Module.finrank ℂ σ.H := by
  classical
  let : Fintype (F ⧸ H) := Fintype.ofFinite _
  rw [(inductionCosetLinearEquiv F H σ).finrank_eq]
  rw [Module.finrank_pi_fintype]
  simp [Subgroup.index, Nat.card_eq_fintype_card]


-- keep: Preserve the verified public inducedCovariantSpace_rank interface in LittleGroupDimensions from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- [The cardinal dimension of the induced covariant space equals the number of
left cosets times the cardinal dimension of the subgroup representation](goal). -/
lemma inducedCovariantSpace_rank :
    Module.rank ℂ (inducedCovariantSpace F H σ) =
      Cardinal.mk (F ⧸ H) * Module.rank ℂ σ.H := by
  classical
  let : Fintype (F ⧸ H) := Fintype.ofFinite _
  rw [(inductionCosetLinearEquiv F H σ).rank_eq]
  simpa only [Cardinal.mk_fintype, Cardinal.lift_id] using
    (rank_fun_eq_lift_mul (R := ℂ) (M := σ.H) (η := F ⧸ H))

end Papers.PedersenFellMooreRanks


