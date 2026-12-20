module
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.MinimalAxioms
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotientGroup

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveAction
open Toolkit.Foundations.Operator.Schatten

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- Inversion preserves scalar-phase equivalence: the inverse phase is the complex conjugate
unit scalar. -/
def projectiveInv : ProjectiveUnitary (H := H) → ProjectiveUnitary (H := H) :=
  Quotient.map (fun U : H ≃ₗᵢ[ℂ] H => U⁻¹) (by
    intro U V h
    rcases h with ⟨c, hc, hUV⟩
    have hV : V = phaseMultiply c hc U := by
      ext x
      exact hUV x
    refine ⟨c⁻¹, by simp [norm_inv, hc], ?_⟩
    intro x
    rw [hV]
    change (phaseMultiply c hc U).symm x = c⁻¹ • U.symm x
    exact unitaryOperator_phaseMultiply_symm_apply c hc U x)

/-- The scalar-phase quotient of unitary equivalences is a group. -/
instance projectiveUnitaryGroup : Group (ProjectiveUnitary (H := H)) := by
  letI : Mul (ProjectiveUnitary (H := H)) := ⟨projectiveMul⟩
  letI : One (ProjectiveUnitary (H := H)) :=
    ⟨Quotient.mk (scalarPhaseSetoid (H := H)) (1 : H ≃ₗᵢ[ℂ] H)⟩
  letI : Inv (ProjectiveUnitary (H := H)) := ⟨projectiveInv⟩
  exact Group.ofLeftAxioms
    (by
      intro a b c
      refine Quotient.inductionOn₃ a b c ?_
      intro U V W
      change Quotient.mk (scalarPhaseSetoid (H := H)) ((U * V) * W) =
        Quotient.mk (scalarPhaseSetoid (H := H)) (U * (V * W))
      exact congrArg (Quotient.mk (scalarPhaseSetoid (H := H))) (mul_assoc U V W))
    (by
      intro a
      refine Quotient.inductionOn a ?_
      intro U
      change Quotient.mk (scalarPhaseSetoid (H := H)) ((1 : H ≃ₗᵢ[ℂ] H) * U) =
        Quotient.mk (scalarPhaseSetoid (H := H)) U
      exact congrArg (Quotient.mk (scalarPhaseSetoid (H := H))) (one_mul U))
    (by
      intro a
      refine Quotient.inductionOn a ?_
      intro U
      change Quotient.mk (scalarPhaseSetoid (H := H)) (U⁻¹ * U) =
        Quotient.mk (scalarPhaseSetoid (H := H)) (1 : H ≃ₗᵢ[ℂ] H)
      exact congrArg (Quotient.mk (scalarPhaseSetoid (H := H))) (inv_mul_cancel U))

@[simp] theorem projectiveInv_mk (U : H ≃ₗᵢ[ℂ] H) :
    projectiveInv (Quotient.mk (scalarPhaseSetoid (H := H)) U) =
      Quotient.mk (scalarPhaseSetoid (H := H)) U⁻¹ := rfl

@[simp] theorem projectiveOne_eq_mk :
    (1 : ProjectiveUnitary (H := H)) =
      Quotient.mk (scalarPhaseSetoid (H := H)) (1 : H ≃ₗᵢ[ℂ] H) := rfl

@[simp] theorem projectiveMul_mk (U V : H ≃ₗᵢ[ℂ] H) :
    (Quotient.mk (scalarPhaseSetoid (H := H)) U : ProjectiveUnitary (H := H)) *
        Quotient.mk (scalarPhaseSetoid (H := H)) V =
      Quotient.mk (scalarPhaseSetoid (H := H)) (U * V) := rfl

/-- The conjugation isometry on a Hilbert--Schmidt ideal is independent of the representative
of a scalar-phase class, so it descends to a linear isometric equivalence on the quotient. -/
def projectiveConjugationIsometryEquiv (hs : HilbertSchmidtIdeal H)
    (q : ProjectiveUnitary (H := H)) : hs.Space ≃ₗᵢ[ℂ] hs.Space :=
  Quotient.lift (fun U : H ≃ₗᵢ[ℂ] H => conjugation_isometryEquiv hs U) (by
    intro U V h
    rcases h with ⟨c, hc, hUV⟩
    have hV : V = phaseMultiply c hc U := by
      ext x
      exact hUV x
    rw [hV]
    ext x
    exact (conjugationLinear_phaseMultiply hs c hc U x).symm) q

@[simp] theorem projectiveConjugationIsometryEquiv_mk (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) :
    projectiveConjugationIsometryEquiv hs
      (Quotient.mk (scalarPhaseSetoid (H := H)) U) = conjugation_isometryEquiv hs U := rfl

theorem projectiveConjugationIsometryEquiv_norm_map (hs : HilbertSchmidtIdeal H)
    (q : ProjectiveUnitary (H := H)) (x : hs.Space) :
    ‖projectiveConjugationIsometryEquiv hs q x‖ = ‖x‖ :=
  (projectiveConjugationIsometryEquiv hs q).norm_map x

/-- The quotient action fixes the S₂ vector under the identity class. -/
theorem projectiveConjugationIsometryEquiv_one_apply (hs : HilbertSchmidtIdeal H)
    (x : hs.Space) :
    projectiveConjugationIsometryEquiv hs (1 : ProjectiveUnitary (H := H)) x = x := by
  change conjugation_isometryEquiv hs (1 : H ≃ₗᵢ[ℂ] H) x = x
  apply hs.injective
  ext z
  simp [conjugation_isometryEquiv, conjugationLinearEquiv, conjugationLinear_apply,
    hs.leftMultiply_operator, hs.rightMultiply_operator, ContinuousLinearMap.comp_apply,
    unitaryOperator]
  rw [show (1 : H ≃L[ℂ] H).symm = 1 by ext y; rfl]
  rfl

/-- The descended isometries compose according to multiplication of phase classes. -/
theorem projectiveConjugationIsometryEquiv_mul_apply (hs : HilbertSchmidtIdeal H)
    (q r : ProjectiveUnitary (H := H)) (x : hs.Space) :
    projectiveConjugationIsometryEquiv hs (q * r) x =
      projectiveConjugationIsometryEquiv hs q
        (projectiveConjugationIsometryEquiv hs r x) := by
  refine Quotient.inductionOn₂ q r ?_
  intro U V
  change conjugationLinear hs (U * V) x =
    conjugationLinear hs U (conjugationLinear hs V x)
  rw [LinearIsometryEquiv.mul_def, conjugationLinear_trans hs V U]
  rfl

/-- The projective-unitary quotient acts on every supplied Hilbert--Schmidt space by the
phase-independent conjugation isometries. This is only an algebraic action; no quotient topology,
Borel structure, measurable cocycle over `X`, or induced L² representation is asserted. -/
instance projectiveUnitaryMulAction (hs : HilbertSchmidtIdeal H) :
    MulAction (ProjectiveUnitary (H := H)) hs.Space where
  smul q x := projectiveConjugationIsometryEquiv hs q x
  one_smul := projectiveConjugationIsometryEquiv_one_apply hs
  mul_smul := projectiveConjugationIsometryEquiv_mul_apply hs

/-- Canonical Schatten-2 specialization of the quotient action's fiber isometry. It inherits the
separately named Palmer 9.1.32 foundation through `hsData`. -/
def schatten2_projectiveConjugationIsometryEquiv
    (q : ProjectiveUnitary (H := H)) : Schatten2 H ≃ₗᵢ[ℂ] Schatten2 H :=
  projectiveConjugationIsometryEquiv (hsData H) q

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotientGroup

end
