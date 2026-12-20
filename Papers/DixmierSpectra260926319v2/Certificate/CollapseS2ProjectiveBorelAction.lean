module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotientGroup
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelAction

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotientGroup
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveAction
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology
open Toolkit.Foundations.Operator.Schatten
open Topology

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

local instance strongTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

/-- Multiplication of a unitary by a fixed unit-modulus scalar is continuous for the strong
operator topology, which here is the topology induced by pointwise convergence of its associated
continuous linear map. -/
theorem continuous_phaseMultiply (c : ℂ) (hc : ‖c‖ = 1) :
    Continuous (phaseMultiply c hc : (H ≃ₗᵢ[ℂ] H) → (H ≃ₗᵢ[ℂ] H)) := by
  apply continuous_induced_rng.2
  apply PointwiseConvergenceCLM.continuous_of_continuous_eval
  intro x
  have hEval : Continuous (fun U : H ≃ₗᵢ[ℂ] H => c • U x) :=
    continuous_const.smul (strongUnitary_eval_continuous x)
  convert hEval using 1
  funext U
  change unitaryOperator (phaseMultiply c hc U) x = c • U x
  rw [unitaryOperator_phaseMultiply_apply]
  congr 1

/-- Every scalar-phase map is a homeomorphism of the strong-topology unitary space. Its inverse
is multiplication by the conjugate phase, represented by `c⁻¹`. -/
def phaseMultiplyHomeomorph (c : ℂ) (hc : ‖c‖ = 1) :
    Homeomorph (H ≃ₗᵢ[ℂ] H) (H ≃ₗᵢ[ℂ] H) where
  toEquiv :=
    { toFun := phaseMultiply c hc
      invFun := phaseMultiply c⁻¹ (by simp [norm_inv, hc])
      left_inv := by
        have hc0 : c ≠ 0 := by
          intro hzero
          rw [hzero, norm_zero] at hc
          norm_num at hc
        intro U
        ext x
        change c⁻¹ • (c • U x) = U x
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      right_inv := by
        have hc0 : c ≠ 0 := by
          intro hzero
          rw [hzero, norm_zero] at hc
          norm_num at hc
        intro U
        ext x
        change c • (c⁻¹ • U x) = U x
        rw [smul_smul, mul_inv_cancel₀ hc0, one_smul] }
  continuous_toFun := continuous_phaseMultiply c hc
  continuous_invFun := continuous_phaseMultiply c⁻¹ (by simp [norm_inv, hc])

/-- The quotient map from strongly topologized unitaries to scalar-phase classes is open. The
preimage of the image of an open set is its saturation, a union of images under the phase
homeomorphisms. -/
theorem isOpenMap_projectiveQuotientMk :
    IsOpenMap (Quotient.mk (scalarPhaseSetoid (H := H)) :
      (H ≃ₗᵢ[ℂ] H) → ProjectiveUnitary (H := H)) := by
  intro s hs
  have hpre :
      (Quotient.mk (scalarPhaseSetoid (H := H))) ⁻¹'
          ((Quotient.mk (scalarPhaseSetoid (H := H))) '' s) =
        ⋃ c : {c : ℂ // ‖c‖ = 1}, phaseMultiply c.1 c.2 '' s := by
    ext V
    constructor
    · rintro ⟨U, hUs, hq⟩
      have hUV : scalarPhaseRel U V := Quotient.exact hq
      rcases hUV with ⟨c, hc, hUV⟩
      have hV : V = phaseMultiply c hc U := by
        ext x
        exact hUV x
      refine Set.mem_iUnion.2 ⟨⟨c, hc⟩, ?_⟩
      exact ⟨U, hUs, hV.symm⟩
    · intro hV
      rcases Set.mem_iUnion.1 hV with ⟨c, hV⟩
      rcases hV with ⟨U, hUs, hEq⟩
      refine ⟨U, hUs, ?_⟩
      rw [← hEq]
      apply Quotient.sound
      exact ⟨c.1, c.2, by intro x; rfl⟩
  have hquot : Topology.IsQuotientMap (Quotient.mk (scalarPhaseSetoid (H := H)) :
      (H ≃ₗᵢ[ℂ] H) → ProjectiveUnitary (H := H)) := isQuotientMap_quotient_mk'
  have hsatOpen : IsOpen
      ((Quotient.mk (scalarPhaseSetoid (H := H))) ⁻¹'
        ((Quotient.mk (scalarPhaseSetoid (H := H))) '' s)) := by
    rw [hpre]
    exact isOpen_iUnion fun c => (phaseMultiplyHomeomorph c.1 c.2).isOpenMap s hs
  exact hquot.isCoinducing.isOpen_preimage.mp hsatOpen

/-- With the quotient topology induced by the strong topology, the scalar-phase projection is an
open quotient map. -/
theorem isOpenQuotientMap_projectiveQuotientMk :
    IsOpenQuotientMap (Quotient.mk (scalarPhaseSetoid (H := H)) :
      (H ≃ₗᵢ[ℂ] H) → ProjectiveUnitary (H := H)) := by
  exact ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_projectiveQuotientMk⟩

/-- The product of the projective quotient map with the identity on the Hilbert--Schmidt space is
an open quotient map. Its target has the product topology of the quotient strong topology and the
S₂ norm topology. -/
theorem isOpenQuotientMap_projectiveProduct (hs : HilbertSchmidtIdeal H) :
    IsOpenQuotientMap
      (Prod.map (Quotient.mk (scalarPhaseSetoid (H := H))) (id : hs.Space → hs.Space) :
        (H ≃ₗᵢ[ℂ] H) × hs.Space → ProjectiveUnitary (H := H) × hs.Space) :=
  IsOpenQuotientMap.prodMap isOpenQuotientMap_projectiveQuotientMk IsOpenQuotientMap.id

/-- Conjugation descends continuously to the algebraic phase quotient with its quotient strong
topology. Continuity uses the product topology of that quotient topology and the S₂ norm topology.
This result alone does not assert any Borel identification with a separate product sigma-algebra,
measurability of the paper's cocycle over `X`, or continuity/measurability of the induced `L²`
representation. -/
theorem continuous_projectiveConjugation_hs (hs : HilbertSchmidtIdeal H) :
    Continuous (fun p : ProjectiveUnitary (H := H) × hs.Space =>
      projectiveConjugationIsometryEquiv hs p.1 p.2) := by
  apply (isOpenQuotientMap_projectiveProduct hs).isQuotientMap.continuous_iff.mpr
  convert continuous_joint_conjugation_hs hs using 1
  funext p
  change projectiveConjugationIsometryEquiv hs
      (Quotient.mk (scalarPhaseSetoid (H := H)) p.1) p.2 =
    conjugationLinear hs p.1 p.2
  rw [projectiveConjugationIsometryEquiv_mk]
  rfl

/-- Measurability of the descended conjugation action on the Borel space of the product topology
(quotient strong topology on projective unitaries times the S₂ norm topology). No identification
with the product of the separate Borel sigma-algebras is used. This is not the paper's cocycle over
`X` and does not construct its induced `L²` representation. -/
theorem measurable_projectiveConjugation_hs (hs : HilbertSchmidtIdeal H) :
    @Measurable (ProjectiveUnitary (H := H) × hs.Space) hs.Space
      (borel (ProjectiveUnitary (H := H) × hs.Space)) (borel hs.Space)
      (fun p : ProjectiveUnitary (H := H) × hs.Space =>
        projectiveConjugationIsometryEquiv hs p.1 p.2) :=
  (continuous_projectiveConjugation_hs hs).borel_measurable

/-- Canonical Schatten-2 specialization of the projective conjugation measurability theorem. The
source sigma-algebra is Borel for the product topology, not an asserted separate product sigma. -/
theorem measurable_projectiveConjugation_schatten2 :
    @Measurable (ProjectiveUnitary (H := H) × Schatten2 H) (Schatten2 H)
      (borel (ProjectiveUnitary (H := H) × Schatten2 H)) (borel (Schatten2 H))
      (fun p : ProjectiveUnitary (H := H) × Schatten2 H =>
        schatten2_projectiveConjugationIsometryEquiv p.1 p.2) :=
  measurable_projectiveConjugation_hs (hsData H)

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelAction

end
