module

public import Papers.DixmierSpectra260926319v2.Certificate.ProjectiveCollapse

/-!
PF-031 conditional core for the intertwiner/projective-cocycle passage in arXiv:2609.26319v2,
Theorem 4.1, equations (4.3)--(4.5).

The input `U` is a jointly Borel field of actual unitaries and `hPhaseDefect` is the scalar-phase
composition conclusion. This file proves that these inputs descend to a Borel projective-unitary
cocycle and give a Borel conjugation cocycle on any supplied second-countable Hilbert--Schmidt
space. The Lean hypotheses do not encode representation intertwiners: the existence of the Borel
selector of Lemma 2.6, the intertwining equations, the phase-defect implication from
irreducibility/Schur's lemma, and the invariant conull fixed-dimension carrier are all separate
open obligations. The Lusin--Souslin result quoted in Lemma 2.6 is not used here and is therefore
not introduced as an axiom in this module. No L² representation is asserted.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IntertwinerCocycle

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotientGroup
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveBorelProduct
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology
open Toolkit.Foundations.Operator.Schatten

universe u v w

variable {Γ : Type u} {X : Type v} {H : Type w}
  [Group Γ] [MeasurableSpace Γ] [MeasurableSpace X] [MulAction Γ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H]

local instance strongTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

/-- A jointly measurable field of actual unitaries. Such a field is the output desired from
Lemma 2.6 after restriction to one dimension stratum, but its existence and intertwining property
are not asserted here. -/
def projectiveField (U : Γ × X → H ≃ₗᵢ[ℂ] H) : Γ × X → ProjectiveUnitary (H := H) :=
  fun p => Quotient.mk (scalarPhaseSetoid (H := H)) (U p)

/-- Joint Borelness of the projective class field follows by composing the Borel unitary field
with the continuous quotient map from PF-028. -/
theorem measurable_projectiveField (U : Γ × X → H ≃ₗᵢ[ℂ] H)
    (hU : @Measurable (Γ × X) (H ≃ₗᵢ[ℂ] H)
      (MeasurableSpace.prod ‹MeasurableSpace Γ› ‹MeasurableSpace X›)
      (borel (H ≃ₗᵢ[ℂ] H)) U) :
    @Measurable (Γ × X) (ProjectiveUnitary (H := H))
      (MeasurableSpace.prod ‹MeasurableSpace Γ› ‹MeasurableSpace X›)
      (borel (ProjectiveUnitary (H := H))) (projectiveField U) := by
  letI : MeasurableSpace (H ≃ₗᵢ[ℂ] H) := borel (H ≃ₗᵢ[ℂ] H)
  letI : BorelSpace (H ≃ₗᵢ[ℂ] H) := ⟨rfl⟩
  letI : MeasurableSpace (ProjectiveUnitary (H := H)) :=
    borel (ProjectiveUnitary (H := H))
  letI : BorelSpace (ProjectiveUnitary (H := H)) := ⟨rfl⟩
  exact continuous_quotient_mk'.measurable.comp hU

/-- Conditional projective cocycle identity. The hypothesis is precisely the scalar-phase
composition defect in (4.4), oriented as `U(g,hx) U(h,x) = c U(gh,x)`; it is not proved from
irreducibility in this module. -/
theorem projectiveField_cocycle (U : Γ × X → H ≃ₗᵢ[ℂ] H)
    (hPhaseDefect : ∀ g h x,
      scalarPhaseRel (U (g * h, x)) (U (g, h • x) * U (h, x)))
    (g h : Γ) (x : X) :
    projectiveField U (g, h • x) * projectiveField U (h, x) =
      projectiveField U (g * h, x) := by
  change (Quotient.mk (scalarPhaseSetoid (H := H)) (U (g, h • x)) :
      ProjectiveUnitary (H := H)) *
      Quotient.mk (scalarPhaseSetoid (H := H)) (U (h, x)) =
    Quotient.mk (scalarPhaseSetoid (H := H)) (U (g * h, x))
  rw [projectiveMul_mk]
  exact Quotient.sound (scalarPhaseRel_symm (hPhaseDefect g h x))

/-- The descended conjugations satisfy the S₂-valued cocycle identity whenever the unitary field
has the scalar defect from (4.4). This proves the formal quotient consequence of equation (4.5)
on vectors; the actual intertwiner and defect hypotheses remain separate. -/
theorem projectiveConjugation_cocycle_apply (hs : HilbertSchmidtIdeal H)
    (U : Γ × X → H ≃ₗᵢ[ℂ] H)
    (hPhaseDefect : ∀ g h x,
      scalarPhaseRel (U (g * h, x)) (U (g, h • x) * U (h, x)))
    (g h : Γ) (x : X) (T : hs.Space) :
    projectiveConjugationIsometryEquiv hs (projectiveField U (g, h • x))
        (projectiveConjugationIsometryEquiv hs (projectiveField U (h, x)) T) =
      projectiveConjugationIsometryEquiv hs (projectiveField U (g * h, x)) T := by
  have hcoc := projectiveField_cocycle U hPhaseDefect g h x
  calc
    projectiveConjugationIsometryEquiv hs (projectiveField U (g, h • x))
        (projectiveConjugationIsometryEquiv hs (projectiveField U (h, x)) T) =
      projectiveConjugationIsometryEquiv hs
        (projectiveField U (g, h • x) * projectiveField U (h, x)) T := by
          symm
          exact projectiveConjugationIsometryEquiv_mul_apply hs
            (projectiveField U (g, h • x)) (projectiveField U (h, x)) T
    _ = projectiveConjugationIsometryEquiv hs (projectiveField U (g * h, x)) T := by
      rw [hcoc]

/-- For each group element, a Borel S₂ field is sent to a Borel field by conjugation with the
projective class of the supplied Borel unitary field. This uses the PF-029/030 product-Borel
bridge; it does not construct a representation intertwiner, `U`, or its scalar defect. -/
theorem measurable_projectiveConjugationField (hs : HilbertSchmidtIdeal H)
    [SecondCountableTopology hs.Space]
    (U : Γ × X → H ≃ₗᵢ[ℂ] H)
    (hU : @Measurable (Γ × X) (H ≃ₗᵢ[ℂ] H)
      (MeasurableSpace.prod ‹MeasurableSpace Γ› ‹MeasurableSpace X›)
      (borel (H ≃ₗᵢ[ℂ] H)) U)
    (v : X → hs.Space)
    (hv : @Measurable X hs.Space ‹MeasurableSpace X› (borel hs.Space) v)
    (g : Γ) :
    @Measurable X hs.Space ‹MeasurableSpace X› (borel hs.Space)
      (fun x => projectiveConjugationIsometryEquiv hs
        (projectiveField U (g, x)) (v x)) := by
  letI : MeasurableSpace (H ≃ₗᵢ[ℂ] H) := borel (H ≃ₗᵢ[ℂ] H)
  letI : BorelSpace (H ≃ₗᵢ[ℂ] H) := ⟨rfl⟩
  letI : MeasurableSpace (ProjectiveUnitary (H := H)) :=
    borel (ProjectiveUnitary (H := H))
  letI : BorelSpace (ProjectiveUnitary (H := H)) := ⟨rfl⟩
  have hsection : @Measurable X (H ≃ₗᵢ[ℂ] H) ‹MeasurableSpace X›
      (borel (H ≃ₗᵢ[ℂ] H)) (fun x => U (g, x)) := by
    exact hU.comp (measurable_const.prodMk measurable_id)
  have hq : @Measurable X (ProjectiveUnitary (H := H)) ‹MeasurableSpace X›
      (borel (ProjectiveUnitary (H := H))) (fun x => projectiveField U (g, x)) := by
    exact continuous_quotient_mk'.measurable.comp hsection
  exact measurable_projectiveConjugation_of_separatelyMeasurable hs
    (fun x => projectiveField U (g, x)) v hq hv

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IntertwinerCocycle

end
