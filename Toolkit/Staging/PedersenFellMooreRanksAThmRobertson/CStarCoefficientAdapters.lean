module

public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarAnalyticClaims
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.VectorQuasiStates

/-! Private same-space representation and coefficient/state adapters. -/

@[expose] public section

universe u

namespace Toolkit.Tricks.Topology

abbrev unitaryActionToPaper {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : ContRepresentation ℂ G E)
    (hU : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (hC : ∀ v, Continuous (fun g ↦ ρ g v)) :
    Papers.PedersenFellMooreRanks.StronglyContinuousUnitaryRepresentation.{u, u} G where
  H := E
  op := ρ
  map_one := map_one ρ
  map_mul := map_mul ρ
  isUnitary := fun g ↦ Unitary.mem_iff.mp
    ((ContRepresentation.isUnitary_iff_mem_unitary ρ).mp
      ((ContRepresentation.isUnitary_iff_norm_map ρ).mpr hU) g)
  stronglyContinuous := hC

end Toolkit.Tricks.Topology

namespace Toolkit.Tricks.Analysis.Normed

def cyclicRepresentationToPaper {A : Type u} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation A) (v : π.H)
    (hcyclic : Dense (Submodule.span ℂ (Set.range (fun a : A ↦ π.hom a v)) : Set π.H)) :
    Papers.PedersenFellMooreRanks.HilbertRepresentation.{u, u} A where
  H := π.H
  ρ := π.hom
  nondegenerate := by
    have hspan : Submodule.span ℂ (Set.range (fun a : A ↦ π.hom a v)) ≤
        ⨆ a : A, LinearMap.range (π.hom a).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact (le_iSup (fun a : A ↦ LinearMap.range (π.hom a).toLinearMap) a) ⟨v, rfl⟩
    apply top_unique
    rw [← Submodule.dense_iff_topologicalClosure_eq_top.mp hcyclic]
    exact Submodule.topologicalClosure_mono hspan

end Toolkit.Tricks.Analysis.Normed

namespace Papers.PedersenFellMooreRanks

open MeasureTheory

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

noncomputable abbrev integratedToolkitRepresentation
    (π : StronglyContinuousUnitaryRepresentation.{u, u} G) :
    Toolkit.Tricks.Analysis.Normed.HilbertRepresentation (FullGroupCStarAlgebra G) where
  H := π.H
  normedAddCommGroup := π.instNormedAddCommGroup
  innerProductSpace := π.instInnerProductSpace
  completeSpace := π.instCompleteSpace
  hom := integratedForm G π
  continuous_hom := by
    let := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
      (F := FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H))
    exact map_continuous _

theorem exists_integrated_vectorQuasiState
    (π : StronglyContinuousUnitaryRepresentation.{u, u} G) (v : π.H) (hv : ‖v‖ ^ 2 ≤ 1) :
    ∃ F : WeakDual ℂ (FullGroupCStarAlgebra G),
      F ∈ Toolkit.Tricks.Analysis.Normed.quasiStateSpace (FullGroupCStarAlgebra G) ∧
      ∀ a, F a = inner ℂ v (integratedForm G π a v) := by
  obtain ⟨F, hF, hFeval⟩ := (integratedToolkitRepresentation G π).exists_vectorQuasiState
    v 1 zero_lt_one hv
  exact ⟨F, hF, fun a ↦ by
    simpa only [one_smul, integratedToolkitRepresentation] using hFeval a⟩

omit [MeasurableSpace G] [BorelSpace G] in
theorem exists_groupAction_of_cyclicToolkitRepresentation
    (F : WeakDual ℂ (GroupAlgebra G))
    (hF : F ∈ Toolkit.Tricks.Analysis.Normed.quasiStateSpace (GroupAlgebra G)) :
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    ∃ (π : Toolkit.Tricks.Analysis.Normed.HilbertRepresentation (GroupAlgebra G))
      (v : π.H), ‖v‖ ^ 2 = ‖F.toStrongDual‖ ∧
      (∀ a, inner ℂ v (π.hom a v) = F a) ∧
      Dense (Submodule.span ℂ (Set.range (fun a : GroupAlgebra G ↦ π.hom a v)) : Set π.H) ∧
      ∃ (op : G → π.H →L[ℂ] π.H) (mapOne : op 1 = 1)
        (mapMul : ∀ g h, op (g * h) = op g * op h)
        (unitary : ∀ g, star (op g) * op g = 1 ∧ op g * star (op g) = 1)
        (stronglyContinuous : ∀ ξ : π.H, Continuous (fun g ↦ op g ξ)),
        integratedForm G
          { H := π.H, op := op, map_one := mapOne, map_mul := mapMul,
            isUnitary := unitary, stronglyContinuous := stronglyContinuous } = π.hom := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨π, v, hvnorm, hveval, hcyclic⟩ :=
    Toolkit.Tricks.Analysis.Normed.exists_cyclicRepresentation_of_quasiState F hF
  let paperRep := Toolkit.Tricks.Analysis.Normed.cyclicRepresentationToPaper π v hcyclic
  obtain ⟨op, ⟨mapOne, mapMul, unitary, stronglyContinuous, hintegrated⟩, _⟩ :=
    (blackadarFullGroupCStarAnalytic_source G).2.1 paperRep
  exact ⟨π, v, hvnorm, hveval, hcyclic, op, mapOne, mapMul, unitary,
    stronglyContinuous, hintegrated⟩


end Papers.PedersenFellMooreRanks
