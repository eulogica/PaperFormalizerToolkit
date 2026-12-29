module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSPureVectorState

/-!
# The right inverse to GNS coding up to unitary equivalence

Strong operator density gives a cyclic orbit for each unit vector in an
irreducible code. The uniqueness of the GNS representation applies after lifting
the fixed Hilbert-space models to the universe of the algebra.
-/

@[expose] public section

open InnerProductSpace

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta
open CollapseS2IrredCountableDensityBridge

universe u

variable {A : Type u} [CStarAlgebra A]
variable {H K : Type}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private noncomputable local instance liftCodeInnerProductSpace : InnerProductSpace ℂ (ULift.{u} H) where
  toNormedSpace := inferInstance
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y c := InnerProductSpace.smul_left x.down y.down c

private abbrev liftCodeIsometry (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    E ≃ₗᵢ[ℂ] ULift.{u} E :=
  (LinearIsometryEquiv.ulift ℂ E).symm

private noncomputable abbrev liftCodeRep (π : RepOn A H) : HilbertRepresentation A := by
  let P : A →⋆ₙₐ[ℂ] (ULift.{u} H →L[ℂ] ULift.{u} H) :=
    (liftCodeIsometry H).conjStarAlgEquiv.toNonUnitalStarAlgHom.comp π.toNonUnitalStarAlgHom
  refine { H := ULift.{u} H, hom := P, continuous_hom := ?_ }
  let _ := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
    (F := A →⋆ₙₐ[ℂ] (ULift.{u} H →L[ℂ] ULift.{u} H))
  exact map_continuous P

private theorem liftCodeRep_hom_apply (π : RepOn A H) (b : A) (x : H) :
    (liftCodeRep π).hom b (liftCodeIsometry H x) = liftCodeIsometry H (π b x) := by
  change (liftCodeIsometry H).conjStarAlgEquiv (π b) (liftCodeIsometry H x) = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]

private theorem denseRange_repOn_unitVectorOrbit (π : RepOn A H)
    (hdense : StrongOperatorDenseImage π) (w : H) (hw : ‖w‖ = 1) :
    DenseRange (fun b : A => π b w) := by
  classical
  have hInner : inner ℂ w w = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hw] <;> simp
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨b, hb⟩ := hdense (rankOne ℂ x w) {w} ε hε
  have hAt := hb w (Finset.mem_singleton_self w)
  rw [rankOne_apply, hInner, one_smul] at hAt
  exact ⟨π b w, ⟨b, rfl⟩, by simpa only [dist_comm] using hAt⟩

private theorem liftCodeRep_cyclic (π : RepOn A H)
    (hdense : StrongOperatorDenseImage π) (w : H) (hw : ‖w‖ = 1) :
    Dense (Submodule.span ℂ
      (Set.range fun b : A => (liftCodeRep π).hom b (liftCodeIsometry H w)) :
      Set (liftCodeRep π).H) := by
  apply Dense.mono (Submodule.subset_span)
  let e := liftCodeIsometry.{u} H
  have hOrbit : DenseRange (fun b : A => e (π b w)) :=
    e.surjective.denseRange.comp (denseRange_repOn_unitVectorOrbit π hdense w hw) e.continuous
  have hEq : (fun b : A => (liftCodeRep π).hom b (e w)) = (fun b : A => e (π b w)) :=
    funext (fun b => liftCodeRep_hom_apply π b w)
  change DenseRange (fun b : A => (liftCodeRep π).hom b (e w))
  rw [hEq]
  exact hOrbit

private theorem exists_intertwiner_of_same_unitVectorState [Nontrivial H] [Nontrivial K]
    (π : RepOn A H) (ρ : RepOn A K) (hπ : IsIrreducibleRep π) (hρ : IsIrreducibleRep ρ)
    (w : H) (z : K) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (hState : ∀ b : A, inner ℂ w (π b w) = inner ℂ z (ρ b z)) :
    ∃ U : H ≃ₗᵢ[ℂ] K, ∀ (b : A) (x : H), U (π b x) = ρ b (U x) := by
  have hπDense := (murphy_4_1_12_irreducible_iff_strongOperatorDense π).mp hπ
  have hρDense := (murphy_4_1_12_irreducible_iff_strongOperatorDense ρ).mp hρ
  let eH := liftCodeIsometry.{u} H
  let eK := liftCodeIsometry.{u} K
  have hLiftedState (b : A) :
      inner ℂ (eH w) ((liftCodeRep π).hom b (eH w)) =
        inner ℂ (eK z) ((liftCodeRep ρ).hom b (eK z)) := by
    calc
      _ = inner ℂ (eH w) (eH (π b w)) :=
        congrArg (inner ℂ (eH w)) (liftCodeRep_hom_apply π b w)
      _ = inner ℂ w (π b w) := eH.inner_map_map w (π b w)
      _ = inner ℂ z (ρ b z) := hState b
      _ = inner ℂ (eK z) (eK (ρ b z)) := (eK.inner_map_map z (ρ b z)).symm
      _ = _ := congrArg (inner ℂ (eK z)) (liftCodeRep_hom_apply ρ b z).symm
  obtain ⟨U, _, hU⟩ := derezinskiGerard_theorem_6_36_gns_uniqueness
    (liftCodeRep π) (liftCodeRep ρ) (eH w) (eK z)
    ((eH.norm_map w).trans hw) ((eK.norm_map z).trans hz)
    (liftCodeRep_cyclic π hπDense w hw) (liftCodeRep_cyclic ρ hρDense z hz) hLiftedState
  refine ⟨(eH.trans U).trans eK.symm, ?_⟩
  intro b x
  let y : ULift.{u} K := U (eH x)
  let x' : K := eK.symm y
  have hy : eK x' = y := eK.apply_symm_apply y
  change eK.symm (U (eH (π b x))) = ρ b x'
  apply eK.injective
  calc
    eK (eK.symm (U (eH (π b x)))) = U (eH (π b x)) := eK.apply_symm_apply _
    _ = U ((liftCodeRep π).hom b (eH x)) :=
      congrArg (fun v : (liftCodeRep π).H => U v) (liftCodeRep_hom_apply π b x).symm
    _ = (liftCodeRep ρ).hom b y := hU b (eH x)
    _ = (liftCodeRep ρ).hom b (eK x') :=
      congrArg (fun v : (liftCodeRep ρ).H => (liftCodeRep ρ).hom b v) hy.symm
    _ = eK (ρ b x') := liftCodeRep_hom_apply ρ b x'

/-- Unitary equivalence of representations in the countable sum of fixed Hilbert spaces. -/
def GNSCodeUnitaryEquivalent (π ρ : GNSIrreducibleCodeSum A) : Prop :=
  ∃ U : GNSModel (GNSPositiveDimensionIndex π.1) ≃ₗᵢ[ℂ]
      GNSModel (GNSPositiveDimensionIndex ρ.1),
    ∀ (b : A) (x : GNSModel (GNSPositiveDimensionIndex π.1)),
      U (π.2.val b x) = ρ.2.val b (U x)

/-- Coding the first-vector pure state returns a unitarily equivalent representation. -/
theorem pureStateGNSCodeMap_rightInverse_mod_unitary (a : ℕ → A) (ha : DenseRange a)
    (hUnit : a 0 = 1) (ρ : GNSIrreducibleCodeSum A) :
    GNSCodeUnitaryEquivalent (pureStateGNSCodeMap a ha (gnsCodeFirstVectorPureState ρ)) ρ := by
  let π := pureStateGNSCodeMap a ha (gnsCodeFirstVectorPureState ρ)
  letI := gnsPositiveDimensionModel_nontrivial π.1
  letI := gnsPositiveDimensionModel_nontrivial ρ.1
  apply exists_intertwiner_of_same_unitVectorState π.2.val ρ.2.val
    π.2.property ρ.2.property (gnsPositiveDimensionFirstVector π.1)
    (gnsPositiveDimensionFirstVector ρ.1)
    (norm_gnsPositiveDimensionFirstVector π.1) (norm_gnsPositiveDimensionFirstVector ρ.1)
  intro b
  have h := congrArg (fun f : {f : WeakDual ℂ A // IsPureState f} => f.val b)
    (gnsCodeFirstVectorPureState_leftInverse a ha hUnit (gnsCodeFirstVectorPureState ρ))
  change (gnsCodeFirstVectorState π).val b = (gnsCodeFirstVectorState ρ).val b at h
  simpa only [gnsCodeFirstVectorState_apply, gnsCodeFirstVectorValue] using h

end Papers.DixmierSpectra260926319v2.Certificate
