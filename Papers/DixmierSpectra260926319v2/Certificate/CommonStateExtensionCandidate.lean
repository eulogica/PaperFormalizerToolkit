module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.CommonStateGNSCandidate

@[expose] public section

universe u

namespace Papers.DixmierSpectra260926319v2.Certificate.CommonStateExtensionCandidate

open Toolkit.Foundations.Operator.Schatten
open Toolkit.Tricks.Analysis.Normed
open Papers.DixmierSpectra260926319v2.Helpers.CommonStateCyclic
open Papers.DixmierSpectra260926319v2.Helpers.NormalStates
open Papers.DixmierSpectra260926319v2.Certificate.CommonStateGNSCandidate

/-- The orthogonal complement of a closed invariant subspace is invariant under a
*-representation, since the subspace is invariant under the adjoint action as well. -/
theorem cyclicOrthogonalComplement_invariant
    {B : Type u} [NonUnitalCStarAlgebra B]
    (σ : HilbertRepresentation B) (v : σ.H) (b : B) (x : σ.H)
    (hx : x ∈ (cyclicClosedSubspace σ v).toSubmoduleᗮ) :
    σ.hom b x ∈ (cyclicClosedSubspace σ v).toSubmoduleᗮ := by
  let M : Submodule ℂ σ.H := (cyclicClosedSubspace σ v).toSubmodule
  letI : CompleteSpace M := by
    dsimp [M]
    apply IsComplete.completeSpace_coe
    simpa using (cyclicClosedSubspace σ v).isClosed'.isComplete
  apply (M.mem_orthogonal' _).2
  intro y hy
  rw [← ContinuousLinearMap.adjoint_inner_right]
  have hadj : (σ.hom b).adjoint = σ.hom (star b) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, map_star]
  rw [hadj]
  exact (M.mem_orthogonal' x).1 hx _
    (cyclicClosedSubspace_invariant σ v (star b) y hy)

/-- Orthogonal projection onto the cyclic subspace intertwines the ambient action with its
restriction to that subspace. This is proved locally from the orthogonal decomposition. -/
theorem cyclicProjectionOnto_intertwines
    {B : Type u} [NonUnitalCStarAlgebra B]
    (σ : HilbertRepresentation B) (v : σ.H) (b : B) (x : σ.H) :
    (cyclicClosedSubspace σ v).toSubmodule.orthogonalProjectionOnto (σ.hom b x) =
      (cyclicRepresentation σ v).hom b
        ((cyclicClosedSubspace σ v).toSubmodule.orthogonalProjectionOnto x) := by
  let M : Submodule ℂ σ.H := (cyclicClosedSubspace σ v).toSubmodule
  letI : CompleteSpace M := by
    dsimp [M]
    apply IsComplete.completeSpace_coe
    simpa using (cyclicClosedSubspace σ v).isClosed'.isComplete
  apply Subtype.ext
  change M.starProjection (σ.hom b x) = σ.hom b (M.starProjection x)
  apply M.eq_starProjection_of_mem_orthogonal
  · exact cyclicClosedSubspace_invariant σ v b _ (M.starProjection_apply_mem x)
  · simpa only [map_sub] using
      cyclicOrthogonalComplement_invariant σ v b (x - M.starProjection x)
        (M.sub_starProjection_mem_orthogonal x)

/-- Extend an intertwining unitary on cyclic subspaces by zero on the orthogonal complement. -/
noncomputable def zeroExtendCyclicMap
    {B : Type u} [NonUnitalCStarAlgebra B]
    (σ : HilbertRepresentation B) (τ : HilbertRepresentation B)
    (v : σ.H) (w : τ.H)
    (U : (cyclicRepresentation σ v).H ≃ₗᵢ[ℂ] (cyclicRepresentation τ w).H) :
    σ.H →L[ℂ] τ.H := by
  let Mπ : Submodule ℂ σ.H := (cyclicClosedSubspace σ v).toSubmodule
  let Mρ : Submodule ℂ τ.H := (cyclicClosedSubspace τ w).toSubmodule
  letI : CompleteSpace Mπ := by
    dsimp [Mπ]
    apply IsComplete.completeSpace_coe
    simpa using (cyclicClosedSubspace σ v).isClosed'.isComplete
  letI : CompleteSpace Mρ := by
    dsimp [Mρ]
    apply IsComplete.completeSpace_coe
    simpa using (cyclicClosedSubspace τ w).isClosed'.isComplete
  let Pπ : σ.H →L[ℂ] (cyclicRepresentation σ v).H :=
    by
      change σ.H →L[ℂ] (cyclicClosedSubspace σ v).toSubmodule
      exact (cyclicClosedSubspace σ v).toSubmodule.orthogonalProjectionOnto
  let Uclm : (cyclicRepresentation σ v).H →L[ℂ] (cyclicRepresentation τ w).H :=
    U.toLinearIsometry.toContinuousLinearMap
  let Iρ : (cyclicRepresentation τ w).H →L[ℂ] τ.H := by
    change (cyclicClosedSubspace τ w).toSubmodule →L[ℂ] τ.H
    exact (cyclicClosedSubspace τ w).toSubmodule.subtypeL
  exact Iρ.comp (Uclm.comp Pπ)

theorem zeroExtendCyclicMap_intertwines
    {B : Type u} [NonUnitalCStarAlgebra B]
    (σ : HilbertRepresentation B) (τ : HilbertRepresentation B)
    (v : σ.H) (w : τ.H)
    (U : (cyclicRepresentation σ v).H ≃ₗᵢ[ℂ] (cyclicRepresentation τ w).H)
    (hU : ∀ b y, U ((cyclicRepresentation σ v).hom b y) =
      (cyclicRepresentation τ w).hom b (U y)) :
    ∀ b x, zeroExtendCyclicMap σ τ v w U (σ.hom b x) =
      τ.hom b (zeroExtendCyclicMap σ τ v w U x) := by
  letI : CompleteSpace ((cyclicClosedSubspace σ v).toSubmodule) := by
    apply IsComplete.completeSpace_coe
    simpa using (cyclicClosedSubspace σ v).isClosed'.isComplete
  letI : CompleteSpace ((cyclicClosedSubspace τ w).toSubmodule) := by
    apply IsComplete.completeSpace_coe
    simpa using (cyclicClosedSubspace τ w).isClosed'.isComplete
  intro b x
  change
    (cyclicClosedSubspace τ w).toSubmodule.subtypeL
        (U.toLinearIsometry.toContinuousLinearMap
          ((cyclicClosedSubspace σ v).toSubmodule.orthogonalProjectionOnto
            (σ.hom b x))) =
      τ.hom b ((cyclicClosedSubspace τ w).toSubmodule.subtypeL
        (U.toLinearIsometry.toContinuousLinearMap
          ((cyclicClosedSubspace σ v).toSubmodule.orthogonalProjectionOnto x)))
  simp only [LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry]
  let p : (cyclicRepresentation σ v).H :=
    (cyclicRepresentation_hilbertSpace σ v).symm ▸
      ((cyclicClosedSubspace σ v).toSubmodule.orthogonalProjectionOnto x)
  rw [cyclicProjectionOnto_intertwines σ v b x]
  calc
    _ = (cyclicClosedSubspace τ w).toSubmodule.subtypeL
        (U ((cyclicRepresentation σ v).hom b p)) := by
      rfl
    _ = (cyclicClosedSubspace τ w).toSubmodule.subtypeL
        ((cyclicRepresentation τ w).hom b (U p)) :=
      congrArg (cyclicClosedSubspace τ w).toSubmodule.subtypeL (hU b p)
    _ = _ := by rfl

theorem zeroExtendCyclicMap_root
    {B : Type u} [NonUnitalCStarAlgebra B]
    (σ : HilbertRepresentation B) (τ : HilbertRepresentation B)
    (v : σ.H) (w : τ.H)
    (hv : v ∈ cyclicClosedSubspace σ v) (hw : w ∈ cyclicClosedSubspace τ w)
    (U : (cyclicRepresentation σ v).H ≃ₗᵢ[ℂ] (cyclicRepresentation τ w).H)
    (hU : U (cyclicVector σ v hv) = cyclicVector τ w hw) :
    zeroExtendCyclicMap σ τ v w U v = w := by
  letI : CompleteSpace ((cyclicClosedSubspace σ v).toSubmodule) := by
    apply IsComplete.completeSpace_coe
    simpa using (cyclicClosedSubspace σ v).isClosed'.isComplete
  letI : CompleteSpace ((cyclicClosedSubspace τ w).toSubmodule) := by
    apply IsComplete.completeSpace_coe
    simpa using (cyclicClosedSubspace τ w).isClosed'.isComplete
  have hP :
      (cyclicRepresentation_hilbertSpace σ v).symm ▸
          (cyclicClosedSubspace σ v).toSubmodule.orthogonalProjectionOnto v =
        cyclicVector σ v hv := by
    simpa [cyclicVector, cyclicRepresentation_hilbertSpace] using
      (cyclicClosedSubspace σ v).toSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨v, hv⟩ : (cyclicClosedSubspace σ v).toSubmodule)
  change (cyclicClosedSubspace τ w).toSubmodule.subtypeL
      (U.toLinearIsometry.toContinuousLinearMap
        ((cyclicClosedSubspace σ v).toSubmodule.orthogonalProjectionOnto v)) = w
  simp only [LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry]
  calc
    _ = (cyclicClosedSubspace τ w).toSubmodule.subtypeL
        (U ((cyclicRepresentation_hilbertSpace σ v).symm ▸
          (cyclicClosedSubspace σ v).toSubmodule.orthogonalProjectionOnto v)) := by
      rfl
    _ = (cyclicClosedSubspace τ w).toSubmodule.subtypeL (U (cyclicVector σ v hv)) := by
      rw [hP]
    _ = (cyclicClosedSubspace τ w).toSubmodule.subtypeL (cyclicVector τ w hw) := by
      rw [hU]
    _ = w := by simp [cyclicVector, cyclicRepresentation_hilbertSpace]

/-- A vector-preserving unitary between the cyclic unitized S₂ subrepresentations yields a
nonzero intertwiner between the original irreducible representations, by zero extension and a
rank-one slice. This is downstream of the GNS candidate and does not use D–G 6.29. -/
theorem exists_nonzero_originalIntertwiner_of_cyclicS2Unitary
    {A : Type u} [NonUnitalCStarAlgebra A]
    (π ρ : IrreducibleRepresentation A)
    [SecondCountableTopology π.val.H] [SecondCountableTopology ρ.val.H]
    (rπ : Schatten2 π.val.H) (rρ : Schatten2 ρ.val.H)
    (hrπ : ‖rπ‖ = 1) (hrρ : ‖rρ‖ = 1)
    (U : (leftS2CyclicRepresentation π rπ).H ≃ₗᵢ[ℂ]
      (leftS2CyclicRepresentation ρ rρ).H)
    (hUvec : U (leftS2CyclicVector π rπ) = leftS2CyclicVector ρ rρ)
    (hUInt : ∀ (b : Unitization ℂ A) (x : (leftS2CyclicRepresentation π rπ).H),
      U ((leftS2CyclicRepresentation π rπ).hom b x) =
        (leftS2CyclicRepresentation ρ rρ).hom b (U x)) :
    ∃ T : π.val.H →L[ℂ] ρ.val.H, T ≠ 0 ∧
      ∀ a x, T (π.val.hom a x) = ρ.val.hom a (T x) := by
  let σ := leftS2UnitizedRepresentation π
  let τ := leftS2UnitizedRepresentation ρ
  let hπmem : rπ ∈ cyclicClosedSubspace σ rπ := by
    exact unitizedVector_mem_cyclicClosedSubspace (leftS2HilbertRepresentation π) rπ
  let hρmem : rρ ∈ cyclicClosedSubspace τ rρ := by
    exact unitizedVector_mem_cyclicClosedSubspace (leftS2HilbertRepresentation ρ) rρ
  let V := zeroExtendCyclicMap σ τ rπ rρ U
  have hπvec : cyclicVector σ rπ hπmem = leftS2CyclicVector π rπ := by
    simp [cyclicVector, cyclicRepresentation_hilbertSpace,
      leftS2CyclicVector, σ]
  have hρvec : cyclicVector τ rρ hρmem = leftS2CyclicVector ρ rρ := by
    simp [cyclicVector, cyclicRepresentation_hilbertSpace,
      leftS2CyclicVector, τ]
  have hUvec' : U (cyclicVector σ rπ hπmem) = cyclicVector τ rρ hρmem := by
    calc
      U (cyclicVector σ rπ hπmem) = U (leftS2CyclicVector π rπ) :=
        congrArg U hπvec
      _ = leftS2CyclicVector ρ rρ := hUvec
      _ = cyclicVector τ rρ hρmem := hρvec.symm
  have hVroot : V rπ = rρ := by
    exact zeroExtendCyclicMap_root σ τ rπ rρ hπmem hρmem U hUvec'
  have hrρ_ne : rρ ≠ 0 := by
    intro h
    rw [h] at hrρ
    norm_num at hrρ
  have hVne : V ≠ 0 := by
    intro h
    have h' := congrArg (fun f => f rπ) h
    rw [hVroot] at h'
    exact hrρ_ne h'
  have hV_unitized : ∀ b x, V (σ.hom b x) = τ.hom b (V x) := by
    exact zeroExtendCyclicMap_intertwines σ τ rπ rρ U hUInt
  have hV_action : ∀ a x,
      V ((hsData π.val.H).leftMultiply (π.val.hom a) x) =
        (hsData ρ.val.H).leftMultiply (ρ.val.hom a) (V x) := by
    intro a x
    have h := hV_unitized (a : Unitization ℂ A) x
    change V (((unitizedRepresentation (leftS2HilbertRepresentation π)).hom
      (a : Unitization ℂ A)) x) =
      ((unitizedRepresentation (leftS2HilbertRepresentation ρ)).hom
        (a : Unitization ℂ A)) (V x) at h
    rw [unitizedRepresentation_coe, unitizedRepresentation_coe] at h
    change V (leftMultiplyContinuous (hsData π.val.H) (π.val.hom a) x) =
      leftMultiplyContinuous (hsData ρ.val.H) (ρ.val.hom a) (V x) at h
    simpa only [leftMultiplyContinuous_apply] using h
  obtain ⟨η, ζ, hslice⟩ :=
    exists_nonzero_schatten2_slice V hVne
  let T := hsRankOneSlice (hsData π.val.H) (hsData ρ.val.H) V η ζ
  have hTne : T ≠ 0 := by
    exact hslice
  have hTint : ∀ a x, T (π.val.hom a x) = ρ.val.hom a (T x) := by
    exact hsRankOneSlice_intertwines
      (hsData π.val.H) (hsData ρ.val.H)
      (fun a => π.val.hom a) (fun a => ρ.val.hom a) V hV_action η ζ
  exact ⟨T, hTne, hTint⟩

end Papers.DixmierSpectra260926319v2.Certificate.CommonStateExtensionCandidate

end
