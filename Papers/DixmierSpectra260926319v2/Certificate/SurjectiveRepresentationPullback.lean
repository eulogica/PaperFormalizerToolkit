module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta

/-!
# Pullback along a surjective C*-homomorphism

For the upper comparison, the representation image of a pullback is unchanged.
Its range in the representation space is the closed set annihilating the kernel
of the quotient map. Factoring through the quotient is continuous on this range.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.SurjectiveRepresentationPullback

open scoped CStarAlgebra
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta

variable {A D H : Type*} [CStarAlgebra A] [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compose a fixed-carrier representation with the algebra map. -/
def pullback (q : A →⋆ₐ[ℂ] D) (π : RepOn D H) : RepOn A H :=
  π.comp q

/-- A representation annihilates the kernel of the algebra map. -/
def AnnihilatesKernel (q : A →⋆ₐ[ℂ] D) (ρ : RepOn A H) : Prop :=
  ∀ a : A, q a = 0 → ρ a = 0

private theorem eq_apply_of_eq
    {q : A →⋆ₐ[ℂ] D} {ρ : RepOn A H} (hρ : AnnihilatesKernel q ρ)
    {a b : A} (h : q a = q b) : ρ a = ρ b := by
  have hz : ρ (a - b) = 0 := hρ (a - b) (by rw [map_sub, h, sub_self])
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

/-- An annihilating representation factors through a supplied surjection. -/
@[no_expose] def factor (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q) (ρ : RepOn A H)
    (hρ : AnnihilatesKernel q ρ) : RepOn D H := by
  let pre := Function.surjInv hq
  have hp (d : D) : q (pre d) = d := Function.surjInv_eq hq d
  refine
    { toFun := fun d => ρ (pre d)
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_
      commutes' := ?_
      map_star' := ?_ }
  · exact (eq_apply_of_eq hρ ((hp 1).trans (map_one q).symm)).trans (map_one ρ)
  · intro a b
    have h : q (pre a * pre b) = a * b := by simp only [map_mul, hp]
    exact (eq_apply_of_eq hρ ((hp (a * b)).trans h.symm)).trans (map_mul ρ _ _)
  · exact (eq_apply_of_eq hρ ((hp 0).trans (map_zero q).symm)).trans (map_zero ρ)
  · intro a b
    have h : q (pre a + pre b) = a + b := by simp only [map_add, hp]
    exact (eq_apply_of_eq hρ ((hp (a + b)).trans h.symm)).trans (map_add ρ _ _)
  · intro z
    exact (eq_apply_of_eq hρ ((hp (algebraMap ℂ D z)).trans (q.commutes z).symm)).trans
      (ρ.commutes z)
  · intro a
    have h : q (star (pre a)) = star a := by simp only [map_star, hp]
    exact (eq_apply_of_eq hρ ((hp (star a)).trans h.symm)).trans (map_star ρ _)

theorem pullback_factor (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q) (ρ : RepOn A H)
    (hρ : AnnihilatesKernel q ρ) :
    pullback q (factor q hq ρ hρ) = ρ := by
  apply StarAlgHom.ext
  intro a
  change ρ (Function.surjInv hq (q a)) = ρ a
  exact eq_apply_of_eq hρ (Function.surjInv_eq hq (q a))

theorem pullback_injective (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q) :
    Function.Injective (pullback (H := H) q) := by
  intro π σ h
  apply StarAlgHom.ext
  intro d
  obtain ⟨a, rfl⟩ := hq d
  exact DFunLike.congr_fun h a

theorem range_pullback (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q) :
    Set.range (pullback (H := H) q) = {ρ | AnnihilatesKernel q ρ} := by
  ext ρ
  constructor
  · rintro ⟨π, rfl⟩ a ha
    change π (q a) = 0
    rw [ha, map_zero]
  · intro hρ
    exact ⟨factor q hq ρ hρ, pullback_factor q hq ρ hρ⟩

/-- The same closed subspaces are invariant before and after pullback. -/
theorem isIrreducibleRep_pullback_iff [Nontrivial H]
    (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q) (π : RepOn D H) :
    IsIrreducibleRep (pullback q π) ↔ IsIrreducibleRep π := by
  constructor
  · intro h K hclosed hInv
    exact h K hclosed (fun a x hx => hInv (q a) x hx)
  · intro h K hclosed hInv
    apply h K hclosed
    intro d x hx
    obtain ⟨a, rfl⟩ := hq d
    exact hInv a x hx

local instance : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
local instance : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H

private theorem isClosed_annihilatesKernel (q : A →⋆ₐ[ℂ] D) :
    IsClosed {ρ : RepOn A H | AnnihilatesKernel q ρ} := by
  have hset : {ρ : RepOn A H | AnnihilatesKernel q ρ} =
      ⋂ a : {a : A // q a = 0}, ⋂ x : H, {ρ | ρ a.val x = 0} := by
    ext ρ
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h a x
      simp only [h a a.property, ContinuousLinearMap.zero_apply]
    · intro h a ha
      apply ContinuousLinearMap.ext
      intro x
      exact h ⟨a, ha⟩ x
  rw [hset]
  exact isClosed_iInter fun a => isClosed_iInter fun x =>
    isClosed_eq (continuous_pointwiseSOTEval A H a.val x) continuous_const

/-- Pullback is a closed embedding of fixed-carrier representation spaces for
the pointwise strong-operator topology. -/
theorem isClosedEmbedding_pullback (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q) :
    Topology.IsClosedEmbedding (pullback (H := H) q) := by
  let f := pullback (H := H) q
  have hf : Continuous f := by
    apply continuous_induced_rng.mpr
    change Continuous (fun π : RepOn D H => fun a : A => fun x : H => π (q a) x)
    exact continuous_pi fun a => continuous_pi fun x =>
      continuous_pointwiseSOTEval D H (q a) x
  have hReverse : TopologicalSpace.induced f (pointwiseSOTTopology A H) ≤
      pointwiseSOTTopology D H := by
    let t := TopologicalSpace.induced f (pointwiseSOTTopology A H)
    have hf' : @Continuous _ _ t (pointwiseSOTTopology A H) f :=
      continuous_induced_dom
    change t ≤ TopologicalSpace.induced (pointwiseSOTEval D H) inferInstance
    apply continuous_iff_le_induced.mp
    change @Continuous _ _ t _ (fun π : RepOn D H => fun d : D => fun x : H => π d x)
    apply continuous_pi
    intro d
    apply continuous_pi
    intro x
    obtain ⟨a, rfl⟩ := hq d
    exact (continuous_pointwiseSOTEval A H a x).comp hf'
  refine ⟨⟨⟨le_antisymm (continuous_iff_le_induced.mp hf) hReverse⟩,
    pullback_injective q hq⟩, ?_⟩
  rw [range_pullback q hq]
  exact isClosed_annihilatesKernel q

local instance : MeasurableSpace (RepOn A H) := borel (RepOn A H)
local instance : MeasurableSpace (RepOn D H) := borel (RepOn D H)
local instance : BorelSpace (RepOn A H) := ⟨rfl⟩
local instance : BorelSpace (RepOn D H) := ⟨rfl⟩

/-- Pullback and the inverse on its range are Borel. -/
theorem measurableEmbedding_pullback (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q) :
    MeasurableEmbedding (pullback (H := H) q) :=
  (isClosedEmbedding_pullback q hq).measurableEmbedding

end Papers.DixmierSpectra260926319v2.Certificate.SurjectiveRepresentationPullback

end
