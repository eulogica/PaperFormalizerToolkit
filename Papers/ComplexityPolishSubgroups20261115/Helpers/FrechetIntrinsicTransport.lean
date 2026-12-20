module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetPolishSubgroups
public import Papers.ComplexityPolishSubgroups20261115.Foundations.IntersectionTopology
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRangeHomeomorph
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiTopology

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PolishSubgroup

open Set Topology TopologicalSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)]

/-- A topology induced by a real linear map into a locally convex vector
space has the same continuous operations on the intrinsic Polish carrier.
The attached group uniformity is complete independently. -/
theorem intrinsicReal_frechet_of_isInducing (H : PolishSubgroup (Multiplicative X))
    (h : RealScalarStable H.subgroup) {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    let M := realSubmoduleOfStable H.subgroup h
    let : TopologicalSpace M := H.intrinsicRealTopology h
    ∀ f : M →ₗ[ℝ] E, IsInducing f →
      @BanachTree.FrechetSpace M inferInstance inferInstance (H.intrinsicRealUniformity h) := by
  dsimp only
  let M := realSubmoduleOfStable H.subgroup h
  let : UniformSpace M := H.intrinsicRealUniformity h
  let : TopologicalSpace M := H.intrinsicRealTopology h
  let : PolishSpace M := H.intrinsicRealTopology_polish h
  intro f hf
  exact
    { toIsUniformAddGroup := H.intrinsicRealUniformity_group h
      toContinuousSMul := hf.continuousSMul (f := id) continuous_id (fun {c x} ↦ f.map_smul c x)
      toCompleteSpace := H.intrinsicRealUniformity_complete h
      toMetrizableSpace := inferInstance
      toLocallyConvexSpace := hf.locallyConvexSpace }

/-- Countable intersections retain the Fréchet property on the exact initial
topology of their projections. Each projection acts on the original points. -/
theorem intersection_isIntrinsicFrechet (H : ℕ → PolishSubgroup (Multiplicative X))
    (hH : ∀ n, (H n).IsIntrinsicFrechet) : (intersection H).IsIntrinsicFrechet := by
  unfold IsIntrinsicFrechet at hH
  choose hS hF using hH
  let K := intersection H
  have hK : RealScalarStable K.subgroup := by
    intro r x hx
    change Multiplicative.ofAdd x ∈ (intersection H).subgroup at hx
    change Multiplicative.ofAdd (r • x) ∈ (intersection H).subgroup
    simp only [intersection_subgroup, Subgroup.mem_iInf] at hx ⊢
    exact fun n ↦ hS n r x (hx n)
  let M := realSubmoduleOfStable K.subgroup hK
  let L (n : ℕ) := realSubmoduleOfStable (H n).subgroup (hS n)
  let : TopologicalSpace M := K.intrinsicRealTopology hK
  let (n : ℕ) : TopologicalSpace (L n) := (H n).intrinsicRealTopology (hS n)
  let (n : ℕ) : ContinuousSMul ℝ (L n) := (hF n).toContinuousSMul
  let (n : ℕ) : LocallyConvexSpace ℝ (L n) := (hF n).toLocallyConvexSpace
  let f : M →ₗ[ℝ] ((n : ℕ) → L n) :=
    { toFun := fun x n ↦ intersectionProjection H n x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : IsInducing f := by
    constructor
    change K.topology = TopologicalSpace.induced f Pi.topologicalSpace
    rw [induced_to_pi]
    exact intersection_topology H
  exact ⟨hK, K.intrinsicReal_frechet_of_isInducing hK f hf⟩

variable [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- The ambient closure of the original real submodule is Fréchet in the
original topology of the actual zeroth stage. -/
theorem soleckiStageZero_isIntrinsicFrechet (H : PolishSubgroup (Multiplicative X))
    (hH : RealScalarStable H.subgroup) : (soleckiStageZero H).IsIntrinsicFrechet := by
  let K := soleckiStageZero H
  have hK : RealScalarStable K.subgroup := by
    intro a x hx
    let g : Multiplicative X → Multiplicative X := fun y ↦ Multiplicative.ofAdd (a • Multiplicative.toAdd y)
    have hg : Continuous g := show Continuous (fun y : X ↦ a • y) from continuous_const_smul a
    have hmap : MapsTo g (H.subgroup : Set (Multiplicative X)) (H.subgroup : Set (Multiplicative X)) :=
      fun y hy ↦ hH a (Multiplicative.toAdd y) hy
    change Multiplicative.ofAdd x ∈ (K.subgroup : Set (Multiplicative X)) at hx
    change g (Multiplicative.ofAdd x) ∈ (K.subgroup : Set (Multiplicative X))
    rw [show K.subgroup = H.subgroup.topologicalClosure from soleckiStageZero_subgroup H,
      Subgroup.topologicalClosure_coe] at hx ⊢
    exact hmap.closure hg hx
  let M := realSubmoduleOfStable K.subgroup hK
  let : TopologicalSpace M := K.intrinsicRealTopology hK
  let C := H.subgroup.topologicalClosure
  let : PolishSpace C := H.subgroup.isClosed_topologicalClosure.polishSpace
  let : TopologicalSpace K.subgroup := K.topology
  let e : C ≃ₜ K.subgroup := PolishSubgroup.rangeHomeomorph C.subtype continuous_subtype_val Subtype.val_injective
  have hFactor : (fun y : M ↦ (y : X)) = (fun z : C ↦ (z : Multiplicative X)) ∘ e.symm := by
    funext y
    have he := PolishSubgroup.coe_rangeHomeomorph_apply C.subtype continuous_subtype_val
      Subtype.val_injective (e.symm y)
    exact (congrArg (fun z : K.subgroup ↦ (z : Multiplicative X)) (e.apply_symm_apply y)).symm.trans he
  have hInd : IsInducing (M.subtype : M → X) := by
    change IsInducing (fun y : M ↦ (y : X))
    rw [hFactor]
    exact IsInducing.subtypeVal.comp e.symm.isInducing
  exact ⟨hK, K.intrinsicReal_frechet_of_isInducing hK M.subtype hInd⟩

end Papers.ComplexityPolishSubgroups20261115.PolishSubgroup
