module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetPolishSubgroups
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiTopology

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace

private theorem firstCarrier_mapsTo {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] (H : PolishSubgroup G)
    (f : G →* G) (fH : H.subgroup →* H.subgroup) (hf : Continuous f)
    (hfH : @Continuous H.subgroup H.subgroup H.topology H.topology fH)
    (hComm : ∀ x : H.subgroup, (fH x : G) = f x) :
    MapsTo f (Solecki.firstCarrier H) (Solecki.firstCarrier H) := by
  let : TopologicalSpace H.subgroup := H.topology
  intro x hx V hV hOne
  let W := fH ⁻¹' V
  have hOpen : IsOpen W := hV.preimage hfH
  have hOneW : (1 : H.subgroup) ∈ W := by simpa [W] using hOne
  obtain ⟨a, b, ha, hb⟩ := hx W hOpen hOneW
  have hSets : MapsTo f ((fun z : H.subgroup ↦ (z : G)) '' W)
      ((fun z : H.subgroup ↦ (z : G)) '' V) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨fH z, hz, hComm z⟩
  have hClosure : MapsTo f (Solecki.ambientClosure H W) (Solecki.ambientClosure H V) :=
    hSets.closure hf
  refine ⟨fH a, fH b, ?_, ?_⟩
  · simpa only [hComm, ← map_inv, ← map_mul] using hClosure ha
  · simpa only [hComm, ← map_inv, ← map_mul] using hClosure hb

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
  [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)]
  (H : PolishSubgroup (Multiplicative X)) (hH : RealScalarStable H.subgroup)

omit [IsTopologicalAddGroup X] in
/-- Scalar maps preserve the first stage by mapping the actual ambient closures
of intrinsic preimages into the corresponding ambient closures. -/
theorem realScalarStable_soleckiFirst
    (hTop : @ContinuousSMul ℝ (realSubmoduleOfStable H.subgroup hH) inferInstance inferInstance
      (H.intrinsicRealTopology hH)) : RealScalarStable (soleckiFirstPolishSubgroup H).subgroup := by
  let M := realSubmoduleOfStable H.subgroup hH
  let : TopologicalSpace M := H.intrinsicRealTopology hH
  let : ContinuousSMul ℝ M := hTop
  intro a x hx
  let f : Multiplicative X →* Multiplicative X :=
    { toFun := fun z ↦ Multiplicative.ofAdd (a • Multiplicative.toAdd z)
      map_one' := congrArg Multiplicative.ofAdd (show a • (0 : X) = 0 from smul_zero a)
      map_mul' := fun x y ↦ congrArg Multiplicative.ofAdd
        (smul_add a (Multiplicative.toAdd x) (Multiplicative.toAdd y)) }
  let fH : H.subgroup →* H.subgroup :=
    { toFun := fun z ↦ ⟨f z.val, hH a (Multiplicative.toAdd z.val) z.property⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun x y ↦ Subtype.ext (f.map_mul x.val y.val) }
  have hf : Continuous f :=
    show Continuous (fun x : X ↦ a • x) from continuous_const_smul a
  have hfH : @Continuous H.subgroup H.subgroup H.topology H.topology fH := by
    change Continuous (fun z : M ↦ a • z)
    exact continuous_const_smul a
  have hStep := firstCarrier_mapsTo H f fH hf hfH (fun _ ↦ rfl)
  change Multiplicative.ofAdd x ∈ ((soleckiFirstPolishSubgroup H).subgroup : Set (Multiplicative X)) at hx
  change f (Multiplicative.ofAdd x) ∈ ((soleckiFirstPolishSubgroup H).subgroup : Set (Multiplicative X))
  rw [(soleckiFirstPolishSubgroup_spec H).1] at hx ⊢
  exact hStep hx

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
  [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)] in
private theorem absConvex_subtype_image {M : Submodule ℝ X} {W : Set M}
    (hW : AbsConvex ℝ W) : AbsConvex ℝ (M.subtype '' W) := by
  refine ⟨balanced_iff_smul_mem.mpr ?_, hW.2.linear_image M.subtype⟩
  rintro a ha _ ⟨x, hx, rfl⟩
  exact ⟨a • x, hW.1.smul_mem ha hx, rfl⟩

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
  [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)] in
private theorem absConvex_subtype_preimage {M : Submodule ℝ X} {W : Set X}
    (hW : AbsConvex ℝ W) : AbsConvex ℝ (M.subtype ⁻¹' W) :=
  ⟨balanced_iff_smul_mem.mpr (fun a ha _ hx ↦ hW.1.smul_mem (a := a) ha hx),
    hW.2.linear_preimage M.subtype⟩

/-- The original first-stage topology has a basis of absolutely convex sets.
These are traces of ambient closures of absolutely convex neighborhoods in H. -/
theorem soleckiFirst_absConvexBasis
    (hTop : @ContinuousSMul ℝ (realSubmoduleOfStable H.subgroup hH) inferInstance inferInstance
      (H.intrinsicRealTopology hH))
    (hLC : @LocallyConvexSpace ℝ (realSubmoduleOfStable H.subgroup hH) inferInstance inferInstance
      inferInstance inferInstance (H.intrinsicRealTopology hH))
    (hK : RealScalarStable (soleckiFirstPolishSubgroup H).subgroup) :
    let K := soleckiFirstPolishSubgroup H
    let N := realSubmoduleOfStable K.subgroup hK
    let : TopologicalSpace N := K.intrinsicRealTopology hK
    (𝓝 (0 : N)).HasBasis (fun U : Set N ↦ U ∈ 𝓝 (0 : N) ∧ AbsConvex ℝ U) id := by
  let K := soleckiFirstPolishSubgroup H
  let M := realSubmoduleOfStable H.subgroup hH
  let N := realSubmoduleOfStable K.subgroup hK
  let : TopologicalSpace M := H.intrinsicRealTopology hH
  let : IsTopologicalAddGroup M := H.intrinsicRealTopology_addGroup hH
  let : ContinuousSMul ℝ M := hTop
  let : LocallyConvexSpace ℝ M := hLC
  let : TopologicalSpace N := K.intrinsicRealTopology hK
  let T (W : Set M) : Set N := N.subtype ⁻¹' closure (M.subtype '' W)
  have hBasis : (𝓝 (0 : N)).HasBasis (fun W : Set M ↦ IsOpen W ∧ (0 : M) ∈ W) T := by
    change (@nhds K.subgroup K.topology 1).HasBasis
      (fun W : Set H.subgroup ↦ @IsOpen _ H.topology W ∧ (1 : H.subgroup) ∈ W)
      (fun W ↦ {y : K.subgroup | (y : Multiplicative X) ∈
        closure ((fun z : H.subgroup ↦ (z : Multiplicative X)) '' W)})
    simpa only [Solecki.translatedAmbientClosure, Subgroup.coe_one, mul_one] using
      (soleckiFirstPolishSubgroup_hasBasis H (1 : K.subgroup))
  refine hBasis.to_hasBasis ?_ (fun U hU ↦ hBasis.mem_iff.mp hU.1)
  intro V hV
  obtain ⟨W, ⟨hZero, hOpen, hAbs⟩, hWV⟩ :=
    (nhds_hasBasis_absConvex_open ℝ M).mem_iff.mp (hV.1.mem_nhds hV.2)
  refine ⟨T W, ⟨hBasis.mem_of_mem ⟨hOpen, hZero⟩, ?_⟩, ?_⟩
  · exact absConvex_subtype_preimage ((absConvex_subtype_image hAbs).closure)
  · exact preimage_mono (closure_mono (image_mono hWV))

end Papers.ComplexityPolishSubgroups20261115
