module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetIntrinsicLinearRanges
public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSoleckiFrechet
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelativeExtension

/-!
# Saint-Raymond's canonical image and the actual Solecki stage

The source interface projects Theorem 31 to its coherent Fréchet tower and records
Corollary 53 for that same family. The comparison is proved from this explicit
published premise. No Banach structure on the operator domain is needed.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CanonicalModels

open Set Topology TopologicalSpace BorelHierarchy
open scoped Ordinal Uniformity

universe u

/-- The topology of the given separable Fréchet uniformity is Polish. -/
theorem polishSpace_of_separableFrechet (X : Type u) [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [BanachTree.FrechetSpace X] [SeparableSpace X] : PolishSpace X := by
  let : (𝓤 X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact inferInstanceAs (PolishSpace X)

attribute [local instance]
  SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace

/-- The structural data of Saint-Raymond's Theorem 31 for a continuous linear
bijection from a separable Fréchet model. The comparison uses the actual
transition maps, with identity transitions on the diagonal. -/
structure FrechetCanonicalFamily {E V : Type u}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (f : E →L[ℝ] V) (hf : Function.Bijective f) where
  N : CountableOrdinal → SeparableFrechetSpace.{u}
  r : ∀ a, E →L[ℝ] (N a).Carrier
  r_injective : ∀ a, Function.Injective (r a)
  r_dense : ∀ a, ModelDenseRange (N a) (r a)
  v : ∀ a b, a ≤ b → ModelCLM (N b) (N a)
  v_injective : ∀ a b (hab : a ≤ b), Function.Injective (v a b hab)
  v_comp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c) (hac : a ≤ c)
    (x : (N c).Carrier), v a b hab (v b c hbc x) = v a c hac x
  v_r : ∀ a b (hab : a ≤ b) (x : E), v a b hab (r b x) = r a x
  n0_equiv : ModelCompletionEquiv (V := V) (N CountableOrdinal.zero)
  n0_r : ∀ x : E, n0_equiv (r CountableOrdinal.zero x) = modelCompletionCoee (f x)

namespace FrechetCanonicalFamily

section ModelMinimality

variable {E V : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  {f : E →L[ℝ] V} {hf : Function.Bijective f}

/-- Corollary 53 in the zero model, identified with the completion of `V` by
`M.n0_equiv`. Its leastness is among all submodules with the specified ambient
multiplicative Borel bound, with no Fréchet premise on a competing submodule. -/
def HasLeastModelImages (M : FrechetCanonicalFamily f hf) : Prop :=
  ∀ a, IsLeast
    {Z : Submodule ℝ (M.N CountableOrdinal.zero).Carrier |
      LinearMap.range (M.r CountableOrdinal.zero).toLinearMap ≤ Z ∧
        IsPi (M.N CountableOrdinal.zero).Carrier (1 + a.val + 1)
          (Z : Set (M.N CountableOrdinal.zero).Carrier)}
    (LinearMap.range (M.v CountableOrdinal.zero a (canonicalZero_le a)).toLinearMap)

end ModelMinimality

section Ambient

variable {E F : Type u}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [BanachTree.FrechetSpace E]
  [SeparableSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [SeparableSpace F]
  (A : E →L[ℝ] F) (hA : Function.Injective A)
  (M : FrechetCanonicalFamily A.rangeRestrict (rangeRestrict_bijective_of_injective A hA))

local instance ambientPolish : PolishSpace (Multiplicative F) := polishSpace_of_separableFrechet F

/-- Identify the zero model with the actual closed operator range through the
canonical completion equivalence, before including it in the ambient space. -/
noncomputable def zeroToClosure :
    ModelLinearEquiv (M.N CountableOrdinal.zero)
      (Y := (LinearMap.range A.toLinearMap).topologicalClosure) := by
  let S := LinearMap.range A.toLinearMap
  letI : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  letI : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  letI : UniformContinuousConstSMul ℝ S :=
    uniformContinuousConstSMul_of_continuousConstSMul ℝ S
  exact M.n0_equiv.trans (modelCompletion_closure S).choose

/-- The published transition `v₀,a`, included into the actual ambient target. -/
noncomputable def toAmbient (a : CountableOrdinal) : ModelToAmbientCLM (M.N a) F :=
  ((LinearMap.range A.toLinearMap).topologicalClosure.subtypeL.comp
    (M.zeroToClosure A hA).toContinuousLinearMap).comp
      (M.v CountableOrdinal.zero a (canonicalZero_le a))

omit [BanachTree.FrechetSpace E] [SeparableSpace E] [SeparableSpace F] in
theorem zeroToClosure_r (x : E) :
    ((M.zeroToClosure A hA (M.r CountableOrdinal.zero x) :
      (LinearMap.range A.toLinearMap).topologicalClosure) : F) = A x := by
  change (((modelCompletion_closure (LinearMap.range A.toLinearMap)).choose
    (M.n0_equiv (M.r CountableOrdinal.zero x)) :
      (LinearMap.range A.toLinearMap).topologicalClosure) : F) = A x
  rw [M.n0_r, (modelCompletion_closure (LinearMap.range A.toLinearMap)).choose_spec]
  rfl

omit [BanachTree.FrechetSpace E] [SeparableSpace E] [SeparableSpace F] in
/-- The leastness from Corollary 53 persists in the original target. Pull a
competing submodule back to the zero model and transport the image's Borel
class through the inclusion of the closed range. -/
theorem isLeast_ambientImage (hM : M.HasLeastModelImages) (a : CountableOrdinal) :
    IsLeast {Z : Submodule ℝ F |
      LinearMap.range A.toLinearMap ≤ Z ∧ IsPi F (1 + a.val + 1) (Z : Set F)}
      (LinearMap.range (M.toAmbient A hA a).toLinearMap) := by
  let S := LinearMap.range A.toLinearMap
  let C := S.topologicalClosure
  let e : ModelLinearEquiv (M.N CountableOrdinal.zero) (Y := C) := M.zeroToClosure A hA
  let v := M.v CountableOrdinal.zero a (canonicalZero_le a)
  let B := LinearMap.range v.toLinearMap
  have hPiB : IsPi (M.N CountableOrdinal.zero).Carrier (1 + a.val + 1)
      (B : Set (M.N CountableOrdinal.zero).Carrier) := (hM a).1.2
  let : PseudoMetricSpace F := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F
  have hAmbientPi : IsPi F (1 + a.val + 1)
      (Subtype.val '' (e.symm ⁻¹' (B : Set (M.N CountableOrdinal.zero).Carrier))) :=
    (hPiB.preimage e.symm.continuous).image_closedSubtype S.isClosed_topologicalClosure
  have hImage : (LinearMap.range (M.toAmbient A hA a).toLinearMap : Set F) =
      Subtype.val '' (e.symm ⁻¹' (B : Set (M.N CountableOrdinal.zero).Carrier)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e (v y), ⟨y, (e.symm_apply_apply (v y)).symm⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy⟩, rfl⟩
      refine ⟨y, congrArg Subtype.val ?_⟩
      change e (v y) = z
      rw [show v y = e.symm z from hy, e.apply_symm_apply]
  refine ⟨⟨?_, hImage ▸ hAmbientPi⟩, ?_⟩
  · rintro x ⟨y, rfl⟩
    refine ⟨M.r a y, ?_⟩
    change (e (v (M.r a y)) : F) = A y
    rw [show v (M.r a y) = M.r CountableOrdinal.zero y from
      M.v_r CountableOrdinal.zero a (canonicalZero_le a) y]
    exact M.zeroToClosure_r A hA y
  · intro Z hZ
    let j : (M.N CountableOrdinal.zero).Carrier →L[ℝ] F :=
      C.subtypeL.comp e.toContinuousLinearMap
    let Z' := Z.comap j.toLinearMap
    have hZ' : Z' ∈ {W : Submodule ℝ (M.N CountableOrdinal.zero).Carrier |
        LinearMap.range (M.r CountableOrdinal.zero).toLinearMap ≤ W ∧
          IsPi (M.N CountableOrdinal.zero).Carrier (1 + a.val + 1)
            (W : Set (M.N CountableOrdinal.zero).Carrier)} := by
      refine ⟨?_, hZ.2.preimage j.continuous⟩
      rintro x ⟨y, rfl⟩
      change (e (M.r CountableOrdinal.zero y) : F) ∈ Z
      rw [M.zeroToClosure_r A hA y]
      exact hZ.1 ⟨y, rfl⟩
    rintro x ⟨y, rfl⟩
    exact (hM a).2 hZ' (show v y ∈ B from ⟨y, rfl⟩)

/-- The actual ambient image of Saint-Raymond's canonical Fréchet stage equals
the actual Solecki stage of the intrinsic Polish operator range. The sole
source premise of the comparison is Corollary 53 for the given family. -/
theorem ambientImage_eq_soleckiStage (hM : M.HasLeastModelImages) (a : CountableOrdinal) :
    let : PolishSpace E := polishSpace_of_separableFrechet E
    Set.range (M.toAmbient A hA a) = fun x : F ↦
      Multiplicative.ofAdd x ∈ (soleckiStage
        (PolishSubgroup.ofContinuousInjectiveLinearMap A.toLinearMap A.continuous hA) a).subgroup := by
  dsimp only
  let : PolishSpace E := polishSpace_of_separableFrechet E
  let N := M.N a
  let e : ModelLinearEquiv (M.N CountableOrdinal.zero)
      (Y := (LinearMap.range A.toLinearMap).topologicalClosure) := M.zeroToClosure A hA
  let f := M.toAmbient A hA a
  have hf : Function.Injective f := by
    intro x y h
    apply M.v_injective CountableOrdinal.zero a (canonicalZero_le a)
    exact e.injective (Subtype.val_injective h)
  have hSep : @SeparableSpace N.Carrier N.instUniformSpace.toTopologicalSpace :=
    N.topology_eq_uniform ▸ N.instSeparableSpace
  let : @PolishSpace N.Carrier N.instTopologicalSpace :=
    N.topology_eq_uniform.symm ▸ @polishSpace_of_separableFrechet N.Carrier N.instAddCommGroup
      N.instModule N.instUniformSpace N.instFrechetSpace hSep
  have hGroup : @IsTopologicalAddGroup N.Carrier N.instUniformSpace.toTopologicalSpace
      N.instAddCommGroup.toAddGroup := by
    let : UniformSpace N.Carrier := N.instUniformSpace
    let : IsUniformAddGroup N.Carrier := N.instFrechetSpace.toIsUniformAddGroup
    exact inferInstance
  let : @IsTopologicalAddGroup N.Carrier N.instTopologicalSpace N.instAddCommGroup.toAddGroup :=
    N.topology_eq_uniform.symm ▸ hGroup
  let H := PolishSubgroup.ofContinuousInjectiveLinearMap A.toLinearMap A.continuous hA
  let S := soleckiStage H a
  let B := PolishSubgroup.ofContinuousInjectiveLinearMap f.toLinearMap f.continuous hf
  have hLeast := M.isLeast_ambientImage A hA hM a
  have hSub : S.subgroup ≤ B.subgroup := by
    apply (theorem_characterize_solecki H a).2.2
    refine ⟨?_, hLeast.1.2⟩
    intro x hx
    exact hLeast.1.1 (show Multiplicative.toAdd x ∈ LinearMap.range A.toLinearMap from hx)
  have hH := PolishSubgroup.ofContinuousInjectiveLinearMap_isIntrinsicFrechet
    A.toLinearMap A.continuous hA
  obtain ⟨stable, _⟩ := isIntrinsicFrechet_soleckiStage H hH a
  have hSup : LinearMap.range f.toLinearMap ≤ realSubmoduleOfStable S.subgroup stable := by
    refine hLeast.2 ⟨?_, (theorem_characterize_solecki H a).2.1.2⟩
    intro y hy
    exact soleckiStage_contains H a (show Multiplicative.ofAdd y ∈ H.subgroup from hy)
  exact Set.Subset.antisymm (fun _ hx ↦ hSup hx) (fun _ hx ↦ hSub hx)

end Ambient

end FrechetCanonicalFamily

/-- The exact structural projection of Theorem 31 together with Corollary 53,
for the same chosen family and a general separable Fréchet model. This is a
proposition for source registration, without a Lean axiom declaration. -/
def saintRaymondFrechetLeastFamilyStatement : Prop :=
  ∀ (E V : Type u) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [BanachTree.FrechetSpace E] [SeparableSpace E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [MetrizableSpace V] [LocallyConvexSpace ℝ V]
    (f : E →L[ℝ] V) (hf : Function.Bijective f),
      ∃ M : FrechetCanonicalFamily f hf, M.HasLeastModelImages

end Papers.ComplexityPolishSubgroups20261115.CanonicalModels
