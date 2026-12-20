module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetIntrinsicTransport

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PolishSubgroup

open Set Topology TopologicalSpace

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [PolishSpace E]
  (f : E →ₗ[ℝ] X) (hf : Continuous f) (hi : Function.Injective f)

/-- The actual continuous injective range construction for a linear map. -/
noncomputable def ofContinuousInjectiveLinearMap : PolishSubgroup (Multiplicative X) := by
  let : PolishSpace (Multiplicative E) := inferInstanceAs (PolishSpace E)
  exact ofContinuousInjectiveHom f.toAddMonoidHom.toMultiplicative hf hi

/-- The range membership is literal, including for a proper refined topology. -/
theorem mem_ofContinuousInjectiveLinearMap (x : X) :
    Multiplicative.ofAdd x ∈ (ofContinuousInjectiveLinearMap f hf hi).subgroup ↔ x ∈ Set.range f := Iff.rfl

variable [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- A separable Fréchet linear domain supplies the Fréchet topology of its
own actual range, through the already defined intrinsic range homeomorphism. -/
theorem ofContinuousInjectiveLinearMap_isIntrinsicFrechet :
    (ofContinuousInjectiveLinearMap f hf hi).IsIntrinsicFrechet := by
  let K := ofContinuousInjectiveLinearMap f hf hi
  have stable : RealScalarStable K.subgroup := by
    intro a x hx
    obtain ⟨y, rfl⟩ := (mem_ofContinuousInjectiveLinearMap f hf hi x).mp hx
    exact (mem_ofContinuousInjectiveLinearMap f hf hi _).mpr ⟨a • y, f.map_smul a y⟩
  let M := realSubmoduleOfStable K.subgroup stable
  let : TopologicalSpace M := K.intrinsicRealTopology stable
  let : TopologicalSpace K.subgroup := K.topology
  let : PolishSpace (Multiplicative E) := inferInstanceAs (PolishSpace E)
  let fm := f.toAddMonoidHom.toMultiplicative
  let e : Multiplicative E ≃ₜ K.subgroup := PolishSubgroup.rangeHomeomorph fm hf hi
  let q : M → E := fun x ↦ e.symm x
  have hEval (x : M) : f (q x) = (x : X) := by
    have he := PolishSubgroup.coe_rangeHomeomorph_apply fm hf hi (e.symm x)
    exact he.symm.trans (congrArg (fun y : K.subgroup ↦ (y : Multiplicative X)) (e.apply_symm_apply x))
  let g : M →ₗ[ℝ] E :=
    { toFun := q
      map_add' := fun x y ↦ hi (calc
        f (q (x + y)) = (x : X) + (y : X) := hEval (x + y)
        _ = f (q x) + f (q y) := congrArg₂ (· + ·) (hEval x).symm (hEval y).symm
        _ = f (q x + q y) := (f.map_add (q x) (q y)).symm)
      map_smul' := fun a x ↦ hi (calc
        f (q (a • x)) = a • (x : X) := hEval (a • x)
        _ = a • f (q x) := congrArg (a • ·) (hEval x).symm
        _ = f (a • q x) := (f.map_smul a (q x)).symm) }
  have hg : IsInducing g := e.symm.isInducing
  exact ⟨stable, K.intrinsicReal_frechet_of_isInducing stable g hg⟩

end Papers.ComplexityPolishSubgroups20261115.PolishSubgroup
