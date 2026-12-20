module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishSubgroup
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# The intrinsic Polish topology on a continuous injective homomorphism range

The topology is transported from the domain to the actual range, not the ambient subspace
topology. Borel compatibility follows from the existing mathlib Lusin–Souslin theorem.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open TopologicalSpace Topology Function

namespace PolishSubgroup

variable {G Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [PolishSpace Z]

/-- A continuous injective homomorphism gives its actual range the transported intrinsic
Polish topology and the same Borel structure as inherited from the ambient group. -/
noncomputable def ofContinuousInjectiveHom (f : Z →* G) (hf : Continuous f) (hi : Injective f) :
    PolishSubgroup G := by
  let e : Z ≃* f.range := MonoidHom.ofInjective hi
  let t : TopologicalSpace f.range := induced e.symm inferInstance
  have hp : @PolishSpace f.range t := e.symm.toEquiv.polishSpace_induced
  have ht : @IsTopologicalGroup f.range t f.range.toGroup := topologicalGroup_induced e.symm
  let : TopologicalSpace f.range := t
  let : PolishSpace f.range := hp
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace f.range := borel f.range
  let : BorelSpace f.range := ⟨rfl⟩
  have hc : Continuous (fun x : f.range ↦ (x : G)) := by
    have he : Continuous (e.symm : f.range → Z) := continuous_induced_dom
    convert hf.comp he using 1
    funext x
    exact (MonoidHom.apply_ofInjective_symm hi x).symm
  have hm := hc.measurableEmbedding Subtype.val_injective
  refine
    { subgroup := f.range
      topology := t
      polish := hp
      topologicalGroup := ht
      borel_carrier := ?_
      borel_eq := hm.comap_eq.symm }
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  exact (hf.measurableEmbedding hi).measurableSet_range

/-- The construction has the exact original homomorphism range as its carrier. -/
@[simp] theorem ofContinuousInjectiveHom_subgroup (f : Z →* G) (hf : Continuous f)
    (hi : Injective f) : (ofContinuousInjectiveHom f hf hi).subgroup = f.range := rfl

#check ofContinuousInjectiveHom
#print axioms ofContinuousInjectiveHom
#print axioms ofContinuousInjectiveHom_subgroup

end PolishSubgroup

end Papers.ComplexityPolishSubgroups20261115
