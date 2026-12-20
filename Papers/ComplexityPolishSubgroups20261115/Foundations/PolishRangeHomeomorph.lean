module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRange
public import Mathlib.Topology.Homeomorph.TransferInstance

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PolishSubgroup

open Set Function TopologicalSpace

variable {G Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [Group Z] [tZ : TopologicalSpace Z] [IsTopologicalGroup Z] [PolishSpace Z]

/-- The actual-range bundle transports the domain topology. Its homeomorphism is the
ordinary injective map to its range, equipped with that intrinsic topology. -/
noncomputable def rangeHomeomorph (f : Z →* G) (hf : Continuous f) (hi : Injective f) :
    @Homeomorph Z (ofContinuousInjectiveHom f hf hi).subgroup tZ
      (ofContinuousInjectiveHom f hf hi).topology := by
  let e : Z ≃* f.range := MonoidHom.ofInjective hi
  letI : TopologicalSpace f.range := induced (e.symm : f.range → Z) tZ
  change @Homeomorph Z f.range tZ (induced (e.symm : f.range → Z) tZ)
  exact e.toEquiv.symm.homeomorph.symm

@[simp] theorem coe_rangeHomeomorph_apply (f : Z →* G) (hf : Continuous f)
    (hi : Injective f) (z : Z) : ((rangeHomeomorph f hf hi z) : G) = f z := by
  change ((MonoidHom.ofInjective hi z : f.range) : G) = f z
  exact MonoidHom.ofInjective_apply hi

end Papers.ComplexityPolishSubgroups20261115.PolishSubgroup
