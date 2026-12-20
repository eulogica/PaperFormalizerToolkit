module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRangeHomeomorph
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishOpenImages
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Function Set Topology TopologicalSpace

universe u v

namespace PolishSubgroup

section Quotient

variable {Z : Type u} [Group Z] [tZ : TopologicalSpace Z] [IsTopologicalGroup Z] [pZ : PolishSpace Z]

include pZ in
/-- A closed normal subgroup of a Polish group has Polish ordinary quotient topology. -/
theorem polishSpace_quotient_closedNormal (N : Subgroup Z) [N.Normal]
    (hN : IsClosed (N : Set Z)) : PolishSpace (Z ⧸ N) := by
  let : IsClosed (N : Set Z) := hN
  let : SecondCountableTopology Z := pZ.toSecondCountableTopology
  have hSecond : SecondCountableTopology (Z ⧸ N) := QuotientGroup.instSecondCountableTopology N
  have hT3 : T3Space (Z ⧸ N) := QuotientGroup.instT3Space N
  have hMetric : MetrizableSpace (Z ⧸ N) :=
    @metrizableSpace_of_t3_secondCountable (Z ⧸ N) inferInstance hT3 hSecond
  let q : Z → Z ⧸ N := QuotientGroup.mk
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  exact @polishSpace_of_continuous_open_surjection Z (Z ⧸ N) tZ pZ inferInstance hMetric hSecond q
    hq.continuous hq.isOpenMap hq.surjective

end Quotient

variable {Z : Type u} {G : Type v} [Group Z] [Group G]

/-- The induced injection and the original homomorphism have the same set of values. -/
theorem continuousHom_kerLift_range (f : Z →* G) : (QuotientGroup.kerLift f).range = f.range := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨QuotientGroup.mk z, rfl⟩

variable [TopologicalSpace Z] [TopologicalSpace G]

/-- The kernel of a continuous homomorphism into a `T₁` group is closed. -/
theorem continuousHom_isClosed_ker [T1Space G] (f : Z →* G) (hf : Continuous f) :
    IsClosed (f.ker : Set Z) :=
  isClosed_singleton.preimage hf

/-- The map induced on the literal quotient by the kernel is continuous. -/
theorem continuousHom_kerLift_continuous [SeparatelyContinuousMul Z]
    (f : Z →* G) (hf : Continuous f) : Continuous (QuotientGroup.kerLift f) :=
  (QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff).mp hf

variable [IsTopologicalGroup Z] [PolishSpace G] [pZ : PolishSpace Z]

include pZ in
/-- The quotient by the kernel of a continuous homomorphism of Polish groups is Polish. -/
theorem continuousHom_quotient_polish (f : Z →* G) (hf : Continuous f) :
    PolishSpace (Z ⧸ f.ker) :=
  polishSpace_quotient_closedNormal (pZ := pZ) f.ker (continuousHom_isClosed_ker f hf)

variable [IsTopologicalGroup G]

/-- The intrinsic range topology is the topology transported from the ordinary quotient. -/
noncomputable def ofContinuousHom (f : Z →* G) (hf : Continuous f) : PolishSubgroup G :=
  letI : PolishSpace (Z ⧸ f.ker) := continuousHom_quotient_polish f hf
  ofContinuousInjectiveHom (QuotientGroup.kerLift f) (continuousHom_kerLift_continuous f hf)
    (QuotientGroup.kerLift_injective f)

@[simp] theorem ofContinuousHom_subgroup (f : Z →* G) (hf : Continuous f) :
    (ofContinuousHom f hf).subgroup = f.range :=
  continuousHom_kerLift_range f

/-- The range with its intrinsic topology is homeomorphic to the literal quotient by the kernel. -/
noncomputable def continuousHom_rangeQuotientHomeomorph (f : Z →* G) (hf : Continuous f) :
    @Homeomorph (Z ⧸ f.ker) (ofContinuousHom f hf).subgroup
      inferInstance (ofContinuousHom f hf).topology :=
  letI : PolishSpace (Z ⧸ f.ker) := continuousHom_quotient_polish f hf
  rangeHomeomorph (QuotientGroup.kerLift f) (continuousHom_kerLift_continuous f hf)
    (QuotientGroup.kerLift_injective f)

@[simp] theorem coe_continuousHom_rangeQuotientHomeomorph_apply (f : Z →* G) (hf : Continuous f)
    (q : Z ⧸ f.ker) :
    (continuousHom_rangeQuotientHomeomorph f hf q : G) = QuotientGroup.kerLift f q :=
  letI : PolishSpace (Z ⧸ f.ker) := continuousHom_quotient_polish f hf
  coe_rangeHomeomorph_apply (QuotientGroup.kerLift f) (continuousHom_kerLift_continuous f hf)
    (QuotientGroup.kerLift_injective f) q

include pZ in
/-- The original homomorphism is the quotient projection followed by the intrinsic range
homeomorphism and the range inclusion. -/
theorem exists_rangeQuotientHomeomorph_of_continuousHom (f : Z →* G) (hf : Continuous f) :
    ∃ H : PolishSubgroup G, H.subgroup = f.range ∧
      ∃ e : @Homeomorph (Z ⧸ f.ker) H.subgroup inferInstance H.topology,
        ∀ z : Z, (e (QuotientGroup.mk z) : G) = f z := by
  refine ⟨ofContinuousHom f hf, ofContinuousHom_subgroup f hf,
    continuousHom_rangeQuotientHomeomorph f hf, ?_⟩
  intro z
  rw [coe_continuousHom_rangeQuotientHomeomorph_apply, QuotientGroup.kerLift_mk]

end PolishSubgroup

end Papers.ComplexityPolishSubgroups20261115
