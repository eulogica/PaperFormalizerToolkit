module

public import Papers.ComplexityPolishSubgroups20261115.TCorSoleckiNonnormal
public import Papers.ComplexityPolishSubgroups20261115.TCorCosetBijection
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115

open Set CosetComplexity
open scoped Pointwise

namespace NormalQuotientLift

variable {G H : Type*} [Group G] [Group H]

/-- A representative-valued lift of a homomorphism of the actual group quotients. -/
def Induces {N : Subgroup G} {M : Subgroup H} [N.Normal] [M.Normal]
    (f : G → H) (φ : G ⧸ N →* H ⧸ M) : Prop :=
  ∀ x, φ (QuotientGroup.mk x) = QuotientGroup.mk (f x)

variable {N : Subgroup G} {M : Subgroup H} [N.Normal] [M.Normal]
  {f : G → H} {φ : G ⧸ N →* H ⧸ M}

theorem Induces.compatible (hf : Induces f φ) : CosetLift.Compatible N M f := by
  refine ⟨?_, ?_⟩
  · intro x hx
    apply (QuotientGroup.eq_one_iff (f x)).mp
    rw [← hf x, (QuotientGroup.eq_one_iff x).mpr hx, map_one]
  · intro x y
    rw [← hf (x * y), QuotientGroup.mk_mul, map_mul, hf x, hf y, QuotientGroup.mk_mul]

theorem Induces.quotientMap_eq (hf : Induces f φ) : hf.compatible.quotientMap = ⇑φ := by
  funext a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  exact (hf x).symm

theorem Induces.coset_reduction (hf : Induces f φ) (hφ : Function.Injective φ) :
    ∀ x y, (x, y) ∈ relation N ↔ (f x, f y) ∈ relation M := by
  intro x y
  change x⁻¹ * y ∈ N ↔ (f x)⁻¹ * f y ∈ M
  simp only [← QuotientGroup.eq, ← hf x, ← hf y, hφ.eq_iff]

theorem Induces.surjective_on_cosets (hf : Induces f φ) (hφ : Function.Surjective φ) :
    ∀ y, ∃ x, (f x, y) ∈ relation M := by
  intro y
  obtain ⟨a, ha⟩ := hφ (QuotientGroup.mk y)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨x, QuotientGroup.eq.mp ((hf x).symm.trans ha)⟩

section Stages

variable [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [tH : TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H]

/-- Conjugation preserves every actual stage of a normal Polish subgroup. -/
theorem soleckiStage_normal (N : PolishSubgroup G) [N.subgroup.Normal] (a : CountableOrdinal) :
    (soleckiStage N a).subgroup.Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  let f : G →* G := (MulAut.conj g).toMonoidHom
  have hComp : CosetLift.Compatible N.subgroup N.subgroup f := by
    refine ⟨fun y hy ↦ (inferInstance : N.subgroup.Normal).conj_mem y hy g, ?_⟩
    intro y z
    rw [map_mul]
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hCont : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  exact hComp.mapsTo_stage hCont.measurable a hx

/-- The restriction of the quotient projection to a canonical stage subgroup. -/
noncomputable def stageProjection (N : PolishSubgroup G) [N.subgroup.Normal] (a : CountableOrdinal) :
    (soleckiStage N a).subgroup →* G ⧸ N.subgroup :=
  (QuotientGroup.mk' N.subgroup).comp (soleckiStage N a).subgroup.subtype

/-- The subgroup `Sₐ/N` inside the ambient quotient `G/N`. -/
noncomputable def stageQuotient (N : PolishSubgroup G) [N.subgroup.Normal] (a : CountableOrdinal) :
    Subgroup (G ⧸ N.subgroup) := (stageProjection N a).range

theorem stageProjection_ker (N : PolishSubgroup G) [N.subgroup.Normal] (a : CountableOrdinal) :
    (stageProjection N a).ker = N.subgroup.subgroupOf (soleckiStage N a).subgroup := by
  ext x
  exact QuotientGroup.eq_one_iff (x : G)

/-- The literal stage quotient identifies with its own subgroup of the ambient quotient. -/
noncomputable def stageQuotientEquiv (N : PolishSubgroup G) [N.subgroup.Normal]
    (a : CountableOrdinal) :
    ((soleckiStage N a).subgroup ⧸ N.subgroup.subgroupOf (soleckiStage N a).subgroup) ≃*
      stageQuotient N a :=
  (QuotientGroup.quotientMulEquivOfEq (stageProjection_ker N a).symm).trans
    (QuotientGroup.quotientKerEquivRange (stageProjection N a))

theorem stageQuotient_carrier (N : PolishSubgroup G) [N.subgroup.Normal] (a : CountableOrdinal) :
    (stageQuotient N a : Set (G ⧸ N.subgroup)) = CosetLift.stageCosets N a := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

variable {P : PolishSubgroup G} {Q : PolishSubgroup H} [P.subgroup.Normal] [Q.subgroup.Normal]

/-- The inverse of a bijective induced quotient homomorphism has an actual Borel lift. -/
theorem exists_inverse_lift {f : G → H} {φ : G ⧸ P.subgroup →* H ⧸ Q.subgroup}
    (hBorel : @Measurable G H (@borel G tG) (@borel H tH) f)
    (hf : Induces f φ) (hφ : Function.Bijective φ) :
    ∃ g : H → G, @Measurable H G (@borel H tH) (@borel G tG) g ∧
      Induces g (MulEquiv.ofBijective φ hφ).symm.toMonoidHom := by
  obtain ⟨g, hg, hRight, _, _⟩ := classwise_inverse_lift P Q f hBorel
    (hf.coset_reduction hφ.1) (hf.surjective_on_cosets hφ.2)
  let e := MulEquiv.ofBijective φ hφ
  refine ⟨g, hg, fun y ↦ e.injective ?_⟩
  change e (e.symm (QuotientGroup.mk y)) = φ (QuotientGroup.mk (g y))
  rw [e.apply_symm_apply, hf]
  exact (QuotientGroup.eq.mpr (hRight y)).symm

end Stages
end NormalQuotientLift

open NormalQuotientLift

/-- Corollary 7.6 for actual quotient homomorphisms, including the bundled
injective restrictions and the exact saturation identities. -/
-- @node: thm:cor-solecki-isomorphism
theorem cor_solecki_isomorphism {G H : Type*} [Group G] [Group H]
    [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [tH : TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H]
    (N : PolishSubgroup G) (M : PolishSubgroup H) [N.subgroup.Normal] [M.subgroup.Normal]
    (f : G → H) (φ : G ⧸ N.subgroup →* H ⧸ M.subgroup)
    (hBorel : @Measurable G H (@borel G tG) (@borel H tH) f) (hf : Induces f φ) :
    (∀ a : CountableOrdinal,
      MapsTo f ((soleckiStage N a).subgroup : Set G) ((soleckiStage M a).subgroup : Set H) ∧
      MapsTo φ (stageQuotient N a : Set (G ⧸ N.subgroup))
        (stageQuotient M a : Set (H ⧸ M.subgroup))) ∧
    (Function.Injective φ → soleckiRank N ≤ soleckiRank M ∧
      ∀ a : CountableOrdinal, ∃ ψ : stageQuotient N a →* stageQuotient M a,
        (∀ x, (ψ x : H ⧸ M.subgroup) = φ (x : G ⧸ N.subgroup)) ∧ Function.Injective ψ) ∧
    (Function.Bijective φ → ∀ a : CountableOrdinal,
      φ '' (stageQuotient N a : Set (G ⧸ N.subgroup)) =
        (stageQuotient M a : Set (H ⧸ M.subgroup)) ∧
      f ⁻¹' ((soleckiStage M a).subgroup : Set H) = ((soleckiStage N a).subgroup : Set G) ∧
      (f '' ((soleckiStage N a).subgroup : Set G)) * (M.subgroup : Set H) =
        ((soleckiStage M a).subgroup : Set H) ∧
      (Function.Surjective f → f '' ((soleckiStage N a).subgroup : Set G) =
        ((soleckiStage M a).subgroup : Set H))) := by
  have hComp := hf.compatible
  have hQuot (a : CountableOrdinal) :
      MapsTo φ (stageQuotient N a : Set (G ⧸ N.subgroup))
        (stageQuotient M a : Set (H ⧸ M.subgroup)) := by
    rw [stageQuotient_carrier, stageQuotient_carrier, ← hf.quotientMap_eq]
    exact hComp.mapsTo_stageCosets hBorel a
  refine ⟨fun a ↦ ⟨hComp.mapsTo_stage hBorel a, hQuot a⟩, ?_, ?_⟩
  · intro hInj
    refine ⟨hComp.rank_le hBorel (hf.quotientMap_eq ▸ hInj), ?_⟩
    intro a
    let ψ := (φ.domRestrict (stageQuotient N a)).codRestrict (stageQuotient M a)
      fun x ↦ hQuot a x.property
    exact ⟨ψ, fun _ ↦ rfl, fun _ _ h ↦ Subtype.ext (hInj (congrArg Subtype.val h))⟩
  · intro hBij a
    obtain ⟨g, hgBorel, hg⟩ := exists_inverse_lift hBorel hf hBij
    let e := MulEquiv.ofBijective φ hBij
    have hL : Function.LeftInverse hg.compatible.quotientMap hComp.quotientMap := by
      rw [hg.quotientMap_eq, hf.quotientMap_eq]
      exact e.symm_apply_apply
    have hR : Function.RightInverse hg.compatible.quotientMap hComp.quotientMap := by
      rw [hg.quotientMap_eq, hf.quotientMap_eq]
      exact e.apply_symm_apply
    rw [stageQuotient_carrier, stageQuotient_carrier, ← hf.quotientMap_eq]
    exact hComp.stage_equalities hBorel hg.compatible hgBorel hL hR a

end Papers.ComplexityPolishSubgroups20261115
