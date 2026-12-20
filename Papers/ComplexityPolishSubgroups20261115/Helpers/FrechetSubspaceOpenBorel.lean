module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetPolishSubgroups
public import Papers.ComplexityPolishSubgroups20261115.Foundations.OpenBorelCompatibility

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace
open scoped Uniformity

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- A real submodule with a separable Fréchet topology whose open sets are
Borel in the original ambient space. The uniformity induces that topology. -/
def FrechetableTopology (Y : Submodule ℝ X) : Prop :=
  ∃ u : UniformSpace Y,
    @BanachTree.FrechetSpace Y inferInstance inferInstance u ∧
      @SeparableSpace Y u.toTopologicalSpace ∧
        ∀ U : Set Y, @IsOpen Y u.toTopologicalSpace U →
          @MeasurableSet X (borel X) ((fun y : Y ↦ (y : X)) '' U)

/-- Definition 10.1 on the actual real submodule of X. -/
-- @node: def:definition-frechetable
structure FrechetSubspace (Y : Submodule ℝ X) : Prop where
  frechetable : FrechetableTopology Y

omit [TopologicalSpace X] in
theorem realSubmoduleOfStable_toSubgroup (S : Subgroup (Multiplicative X))
    (stable : RealScalarStable S) : (realSubmoduleOfStable S stable).toAddSubgroup.toSubgroup = S := by
  ext x
  rfl

namespace PolishSubgroup

variable [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)]

/-- The actual additive subgroup of a Fréchet subspace with the topology from
the given open-Borel model. The standard-Borel compatibility is derived. -/
noncomputable def ofFrechetSubspace (Y : Submodule ℝ X) (hY : FrechetSubspace Y) :
    PolishSubgroup (Multiplicative X) := by
  let hModel := hY.frechetable
  let u := hModel.choose
  let t := u.toTopologicalSpace
  letI : UniformSpace Y := u
  letI : TopologicalSpace Y := t
  letI : BanachTree.FrechetSpace Y := hModel.choose_spec.1
  letI : SeparableSpace Y := hModel.choose_spec.2.1
  letI : (𝓤 Y).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let S := Y.toAddSubgroup.toSubgroup
  have hB : @MeasurableSet (Multiplicative X) (borel (Multiplicative X)) (S : Set (Multiplicative X)) := by
    have hIm : (fun y : Y ↦ (y : X)) '' (univ : Set Y) = (S : Set (Multiplicative X)) := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
    rw [← hIm]
    exact hModel.choose_spec.2.2 univ isOpen_univ
  exact PolishSubgroup.ofOpenImageBorel S hB t (inferInstanceAs (PolishSpace Y))
    (inferInstanceAs (IsTopologicalGroup (Multiplicative Y))) hModel.choose_spec.2.2

theorem ofFrechetSubspace_subgroup (Y : Submodule ℝ X) (hY : FrechetSubspace Y) :
    (ofFrechetSubspace Y hY).subgroup = Y.toAddSubgroup.toSubgroup := rfl

theorem ofFrechetSubspace_isIntrinsicFrechet (Y : Submodule ℝ X) (hY : FrechetSubspace Y) :
    (ofFrechetSubspace Y hY).IsIntrinsicFrechet := by
  let H := ofFrechetSubspace Y hY
  have stable : RealScalarStable H.subgroup := fun a _ hx ↦ Y.smul_mem a hx
  exact H.isIntrinsicFrechet_of_compatibleUniformity stable hY.frechetable.choose rfl hY.frechetable.choose_spec.1

/-- In the other direction the compatible intrinsic topology is a model with
Borel images of every open set on exactly the same real carrier. -/
theorem intrinsicReal_isFrechetSubspace (H : PolishSubgroup (Multiplicative X))
    (stable : RealScalarStable H.subgroup)
    (hF : @BanachTree.FrechetSpace _ inferInstance inferInstance (H.intrinsicRealUniformity stable)) :
    FrechetSubspace (realSubmoduleOfStable H.subgroup stable) := by
  let M := realSubmoduleOfStable H.subgroup stable
  let : TopologicalSpace M := H.intrinsicRealTopology stable
  let : PolishSpace M := H.intrinsicRealTopology_polish stable
  exact ⟨⟨H.intrinsicRealUniformity stable, hF, inferInstance, H.open_image_borel⟩⟩

end PolishSubgroup

end Papers.ComplexityPolishSubgroups20261115
