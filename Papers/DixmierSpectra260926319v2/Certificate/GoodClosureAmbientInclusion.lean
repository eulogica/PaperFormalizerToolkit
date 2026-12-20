module

public import Papers.DixmierSpectra260926319v2.Certificate.OrbitClosureBorel
public import Papers.DixmierSpectra260926319v2.Certificate.ClopenResidualClosure
public import Mathlib.Topology.LocallyClosed

/-!
# Good orbit closures of a closed invariant subspace

The inclusion sends a good closure of the old residual to that same
closure in the retained whole presentation. An ambient open hit pulls
back to the corresponding relative open hit.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.GoodOrbitClosure

open Set Topology TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X] [tX : TopologicalSpace X]
  (U : SubMulAction G X)

local notation "tU" => (inferInstance : TopologicalSpace U)

theorem subtype_image_orbit (x : U) :
    (Subtype.val : U → X) '' MulAction.orbit G x = MulAction.orbit G x.val := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_orbit_subMulAction_iff U x z).mp hz
  · intro hy
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    exact ⟨g • x, MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩, rfl⟩

/-- Include a residual good closure in the whole presentation. The
closed subspace hypothesis ensures the closure itself stays inside it. -/
def toAmbient (hU : IsClosed (U : Set X)) (C : GoodOrbitClosure G tU) :
    GoodOrbitClosure G tX := by
  refine ⟨(Subtype.val : U → X) '' C.val, ?_⟩
  obtain ⟨x, hx, hC⟩ := C.property
  refine ⟨x.val, ?_, ?_⟩
  · intro hLocal
    apply hx
    have hPre : (Subtype.val : U → X) ⁻¹' MulAction.orbit G x.val = MulAction.orbit G x := by
      ext y
      exact (mem_orbit_subMulAction_iff U x y).symm
    change IsLocallyClosed (MulAction.orbit G x)
    rw [← hPre]
    exact (show IsLocallyClosed (MulAction.orbit G x.val) from hLocal).preimage continuous_subtype_val
  · have hEmbedding : @IsClosedEmbedding U X tU tX (Subtype.val : U → X) :=
      hU.isClosedEmbedding_subtypeVal
    calc
      (Subtype.val : U → X) '' C.val =
          (Subtype.val : U → X) '' (@closure U tU (MulAction.orbit G x)) :=
        congrArg (fun s : Set U ↦ (Subtype.val : U → X) '' s) hC
      _ = @closure X tX ((Subtype.val : U → X) '' MulAction.orbit G x) :=
        (hEmbedding.closure_image_eq (MulAction.orbit G x)).symm
      _ = @closure X tX (MulAction.orbit G x.val) :=
        congrArg (@closure X tX) (subtype_image_orbit U x)

theorem toAmbient_val (hU : IsClosed (U : Set X)) (C : GoodOrbitClosure G tU) :
    (toAmbient U hU C).val = (Subtype.val : U → X) '' C.val := rfl

theorem measurable_toAmbient (hU : IsClosed (U : Set X)) : Measurable (toAmbient U hU) := by
  apply measurable_generateFrom
  rintro _ ⟨O, hO, rfl⟩
  have hEq :
      toAmbient U hU ⁻¹' GoodOrbitClosure.hit (G := G) tX O =
        GoodOrbitClosure.hit (G := G) tU ((Subtype.val : U → X) ⁻¹' O) := by
    ext C
    change (O ∩ ((Subtype.val : U → X) '' C.val)).Nonempty ↔
      (((Subtype.val : U → X) ⁻¹' O) ∩ C.val).Nonempty
    constructor
    · rintro ⟨_, hx, ⟨y, hy, rfl⟩⟩
      exact ⟨y, hx, hy⟩
    · rintro ⟨y, hy, hC⟩
      exact ⟨y.val, hy, ⟨y, hC, rfl⟩⟩
  rw [hEq]
  exact GoodOrbitClosure.measurableSet_hit (hO.preimage continuous_subtype_val)

theorem injective_toAmbient (hU : IsClosed (U : Set X)) : Function.Injective (toAmbient U hU) := by
  intro A B hEq
  apply Subtype.ext
  exact Subtype.val_injective.image_injective (congrArg Subtype.val hEq)

end Papers.DixmierSpectra260926319v2.Certificate.GoodOrbitClosure
