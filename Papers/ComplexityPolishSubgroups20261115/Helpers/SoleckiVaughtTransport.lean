module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtTransport
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiClosedTransform

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Transport the first-stage closed-set Vaught argument through the source and target
homeomorphisms of the recursive successor construction. The two displayed identities
specify that the homeomorphisms preserve the underlying ambient elements. -/
theorem soleckiFirst_isOpen_delta_of_range_homeomorphs (H T S : PolishSubgroup G)
    (Hprev : @PolishSubgroup T.subgroup _ T.topology T.topologicalGroup T.polish)
    (U : Set H.subgroup) (A : Set G) :
    letI : TopologicalSpace T.subgroup := T.topology
    letI : IsTopologicalGroup T.subgroup := T.topologicalGroup
    letI : PolishSpace T.subgroup := T.polish
    let K := soleckiFirstPolishSubgroup Hprev
    letI : TopologicalSpace H.subgroup := H.topology
    letI : TopologicalSpace Hprev.subgroup := Hprev.topology
    letI : TopologicalSpace S.subgroup := S.topology
    letI : TopologicalSpace K.subgroup := K.topology
    letI : MulAction H.subgroup G := H.intrinsicLeftAction
    ∀ (q : Hprev.subgroup ≃ₜ H.subgroup) (e : K.subgroup ≃ₜ S.subgroup),
      (∀ h : Hprev.subgroup, (q h : G) = ((h : T.subgroup) : G)) →
      (∀ x : K.subgroup, (e x : G) = ((x : T.subgroup) : G)) →
      IsOpen U → IsClosed (T.subgroup.subtype ⁻¹' A) →
      IsOpen (S.subgroup.subtype ⁻¹' VaughtTransforms.delta U A) := by
  let : TopologicalSpace T.subgroup := T.topology
  let : IsTopologicalGroup T.subgroup := T.topologicalGroup
  let : PolishSpace T.subgroup := T.polish
  let K := soleckiFirstPolishSubgroup Hprev
  let : TopologicalSpace H.subgroup := H.topology
  let : TopologicalSpace Hprev.subgroup := Hprev.topology
  let : TopologicalSpace S.subgroup := S.topology
  let : TopologicalSpace K.subgroup := K.topology
  let : MulAction H.subgroup G := H.intrinsicLeftAction
  let : MulAction Hprev.subgroup T.subgroup := Hprev.intrinsicLeftAction
  dsimp only
  intro q e hq he hU hA
  have hEq (h : Hprev.subgroup) (x : T.subgroup) :
      (T.subgroup.subtype : T.subgroup → G) (h • x) = q h • (x : G) := by
    change ((h : T.subgroup) : G) * (x : G) = (q h : G) * (x : G)
    rw [hq]
  have hOpen : IsOpen (K.subgroup.subtype ⁻¹'
      VaughtTransforms.delta (q ⁻¹' U) (T.subgroup.subtype ⁻¹' A)) :=
    soleckiFirst_isOpen_delta_of_isClosed Hprev (q ⁻¹' U) hA (hU.preimage q.continuous)
  rw [VaughtTransforms.delta_preimage_homeomorph q T.subgroup.subtype hEq] at hOpen
  apply e.isOpen_preimage.mp
  convert hOpen using 1
  ext x
  change (e x : G) ∈ VaughtTransforms.delta U A ↔
    ((x : T.subgroup) : G) ∈ VaughtTransforms.delta U A
  rw [he]

end Papers.ComplexityPolishSubgroups20261115
