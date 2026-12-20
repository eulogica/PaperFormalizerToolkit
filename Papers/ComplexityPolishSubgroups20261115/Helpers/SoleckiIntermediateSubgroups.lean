module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSuccessorVaught

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

namespace PolishSubgroup

/-- Represent a Polish subgroup inside an intermediate subgroup, keeping its
intrinsic topology through the actual inclusion range. -/
noncomputable def inIntermediate (H B : PolishSubgroup G) (h : H.subgroup ≤ B.subgroup) :
    @PolishSubgroup B.subgroup _ B.topology B.topologicalGroup B.polish := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ : PolishSpace H.subgroup := H.polish
  let _ : TopologicalSpace B.subgroup := B.topology
  let _ : IsTopologicalGroup B.subgroup := B.topologicalGroup
  let _ : PolishSpace B.subgroup := B.polish
  exact ofContinuousInjectiveHom (inclusion h) (continuous_subgroup_inclusion h)
    (fun _ _ hab ↦ Subtype.ext (congrArg (fun z : B.subgroup ↦ (z : G)) hab))

theorem mem_inIntermediate (H B : PolishSubgroup G) (h : H.subgroup ≤ B.subgroup)
    (x : B.subgroup) :
    letI : TopologicalSpace B.subgroup := B.topology
    letI : IsTopologicalGroup B.subgroup := B.topologicalGroup
    letI : PolishSpace B.subgroup := B.polish
    x ∈ (inIntermediate H B h).subgroup ↔ (x : G) ∈ H.subgroup := by
  change x ∈ (inclusion h).range ↔ (x : G) ∈ H.subgroup
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

/-- This homeomorphism sends each point to the same ambient element. -/
noncomputable def intermediateHomeomorph (H B : PolishSubgroup G) (h : H.subgroup ≤ B.subgroup) :
    letI : TopologicalSpace B.subgroup := B.topology
    letI : IsTopologicalGroup B.subgroup := B.topologicalGroup
    letI : PolishSpace B.subgroup := B.polish
    @Homeomorph H.subgroup (inIntermediate H B h).subgroup H.topology
      (inIntermediate H B h).topology := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ : PolishSpace H.subgroup := H.polish
  let _ : TopologicalSpace B.subgroup := B.topology
  let _ : IsTopologicalGroup B.subgroup := B.topologicalGroup
  let _ : PolishSpace B.subgroup := B.polish
  exact rangeHomeomorph (inclusion h) (continuous_subgroup_inclusion h)
    (fun _ _ hab ↦ Subtype.ext (congrArg (fun z : B.subgroup ↦ (z : G)) hab))

theorem coe_intermediateHomeomorph (H B : PolishSubgroup G) (h : H.subgroup ≤ B.subgroup)
    (x : H.subgroup) :
    letI : TopologicalSpace B.subgroup := B.topology
    letI : IsTopologicalGroup B.subgroup := B.topologicalGroup
    letI : PolishSpace B.subgroup := B.polish
    ((intermediateHomeomorph H B h x : (inIntermediate H B h).subgroup) : B.subgroup) =
      inclusion h x := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ : PolishSpace H.subgroup := H.polish
  let _ : TopologicalSpace B.subgroup := B.topology
  let _ : IsTopologicalGroup B.subgroup := B.topologicalGroup
  let _ : PolishSpace B.subgroup := B.polish
  exact coe_rangeHomeomorph_apply (inclusion h) (continuous_subgroup_inclusion h)
    (fun _ _ hab ↦ Subtype.ext (congrArg (fun z : B.subgroup ↦ (z : G)) hab)) x

end PolishSubgroup

/-- The first Solecki subgroup inside an intermediate group, mapped back
to the original ambient group by the literal subtype homomorphism. -/
noncomputable def firstInIntermediate (H B : PolishSubgroup G) (h : H.subgroup ≤ B.subgroup) :
    Subgroup G := by
  let _ : TopologicalSpace B.subgroup := B.topology
  let _ : IsTopologicalGroup B.subgroup := B.topologicalGroup
  let _ : PolishSpace B.subgroup := B.polish
  exact (soleckiFirstPolishSubgroup (H.inIntermediate B h)).subgroup.map B.subgroup.subtype

theorem firstInIntermediate_congr (H B B' : PolishSubgroup G) (e : B = B')
    (h : H.subgroup ≤ B.subgroup) (h' : H.subgroup ≤ B'.subgroup) :
    firstInIntermediate H B h = firstInIntermediate H B' h' := by
  subst B'
  rfl

/-- The actual successor implementation is the indicated first stage and
literal image. The checked range homeomorphisms identify both carriers. -/
theorem soleckiStage_succ_subgroup_eq_firstInIntermediate
    (H : PolishSubgroup G) (a : CountableOrdinal)
    (h : H.subgroup ≤ (soleckiStage H a).subgroup) :
    (soleckiStage H a.succ).subgroup = firstInIntermediate H (soleckiStage H a) h := by
  let B := soleckiStage H a
  let _ : TopologicalSpace B.subgroup := B.topology
  let _ : IsTopologicalGroup B.subgroup := B.topologicalGroup
  let _ : PolishSpace B.subgroup := B.polish
  obtain ⟨Q, q, e, hq, he⟩ := soleckiSuccessorRangeHomeomorphs H a
  let K := soleckiFirstPolishSubgroup Q
  let S := soleckiStage H a.succ
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : TopologicalSpace Q.subgroup := Q.topology
  let _ : TopologicalSpace K.subgroup := K.topology
  let _ : TopologicalSpace S.subgroup := S.topology
  have hQ : Q = H.inIntermediate B h := by
    apply PolishSubgroup.eq_of_subgroup_eq
    refine Subgroup.ext fun x ↦ ?_
    refine Iff.trans ?_ ((H.mem_inIntermediate B h x).symm)
    constructor
    · intro hx
      have hy := (q ⟨x, hx⟩).property
      exact hq ⟨x, hx⟩ ▸ hy
    · intro hx
      let y : H.subgroup := ⟨x, hx⟩
      have hxy : ((q.symm y : Q.subgroup) : B.subgroup) = x := by
        apply Subtype.ext
        exact (hq (q.symm y)).symm.trans (congrArg Subtype.val (q.apply_symm_apply y))
      exact hxy ▸ (q.symm y).property
  change (soleckiStage H a.succ).subgroup =
    (soleckiFirstPolishSubgroup (H.inIntermediate B h)).subgroup.map B.subgroup.subtype
  rw [← hQ]
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
    refine ⟨x, x.property, ?_⟩
    exact (he x).symm.trans (congrArg Subtype.val hx)
  · rintro ⟨x, hx, rfl⟩
    have hy := (e ⟨x, hx⟩).property
    change (x : G) ∈ (soleckiStage H a.succ).subgroup
    exact he ⟨x, hx⟩ ▸ hy

end Papers.ComplexityPolishSubgroups20261115
