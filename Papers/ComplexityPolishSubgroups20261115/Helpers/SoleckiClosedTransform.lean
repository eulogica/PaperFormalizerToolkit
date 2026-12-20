module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBasis
public import Papers.ComplexityPolishSubgroups20261115.Foundations.DualDifferenceCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Solecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology

namespace VaughtTransforms

/-- The Vaught nonmeagre transform of an open set over an open parameter is open. -/
theorem isOpen_delta_of_isOpen {G X : Type*} [TopologicalSpace G] [TopologicalSpace X]
    [BaireSpace G] [SMul G X] [ContinuousSMul G X] {U : Set G} {A : Set X}
    (hU : IsOpen U) (hA : IsOpen A) : IsOpen (delta U A) := by
  have hDelta : delta U A = ⋃ g : U, (fun x : X ↦ (g : G) • x) ⁻¹' A := by
    ext x
    rw [Set.mem_iUnion]
    change (¬IsMeagre {g : G | g ∈ U ∧ g • x ∈ A}) ↔ ∃ g : U, (g : G) • x ∈ A
    constructor
    · intro hx
      by_contra! h
      exact hx (by
        have hEmpty : {g : G | g ∈ U ∧ g • x ∈ A} = ∅ := by
          ext g
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hg ↦ h ⟨g, hg.1⟩ hg.2
        rw [hEmpty]
        exact IsMeagre.empty)
    · rintro ⟨g, hg⟩
      exact not_isMeagre_of_isOpen (hU.inter (hA.preimage (continuous_id.smul continuous_const)))
        ⟨g, g.property, hg⟩
  rw [hDelta]
  exact isOpen_iUnion fun _ ↦ hA.preimage (continuous_const.smul continuous_id)

/-- A closed section which is nonmeagre on an open parameter contains a nonempty open
subset of that parameter. -/
theorem exists_open_subset_of_nonmeagre_inter_closed {G : Type*} [TopologicalSpace G]
    [BaireSpace G] {U C : Set G} (hU : IsOpen U) (hC : IsClosed C)
    (h : ¬IsMeagre (U ∩ C)) :
    ∃ V : Set G, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ C := by
  have hCM : BaireMeasurableSet C := by
    simpa only [compl_compl] using hC.isOpen_compl.baireMeasurableSet.compl
  obtain ⟨B, hB, hBne, hBT⟩ := exists_open_of_baireMeasurable_nonmeagre
    (hU.baireMeasurableSet.inter hCM) h
  have hBUne : (B ∩ U).Nonempty := by
    by_contra hDisjoint
    apply not_isMeagre_of_isOpen hB hBne
    apply hBT.mono
    intro g hg
    exact ⟨hg, fun hUC ↦ hDisjoint ⟨g, hg, hUC.1⟩⟩
  refine ⟨B ∩ U, hB.inter hU, hBUne, inter_subset_right, ?_⟩
  intro g hg
  by_contra hgC
  have hSubset : B ∩ Cᶜ ⊆ B \ (U ∩ C) := by
    intro p hp
    exact ⟨hp.1, fun hUC ↦ hp.2 hUC.2⟩
  have hMeagre : IsMeagre (B ∩ Cᶜ) := hBT.mono hSubset
  exact (not_isMeagre_of_isOpen (hB.inter hC.isOpen_compl) ⟨g, hg.1, hgC⟩) hMeagre

end VaughtTransforms

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Claim 3.2 of the Farah–Solecki argument at the actual first-step constructor.
The old stage is any ambient Polish group, and the source acts by intrinsic left translation. -/
theorem soleckiFirst_isOpen_delta_of_isClosed (H : PolishSubgroup G) (U : Set H.subgroup)
    {A : Set G} (hA : IsClosed A) :
    let K := soleckiFirstPolishSubgroup H
    letI : TopologicalSpace H.subgroup := H.topology
    letI : TopologicalSpace K.subgroup := K.topology
    letI : MulAction H.subgroup G := H.intrinsicLeftAction
    IsOpen U → IsOpen (K.subgroup.subtype ⁻¹' VaughtTransforms.delta U A) := by
  let K := soleckiFirstPolishSubgroup H
  let : TopologicalSpace H.subgroup := H.topology
  let : PolishSpace H.subgroup := H.polish
  let : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let : TopologicalSpace K.subgroup := K.topology
  let : MulAction H.subgroup G := H.intrinsicLeftAction
  change IsOpen U → IsOpen (K.subgroup.subtype ⁻¹' VaughtTransforms.delta U A)
  intro hU
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let C : Set H.subgroup := (fun h : H.subgroup ↦ (h : G) * (x : G)) ⁻¹' A
  have hC : IsClosed C := hA.preimage ((PolishSubgroup.continuous_inclusion H).mul continuous_const)
  obtain ⟨V, hV, ⟨v, hv⟩, hVU, hVC⟩ :=
    VaughtTransforms.exists_open_subset_of_nonmeagre_inter_closed hU hC hx
  let e : H.subgroup ≃ₜ H.subgroup := Homeomorph.mulLeft v
  have hN : e ⁻¹' V ∈ 𝓝 (1 : H.subgroup) :=
    (hV.preimage e.continuous).mem_nhds (by simpa [e] using hv)
  obtain ⟨W, hW, hOne, hWW⟩ := exists_open_nhds_one_split hN
  let P : Set H.subgroup := e '' W
  have hP : IsOpen P := e.isOpenMap W hW
  have hPne : P.Nonempty := ⟨e 1, 1, hOne, rfl⟩
  have hProd (p : H.subgroup) (hp : p ∈ P) (w : H.subgroup) (hw : w ∈ W) : p * w ∈ V := by
    obtain ⟨q, hq, rfl⟩ := hp
    change (v * q) * w ∈ V
    rw [mul_assoc]
    exact hWW q hq w hw
  refine (soleckiFirstPolishSubgroup_hasBasis H x).mem_iff.mpr ⟨W, ⟨hW, hOne⟩, ?_⟩
  intro y hy
  have hPgood : ∀ p ∈ P, (p : G) * (y : G) ∈ A := by
    intro p hp
    have hClosed : IsClosed ((fun z : G ↦ (p : G) * z) ⁻¹' A) :=
      hA.preimage (continuous_const.mul continuous_id)
    apply closure_minimal ?_ hClosed hy
    rintro _ ⟨w, hw, rfl⟩
    have hpw := hVC (hProd p hp w hw)
    change (p : G) * (w : G) * (x : G) ∈ A at hpw
    change (p : G) * ((w : G) * (x : G)) ∈ A
    simpa only [mul_assoc] using hpw
  change ¬IsMeagre {p : H.subgroup | p ∈ U ∧ (p : G) * (y : G) ∈ A}
  intro hMeagre
  apply not_isMeagre_of_isOpen hP hPne
  apply hMeagre.mono
  intro p hp
  have hpU : p ∈ U := hVU (by simpa only [mul_one] using hProd p hp 1 hOne)
  exact ⟨hpU, hPgood p hp⟩

end Papers.ComplexityPolishSubgroups20261115
