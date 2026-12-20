module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiIntermediateSubgroups
public import Papers.ComplexityPolishSubgroups20261115.TLemmaCharacterizeSolecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology BorelHierarchy

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Apply the first-stage criterion inside a given Polish subgroup. Density
and translated closure refer to the intrinsic topologies on the original
subgroups and to their literal inclusion maps into the intermediate group. -/
theorem firstInIntermediate_eq_of_closure_neighborhoods
    (N H B : PolishSubgroup G) (hNH : N.subgroup ≤ H.subgroup) (hHB : H.subgroup ≤ B.subgroup)
    (hDense : @Dense H.subgroup H.topology {x : H.subgroup | (x : G) ∈ N.subgroup})
    (hClosure : ∀ V : Set N.subgroup, @IsOpen N.subgroup N.topology V → 1 ∈ V →
      ∃ W : Set H.subgroup, @IsOpen H.subgroup H.topology W ∧ 1 ∈ W ∧
        ∀ x ∈ W, PolishSubgroup.inclusion hHB x ∈ @closure B.subgroup B.topology
          (PolishSubgroup.inclusion (hNH.trans hHB) '' V))
    (hPi : @IsPi B.subgroup B.topology 3 {x : B.subgroup | (x : G) ∈ H.subgroup}) :
    firstInIntermediate N B (hNH.trans hHB) = H.subgroup := by
  let _ : TopologicalSpace N.subgroup := N.topology
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : TopologicalSpace B.subgroup := B.topology
  let _ : IsTopologicalGroup B.subgroup := B.topologicalGroup
  let _ : PolishSpace B.subgroup := B.polish
  let hNB := hNH.trans hHB
  let Q := N.inIntermediate B hNB
  let R := H.inIntermediate B hHB
  let _ : TopologicalSpace Q.subgroup := Q.topology
  let _ : TopologicalSpace R.subgroup := R.topology
  let eN := N.intermediateHomeomorph B hNB
  let eH := H.intermediateHomeomorph B hHB
  have hN (x : N.subgroup) : (eN x : B.subgroup) = PolishSubgroup.inclusion hNB x :=
    N.coe_intermediateHomeomorph B hNB x
  have hH (x : H.subgroup) : (eH x : B.subgroup) = PolishSubgroup.inclusion hHB x :=
    H.coe_intermediateHomeomorph B hHB x
  have hQ (x : B.subgroup) : x ∈ Q.subgroup ↔ (x : G) ∈ N.subgroup :=
    N.mem_inIntermediate B hNB x
  have hR (x : B.subgroup) : x ∈ R.subgroup ↔ (x : G) ∈ H.subgroup :=
    H.mem_inIntermediate B hHB x
  have hQR : Q.subgroup ≤ R.subgroup := fun x hx ↦ (hR x).2 (hNH ((hQ x).1 hx))
  have hRangeDense :
      Dense (range (PolishSubgroup.inclusion (H := Q) (K := R) hQR)) := by
    apply (eH.surjective.denseRange.dense_image eH.continuous hDense).mono
    rintro _ ⟨x, hx, rfl⟩
    have hxQ : (eH x : B.subgroup) ∈ Q.subgroup := by
      apply (hQ _).2
      rw [hH]
      exact hx
    exact ⟨⟨eH x, hxQ⟩, Subtype.ext rfl⟩
  have hPiR : IsPi B.subgroup 3 (R.subgroup : Set B.subgroup) := by
    have heq : (R.subgroup : Set B.subgroup) = {x : B.subgroup | (x : G) ∈ H.subgroup} :=
      Set.ext hR
    rwa [heq]
  have hNeighborhood (U : Set Q.subgroup) (hU : IsOpen U) (hOne : 1 ∈ U) :
      {x : R.subgroup | (x : B.subgroup) ∈ Solecki.ambientClosure Q U} ∈
        𝓝 (1 : R.subgroup) := by
    let V := eN ⁻¹' U
    have hV : IsOpen V := hU.preimage eN.continuous
    have hNOne : eN (1 : N.subgroup) = 1 := by
      apply Subtype.ext
      rw [hN, map_one]
      rfl
    have hHOne : eH (1 : H.subgroup) = 1 := by
      apply Subtype.ext
      rw [hH, map_one]
      rfl
    have hVOne : 1 ∈ V := by change eN 1 ∈ U; rwa [hNOne]
    obtain ⟨W, hW, hWOne, hWin⟩ := hClosure V hV hVOne
    have hImage :
        (fun x : Q.subgroup ↦ (x : B.subgroup)) '' U = PolishSubgroup.inclusion hNB '' V := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨eN.symm x, ?_, ?_⟩
        · change eN (eN.symm x) ∈ U
          rwa [eN.apply_symm_apply]
        · rw [← hN, eN.apply_symm_apply]
      · rintro ⟨x, hx, rfl⟩
        exact ⟨eN x, hx, hN x⟩
    have hImageOpen : IsOpen (eH '' W) := eH.isOpenMap W hW
    refine mem_of_superset (hImageOpen.mem_nhds ⟨1, hWOne, hHOne⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    change (eH x : B.subgroup) ∈ closure ((fun x : Q.subgroup ↦ (x : B.subgroup)) '' U)
    rw [hH, hImage]
    exact hWin x hx
  have hFirst := (characterize_solecki Q R hQR hRangeDense hNeighborhood).2.2 hPiR
  change (soleckiFirstPolishSubgroup Q).subgroup.map B.subgroup.subtype = H.subgroup
  rw [← hFirst]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hR y).1 hy
  · intro hx
    let y : B.subgroup := ⟨x, hHB hx⟩
    exact ⟨y, (hR y).2 hx, rfl⟩

end Papers.ComplexityPolishSubgroups20261115
