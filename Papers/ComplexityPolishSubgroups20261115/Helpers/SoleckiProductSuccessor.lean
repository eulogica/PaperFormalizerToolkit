module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiProductFirst

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace PolishSubgroup Solecki

noncomputable section

variable {ι : Type*} [Countable ι] {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, PolishSpace (G i)]

namespace PolishSubgroup

/-- The coordinate product equivalence is multiplicative as well as a
homeomorphism for the canonical Polish topology. -/
def countableProductMulEquiv (B : ∀ i, PolishSubgroup (G i)) :
    (∀ i, (B i).subgroup) ≃* (countableProduct B).subgroup :=
  MonoidHom.ofInjective (countableProductInclusion_injective B)

@[simp] theorem coe_countableProductMulEquiv_apply (B : ∀ i, PolishSubgroup (G i))
    (x : ∀ i, (B i).subgroup) :
    ((countableProductMulEquiv B x : (countableProduct B).subgroup) : ∀ i, G i) =
      fun i ↦ (x i : G i) :=
  MonoidHom.ofInjective_apply (countableProductInclusion_injective B)

theorem countableProductMulEquiv_apply_eq_homeomorph (B : ∀ i, PolishSubgroup (G i))
    (x : ∀ i, (B i).subgroup) :
    countableProductMulEquiv B x = countableProductHomeomorph B x :=
  Subtype.ext ((coe_countableProductMulEquiv_apply B x).trans
    (coe_countableProductHomeomorph_apply B x).symm)

theorem continuous_countableProductMulEquiv (B : ∀ i, PolishSubgroup (G i)) :
    @Continuous _ _ (intrinsicPiTopology B) (countableProduct B).topology
      (countableProductMulEquiv B) := by
  let : TopologicalSpace (∀ i, (B i).subgroup) := intrinsicPiTopology B
  let : TopologicalSpace (countableProduct B).subgroup := (countableProduct B).topology
  exact (countableProductHomeomorph B).continuous.congr
    (fun x ↦ (countableProductMulEquiv_apply_eq_homeomorph B x).symm)

theorem continuous_countableProductMulEquiv_symm (B : ∀ i, PolishSubgroup (G i)) :
    @Continuous _ _ (countableProduct B).topology (intrinsicPiTopology B)
      (countableProductMulEquiv B).symm := by
  let : TopologicalSpace (∀ i, (B i).subgroup) := intrinsicPiTopology B
  let : TopologicalSpace (countableProduct B).subgroup := (countableProduct B).topology
  have hSymm (y : (countableProduct B).subgroup) :
      (countableProductHomeomorph B).symm y = (countableProductMulEquiv B).symm y := by
    apply (countableProductMulEquiv B).injective
    rw [countableProductMulEquiv_apply_eq_homeomorph B
        ((countableProductHomeomorph B).symm y), Homeomorph.apply_symm_apply,
      MulEquiv.apply_symm_apply]
  exact (countableProductHomeomorph B).symm.continuous.congr hSymm

end PolishSubgroup

private theorem firstCarrier_mulEquiv_iff
    {X Y : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [PolishSpace X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [PolishSpace Y]
    (H : PolishSubgroup X) (K : PolishSubgroup Y) (e : X ≃* Y)
    (he : Continuous e) (hInv : Continuous e.symm)
    (hPair : ∀ x, e x ∈ K.subgroup ↔ x ∈ H.subgroup) (x : X) :
    e x ∈ firstCarrier K ↔ x ∈ firstCarrier H := by
  have hMap : MapsTo e (H.subgroup : Set X) (K.subgroup : Set Y) :=
    fun x hx ↦ (hPair x).mpr hx
  have hMapInv : MapsTo e.symm (K.subgroup : Set Y) (H.subgroup : Set X) := by
    intro y hy
    exact (hPair (e.symm y)).mp ((e.apply_symm_apply y).symm ▸ hy)
  constructor
  · intro hx
    have h := firstCarrier_mapsTo K H e.symm.toMonoidHom
      (K.restrictHom H e.symm.toMonoidHom hMapInv) hInv
      (K.continuous_restrictHom H e.symm.toMonoidHom hInv hMapInv)
      (fun _ ↦ rfl) hx
    change e.symm (e x) ∈ firstCarrier H at h
    rwa [e.symm_apply_apply] at h
  · intro hx
    exact firstCarrier_mapsTo H K e.toMonoidHom (H.restrictHom K e.toMonoidHom hMap) he
      (H.continuous_restrictHom K e.toMonoidHom he hMap) (fun _ ↦ rfl) hx

/-- Taking the first stage inside a product of intermediate subgroups
agrees with taking it inside the intermediate subgroups coordinatewise. -/
theorem mem_firstInIntermediate_countableProduct (H B : ∀ i, PolishSubgroup (G i))
    (h : ∀ i, (H i).subgroup ≤ (B i).subgroup) (x : ∀ i, G i) :
    x ∈ firstInIntermediate (countableProduct H) (countableProduct B)
      (countableProduct_mono H h) ↔
      ∀ i, x i ∈ firstInIntermediate (H i) (B i) (h i) := by
  let Hb := countableProduct H
  let Bb := countableProduct B
  let hb := countableProduct_mono H h
  let (i : ι) : TopologicalSpace (B i).subgroup := (B i).topology
  let (i : ι) : IsTopologicalGroup (B i).subgroup := (B i).topologicalGroup
  let (i : ι) : PolishSpace (B i).subgroup := (B i).polish
  let : TopologicalSpace Bb.subgroup := Bb.topology
  let : IsTopologicalGroup Bb.subgroup := Bb.topologicalGroup
  let : PolishSpace Bb.subgroup := Bb.polish
  let Q := Hb.inIntermediate Bb hb
  let P (i : ι) := (H i).inIntermediate (B i) (h i)
  let R := countableProduct P
  let e := countableProductMulEquiv B
  have hPair (w : ∀ i, (B i).subgroup) : e w ∈ Q.subgroup ↔ w ∈ R.subgroup := by
    refine (Hb.mem_inIntermediate Bb hb (e w)).trans ?_
    rw [show ((e w : Bb.subgroup) : ∀ i, G i) = (fun i ↦ (w i : G i)) from
      coe_countableProductMulEquiv_apply B w]
    exact (mem_countableProduct H _).trans
      ((forall_congr' fun i ↦ ((H i).mem_inIntermediate (B i) (h i) (w i)).symm).trans
        (mem_countableProduct P w).symm)
  have hTransfer (w : ∀ i, (B i).subgroup) :
      e w ∈ firstCarrier Q ↔ w ∈ firstCarrier R :=
    firstCarrier_mulEquiv_iff R Q e (continuous_countableProductMulEquiv B)
      (continuous_countableProductMulEquiv_symm B) hPair w
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, rfl⟩ := e.surjective y
    have hxQ : e w ∈ firstCarrier Q := by
      change e w ∈ ((soleckiFirstPolishSubgroup Q).subgroup : Set Bb.subgroup) at hy
      rwa [soleckiFirstPolishSubgroup_carrier] at hy
    have hxR := (mem_firstCarrier_countableProduct P w).mp ((hTransfer w).mp hxQ)
    intro i
    have hwi : w i ∈ (soleckiFirstPolishSubgroup (P i)).subgroup := by
      change w i ∈ ((soleckiFirstPolishSubgroup (P i)).subgroup : Set (B i).subgroup)
      rw [soleckiFirstPolishSubgroup_carrier]
      exact hxR i
    exact ⟨w i, hwi, (congrFun (coe_countableProductMulEquiv_apply B w) i).symm⟩
  · intro hx
    have hVec (i : ι) : ∃ y : (B i).subgroup,
        y ∈ (soleckiFirstPolishSubgroup (P i)).subgroup ∧ (y : G i) = x i := hx i
    choose w hw hEval using hVec
    have hwP (i : ι) : w i ∈ firstCarrier (P i) := by
      have hwi : w i ∈ ((soleckiFirstPolishSubgroup (P i)).subgroup : Set (B i).subgroup) := hw i
      rwa [soleckiFirstPolishSubgroup_carrier] at hwi
    have hxR := (mem_firstCarrier_countableProduct P w).mpr hwP
    have hxQ := (hTransfer w).mpr hxR
    have hwQ : e w ∈ (soleckiFirstPolishSubgroup Q).subgroup := by
      change e w ∈ ((soleckiFirstPolishSubgroup Q).subgroup : Set Bb.subgroup)
      rwa [soleckiFirstPolishSubgroup_carrier]
    exact ⟨e w, hwQ, (coe_countableProductMulEquiv_apply B w).trans (funext hEval)⟩

end

end Papers.ComplexityPolishSubgroups20261115
