module
public import Mathlib.GroupTheory.Schreier
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compact derived closure in finite extensions of FC-minus groups

The main lemma bounds mixed commutators by finitely many compact commutator-image
subgroups and applies Mathlib's Schur theorem after a compact normal quotient.
-/

@[expose] public section
universe u

open scoped commutatorElement Pointwise
namespace Toolkit.Tricks.Topology.StructuralSupport

theorem finite_commutator_of_center_finiteIndex
    (G : Type u) [Group G] [(Subgroup.center G).FiniteIndex] : Finite (commutator G) := by
  classical
  let Q := G ⧸ Subgroup.center G
  let rep : Q → G := fun q ↦ Classical.choose (QuotientGroup.mk'_surjective _ q)
  have hrep (q : Q) : QuotientGroup.mk' _ (rep q) = q :=
    Classical.choose_spec (QuotientGroup.mk'_surjective _ q)
  have hfinite : (commutatorSet G).Finite := by
    apply (Set.finite_range (fun p : Q × Q ↦ ⁅rep p.1, rep p.2⁆)).subset
    rintro x ⟨a, b, rfl⟩
    let qa : Q := QuotientGroup.mk' _ a
    let qb : Q := QuotientGroup.mk' _ b
    obtain ⟨za, hza, hzaeq⟩ :=
      (QuotientGroup.mk'_eq_mk' _).mp (hrep qa)
    obtain ⟨zb, hzb, hzbeq⟩ :=
      (QuotientGroup.mk'_eq_mk' _).mp (hrep qb)
    refine ⟨(qa, qb), ?_⟩
    have hza_comm : Commute za b := (Subgroup.mem_center_iff.mp hza b).symm
    have hzb_comm : Commute (rep qa) zb := Subgroup.mem_center_iff.mp hzb (rep qa)
    rw [← hzaeq, commutatorElement_mul_left_eq_conj_mul,
      hza_comm.commutator_eq]
    simp only [mul_one, mul_inv_cancel, one_mul]
    rw [← hzbeq, commutatorElement_mul_right_eq_mul_conj, hzb_comm.commutator_eq]
    simp
  have : Finite (commutatorSet G) := hfinite.to_subtype
  infer_instance

theorem compact_derived_of_compactNormal_finite_quotient_derived
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (C : Subgroup G) [C.Normal] (hC : IsCompact (C : Set G))
    [Finite (commutator (G ⧸ C))] :
    IsCompact (closure (commutator G : Set G)) := by
  classical
  let D : Subgroup (G ⧸ C) := commutator (G ⧸ C)
  let rep : D → G := fun d ↦ Classical.choose (QuotientGroup.mk'_surjective C d.1)
  have hrep (d : D) : QuotientGroup.mk' C (rep d) = d.1 :=
    Classical.choose_spec (QuotientGroup.mk'_surjective C d.1)
  let bound : Set G := ⋃ d : D, (fun c : G ↦ rep d * c) '' (C : Set G)
  have hbound : IsCompact bound :=
    isCompact_iUnion (fun d ↦ hC.image (continuous_const.mul continuous_id))
  have hcover : (commutator G : Set G) ⊆ bound := by
    intro g hg
    have hqg : QuotientGroup.mk' C g ∈ D := by
      have hm : (commutator G).map (QuotientGroup.mk' C) ≤ commutator (G ⧸ C) := by
        rw [map_commutator_eq, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective C),
          ← commutator_def]
      exact hm (Subgroup.mem_map_of_mem _ hg)
    let d : D := ⟨QuotientGroup.mk' C g, hqg⟩
    obtain ⟨c, hc, hcg⟩ := (QuotientGroup.mk'_eq_mk' C).mp (hrep d)
    exact Set.mem_iUnion.mpr ⟨d, ⟨c, hc, hcg⟩⟩
  exact hbound.of_isClosed_subset isClosed_closure (closure_minimal hcover hbound.isClosed)


theorem compact_finset_sup_subgroups
    {A ι : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (s : Finset ι) (K : ι → Subgroup A) (hK : ∀ i ∈ s, IsCompact (K i : Set A)) :
    IsCompact ((s.sup K : Subgroup A) : Set A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Subgroup.mul_normal]
    exact (hK i (by simp)).mul (ih (fun j hj ↦ hK j (by simp [hj])))

theorem compact_derived_of_closed_normal_abelian_finiteIndex_fc
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hNclosed : IsClosed (N : Set G)) (hNcomm : ∀ x y : N, x * y = y * x)
    (hFC : ∀ r : G, IsCompact (closure (Set.range (fun g : G ↦ g * r * g⁻¹)))) :
    IsCompact (closure (commutator G : Set G)) := by
  classical
  let nGroup : Group N := inferInstance
  let : CommGroup N := { nGroup with mul_comm := hNcomm }
  let Q := G ⧸ N
  let rep : Q → G := fun q ↦ Classical.choose (QuotientGroup.mk'_surjective N q)
  have hrep (q : Q) : QuotientGroup.mk' N (rep q) = q :=
    Classical.choose_spec (QuotientGroup.mk'_surjective N q)
  let conj (r : G) : N →* N :=
    { toFun := fun n ↦ ⟨r * n * r⁻¹,
        (inferInstance : N.Normal).conj_mem (n : G) n.property r⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by intro x y; apply Subtype.ext; simp [mul_assoc] }
  let delta (r : G) : N →* N :=
    { toFun := fun n ↦ n * (conj r n)⁻¹
      map_one' := by simp
      map_mul' := by
        intro x y
        rw [map_mul, mul_inv_rev]
        ac_rfl }
  have hdelta (r : G) (n : N) : ((delta r n : N) : G) = ⁅(n : G), r⁆ := by
    simp [delta, conj, commutatorElement_def, mul_assoc]
  let K (q : Q) : Subgroup N := (delta (rep q)).range.topologicalClosure
  have hK (q : Q) : IsCompact (K q : Set N) := by
    let B : Set G := closure (Set.range (fun g : G ↦ g * rep q * g⁻¹)) * {(rep q)⁻¹}
    have hB : IsCompact B := (hFC (rep q)).mul isCompact_singleton
    have hpre : IsCompact ((Subtype.val : N → G) ⁻¹' B) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage
        (by rw [Subtype.range_val_subtype]; exact hNclosed) hB
    apply hpre.of_isClosed_subset isClosed_closure
    apply closure_minimal ?_ (hB.isClosed.preimage continuous_subtype_val)
    rintro x ⟨n, rfl⟩
    change (delta (rep q) n : G) ∈ B
    rw [hdelta, commutatorElement_def]
    exact Set.mem_mul.mpr ⟨n * rep q * (n : G)⁻¹,
      subset_closure ⟨(n : G), rfl⟩, (rep q)⁻¹, by simp, rfl⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  let J : Subgroup N := Finset.univ.sup K
  have hJ : IsCompact (J : Set N) :=
    compact_finset_sup_subgroups Finset.univ K (fun q _ ↦ hK q)
  let E : Subgroup G := J.map N.subtype
  have hE : IsCompact (E : Set G) := hJ.image continuous_subtype_val
  let D : Subgroup G := (⁅N, (⊤ : Subgroup G)⁆).topologicalClosure
  have hDle : D ≤ E := by
    apply closure_minimal ?_ hE.isClosed
    apply Subgroup.commutator_le.mpr
    intro n hn g _
    let q : Q := QuotientGroup.mk' N g
    obtain ⟨z, hz, hzg⟩ := (QuotientGroup.mk'_eq_mk' N).mp (hrep q)
    have hnz : Commute n z := congrArg Subtype.val (hNcomm ⟨n, hn⟩ ⟨z, hz⟩)
    have heq : ⁅n, g⁆ = ((delta (rep q) ⟨n, hn⟩ : N) : G) := by
      rw [hdelta, ← hzg, commutatorElement_mul_right_eq_mul_conj, hnz.commutator_eq]
      simp
    rw [heq]
    change N.subtype (delta (rep q) ⟨n, hn⟩) ∈ J.map N.subtype
    apply Subgroup.mem_map_of_mem N.subtype
    change delta (rep q) ⟨n, hn⟩ ∈ Finset.univ.sup K
    apply (Finset.le_sup (f := K) (Finset.mem_univ q))
    apply (delta (rep q)).range.le_topologicalClosure
    exact ⟨⟨n, hn⟩, rfl⟩
  have hD : IsCompact (D : Set G) := hE.of_isClosed_subset isClosed_closure hDle
  have : D.Normal := Subgroup.is_normal_topologicalClosure _
  let q : G →* G ⧸ D := QuotientGroup.mk' D
  have hNcenter : N.map q ≤ Subgroup.center (G ⧸ D) := by
    rintro x ⟨n, hn, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D y
    apply (commutatorElement_eq_one_iff_mul_comm.mp ?_).symm
    rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact (⁅N, (⊤ : Subgroup G)⁆).le_topologicalClosure
      (Subgroup.commutator_mem_commutator hn (Subgroup.mem_top _))
  have : (N.map q).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := N))
      (N.index_map_dvd (QuotientGroup.mk'_surjective D))⟩
  have : (Subgroup.center (G ⧸ D)).FiniteIndex := Subgroup.finiteIndex_of_le hNcenter
  have : Finite (commutator (G ⧸ D)) := finite_commutator_of_center_finiteIndex _
  exact compact_derived_of_compactNormal_finite_quotient_derived D hD


theorem quotient_compact_isProperMap
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (C : Subgroup G) [C.Normal] (hC : IsCompact (C : Set G)) :
    IsProperMap (QuotientGroup.mk' C) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hC, ?_⟩
  intro x
  obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective C x
  have heq : (QuotientGroup.mk' C) ⁻¹' {QuotientGroup.mk' C r} =
      (fun c : G ↦ r * c) '' (C : Set G) := by
    ext g
    constructor
    · intro hg
      obtain ⟨c, hc, hcg⟩ := (QuotientGroup.mk'_eq_mk' C).mp (Set.mem_singleton_iff.mp hg).symm
      exact ⟨c, hc, hcg⟩
    · rintro ⟨c, hc, rfl⟩
      simp [(QuotientGroup.eq_one_iff c).mpr hc]
  rw [heq]
  exact hC.image (continuous_const.mul continuous_id)

theorem compact_derived_of_compactNormal_quotient_compactDerived
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (C : Subgroup G) [C.Normal] (hC : IsCompact (C : Set G))
    (hQuot : IsCompact (closure (commutator (G ⧸ C) : Set (G ⧸ C)))) :
    IsCompact (closure (commutator G : Set G)) := by
  have hpre := (quotient_compact_isProperMap C hC).isCompact_preimage hQuot
  apply hpre.of_isClosed_subset isClosed_closure
  apply closure_minimal ?_ (isClosed_closure.preimage QuotientGroup.continuous_mk)
  intro g hg
  apply subset_closure
  have hm : (commutator G).map (QuotientGroup.mk' C) ≤ commutator (G ⧸ C) := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective C),
      ← commutator_def]
  exact hm (Subgroup.mem_map_of_mem _ hg)

theorem compact_derived_of_closed_normal_compactDerived_finiteIndex_fc
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hNclosed : IsClosed (N : Set G))
    (hNcomm : IsCompact (closure (commutator N : Set N)))
    (hFC : ∀ r : G, IsCompact (closure (Set.range (fun g : G ↦ g * r * g⁻¹)))) :
    IsCompact (closure (commutator G : Set G)) := by
  let C0 : Subgroup G := (commutator N).topologicalClosure.map N.subtype
  have hC0 : IsCompact (C0 : Set G) := hNcomm.image continuous_subtype_val
  let C : Subgroup G := (⁅N, N⁆).topologicalClosure
  have hC0le : ⁅N, N⁆ ≤ C0 := by
    rw [← N.map_subtype_commutator]
    rintro x ⟨n, hn, rfl⟩
    exact Subgroup.mem_map_of_mem N.subtype ((commutator N).le_topologicalClosure hn)
  have hCle : C ≤ C0 := closure_minimal hC0le hC0.isClosed
  have hC : IsCompact (C : Set G) := hC0.of_isClosed_subset isClosed_closure hCle
  have : C.Normal := Subgroup.is_normal_topologicalClosure _
  have : IsClosed (C : Set G) := isClosed_closure
  let q : G →* G ⧸ C := QuotientGroup.mk' C
  let A : Subgroup (G ⧸ C) := N.map q
  have hAclosed : IsClosed (A : Set (G ⧸ C)) :=
    QuotientGroup.isClosedMap_coe hC (N : Set G) hNclosed
  have : A.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective C)
  have : A.FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := N))
      (N.index_map_dvd (QuotientGroup.mk'_surjective C))⟩
  have hAcomm (x y : A) : x * y = y * x := by
    obtain ⟨n, hn, hnx⟩ := x.property
    obtain ⟨m, hm, hmy⟩ := y.property
    apply Subtype.ext
    change (x : G ⧸ C) * y = y * x
    rw [← hnx, ← hmy]
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact (⁅N, N⁆).le_topologicalClosure (Subgroup.commutator_mem_commutator hn hm)
  have hQFC (r : G ⧸ C) :
      IsCompact (closure (Set.range (fun g : G ⧸ C ↦ g * r * g⁻¹))) := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective C r
    have hb := (hFC r).image (QuotientGroup.continuous_mk (N := C))
    apply hb.of_isClosed_subset isClosed_closure
    apply closure_minimal ?_ hb.isClosed
    rintro x ⟨g, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C g
    exact ⟨g * r * g⁻¹, subset_closure ⟨g, rfl⟩, by simp⟩
  exact compact_derived_of_compactNormal_quotient_compactDerived C hC
    (compact_derived_of_closed_normal_abelian_finiteIndex_fc A hAclosed hAcomm hQFC)

end Toolkit.Tricks.Topology.StructuralSupport
