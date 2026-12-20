module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.AutomaticContinuity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel
public import Mathlib.Tactic.TFAE
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open BorelHierarchy Filter Set Topology

section

variable {G : Type*} [Group G]

/-- Ambient left translation, expressed using the inverse homeomorphism. -/
def localLeftTranslate (d : G) (S : Set G) : Set G :=
  (fun x ↦ d⁻¹ * x) ⁻¹' S

theorem localLeftTranslate_eq_image (d : G) (S : Set G) :
    localLeftTranslate d S = (fun x ↦ d * x) '' S := by
  ext x
  constructor
  · intro hx
    exact ⟨d⁻¹ * x, hx, mul_inv_cancel_left d x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [localLeftTranslate] using hy

variable [TopologicalSpace G] [IsTopologicalGroup G]

private theorem isClosed_localLeftTranslate (d : G) {S : Set G} (hS : IsClosed S) :
    IsClosed (localLeftTranslate d S) :=
  hS.preimage (continuous_const.mul continuous_id)

private theorem isGδ_localLeftTranslate (d : G) {S : Set G} (hS : IsGδ S) :
    IsGδ (localLeftTranslate d S) :=
  IsGδ.preimage (continuous_const.mul continuous_id) hS

variable [PolishSpace G]

/-- The closure in the ambient group of the given intrinsic neighborhood. -/
def localClosure (H : PolishSubgroup G) (V : Set H.subgroup) : Set G :=
  closure ((fun x : H.subgroup ↦ (x : G)) '' V)

/-- The union of the actual left translates of the ambient closure by elements of `D`. -/
-- @node: def:local-translate-sets
def localTranslateUnion (H : PolishSubgroup G) (D : Set H.subgroup) (K : Set G) : Set G :=
  ⋃ d : D, localLeftTranslate (d.val : G) K

/-- The ambient factor used to pass from a local `Gδ` trace to the whole subgroup. -/
def localGδWitness (H : PolishSubgroup G) (D : Set H.subgroup) (K U : Set G) : Set G :=
  ⋂ d : D, (localLeftTranslate (d.val : G) K)ᶜ ∪ localLeftTranslate (d.val : G) U

end

private theorem isGδ_iff_piTwo {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsGδ S ↔ IsPi X 2 S := by
  rw [IsPi, isSigma_two_iff_exists_closed]
  constructor
  · intro hGδ
    obtain ⟨U, hU, hS⟩ := hGδ.eq_iInter_nat
    refine ⟨fun n ↦ (U n)ᶜ, fun n ↦ (hU n).isClosed_compl, ?_⟩
    rw [hS, compl_iInter]
  · rintro ⟨F, hF, hS⟩
    refine isGδ_iff_eq_iInter_nat.mpr ⟨fun n ↦ (F n)ᶜ, fun n ↦ (hF n).isOpen_compl, ?_⟩
    rw [← compl_iUnion, ← hS, compl_compl]

private theorem exists_ambient_isGδ {X : Type*} [TopologicalSpace X] {S : Set X}
    {A : Set S} (hA : IsGδ A) : ∃ U : Set X, IsGδ U ∧ Subtype.val ⁻¹' U = A := by
  classical
  obtain ⟨V, hV, hA⟩ := hA.eq_iInter_nat
  have hLift (n : ℕ) : ∃ U : Set X, IsOpen U ∧ Subtype.val ⁻¹' U = V n :=
    isOpen_induced_iff.mp (hV n)
  choose U hU hEq using hLift
  exact ⟨⋂ n, U n, IsGδ.iInter_of_isOpen hU, by simp only [preimage_iInter, hEq, hA]⟩

/-- Proposition 6.1. The basis and density refer to the intrinsic topology; the closures
and the two relative `Gδ` assertions use the ambient and ambient-subspace topologies. -/
-- @node: prop:prop-local
lemma prop_local {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] (H : PolishSubgroup G) (V : ℕ → Set H.subgroup) (D : Set H.subgroup)
    (hV : (@nhds H.subgroup H.topology 1).HasBasis (fun _ ↦ True) V)
    (hD : D.Countable) (hDense : @Dense H.subgroup H.topology D) :
    (∀ n, IsSigma G 2 (localTranslateUnion H D (localClosure H (V n))) ∧
      (H.subgroup : Set G) ⊆ localTranslateUnion H D (localClosure H (V n))) ∧
    List.TFAE
      [IsDifferencePi G 2 (H.subgroup : Set G),
        ∃ n, IsGδ (Subtype.val ⁻¹' (H.subgroup : Set G) : Set (localClosure H (V n))),
        ∃ n, IsGδ (Subtype.val ⁻¹' (H.subgroup : Set G) :
          Set (localTranslateUnion H D (localClosure H (V n))))] := by
  classical
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : PolishSpace H.subgroup := H.polish
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ : Countable D := hD.to_subtype
  let _ : Nonempty D := hDense.nonempty.to_subtype
  let K (n : ℕ) := localClosure H (V n)
  let P (n : ℕ) := localTranslateUnion H D (K n)
  have hK (n : ℕ) : IsClosed (K n) := isClosed_closure
  have hP (n : ℕ) : IsSigma G 2 (P n) ∧ (H.subgroup : Set G) ⊆ P n := by
    constructor
    · obtain ⟨e, he⟩ := exists_surjective_nat D
      exact isSigma_two_iff_exists_closed.mpr
        ⟨fun j ↦ localLeftTranslate ((e j).val : G) (K n),
          fun j ↦ isClosed_localLeftTranslate _ (hK n),
          (he.iUnion_comp fun d ↦ localLeftTranslate (d.val : G) (K n)).symm⟩
    · intro x hx
      let h : H.subgroup := ⟨x, hx⟩
      have hInterior : (1 : H.subgroup) ∈ interior (V n) :=
        mem_interior_iff_mem_nhds.mpr (hV.mem_iff.mpr ⟨n, trivial, Subset.rfl⟩)
      let W := (fun d : H.subgroup ↦ d⁻¹ * h) ⁻¹' interior (V n)
      have hW : IsOpen W := isOpen_interior.preimage (continuous_inv.mul continuous_const)
      have hWne : W.Nonempty := ⟨h, by simpa [W] using hInterior⟩
      obtain ⟨d, hdW, hdD⟩ := hDense.inter_open_nonempty W hW hWne
      exact mem_iUnion.mpr ⟨⟨d, hdD⟩, subset_closure ⟨d⁻¹ * h, interior_subset hdW, rfl⟩⟩
  refine ⟨hP, ?_⟩
  tfae_have 1 → 2 := by
    rintro ⟨U, B, hU, hB, hEq⟩
    have hUGδ := (isGδ_iff_piTwo U).mpr hU
    obtain ⟨F, hF, hBF⟩ := isSigma_two_iff_exists_closed.mp hB
    have hDecomp : (H.subgroup : Set G) = U ∩ ⋃ j, F j := by
      rw [hEq, Set.sdiff_eq, hBF]
    let F' (j : ℕ) : Set H.subgroup := (fun x : H.subgroup ↦ (x : G)) ⁻¹' F j
    have hClosed (j : ℕ) : IsClosed (F' j) := (hF j).preimage H.continuous_inclusion
    have hCover : ⋃ j, F' j = univ := by
      apply eq_univ_of_forall
      intro x
      have hx : (x : G) ∈ (H.subgroup : Set G) := x.property
      rw [hDecomp] at hx
      simpa only [F', mem_iUnion, mem_preimage] using hx.2
    obtain ⟨j, h₀, hh₀⟩ := nonempty_interior_of_iUnion_of_closed hClosed hCover
    have hOpen : IsOpen ((fun x : H.subgroup ↦ h₀ * x) ⁻¹' interior (F' j)) :=
      isOpen_interior.preimage (continuous_const.mul continuous_id)
    have hNbr : (fun x : H.subgroup ↦ h₀ * x) ⁻¹' interior (F' j) ∈ 𝓝 (1 : H.subgroup) :=
      hOpen.mem_nhds (by simpa using hh₀)
    obtain ⟨n, -, hn⟩ := hV.mem_iff.mp hNbr
    have hContain : K n ⊆ (fun x : G ↦ (h₀ : G) * x) ⁻¹' F j := by
      refine closure_minimal ?_ ((hF j).preimage (continuous_const.mul continuous_id))
      rintro _ ⟨x, hx, rfl⟩
      have hx' : h₀ * x ∈ interior (F' j) := hn hx
      have hxF : h₀ * x ∈ F' j := interior_subset hx'
      exact hxF
    have hRel : (Subtype.val ⁻¹' (H.subgroup : Set G) : Set (K n)) =
        (fun x : K n ↦ (h₀ : G) * (x : G)) ⁻¹' U := by
      ext x
      change (x : G) ∈ (H.subgroup : Set G) ↔ (h₀ : G) * (x : G) ∈ U
      constructor
      · intro hx
        have hm : (h₀ : G) * (x : G) ∈ (H.subgroup : Set G) :=
          H.subgroup.mul_mem h₀.property hx
        rw [hDecomp] at hm
        exact hm.1
      · intro hx
        have hm : (h₀ : G) * (x : G) ∈ (H.subgroup : Set G) := by
          rw [hDecomp]
          exact ⟨hx, mem_iUnion.mpr ⟨j, hContain x.property⟩⟩
        change (x : G) ∈ H.subgroup
        simpa only [inv_mul_cancel_left] using H.subgroup.mul_mem (H.subgroup.inv_mem h₀.property) hm
    exact ⟨n, hRel ▸ IsGδ.preimage (continuous_const.mul continuous_subtype_val) hUGδ⟩
  tfae_have 2 → 3 := by
    rintro ⟨n, hn⟩
    obtain ⟨U, hU, hTrace⟩ := exists_ambient_isGδ hn
    let Q := localGδWitness H D (K n) U
    have hQ : IsGδ Q := IsGδ.iInter fun d ↦
      ((isClosed_localLeftTranslate (d.val : G) (hK n)).isOpen_compl.isGδ).union
        (isGδ_localLeftTranslate (d.val : G) hU)
    have hTraceAt (y : K n) : (y : G) ∈ U ↔ (y : G) ∈ (H.subgroup : Set G) := by
      change y ∈ Subtype.val ⁻¹' U ↔ y ∈ Subtype.val ⁻¹' (H.subgroup : Set G)
      rw [hTrace]
    have hDecomp : (H.subgroup : Set G) = P n ∩ Q := by
      ext x
      constructor
      · intro hx
        refine ⟨(hP n).2 hx, mem_iInter.mpr fun d ↦ ?_⟩
        by_cases hd : x ∈ localLeftTranslate (d.val : G) (K n)
        · have hDx : (d.val : G)⁻¹ * x ∈ (H.subgroup : Set G) :=
            H.subgroup.mul_mem (H.subgroup.inv_mem d.val.property) hx
          exact Or.inr ((hTraceAt ⟨(d.val : G)⁻¹ * x, hd⟩).mpr hDx)
        · exact Or.inl hd
      · rintro ⟨hxP, hxQ⟩
        obtain ⟨d, hd⟩ := mem_iUnion.mp hxP
        have hDxU : (d.val : G)⁻¹ * x ∈ U := (mem_iInter.mp hxQ d).resolve_left (fun h ↦ h hd)
        have hDx := (hTraceAt ⟨(d.val : G)⁻¹ * x, hd⟩).mp hDxU
        change x ∈ H.subgroup
        simpa only [mul_inv_cancel_left] using H.subgroup.mul_mem d.val.property hDx
    have hRel : (Subtype.val ⁻¹' (H.subgroup : Set G) : Set (P n)) = Subtype.val ⁻¹' Q := by
      rw [hDecomp]
      ext x
      exact ⟨And.right, fun hx ↦ ⟨x.property, hx⟩⟩
    exact ⟨n, hRel ▸ IsGδ.preimage continuous_subtype_val hQ⟩
  tfae_have 3 → 1 := by
    rintro ⟨n, hn⟩
    obtain ⟨U, hU, hTrace⟩ := exists_ambient_isGδ hn
    refine ⟨U, (P n)ᶜ, (isGδ_iff_piTwo U).mp hU, ?_, ?_⟩
    · change IsSigma G 2 ((P n)ᶜ)ᶜ
      simpa only [compl_compl] using (hP n).1
    · rw [Set.sdiff_eq, compl_compl]
      ext x
      have hTraceAt (y : P n) : (y : G) ∈ U ↔ (y : G) ∈ (H.subgroup : Set G) := by
        change y ∈ Subtype.val ⁻¹' U ↔ y ∈ Subtype.val ⁻¹' (H.subgroup : Set G)
        rw [hTrace]
      exact ⟨fun hx ↦ ⟨(hTraceAt ⟨x, (hP n).2 hx⟩).mpr hx, (hP n).2 hx⟩,
        fun hx ↦ (hTraceAt ⟨x, hx.2⟩).mp hx.1⟩
  tfae_finish

end Papers.ComplexityPolishSubgroups20261115
