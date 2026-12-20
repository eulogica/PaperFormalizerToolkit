module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRankProduct

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy

variable {G : ℕ → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, PolishSpace (G i)]

theorem isOpen_countableProduct_iff (H : ∀ i, PolishSubgroup (G i)) :
    IsOpen ((PolishSubgroup.countableProduct H).subgroup : Set (∀ i, G i)) ↔
      (∀ i, IsOpen ((H i).subgroup : Set (G i))) ∧ {i | (H i).subgroup ≠ ⊤}.Finite := by
  classical
  rw [PolishSubgroup.countableProduct_carrier]
  let A (i : ℕ) : Set (G i) := (H i).subgroup
  let S : Set (∀ i, G i) := univ.pi A
  change IsOpen S ↔ (∀ i, IsOpen (A i)) ∧ _
  constructor
  · intro hS
    have hFactor (i : ℕ) : IsOpen (A i) := by
      let e : G i → ∀ j, G j := Function.update (1 : ∀ j, G j) i
      have he : Continuous e :=
        (continuous_update i).comp ((continuous_const (y := (1 : ∀ j, G j))).prodMk continuous_id)
      have hE : e ⁻¹' S = A i := by
        ext x
        simp only [mem_preimage, S, mem_univ_pi]
        constructor
        · intro hx
          simpa only [e, Function.update_self] using hx i
        · intro hx j
          by_cases hij : j = i
          · subst j
            simpa only [e, Function.update_self] using hx
          · simpa only [e, Function.update_of_ne hij, Pi.one_apply] using
              (show (1 : G j) ∈ A j from (H j).subgroup.one_mem)
      exact hE ▸ hS.preimage he
    refine ⟨hFactor, ?_⟩
    have hOne : (1 : ∀ i, G i) ∈ S := mem_univ_pi.mpr fun i ↦ (H i).subgroup.one_mem
    obtain ⟨I, U, hU, hSub⟩ := isOpen_pi_iff.mp hS 1 hOne
    refine I.finite_toSet.subset ?_
    intro i hi
    by_contra hI
    apply hi
    apply top_unique
    intro x _
    let e : ∀ j, G j := Function.update 1 i x
    have hBox : e ∈ (I : Set ℕ).pi U := by
      intro j hj
      have hji : j ≠ i := fun h ↦ hI (h ▸ hj)
      simpa only [e, Function.update_of_ne hji] using (hU j hj).2
    change x ∈ A i
    simpa only [e, Function.update_self] using (mem_univ_pi.mp (hSub hBox)) i
  · rintro ⟨hFactor, hFinite⟩
    let I : Set ℕ := {i | (H i).subgroup ≠ ⊤}
    have hEq : S = I.pi A := by
      ext x
      refine ⟨fun hx i _ ↦ mem_univ_pi.mp hx i, fun hx ↦ mem_univ_pi.mpr ?_⟩
      intro i
      by_cases hi : i ∈ I
      · exact hx i hi
      · have hTop : (H i).subgroup = ⊤ := not_ne_iff.mp hi
        change x i ∈ (H i).subgroup
        rw [hTop]
        exact Subgroup.mem_top _
    rw [hEq]
    exact isOpen_set_pi hFinite fun i _ ↦ hFactor i

/-- Remark 5.8, including the exact nonopen criterion and the clopen case. -/
theorem rank_zero_products (H : ∀ i, PolishSubgroup (G i)) (hr : ∀ i, soleckiRank (H i) = 0) :
    let P := (PolishSubgroup.countableProduct H).subgroup
    IsClosed (P : Set (∀ i, G i)) ∧
      ((¬ IsOpen (P : Set (∀ i, G i))) ↔
        (∃ i, ¬ IsOpen ((H i).subgroup : Set (G i))) ∨ {i | (H i).subgroup ≠ ⊤}.Infinite) ∧
      ((¬ IsOpen (P : Set (∀ i, G i))) →
        IsPi (∀ i, G i) 1 (P : Set _) ∧ ¬ IsSigma (∀ i, G i) 1 (P : Set _)) ∧
      ((∀ i, IsOpen ((H i).subgroup : Set (G i))) → {i | (H i).subgroup ≠ ⊤}.Finite →
        IsClopen (P : Set (∀ i, G i))) := by
  classical
  have hC (i : ℕ) : IsClosed ((H i).subgroup : Set (G i)) := by
    obtain ⟨a, ha, hEq⟩ := exists_soleckiRank_stage_eq (H i)
    have ha0 : a = CountableOrdinal.zero := Subtype.ext (ha.trans (hr i))
    subst a
    have hSet := congrArg (fun K : PolishSubgroup (G i) ↦ (K.subgroup : Set (G i))) hEq
    have hZero : (soleckiStage (H i) CountableOrdinal.zero).subgroup =
        (H i).subgroup.topologicalClosure := soleckiStage_zero_subgroup (H i)
    rw [hZero] at hSet
    change closure ((H i).subgroup : Set (G i)) = ((H i).subgroup : Set (G i)) at hSet
    rw [← hSet]
    exact isClosed_closure
  have hProd : IsClosed ((PolishSubgroup.countableProduct H).subgroup : Set (∀ i, G i)) := by
    rw [PolishSubgroup.countableProduct_carrier]
    exact isClosed_set_pi fun i _ ↦ hC i
  refine ⟨hProd, ?_, ?_, ?_⟩
  · rw [isOpen_countableProduct_iff, not_and_or, not_forall]
    rfl
  · intro h
    exact ⟨(isPi_one_iff _).mpr hProd, fun hs ↦ h ((isSigma_one_iff _).mp hs)⟩
  · intro hAll hFinite
    exact ⟨hProd, (isOpen_countableProduct_iff H).2 ⟨hAll, hFinite⟩⟩

end Papers.ComplexityPolishSubgroups20261115
