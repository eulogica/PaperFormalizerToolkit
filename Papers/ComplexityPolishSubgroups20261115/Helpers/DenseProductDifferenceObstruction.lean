module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiStageMinimality
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology BorelHierarchy

variable {D X : ℕ → Type*} [∀ k, TopologicalSpace (D k)] [∀ k, TopologicalSpace (X k)]

private def freeze (I : Finset ℕ) (b x : ∀ k, X k) : ∀ k, X k :=
  fun k ↦ if k ∈ I then b k else x k

private theorem continuous_freeze (I : Finset ℕ) (b : ∀ k, X k) :
    Continuous (freeze I b) := by
  apply continuous_pi
  intro k
  by_cases hk : k ∈ I
  · simpa only [freeze, if_pos hk] using (continuous_const : Continuous fun _ : ∀ i, X i ↦ b k)
  · simpa only [freeze, if_neg hk] using (continuous_apply k : Continuous fun x : ∀ i, X i ↦ x k)

/-- A product of dense meagre continuous ranges of nonempty Polish spaces
cannot be a difference of two Gδ sets. -/
theorem not_isDifferencePi_two_product_range [∀ k, PolishSpace (D k)]
    [∀ k, PolishSpace (X k)] [∀ k, Nonempty (D k)] [∀ k, Nonempty (X k)]
    (f : ∀ k, D k → X k) (hc : ∀ k, Continuous (f k)) (hd : ∀ k, DenseRange (f k))
    (hm : ∀ k, IsMeagre (range (f k))) :
    ¬ IsDifferencePi (∀ k, X k) 2 (univ.pi (fun k ↦ range (f k))) := by
  classical
  rintro ⟨A, B, hA, hB, hEq⟩
  let incl : (∀ k, D k) → (∀ k, X k) := fun x k ↦ f k (x k)
  have hIncl : Continuous incl := continuous_pi fun k ↦ (hc k).comp (continuous_apply k)
  have hDense : DenseRange incl := DenseRange.piMap hd
  have hIn (x : ∀ k, D k) : incl x ∈ A \ B := by
    rw [← hEq]
    exact mem_univ_pi.mpr fun k ↦ ⟨x k, rfl⟩
  obtain ⟨U, hU, hBU⟩ := (BorelHierarchy.isGδ_of_isPi_two hB).eq_iInter_nat
  have hCover : ⋃ j, incl ⁻¹' (U j)ᶜ = univ := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_compl_iff, mem_univ, iff_true]
    have hNot := (hIn x).2
    rw [hBU, mem_iInter] at hNot
    exact not_forall.mp hNot
  obtain ⟨j, b, hb⟩ := nonempty_interior_of_iUnion_of_closed
    (fun j ↦ (hU j).isClosed_compl.preimage hIncl) hCover
  obtain ⟨I, V, hV, hSub⟩ := isOpen_pi_iff.mp isOpen_interior b hb
  let d := freeze I b
  let c := freeze I (incl b)
  have hComm (x : ∀ k, D k) : c (incl x) = incl (d x) := by
    funext k
    by_cases hk : k ∈ I <;> simp [c, d, incl, freeze, hk]
  have hOn (x : ∀ k, D k) : c (incl x) ∉ U j := by
    rw [hComm]
    apply interior_subset (hSub ?_)
    intro k hk
    have hk' : k ∈ I := hk
    simpa only [d, freeze, if_pos hk'] using (hV k hk).2
  have hAll : ∀ y, c y ∉ U j := by
    have hClosed : IsClosed (c ⁻¹' (U j)ᶜ) :=
      (hU j).isClosed_compl.preimage (continuous_freeze I (incl b))
    exact fun y ↦ hClosed.closure_subset_iff.mpr (by rintro _ ⟨x, rfl⟩; exact hOn x) (hDense y)
  have hDenseA : Dense (c ⁻¹' A) := hDense.mono (by
    rintro _ ⟨x, rfl⟩
    rw [mem_preimage, hComm]
    exact (hIn (d x)).1)
  have hGA : IsGδ (c ⁻¹' A) := (BorelHierarchy.isGδ_of_isPi_two hA).preimage
    (continuous_freeze I (incl b))
  let k := I.sup id + 1
  have hk : k ∉ I := by
    intro hk
    exact (Nat.not_succ_le_self (I.sup id)) (Finset.le_sup (f := id) hk)
  apply (not_isMeagre_of_isGδ_of_dense hGA hDenseA)
  apply (hm k).preimage_of_isOpenMap (continuous_apply k) (isOpenMap_eval k) |>.mono
  intro x hx
  have hNot : c x ∉ B := fun h ↦ hAll x (mem_iInter.mp (hBU ▸ h) j)
  have hMem : c x ∈ univ.pi (fun k ↦ range (f k)) := hEq.symm ▸ ⟨hx, hNot⟩
  simpa only [mem_preimage, c, freeze, if_neg hk] using (mem_univ_pi.mp hMem k)

end Papers.ComplexityPolishSubgroups20261115
