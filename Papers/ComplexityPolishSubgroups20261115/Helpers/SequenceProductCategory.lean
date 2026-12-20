module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Bases

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Function Set Topology

universe u v

variable {D : Type u} {X : Type v} [TopologicalSpace D] [DiscreteTopology D]
  [TopologicalSpace X]

private def keepPrefix {T : Type*} (b : ℕ → T) (N : ℕ) (x : ℕ → T) : ℕ → T :=
  fun k ↦ if k < N then b k else x (k - N)

private theorem continuous_keepPrefix {T : Type*} [TopologicalSpace T]
    (b : ℕ → T) (N : ℕ) : Continuous (keepPrefix b N) := by
  apply continuous_pi
  intro k
  by_cases hk : k < N
  · simpa only [keepPrefix, if_pos hk] using
      (continuous_const : Continuous fun _ : ℕ → T ↦ b k)
  · simpa only [keepPrefix, if_neg hk] using
      (continuous_apply (k - N) : Continuous fun x : ℕ → T ↦ x (k - N))

private def prefixCylinder (b : ℕ → D) (N : ℕ) : Set (ℕ → D) :=
  {x | ∀ k : Fin N, x k.val = b k.val}

private theorem isOpen_prefixCylinder (b : ℕ → D) (N : ℕ) :
    IsOpen (prefixCylinder b N) := by
  have heq : prefixCylinder b N = ⋂ k : Fin N, {x : ℕ → D | x k.val = b k.val} := by
    ext x
    exact ⟨fun hx ↦ mem_iInter.mpr fun k ↦ hx k, fun hx k ↦ mem_iInter.mp hx k⟩
  rw [heq]
  apply isOpen_iInter_of_finite
  intro k
  change IsOpen ((fun x : ℕ → D ↦ x k.val) ⁻¹' {b k.val})
  exact (isOpen_discrete _).preimage (continuous_apply k.val)

omit [DiscreteTopology D] in
private theorem exists_prefixCylinder_subset {U : Set (ℕ → D)} (hU : IsOpen U)
    {b : ℕ → D} (hb : b ∈ U) : ∃ N, prefixCylinder b N ⊆ U := by
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hU b hb
  refine ⟨I.sup id + 1, fun x hx ↦ hsub ?_⟩
  intro k hk
  have hlt : k < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  rw [hx ⟨k, hlt⟩]
  exact (hV k hk).2

private theorem dense_preimage_keepPrefix_of_cylinder (f : D → X)
    (hf : Continuous f) (hd : DenseRange f)
    (Z : Set (ℕ → X)) (b : ℕ → D) (N : ℕ)
    (hcylinder : prefixCylinder b N ⊆ closure ((fun x : ℕ → D ↦ f ∘ x) ⁻¹' Z)) :
    Dense (keepPrefix (f ∘ b) N ⁻¹' Z) := by
  apply dense_iff_inter_open.mpr
  intro V hV hVne
  have hdense : Dense (range (fun x : ℕ → D ↦ f ∘ x)) := DenseRange.piMap fun _ ↦ hd
  obtain ⟨y, hdV, ⟨d, rfl⟩⟩ := hdense.inter_open_nonempty V hV hVne
  let drop (x : ℕ → D) : ℕ → X := fun i ↦ f (x (i + N))
  have hdrop : Continuous drop := continuous_pi fun i ↦ hf.comp (continuous_apply (i + N))
  have hdpre : keepPrefix b N d ∈ prefixCylinder b N :=
    fun k ↦ by simp [keepPrefix, k.isLt]
  have hDropEq : drop (keepPrefix b N d) = f ∘ d := by
    ext i
    have hn : ¬ i + N < N := by omega
    simp [drop, keepPrefix, hn]
  have hOpen : IsOpen (prefixCylinder b N ∩ drop ⁻¹' V) :=
    (isOpen_prefixCylinder b N).inter (hV.preimage hdrop)
  have hm : keepPrefix b N d ∈ prefixCylinder b N ∩ drop ⁻¹' V :=
    ⟨hdpre, show drop (keepPrefix b N d) ∈ V by rwa [hDropEq]⟩
  obtain ⟨q, ⟨hqprefix, hqV⟩, hqZ⟩ :=
    mem_closure_iff.mp (hcylinder hdpre) _ hOpen hm
  refine ⟨drop q, hqV, ?_⟩
  have happly : keepPrefix (f ∘ b) N (drop q) = f ∘ q := by
    funext k
    by_cases hk : k < N
    · rw [keepPrefix, if_pos hk]
      exact congrArg f (hqprefix ⟨k, hk⟩).symm
    · simp [keepPrefix, drop, hk, Nat.sub_add_cancel (le_of_not_gt hk)]
  exact show keepPrefix (f ∘ b) N (drop q) ∈ Z by rwa [happly]

/-- A dense meagre image of a discrete space has a countable power that is not
a countable union of Gδ sets, under the Baire hypotheses on the two products. -/
theorem not_countable_union_isGδ_pi_range [Nonempty D]
    [BaireSpace (ℕ → D)] [BaireSpace (ℕ → X)]
    (f : D → X) (hf : Continuous f) (hd : DenseRange f) (hm : IsMeagre (range f)) :
    ¬ ∃ Z : ℕ → Set (ℕ → X), (∀ j, IsGδ (Z j)) ∧
      {x | ∀ k, x k ∈ range f} = ⋃ j, Z j := by
  rintro ⟨Z, hZ, heq⟩
  let _ : Nonempty X := Nonempty.map f inferInstance
  let incl : (ℕ → D) → (ℕ → X) := fun x ↦ f ∘ x
  have hCover : ⋃ j, closure (incl ⁻¹' Z j) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : incl x ∈ {x | ∀ k, x k ∈ range f} := fun k ↦ ⟨x k, rfl⟩
    rw [heq, mem_iUnion] at hx
    obtain ⟨j, hj⟩ := hx
    exact mem_iUnion.mpr ⟨j, subset_closure hj⟩
  obtain ⟨j, b, hb⟩ := nonempty_interior_of_iUnion_of_closed
    (fun _ ↦ isClosed_closure) hCover
  obtain ⟨N, hN⟩ := exists_prefixCylinder_subset isOpen_interior hb
  let W := keepPrefix (f ∘ b) N ⁻¹' Z j
  have hg : IsGδ W := IsGδ.preimage (continuous_keepPrefix _ _) (hZ j)
  have hw : Dense W := dense_preimage_keepPrefix_of_cylinder f hf hd (Z j) b N
    (hN.trans interior_subset)
  have hMeagre : IsMeagre ((fun x : ℕ → X ↦ x 0) ⁻¹' range f) :=
    hm.preimage_of_isOpenMap (continuous_apply 0) (isOpenMap_eval 0)
  refine not_isMeagre_of_isGδ_of_dense hg hw (hMeagre.mono ?_)
  intro x hx
  have hmem : keepPrefix (f ∘ b) N x ∈ {y | ∀ k, y k ∈ range f} := by
    rw [heq]
    exact mem_iUnion.mpr ⟨j, hx⟩
  simpa [keepPrefix] using hmem N

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
