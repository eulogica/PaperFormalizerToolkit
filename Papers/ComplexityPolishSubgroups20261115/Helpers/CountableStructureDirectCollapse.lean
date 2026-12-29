module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.ClassifiableAdditiveCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRelativeCollapseIndex

/-!
# The additive collapse for relations classifiable by countable structures

The group of all permutations of the natural numbers has a countable basis that is invariant under
right translations, and it acts continuously on the space of the structures on the natural numbers
in a countable language. So the direct argument of `ClassifiableAdditiveCollapse` applies to a coset
relation that is classifiable by countable structures.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy

namespace CountableStructures

/-- The permutations whose inverse begins with a given finite sequence. -/
def inverseCylinder (p : Σ n, Fin n → ℕ) : Set (Equiv.Perm ℕ) := 
  {σ | ∀ i : Fin p.1, σ.symm i = p.2 i}

theorem inverseCylinder_invariant (p : Σ n, Fin n → ℕ) (g : Equiv.Perm ℕ) :
    ∃ q, ∀ h, h ∈ inverseCylinder q ↔ h * g⁻¹ ∈ inverseCylinder p := by
  refine ⟨⟨p.1, fun i ↦ g.symm (p.2 i)⟩, fun h ↦ forall_congr' fun i ↦ ?_⟩
  change h.symm (i : ℕ) = g.symm (p.2 i) ↔ g (h.symm (i : ℕ)) = p.2 i
  rw [Equiv.eq_symm_apply]

theorem isTopologicalBasis_inverseCylinder : IsTopologicalBasis (range inverseCylinder) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun σ U hσ hU ↦ ?_
  · rintro _ ⟨p, rfl⟩
    have h : inverseCylinder p = ⋂ i : Fin p.1, {σ : Equiv.Perm ℕ | σ.symm i = p.2 i} := by
      ext σ
      simp only [inverseCylinder, mem_ofPred_eq, mem_iInter]
    rw [h]
    exact isOpen_iInter_of_finite fun i : Fin p.1 ↦
      (isOpen_discrete ({p.2 i} : Set ℕ)).preimage (continuous_perm_symm_apply i)
  · have hinv := (congrArg (fun t ↦ @IsOpen _ t ((fun τ : Equiv.Perm ℕ ↦ τ⁻¹) ⁻¹' U))
      permPairTopology_eq_forwardPointwise).mp (hU.preimage continuous_inv)
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hinv
    have hσO : ((σ⁻¹ : Equiv.Perm ℕ) : ℕ → ℕ) ∈ O := by
      change σ⁻¹ ∈ (fun τ : Equiv.Perm ℕ ↦ (τ : ℕ → ℕ)) ⁻¹' O
      rw [hOU]
      simpa using hσ
    obtain ⟨_, ⟨x, n, rfl⟩, hx, hV⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ ↦ ℕ)).exists_subset_of_mem_open hσO hO
    refine ⟨_, ⟨⟨n, fun i : Fin n ↦ σ.symm i⟩, rfl⟩, fun _ ↦ rfl, fun τ hτ ↦ ?_⟩
    have h1 : τ⁻¹ ∈ (fun τ : Equiv.Perm ℕ ↦ (τ : ℕ → ℕ)) ⁻¹' O := by
      refine hV fun i hi ↦ ?_
      exact (hτ ⟨i, hi⟩).trans (hx i hi)
    rw [hOU] at h1
    simpa using h1

open FirstOrder in
/-- The permutations act continuously on the space of codes. -/
instance LanguageCode.continuousSMul (L : Language) :
    ContinuousSMul (Equiv.Perm ℕ) (LanguageCode L) := by
  have harg (n : ℕ) (t : Fin n → ℕ) :
      Continuous fun p : Equiv.Perm ℕ × LanguageCode L ↦ fun i ↦ p.1.symm (t i) :=
    continuous_pi fun i ↦ (continuous_perm_symm_apply (t i)).comp continuous_fst
  have heval {n : ℕ} {B : Type} [TopologicalSpace B] :
      Continuous fun q : ((Fin n → ℕ) → B) × (Fin n → ℕ) ↦ q.1 q.2 :=
    continuous_prod_of_discrete_right.mpr fun t ↦ continuous_apply t
  refine ⟨Continuous.prodMk ?_ ?_⟩
  · refine continuous_pi fun n ↦ continuous_pi fun f ↦ continuous_pi fun t ↦ ?_
    have h1 : Continuous fun p : Equiv.Perm ℕ × LanguageCode L ↦ p.2.1 n f :=
      (continuous_apply f).comp ((continuous_apply n).comp (continuous_fst.comp continuous_snd))
    exact continuous_eval_perm.comp (continuous_fst.prodMk (heval.comp (h1.prodMk (harg n t))))
  · refine continuous_pi fun n ↦ continuous_pi fun r ↦ continuous_pi fun t ↦ ?_
    have h1 : Continuous fun p : Equiv.Perm ℕ × LanguageCode L ↦ p.2.2 n r :=
      (continuous_apply r).comp ((continuous_apply n).comp (continuous_snd.comp continuous_snd))
    exact heval.comp (h1.prodMk (harg n t))

end CountableStructures

namespace CosetComplexity

open CountableStructures

/-- The relative clause of Theorem 7.7: if the coset relation of `N` is classifiable by countable
structures, and `N` is of additive class three in an intermediate Polish subgroup `K`, then it is of
additive class two there, and its intrinsic Borel index is at most one half. -/
theorem relativeCountableStructureCollapse
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    {N K : PolishSubgroup G} (hNK : N.subgroup ≤ K.subgroup)
    (hAmbient : @CountableStructuresClassifiability G (borel G)
      (fun x y ↦ (x, y) ∈ relation N.subgroup))
    (hN : @IsSigma K.subgroup K.topology 3
      ((PolishSubgroup.inclusion hNK).range : Set K.subgroup)) :
    @IsSigma K.subgroup K.topology 2 ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) ∧
      intrinsicCosetBorelIndex hNK ≤ FractionalOrdinal.half CountableOrdinal.zero := by
  suffices h : @IsSigma K.subgroup K.topology 2
      ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) from
    ⟨h, (intrinsicCosetBorelIndex_le_half_iff hNK).mpr h⟩
  obtain ⟨L, hFn, hRel, f, hf, hReduce⟩ :=
    countableStructuresClassifiable_intrinsicCoset hNK hAmbient
  let _ : TopologicalSpace N.subgroup := N.topology
  let _ : TopologicalSpace K.subgroup := K.topology
  have : PolishSpace N.subgroup := N.polish
  have : PolishSpace K.subgroup := K.polish
  have : IsTopologicalGroup N.subgroup := N.topologicalGroup
  have : IsTopologicalGroup K.subgroup := K.topologicalGroup
  have : PolishSpace (LanguageCode L) := LanguageCode.polish hFn hRel
  refine ClassifiableCollapse.isSigma_two_range_of_reduction (Γ := Equiv.Perm ℕ)
    (PolishSubgroup.continuous_subgroup_inclusion hNK) isTopologicalBasis_inverseCylinder
    inverseCylinder_invariant hf (fun x y ↦ ?_) hN
  refine (hReduce x y).trans ((LanguageCode.relabelOrbit_iff_structureEquiv _ _).symm.trans ?_)
  exact exists_congr fun σ ↦ eq_comm

end CosetComplexity

end Papers.ComplexityPolishSubgroups20261115

open Papers.ComplexityPolishSubgroups20261115 in
#print axioms CosetComplexity.relativeCountableStructureCollapse
