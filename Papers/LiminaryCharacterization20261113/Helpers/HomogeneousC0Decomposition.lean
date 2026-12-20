module

public import Papers.LiminaryCharacterization20261113.Helpers.OrthogonalIdealC0

/-! # Homogeneous c₀ decompositions from locally constant finite dimension -/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- If [the spectrum sets where the closed ideals I and J act nontrivially are
disjoint](hyp:hIJ), [a belongs to I](hyp:haI), and [a belongs to J](hyp:haJ), then
[a is zero](goal). -/
lemma eq_zero_of_disjoint_dualIdealOpen (I J : ClosedIdeal A)
    (hIJ : Disjoint (dualIdealOpen.{u,u} I.1) (dualIdealOpen.{u,u} J.1))
    (a : A) (haI : a ∈ I.1) (haJ : a ∈ J.1) : a = 0 := by
  by_contra hne
  have hpos : 0 < Metric.infDist a ((⊥ : TwoSidedIdeal A) : Set A) := by
    simpa using norm_pos_iff.mpr hne
  obtain ⟨p, _, hp⟩ :=
    Toolkit.Tricks.Analysis.Normed.exists_primitiveQuotientNorm_eq_infDist
      (⊥ : TwoSidedIdeal A) a hpos
  have hqpos : 0 < Toolkit.Tricks.Analysis.Normed.primitiveQuotientNorm p a := by
    rw [hp]
    exact hpos
  have hnot : a ∉ p.1 :=
    (Toolkit.Tricks.Analysis.Normed.primitiveQuotientNorm_pos_iff p a).mp hqpos
  obtain ⟨π, hπ⟩ := p.2
  let t : Spectrum A := Quotient.mk _ (ofToolkitIrreducible π)
  have hkernel : algebraKernel t = p.1 := by
    dsimp [t]
    rw [algebraKernel_mk]
    ext x
    rw [← hπ]
    change (ofToolkitIrreducible π).ρ x = 0 ↔ x ∈ π.1.kernel
    change π.1.hom x = 0 ↔ x ∈ π.1.kernel
    exact (Toolkit.Tricks.Analysis.Normed.HilbertRepresentation.mem_kernel_iff π.1 x).symm
  have htI : t ∈ dualIdealOpen I.1 := by
    intro hkill
    have ha : a ∈ algebraKernel t := hkill haI
    rw [hkernel] at ha
    exact hnot ha
  have htJ : t ∈ dualIdealOpen J.1 := by
    intro hkill
    have ha : a ∈ algebraKernel t := hkill haJ
    rw [hkernel] at ha
    exact hnot ha
  exact Set.disjoint_left.mp hIJ htI htJ

/-- For [a C*-algebra A](hyp:A) [whose representation dimension is locally
constant](hyp:_hw) and [a natural number n](hyp:n), the [dimension-level closed
ideal](goal) is the ideal associated with the spectrum points of representation
dimension n + 1. -/
noncomputable def homogeneousDimensionLevelIdeal
    (_hw : IsLocallyConstant (dimensionWeight A)) (n : ℕ) : ClosedIdeal A :=
  ⟨idealOfSet {t : Spectrum A | dimensionWeight A t = (n + 1 : ℕ∞)},
    idealOfSet_isClosed _⟩

/-- If [representation dimension is locally constant](hyp:hw), then [the open
spectrum set associated with the n-th dimension-level ideal consists exactly of
the points with representation dimension n + 1](goal). -/
theorem idealOpenSet_homogeneousDimensionLevelIdeal
    (hw : IsLocallyConstant (dimensionWeight A)) (n : ℕ) :
    idealOpenSet (homogeneousDimensionLevelIdeal hw n).1 =
      {t : Spectrum A | dimensionWeight A t = (n + 1 : ℕ∞)} := by
  change dualIdealOpen (idealOfSet _) = _
  exact idealOpenSet_idealOfSet_eq (hw.isOpen_fiber (n + 1 : ℕ∞))

/-- If [representation dimension is finite at every spectrum point](hyp:hfinite)
and [is locally constant](hyp:hw), then [A admits a countable c₀ direct-sum
decomposition into homogeneous C*-algebras](goal). -/
theorem hasHomogeneousDecomposition_of_finite_locallyConstant_dimension
    (hfinite : FiniteWeight (dimensionWeight A))
    (hw : IsLocallyConstant (dimensionWeight A)) : HasHomogeneousDecomposition A := by
  classical
  let I : ULift.{u} ℕ → ClosedIdeal A := fun i ↦
    homogeneousDimensionLevelIdeal hw i.down
  have hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0 := by
    intro i j hij a ha b hb
    have hdis : Disjoint (idealOpenSet (I i).1) (idealOpenSet (I j).1) := by
      change Disjoint
        (idealOpenSet (homogeneousDimensionLevelIdeal hw i.down).1)
        (idealOpenSet (homogeneousDimensionLevelIdeal hw j.down).1)
      rw [idealOpenSet_homogeneousDimensionLevelIdeal,
        idealOpenSet_homogeneousDimensionLevelIdeal]
      apply Set.disjoint_left.mpr
      intro t ht hs
      apply hij
      apply ULift.ext
      exact Nat.add_right_cancel (by exact_mod_cast ht.symm.trans hs)
    exact eq_zero_of_disjoint_dualIdealOpen (I i) (I j) hdis (a * b)
      ((I i).1.mul_mem_right a b ha) ((I j).1.mul_mem_left a b hb)
  have hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    let n := (dimensionWeight A t).toNat - 1
    have hn : 0 < (dimensionWeight A t).toNat := by
      have hp := dimensionWeight_pos (A := A) t
      rw [← ENat.natCast_toNat (hfinite t)] at hp
      exact_mod_cast hp
    have hnat : (dimensionWeight A t).toNat =
        ((dimensionWeight A t).toNat - 1) + 1 := by
      omega
    have hlevel : dimensionWeight A t = (n + 1 : ℕ∞) := by
      rw [← ENat.natCast_toNat (hfinite t)]
      exact_mod_cast hnat
    refine Set.mem_iUnion.mpr ⟨ULift.up n, ?_⟩
    change t ∈ idealOpenSet (homogeneousDimensionLevelIdeal hw n).1
    rw [idealOpenSet_homogeneousDimensionLevelIdeal]
    exact hlevel
  let D : ULift.{u} ℕ → BundledCStar.{u} := fun i ↦
    ⟨closedIdealAlgebra (I i), inferInstance⟩
  refine ⟨ULift.{u} ℕ, inferInstance, D, ?_, ?_⟩
  · exact ⟨(orthogonalIdealC0Equivalence I hIJ hcover).symm⟩
  · intro i
    refine ⟨i.down + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    intro t
    have ht :
        (idealDualHomeomorph (I i).1 (I i).2 t).1 ∈
          idealOpenSet (homogeneousDimensionLevelIdeal hw i.down).1 := by
      exact (idealDualHomeomorph (I i).1 (I i).2 t).2
    rw [idealOpenSet_homogeneousDimensionLevelIdeal] at ht
    have hd := representationDimension_idealDualHomeomorph (I i).1 (I i).2 t
    change representationDimension t = (i.down + 1 : ℕ∞)
    rw [← hd]
    exact ht

end Papers.LiminaryCharacterization20261113
