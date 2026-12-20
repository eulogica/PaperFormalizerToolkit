module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeSum

/-!
# Recovery of the state from the first basis vector

Starting the dense algebra sequence with the unit makes its first
normalized GNS residual the cyclic vector. The first coordinate in the
fixed-space code therefore recovers the original state.
-/

@[expose] public section

open InnerProductSpace

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [CStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- The first selected basis vector is the cyclic vector. -/
theorem pureStateGNSResidualHilbertBasis_rank_zero {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) (ha : DenseRange a) (hUnit : a 0 = 1)
    (hRank : f ∈ nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) 0) :
    pureStateGNSResidualHilbertBasis d a ha (pureStateGNSRankIndex a 0 ⟨f, hRank⟩) =
      d.vector := by
  classical
  let v := pureStateGNSOrbitVector d a
  have hv : v 0 = d.vector := by
    simp only [v, pureStateGNSOrbitVector, hUnit, d.hom_one, one_apply_eq_self]
  have hFirst : gramSchmidt ℂ v 0 = d.vector :=
    (show gramSchmidt ℂ v 0 = v 0 from gramSchmidt_bot ℂ v).trans hv
  have hNonzero : d.vector ≠ 0 := by
    intro hz
    have hNorm := d.norm_vector
    rw [hz, norm_zero] at hNorm
    exact zero_ne_one hNorm
  have hDiag : pureStateGNSGramDiagonal a f 0 ≠ 0 :=
    (pureStateGNSGram_residual_ne_zero_iff d a 0).mpr (by
      change gramSchmidt ℂ v 0 ≠ 0
      rw [hFirst]
      exact hNonzero)
  have hIndex : (pureStateGNSRankIndex a 0 ⟨f, hRank⟩).val = 0 := by
    apply (nonzeroGramRowIndex_eq_iff (pureStateGNSGramDiagonal a) 0 ⟨f, hRank⟩ 0).mpr
    exact ⟨hDiag, by simp [nonzeroGramRowRank]⟩
  rw [pureStateGNSResidualHilbertBasis_apply]
  change gramSchmidtNormed ℂ v (pureStateGNSRankIndex a 0 ⟨f, hRank⟩).val = d.vector
  rw [hIndex, gramSchmidtNormed, hFirst, d.norm_vector] <;> simp

/-- A fixed model gives the original value of the functional at any
coordinate corresponding to the original cyclic vector. -/
theorem pureStateGNSFixedRep_vectorValue {ι : Type*} [DecidableEq ι] {f : Pure}
    (d : PureStateGNSData f) (a : ℕ → A) (ha : DenseRange a)
    (e : PureStateGNSResidualIndex a f ≃ ι) (j : ι)
    (hBasis : pureStateGNSResidualHilbertBasis d a ha (e.symm j) = d.vector) (b : A) :
    inner ℂ (lp.single 2 j 1 : GNSModel ι)
      (pureStateGNSFixedRep d a ha e b (lp.single 2 j 1)) = f.val b := by
  let B := reindexGNSHilbertBasis (pureStateGNSResidualHilbertBasis d a ha) e
  change inner ℂ (lp.single 2 j 1)
    (B.repr.conjStarAlgEquiv (d.rep.val.hom b) (lp.single 2 j 1)) = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, B.repr_symm_single, ← B.repr_self,
    B.repr.inner_map_map]
  simp only [B, reindexGNSHilbertBasis_apply, hBasis]
  exact d.eval b

/-- The first coordinate in every positive-dimensional model. -/
def gnsPositiveDimensionFirstCoordinate : ∀ i, GNSPositiveDimensionIndex i
  | none => (0 : ℕ)
  | some n => (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))

/-- Equality of coordinates uses the standard decision procedure in each model. -/
instance gnsPositiveDimensionIndex_decidableEq (i : Option ℕ) :
    DecidableEq (GNSPositiveDimensionIndex i) := by
  cases i with
  | none => exact (inferInstance : DecidableEq ℕ)
  | some n => exact (inferInstance : DecidableEq (Fin (n + 1)))

/-- The unit vector in the first coordinate of a fixed model. -/
noncomputable def gnsPositiveDimensionFirstVector (i : Option ℕ) :
    GNSModel (GNSPositiveDimensionIndex i) :=
  lp.single 2 (gnsPositiveDimensionFirstCoordinate i) 1

private theorem gnsPositiveDimensionFirstVector_eq_single (i : Option ℕ)
    [DecidableEq (GNSPositiveDimensionIndex i)] :
    gnsPositiveDimensionFirstVector i =
      (lp.single 2 (gnsPositiveDimensionFirstCoordinate i) 1 :
        GNSModel (GNSPositiveDimensionIndex i)) := by
  apply lp.ext
  funext j
  by_cases hj : j = gnsPositiveDimensionFirstCoordinate i
  · subst j
    simp only [gnsPositiveDimensionFirstVector, lp.single_apply_self]
  · simp only [gnsPositiveDimensionFirstVector, lp.single_apply, Pi.single_apply, hj, if_false]

private theorem pureStateGNSFixedRep_vectorValue_of_eq {ι : Type*} [DecidableEq ι] {f : Pure}
    (d : PureStateGNSData f) (a : ℕ → A) (ha : DenseRange a)
    (e : PureStateGNSResidualIndex a f ≃ ι) (j : ι) (v : GNSModel ι)
    (hVector : v = lp.single 2 j 1)
    (hBasis : pureStateGNSResidualHilbertBasis d a ha (e.symm j) = d.vector) (b : A) :
    inner ℂ v (pureStateGNSFixedRep d a ha e b v) = f.val b := by
  rw [hVector]
  exact pureStateGNSFixedRep_vectorValue d a ha e j hBasis b

/-- Read the vector functional at the first coordinate of an irreducible code. -/
noncomputable def gnsCodeFirstVectorValue (π : GNSIrreducibleCodeSum A) (b : A) : ℂ :=
  inner ℂ (gnsPositiveDimensionFirstVector π.1)
    (π.2.val b (gnsPositiveDimensionFirstVector π.1))

/-- The first-coordinate vector functional recovers the pure state sent to its code. -/
theorem pureStateGNSCodeMap_firstVectorValue (a : ℕ → A) (ha : DenseRange a)
    (hUnit : a 0 = 1) (f : Pure) (b : A) :
    gnsCodeFirstVectorValue (pureStateGNSCodeMap a ha f) b = f.val b := by
  classical
  have hAt : ∀ i (g : pureStateGNSPositiveDimensionStratum a i),
      gnsCodeFirstVectorValue (⟨i, pureStateGNSCodeAtDimension a ha i g⟩ :
        GNSIrreducibleCodeSum A) b = g.val.val b := by
    intro i
    cases i with
    | none =>
        intro g
        have hRank : g.val ∈ nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) 0 :=
          Set.mem_iInter.mp (show g.val ∈ ⋂ k, nonzeroGramRowRankDomain
            (pureStateGNSGramDiagonal a) k from g.property) 0
        simp only [gnsCodeFirstVectorValue, pureStateGNSCodeAtDimension, pureStateGNSInfiniteRep]
        exact pureStateGNSFixedRep_vectorValue_of_eq (pureStateGNS g.val) a ha
          (pureStateGNSInfiniteRankEquiv a g.val g.property) (gnsPositiveDimensionFirstCoordinate none)
          (gnsPositiveDimensionFirstVector none) (gnsPositiveDimensionFirstVector_eq_single none)
          (pureStateGNSResidualHilbertBasis_rank_zero (pureStateGNS g.val) a ha hUnit hRank) b
    | some n =>
        intro g
        have hFinite : g.val ∈ nonzeroGramRowFiniteDomain (pureStateGNSGramDiagonal a) (n + 1) :=
          g.property
        have hRank : g.val ∈ nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) 0 :=
          (hFinite 0).mpr (Nat.zero_lt_succ n)
        simp only [gnsCodeFirstVectorValue, pureStateGNSCodeAtDimension, pureStateGNSFiniteRep]
        exact pureStateGNSFixedRep_vectorValue_of_eq (pureStateGNS g.val) a ha
          (pureStateGNSFiniteRankEquiv a g.val g.property)
          (gnsPositiveDimensionFirstCoordinate (some n))
          (gnsPositiveDimensionFirstVector (some n))
          (gnsPositiveDimensionFirstVector_eq_single (some n))
          (pureStateGNSResidualHilbertBasis_rank_zero (pureStateGNS g.val) a ha hUnit hRank) b
  have hf : f ∈ ⋃ i, pureStateGNSPositiveDimensionStratum a i := by
    rw [pureStateGNSPositiveDimensionStratum_cover a ha]
    exact Set.mem_univ f
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
  rw [pureStateGNSCodeMap_of_mem a ha hi]
  exact hAt i ⟨f, hi⟩

end Papers.DixmierSpectra260926319v2.Certificate
