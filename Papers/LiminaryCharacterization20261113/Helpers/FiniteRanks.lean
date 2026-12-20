module

public import Papers.LiminaryCharacterization20261113.Helpers.Sections
public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRepresentationImage
public import Papers.LiminaryCharacterization20261113.Helpers.C0SummandRepresentations

/-! # Finite Pedersen ranks and the finite dimension-level decomposition -/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- For [a C*-algebra A](hyp:A) and [a natural-number dimension d](hyp:d), the
[dimension-level ideal](goal) is the closed ideal associated with the irreducible
representations of A whose dimension is d. -/
noncomputable def dimensionLevelIdeal (d : ℕ) : ClosedIdeal A :=
  ⟨idealOfSet {t : Spectrum A | dimensionWeight A t = d}, idealOfSet_isClosed _⟩
  -- @realizes A_d(ideal corresponding to the clopen dimension level in the decomposition)
  -- @realizes d(finite irreducible dimension indexing the summand)

/-- For [a C*-algebra A](hyp:A) and [a natural number n](hyp:n), the
[finite homogeneous product](goal) is the product of the dimension-level ideals
of A for dimensions one through n, each viewed as a C*-algebra. -/
noncomputable abbrev finiteHomogeneousProduct (n : ℕ) :=
  ∀ d : Fin n, closedIdealAlgebra (dimensionLevelIdeal A (d.1 + 1))

-- @env: S2
variable {A}

/-- If [A is type I and all its irreducible representations have finite dimension](hyp:hA)
and [its dimension function satisfies the weight axioms](hyp:hw), then
[its spectrum with this function is a preliminary weighted space](goal). -/
-- @node: dimensionWeight_preliminarySpace
lemma dimensionWeight_preliminarySpace (hA : IsPreliminary A)
    (hw : IsWeight (dimensionWeight A)) :
    PreliminarySpace (Spectrum A) (dimensionWeight A) := by
  have : T1Space (Spectrum A) := spectrum_t1_of_finite_dimensionWeight hw hA.2
  exact ⟨hw.toSecondCountableTopology, spectrum_locallyCompact,
    spectrum_fellHereditarilyBaire, (show T0Space (Spectrum A) from inferInstance),
    hw.domain, hw.inequality, hA.2, dimensionWeight_pos⟩

/-- If [A is nonzero and type I, all its irreducible representations are finite-dimensional,
and n is at least one](hyp:hA), and [its dimension function satisfies the weight axioms](hyp:hw),
then [its Pedersen rank is at most n if and only if its Pedersen length is one and
every irreducible representation has dimension at most n](goal). -/
-- @node: pedersenRank_le_nat_iff
lemma pedersenRank_le_nat_iff (n : ℕ) (hA : FinitePedersenDomain A n)
    (hw : IsWeight (dimensionWeight A)) :
    pedersenRank A ≤ (n : Ordinal) ↔
      pedersenLength A = 1 ∧ FinitePedersenDimensions A n := by
  have hr := (finite_range_bounds (dimensionWeight A)
    (dimensionWeight_preliminarySpace hA.2.1 hw)).2 n hA.2.2
  have hl := pedersenLength_eq_one_iff hA.2.1 hw
  constructor
  · intro h
    obtain ⟨hloc, hdim⟩ := hr.mp h
    exact ⟨hl.mpr ⟨hA.1, hloc⟩, hdim⟩
  · rintro ⟨hlen, hdim⟩
    exact hr.mpr ⟨(hl.mp hlen).2, hdim⟩

/-- If [n is at least one](hyp:hn), [every irreducible representation of A has finite
dimension](hyp:hfinite), and [each such dimension is at most n](hyp:hdim), then
[the dimension function takes its values in the strictly increasing nonempty list
one through n](goal). -/
-- @node: dimensionWeight_finiteRangeValues
lemma dimensionWeight_finiteRangeValues (n : ℕ) (hn : 1 ≤ n)
    (hfinite : FiniteWeight (dimensionWeight A)) (hdim : FinitePedersenDimensions A n) :
    FiniteRangeValues (dimensionWeight A) (fun i : Fin n ↦ i.val + 1) := by
  refine ⟨?_, hn, ?_⟩
  · intro i j hij
    exact Nat.add_lt_add_right hij 1
  · intro t
    have hcast : ((dimensionWeight A t).toNat : ℕ∞) = dimensionWeight A t :=
      ENat.natCast_toNat (hfinite t)
    have hpos : 0 < (dimensionWeight A t).toNat := by
      have hp := dimensionWeight_pos t
      rw [← hcast] at hp
      exact_mod_cast hp
    have hle : (dimensionWeight A t).toNat ≤ n :=
      ENat.toNat_le_of_le_natCast (hdim t)
    refine ⟨⟨(dimensionWeight A t).toNat - 1, by omega⟩, ?_⟩
    have heq : (dimensionWeight A t).toNat - 1 + 1 = (dimensionWeight A t).toNat := by
      omega
    simpa only [heq] using hcast

/-- If [A is nonzero and type I, all its irreducible representations are finite-dimensional,
and n is at least one](hyp:hA), [its dimension function satisfies the weight axioms](hyp:hw),
and [all irreducible dimensions are at most n](hyp:hdim), then
[its Pedersen length is at most n and its Pedersen rank is at most the ordinal
omega times (n minus one), plus one](goal). -/
-- @node: pedersen_bounds_of_dimensions
lemma pedersen_bounds_of_dimensions (n : ℕ) (hA : FinitePedersenDomain A n)
    (hw : IsWeight (dimensionWeight A)) (hdim : FinitePedersenDimensions A n) :
    pedersenLength A ≤ (n : Ordinal) ∧
      pedersenRank A ≤ omegaMul ((n - 1 : ℕ) : Ordinal) + 1 := by
  have hvals := dimensionWeight_finiteRangeValues n hA.2.2 hA.2.1.2 hdim
  have hb := (finite_range_bounds (dimensionWeight A)
    (dimensionWeight_preliminarySpace hA.2.1 hw)).1 n (fun i : Fin n ↦ i.val + 1) hvals
  exact ⟨hb.1, by simpa only [pedersenRank, Nat.zero_add, Nat.cast_one] using hb.2⟩

/-- If [multiplication in A is commutative](hyp:hcomm), then
[every finite-dimensional irreducible Hilbert representation of A has complex
dimension one](goal). -/
-- @node: commutative_representation_finrank_eq_one
lemma commutative_representation_finrank_eq_one
    (hcomm : ∀ x y : A, x * y = y * x) (π : HilbertRepresentation A)
    [FiniteDimensional ℂ π.H] : Module.finrank ℂ π.H = 1 := by
  have : Nontrivial π.H := π.nontrivial
  have : IsMulCommutative (Module.End ℂ π.H) := isMulCommutative_iff.mpr (by
    intro S T
    obtain ⟨a, ha⟩ := finiteDimensional_representation_surjective π
      (LinearMap.toContinuousLinearMap S)
    obtain ⟨b, hb⟩ := finiteDimensional_representation_surjective π
      (LinearMap.toContinuousLinearMap T)
    have hab : π.ρ a * π.ρ b = π.ρ b * π.ρ a := by
      rw [← map_mul, ← map_mul, hcomm a b]
    rw [ha, hb] at hab
    ext x
    exact congrArg (fun F : π.H →L[ℂ] π.H ↦ F x) hab)
  exact IsSimpleModule.finrank_eq_one_of_isMulCommutative (k := ℂ)
    (A := Module.End ℂ π.H) (V := π.H)

/-- If [all irreducible representations of A have finite dimension](hyp:hfinite)
and [multiplication in A is commutative](hyp:hcomm), then
[the dimension weight at every point of its spectrum is one](goal). -/
-- @node: dimensionWeight_eq_one_of_commutative
lemma dimensionWeight_eq_one_of_commutative (hfinite : FiniteWeight (dimensionWeight A))
    (hcomm : ∀ x y : A, x * y = y * x) (t : Spectrum A) :
    dimensionWeight A t = 1 := by
  classical
  induction t using Quotient.inductionOn with
  | h π =>
    have hfin : FiniteDimensional ℂ π.H := by
      by_contra h
      have ht := hfinite (Quotient.mk _ π)
      change hilbertDimension π.H ≠ ⊤ at ht
      exact ht (by simp [hilbertDimension, h])
    change hilbertDimension π.H = 1
    simp [hilbertDimension, hfin, commutative_representation_finrank_eq_one hcomm π]

/-- If [A is nonzero](hyp:hA), [A is type I with finite-dimensional irreducible
representations](hyp:hp), [its dimension function satisfies the weight axioms](hyp:hw),
and [multiplication in A is commutative](hyp:hcomm), then
[the Pedersen rank of A is one](goal). -/
-- @node: pedersenRank_eq_one_of_commutative
lemma pedersenRank_eq_one_of_commutative (hA : Nontrivial A) (hp : IsPreliminary A)
    (hw : IsWeight (dimensionWeight A)) (hcomm : ∀ x y : A, x * y = y * x) :
    pedersenRank A = 1 := by
  have hdim := dimensionWeight_eq_one_of_commutative hp.2 hcomm
  have hloc : IsLocallyConstant (dimensionWeight A) := by
    have heq : dimensionWeight A = fun _ ↦ 1 := funext hdim
    rw [heq]
    exact IsLocallyConstant.const 1
  have hlen := (pedersenLength_eq_one_iff hp hw).mpr ⟨hA, hloc⟩
  have hbound : pedersenRank A ≤ 1 := by
    simpa only [Nat.cast_one] using (pedersenRank_le_nat_iff 1 ⟨hA, hp, le_refl 1⟩ hw).mpr
      ⟨hlen, fun t ↦ (hdim t).le⟩
  have hpoint (t : Spectrum A) : pointPedersenRank t = 1 := by
    have ho := (pointOrder_zero_iff_locallyConstant (dimensionWeight A)
      (dimensionWeight_preliminarySpace hp hw)).mpr hloc t
    simp [pointPedersenRank, pointRank, ho, hdim t, omegaMul]
  obtain ⟨t⟩ := nonempty_spectrum_of_nontrivial hA
  apply le_antisymm hbound
  rw [pedersenRank_eq_iSup_pointPedersenRank]
  exact (hpoint t).symm.le.trans (Ordinal.le_iSup (fun s : Spectrum A ↦ pointPedersenRank s) t)

/-- For [a family D of C*-algebras indexed by a finite set](hyp:D), the
[canonical complex star-algebra equivalence from their c₀ sum to their ordinary
product](goal) sends each family to the same coordinate values. -/
-- @node: finiteC0SumEquivalence
noncomputable def finiteC0SumEquivalence {ι : Type*} [Finite ι]
    (D : ι → Type u) [∀ i, NonUnitalCStarAlgebra (D i)] :
    c0Sum D ≃⋆ₐ[ℂ] (∀ i, D i) where
  toFun x := fun i ↦ x.1 i
  invFun f := ⟨⟨f, by change Memℓp f ⊤; exact Memℓp.all f⟩, by
    change Filter.Tendsto _ Filter.cofinite _
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot⟩
  left_inv x := by apply Subtype.ext; apply lp.ext; rfl
  right_inv f := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- If [the dimension function of A is locally constant](hyp:hw), then
[the open subset of the spectrum associated with the dimension-d ideal is exactly
the set of irreducible representations of dimension d](goal). -/
-- @node: idealOpenSet_dimensionLevelIdeal
lemma idealOpenSet_dimensionLevelIdeal (hw : IsLocallyConstant (dimensionWeight A))
    (d : ℕ) : idealOpenSet (dimensionLevelIdeal A d).1 =
      {t : Spectrum A | dimensionWeight A t = d} := by
  exact idealOpenSet_idealOfSet_eq (hw.isOpen_fiber (d : ℕ∞))

/-- If [the dimension function of A is locally constant](hyp:hw), then
[every irreducible representation of its dimension-d ideal has dimension d](goal). -/
-- @node: dimensionLevelIdeal_isHomogeneous
lemma dimensionLevelIdeal_isHomogeneous (hw : IsLocallyConstant (dimensionWeight A))
    (d : ℕ) : IsHomogeneous (closedIdealAlgebra (dimensionLevelIdeal A d)) d := by
  intro t
  have ht := (idealDualHomeomorph (dimensionLevelIdeal A d).1
    (dimensionLevelIdeal A d).2 t).2
  change (idealDualHomeomorph (dimensionLevelIdeal A d).1
    (dimensionLevelIdeal A d).2 t).1 ∈ idealOpenSet (dimensionLevelIdeal A d).1 at ht
  rw [idealOpenSet_dimensionLevelIdeal hw] at ht
  have hd := representationDimension_idealDualHomeomorph (dimensionLevelIdeal A d).1
    (dimensionLevelIdeal A d).2 t
  change representationDimension t = (d : ℕ∞)
  rw [← hd]
  exact ht

/-- If [n is at least one](hyp:hn), [every irreducible representation of A has finite
dimension](hyp:hfinite), [the dimension function is locally constant](hyp:hw), and
[all irreducible dimensions are at most n](hyp:hdim), then
[A is isomorphic as a complex star-algebra to the product of its dimension-level
ideals for dimensions one through n](goal). -/
-- @node: finiteHomogeneousProduct_equivalence
lemma finiteHomogeneousProduct_equivalence (n : ℕ) (hn : 1 ≤ n)
    (hfinite : FiniteWeight (dimensionWeight A))
    (hw : IsLocallyConstant (dimensionWeight A)) (hdim : FinitePedersenDimensions A n) :
    Nonempty (A ≃⋆ₐ[ℂ] finiteHomogeneousProduct A n) := by
  classical
  let I : Fin n → ClosedIdeal A := fun d ↦ dimensionLevelIdeal A (d.val + 1)
  have hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0 := by
    intro i j hij a ha b hb
    have hdis : Disjoint (idealOpenSet (I i).1) (idealOpenSet (I j).1) := by
      dsimp [I]
      rw [idealOpenSet_dimensionLevelIdeal hw, idealOpenSet_dimensionLevelIdeal hw]
      apply Set.disjoint_left.mpr
      intro t hi hj
      apply hij
      apply Fin.ext
      have heq : i.val + 1 = j.val + 1 := by exact_mod_cast hi.symm.trans hj
      omega
    exact eq_zero_of_disjoint_dualIdealOpen (I i) (I j) hdis (a * b)
      ((I i).1.mul_mem_right a b ha) ((I j).1.mul_mem_left a b hb)
  have hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨i, hi⟩ := (dimensionWeight_finiteRangeValues n hn hfinite hdim).2.2 t
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change t ∈ idealOpenSet (dimensionLevelIdeal A (i.val + 1)).1
    rw [idealOpenSet_dimensionLevelIdeal hw]
    exact hi.symm
  exact ⟨(orthogonalIdealC0Equivalence I hIJ hcover).symm.trans
    (finiteC0SumEquivalence (OrthogonalIdealCoordinate I))⟩

/-- If [the closed ideal I is zero](hyp:hI), then
[I, viewed as a C*-algebra, is homogeneous of every natural-number dimension d](goal). -/
-- @node: closedIdeal_isHomogeneous_of_eq_bot
lemma closedIdeal_isHomogeneous_of_eq_bot (I : ClosedIdeal A) (hI : I.1 = ⊥)
    (d : ℕ) : IsHomogeneous (closedIdealAlgebra I) d := by
  intro t
  induction t using Quotient.inductionOn with
  | h π =>
    obtain ⟨a, ha⟩ := π.exists_nonzero_action
    have hz : a = 0 := by
      apply Subtype.ext
      have hm := a.2
      change (a : A) ∈ I.1 at hm
      rw [hI] at hm
      exact hm
    exact False.elim (ha (by rw [hz, map_zero]))

/-- For [an indexed family D of C*-algebras](hyp:D), the
[canonical complex star-algebra equivalence between the product indexed by a
universe-lifted copy of the index set and the original product](goal) identifies
corresponding coordinates. -/
-- @node: uliftProductStarAlgEquiv
noncomputable def uliftProductStarAlgEquiv {ι : Type*}
    (D : ι → Type u) [∀ i, NonUnitalCStarAlgebra (D i)] :
    (∀ i : ULift.{u} ι, D i.down) ≃⋆ₐ[ℂ] (∀ i, D i) where
  toFun f i := f ⟨i⟩
  invFun f i := f i.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- If [each coordinate algebra D has irreducible dimension given by d](hyp:hhom)
and [a spectral point t does not annihilate the image, under the equivalence to A,
of the element a supported at coordinate i](hyp:ht), then
[the dimension weight of A at t equals the dimension assigned to coordinate i](goal). -/
-- @node: dimensionWeight_eq_of_homogeneous_coordinate
lemma dimensionWeight_eq_of_homogeneous_coordinate {ι : Type u}
    (D : ι → Type u) [∀ i, NonUnitalCStarAlgebra (D i)] (d : ι → ℕ)
    (hhom : ∀ i, IsHomogeneous (D i) (d i)) (e : c0Sum D ≃⋆ₐ[ℂ] A)
    (i : ι) (a : D i) (t : Spectrum A)
    (ht : t ∈ kernelOpen (e (c0NonunitalSingle D i a))) :
    dimensionWeight A t = (d i : ℕ∞) := by
  induction t using Quotient.inductionOn with
  | h π =>
    let τ := pullbackRepresentation e.toNonUnitalStarAlgHom e.surjective π
    have hτ : τ.ρ (c0NonunitalSingle D i a) ≠ 0 := ht
    obtain ⟨σ, hσ⟩ := c0Nonunital_coordinate_representation D τ i a hτ
    change hilbertDimension π.H = (d i : ℕ∞)
    rw [← show hilbertDimension τ.H = hilbertDimension π.H from rfl, ← hσ]
    exact hhom i (Quotient.mk _ σ)

/-- If [each coordinate algebra D is homogeneous with dimension given by d](hyp:hhom)
and [all these coordinate dimensions are at most n](hyp:hd), then, for any complex
star-algebra equivalence from their c₀ sum to A,
[the dimension function of A is locally constant and every irreducible dimension
of A is at most n](goal). -/
-- @node: homogeneous_c0_equivalence_dimensionWeight
lemma homogeneous_c0_equivalence_dimensionWeight {ι : Type u}
    (D : ι → Type u) [∀ i, NonUnitalCStarAlgebra (D i)] (d : ι → ℕ)
    (hhom : ∀ i, IsHomogeneous (D i) (d i)) (e : c0Sum D ≃⋆ₐ[ℂ] A)
    (n : ℕ) (hd : ∀ i, d i ≤ n) :
    IsLocallyConstant (dimensionWeight A) ∧ FinitePedersenDimensions A n := by
  have hex (t : Spectrum A) :
      ∃ (i : ι) (a : D i), t ∈ kernelOpen (e (c0NonunitalSingle D i a)) := by
    induction t using Quotient.inductionOn with
    | h π =>
      let τ := pullbackRepresentation e.toNonUnitalStarAlgHom e.surjective π
      obtain ⟨i, a, ha⟩ := c0Nonunital_exists_nonzero_coordinate D τ
      exact ⟨i, a, ha⟩
  constructor
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro t
    obtain ⟨i, a, ha⟩ := hex t
    have hopen : IsOpen (kernelOpen (e (c0NonunitalSingle D i a)) : Set (Spectrum A)) := by
      have hg := TopologicalSpace.isOpen_generateFrom_of_mem
        (show kernelOpen (e (c0NonunitalSingle D i a)) ∈
          Set.range (kernelOpen (A := A)) from ⟨_, rfl⟩)
      rwa [← algebraDualTopology_eq_generateFrom.{u, u} A] at hg
    refine ⟨kernelOpen (e (c0NonunitalSingle D i a)), hopen, ha, ?_⟩
    intro s hs
    exact (dimensionWeight_eq_of_homogeneous_coordinate D d hhom e i a s hs).trans
      (dimensionWeight_eq_of_homogeneous_coordinate D d hhom e i a t ha).symm
  · intro t
    obtain ⟨i, a, ha⟩ := hex t
    rw [dimensionWeight_eq_of_homogeneous_coordinate D d hhom e i a t ha]
    exact_mod_cast hd i

/-- Suppose [A is separable](hyp:hSep), [its Hilbert representations are nonzero
and nondegenerate](hyp:hRep), [A is nonzero and type I with finite-dimensional
irreducible representations, and n is at least one](hyp:hA), and
[the Archbold-Somerset trace estimate holds for convergent nets](hyp:h_trace_of_gate).
Then [Pedersen rank at most n is equivalent to Pedersen length one together with
irreducible dimensions at most n; the latter condition is equivalent to a complex
star-algebra decomposition into the dimension-level ideals for dimensions one
through n, each zero or homogeneous of its indexed dimension. Commutativity gives
Pedersen rank one, and an upper bound n on irreducible dimensions gives Pedersen
length at most n and rank at most the ordinal omega times (n minus one), plus one](goal). -/
-- @node: prop:finite-pedersen
lemma finite_pedersen (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (n : ℕ) (hA : FinitePedersenDomain A n)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    (pedersenRank A ≤ (n : Ordinal) ↔
      pedersenLength A = 1 ∧ FinitePedersenDimensions A n) ∧
    ((pedersenLength A = 1 ∧ FinitePedersenDimensions A n) ↔
      Nonempty (A ≃⋆ₐ[ℂ] finiteHomogeneousProduct A n) ∧
        ∀ d : Fin n, (dimensionLevelIdeal A (d.1 + 1)).1 = ⊥ ∨
          IsHomogeneous (closedIdealAlgebra (dimensionLevelIdeal A (d.1 + 1))) (d.1 + 1)) ∧
    ((∀ x y : A, x * y = y * x) → pedersenRank A = 1) ∧
    (FinitePedersenDimensions A n →
      pedersenLength A ≤ (n : Ordinal) ∧
      pedersenRank A ≤ omegaMul ((n - 1 : ℕ) : Ordinal) + 1) := by
  have hw := dimensionWeight_isWeight_of_separable hSep h_trace_of_gate
  suffices hremaining :
      ((pedersenLength A = 1 ∧ FinitePedersenDimensions A n) ↔
        Nonempty (A ≃⋆ₐ[ℂ] finiteHomogeneousProduct A n) ∧
          ∀ d : Fin n, (dimensionLevelIdeal A (d.1 + 1)).1 = ⊥ ∨
            IsHomogeneous (closedIdealAlgebra (dimensionLevelIdeal A (d.1 + 1))) (d.1 + 1)) ∧
      ((∀ x y : A, x * y = y * x) → pedersenRank A = 1) by
    exact ⟨pedersenRank_le_nat_iff n hA hw, hremaining.1, hremaining.2,
      pedersen_bounds_of_dimensions n hA hw⟩
  refine ⟨?_, pedersenRank_eq_one_of_commutative hA.1 hA.2.1 hw⟩
  constructor
  · rintro ⟨hlen, hdim⟩
    have hloc := ((pedersenLength_eq_one_iff hA.2.1 hw).mp hlen).2
    exact ⟨finiteHomogeneousProduct_equivalence n hA.2.2 hA.2.1.2 hloc hdim,
      fun d ↦ Or.inr (dimensionLevelIdeal_isHomogeneous hloc (d.val + 1))⟩
  · rintro ⟨⟨e⟩, hhom⟩
    let D : Fin n → Type u := fun i ↦
      closedIdealAlgebra (dimensionLevelIdeal A (i.val + 1))
    have hh : ∀ i : Fin n, IsHomogeneous (D i) (i.val + 1) := by
      intro i
      rcases hhom i with hz | hi
      · exact closedIdeal_isHomogeneous_of_eq_bot _ hz _
      · exact hi
    let DL : ULift.{u} (Fin n) → Type u := fun i ↦ D i.down
    let ec : c0Sum DL ≃⋆ₐ[ℂ] A := (finiteC0SumEquivalence DL).trans
      ((uliftProductStarAlgEquiv D).trans e.symm)
    obtain ⟨hloc, hdim⟩ := homogeneous_c0_equivalence_dimensionWeight DL
      (fun i : ULift.{u} (Fin n) ↦ i.down.val + 1) (fun i ↦ hh i.down) ec n
      (fun i ↦ by have hi := i.down.isLt; omega)
    exact ⟨(pedersenLength_eq_one_iff hA.2.1 hw).mpr ⟨hA.1, hloc⟩, hdim⟩

end Papers.LiminaryCharacterization20261113
