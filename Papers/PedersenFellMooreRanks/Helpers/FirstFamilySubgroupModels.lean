module
public import Papers.PedersenFellMooreRanks.Helpers.FiniteUnitaryMultiplicityTools
public import Papers.PedersenFellMooreRanks.Helpers.InductionClassConvergence
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyOrbitDimensions
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyZeroOrbit
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyPieceRepresentations
public import Papers.PedersenFellMooreRanks.Helpers.MultiplicityIntegratedRank

/-! # FirstFamilySubgroupModels

Paper-owned proof helpers for the first-family Fell rank; no new literature axioms.
-/

@[expose] public section

universe u


namespace Papers.PedersenFellMooreRanks
open Set
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "P" => firstFamilyPrime m k h p hp hpk r hr
local notation "N" => FirstFamilyVectorGroup m k h p hp hpk r hr
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "v" => firstFamilyV m k h p hp hpk r hr

-- @node: helper:firstFamilySubgroupCoordinateCharacter
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
satisfying [p congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r) of
[order k](hyp:hr), take [a subgroup H of the finite family group](hyp:H) whose
[elements have trivial cyclic component](hyp:hH) and [a coordinate j](hyp:j).
The [coordinate character on H](goal) is obtained by [projecting onto the vector
component](step:1), [applying the finite-field phase to coordinate functional j](step:2),
[regarding this phase as circle-valued](step:3), and [composing with the projection](step:4). -/
noncomputable def firstFamilySubgroupCoordinateCharacter
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j : Fin k) : PontryaginDual H := by
  let left : H →* Multiplicative N := {
    toFun n := n.1.left
    map_one' := rfl
    map_mul' n l := by
      change n.1.left * firstFamilyCyclicAction m k h p hp hpk r hr n.1.right l.1.left =
        n.1.left * l.1.left
      rw [hH n.1 n.2, map_one]
      rfl }
  let ψ : AddChar N ℂ :=
    (finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos).compAddMonoidHom
      (v j.val).toAddMonoidHom
  let ψC : AddChar N Circle := AddChar.circleEquivComplex.symm ψ
  exact ContinuousMonoidHom.mk (ψC.toMonoidHom.comp left) continuous_of_discreteTopology

-- @node: helper:firstFamilySubgroupCoordinateCharacter-apply
/-- For the first-family parameters, suppose
[every element of H has trivial cyclic component](hyp:hH).
Then [the j-th coordinate character at an element n of H equals the finite-field phase
of the j-th coordinate functional on its vector component](goal). -/
lemma firstFamilySubgroupCoordinateCharacter_apply
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j : Fin k) (n : H) :
    (firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH j n : ℂ) =
      finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (v j.val n.1.left.toAdd) := by
  change (AddChar.circleEquivComplex (AddChar.circleEquivComplex.symm
    ((finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos).compAddMonoidHom
      (v j.val).toAddMonoidHom))) n.1.left.toAdd = _
  rw [AddEquiv.apply_symm_apply]
  rfl

-- @node: helper:firstFamilySubgroupCoordinateCharacter-eq-piece
/-- Fix [a nonzero complex coordinate vector x](hyp:x). For the first-family parameters, if
[j belongs to a piece C of a nonzero vector x](hyp:hj), then
[the j-th coordinate character on the stabilizer of x equals the character of C](goal). -/
lemma firstFamilySubgroupCoordinateCharacter_eq_piece
    (x : {x : Fin k → ℂ // x ≠ 0}) (C : FirstFamilyPiece m k h p hp hpk r hr x)
    (j : Fin k) (hj : j ∈ C.1) :
    firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr
      (MulAction.stabilizer FF x.1)
      (fun g hg ↦ (firstFamily_stabilizer_le_vectorGroup m k h p hp hpk r hr x.1 x.2).1 g hg) j =
      firstFamilyPieceCharacter m k h p hp hpk r hr x C := by
  apply PontryaginDual.ext
  intro n
  apply Subtype.ext
  exact (firstFamilySubgroupCoordinateCharacter_apply m k h p hp hpk r hr _ _ j n).trans
    (Classical.choose_spec (pieceCharacter_exists m k h p hp hpk r hr x C) n j hj).symm

-- @node: helper:firstFamilySubgroupPiece
/-- For [dimensions m and k](hyp:m,k) satisfying [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
with [p congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r) of
[order k](hyp:hr), take [a subgroup H of the finite family group](hyp:H) and
[a coordinate j](hyp:j). The [subgroup piece of j](goal) consists of all coordinates
whose coordinate functionals agree with that of j on every vector component in H. -/
noncomputable def firstFamilySubgroupPiece
    (H : Subgroup FF) (j : Fin k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ n : H, v i.val n.1.left.toAdd = v j.val n.1.left.toAdd

-- @node: helper:firstFamilySubgroupPiece-self
/-- For the first-family parameters,
[every coordinate j belongs to its own subgroup piece for any subgroup H](goal). -/
lemma firstFamilySubgroupPiece_self (H : Subgroup FF) (j : Fin k) :
    j ∈ firstFamilySubgroupPiece m k h p hp hpk r hr H j := by
  classical
  simp [firstFamilySubgroupPiece]

-- @node: helper:firstFamilySubgroupPiece-eq-kernelPiece
/-- Fix [a nonzero complex coordinate vector x](hyp:x). For the first-family parameters,
[the subgroup piece of coordinate j for the stabilizer of a nonzero vector x equals
the kernel piece of j for the stabilizer kernel of x](goal). -/
lemma firstFamilySubgroupPiece_eq_kernelPiece (x : {x : Fin k → ℂ // x ≠ 0}) (j : Fin k) :
    firstFamilySubgroupPiece m k h p hp hpk r hr (MulAction.stabilizer FF x.1) j =
      firstFamilyKernelPiece m k h p hp hpk r hr
        (firstFamilyStabilizerKernel m k h p hp hpk r hr x) j := by
  classical
  ext i
  simp only [firstFamilySubgroupPiece, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (firstFamilyKernelPiece_eq_stabilizerPiece m k h p hp hpk r hr x i j).symm


end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open Set
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "P" => firstFamilyPrime m k h p hp hpk r hr
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "τ" => distinguishedRepresentation m k h p hp hpk r hr
local notation "v" => firstFamilyV m k h p hp hpk r hr

-- @node: helper:distinguishedRepresentation-vectorSubgroup-apply
/-- For the first-family parameters, if
[g has trivial cyclic component](hyp:hg), then [the j-th coordinate of its action in
the distinguished representation is the j-th coordinate of the input vector multiplied
by the finite-field phase of the j-th functional on the vector component of g](goal). -/
lemma distinguishedRepresentation_vectorSubgroup_apply (g : FF) (hg : g.right = 1)
    (ξ : EuclideanSpace ℂ (Fin k)) (j : Fin k) :
    (show EuclideanSpace ℂ (Fin k) from (τ).op g ξ) j =
      finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
        (v j.val g.left.toAdd) * ξ j := by
  have heq : SemidirectProduct.inl g.left = g := by
    apply SemidirectProduct.ext
    · rfl
    · exact hg.symm
  change Classical.choose (distinguishedAction_exists m k h p hp hpk r hr) g ξ j = _
  rw [← heq]
  exact (Classical.choose_spec (distinguishedAction_exists m k h p hp hpk r hr)).2.2.1
    g.left.toAdd ξ j

-- @node: helper:firstFamilySubgroup-basis-eigenvector
/-- For the first-family parameters, suppose
[H has trivial cyclic components](hyp:hH) and [i lies in the subgroup piece of j](hyp:hi).
Then [every n in H sends the i-th standard basis vector to itself multiplied by the
j-th coordinate character at n in the distinguished representation](goal). -/
lemma firstFamilySubgroup_basis_eigenvector
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j i : Fin k)
    (hi : i ∈ firstFamilySubgroupPiece m k h p hp hpk r hr H j) (n : H) :
    (show EuclideanSpace ℂ (Fin k) from (τ).op n.1 (EuclideanSpace.single i (1 : ℂ))) =
      (firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH j n : ℂ) •
        EuclideanSpace.single i (1 : ℂ) := by
  have hif : ∀ n : H, v i.val n.1.left.toAdd = v j.val n.1.left.toAdd := by
    simpa only [firstFamilySubgroupPiece, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  ext a
  rw [distinguishedRepresentation_vectorSubgroup_apply m k h p hp hpk r hr n.1 (hH n.1 n.2)]
  by_cases hai : a = i
  · subst a
    have hpj := firstFamilySubgroupCoordinateCharacter_apply m k h p hp hpk r hr H hH j n
    have hc := congrArg (finiteFieldPhase P
      (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos) (hif n)
    exact congrArg (fun c : ℂ ↦ c * (EuclideanSpace.single i (1 : ℂ) i))
      (hc.trans hpj.symm)
  · simp [hai]

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilySubgroupPiece-card-le-multiplicity
/-- For the first-family parameters, suppose
[every element of H has trivial cyclic component](hyp:hH). Then [the number of coordinates
in the subgroup piece of j is at most the multiplicity of its coordinate character
in the distinguished representation restricted to H](goal). -/
lemma firstFamilySubgroupPiece_card_le_multiplicity
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j : Fin k) :
    ((firstFamilySubgroupPiece m k h p hp hpk r hr H j).card : ℕ∞) ≤
      unitaryMultiplicity
        (circleCharacterUnitaryRepresentation
          (firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH j))
        (restrictUnitary τ H.subtype continuous_subtype_val) := by
  let ρ := restrictUnitary τ H.subtype continuous_subtype_val
  let : FiniteDimensional ℂ ρ.H := by
    change FiniteDimensional ℂ (EuclideanSpace ℂ (Fin k)); infer_instance
  let I := firstFamilySubgroupPiece m k h p hp hpk r hr H j
  let e : I → ρ.H := fun i ↦ EuclideanSpace.single i.1 (1 : ℂ)
  have he : LinearIndependent ℂ e := by
    simpa only [e, Function.comp_def, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin k) ℂ).orthonormal.linearIndependent.comp
        (fun i : I ↦ i.1) Subtype.val_injective)
  have heig : ∀ (g : H) (i : I), ρ.op g (e i) =
      (firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH j g : ℂ) • e i := by
    intro g i
    exact firstFamilySubgroup_basis_eigenvector m k h p hp hpk r hr H hH j i.1 i.2 g
  simpa only [I, ρ, Fintype.card_coe] using
    (character_multiplicity_ge_of_independent_eigenvectors
      (firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH j) ρ e he heig)


end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
-- @node: helper:littleGroupInduction-irreducible-of-stabilizer-eq
/-- For a continuous action of a finite discrete group F on a locally compact,
Hausdorff, second-countable abelian group B, suppose [H is contained in the stabilizer
of a character x](hyp:hH) and [H equals that stabilizer](hyp:heq).
Then [little-group induction from any irreducible representation of H is irreducible](goal). -/
lemma littleGroupInduction_irreducible_of_stabilizer_eq
    (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
    [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (φ : ContinuousFiniteAction B F) (x : SemidirectCharacters B F φ)
    (H : Subgroup F) (hH : H ≤ semidirectStabilizer B F φ x)
    (heq : H = semidirectStabilizer B F φ x) (σ : GroupIrreducibleRepresentation H) :
    (littleGroupInduction B F φ x H σ.1 hH).IsIrreducible := by
  subst H
  exact littleGroupInduction_irreducible B F φ x σ

variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "GA" => firstFamilyGroupAction m k h p hp hpk r hr
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr
local notation "B" => Multiplicative (Fin k → ℂ)
local notation "τ" => distinguishedRepresentation m k h p hp hpk r hr

-- @node: helper:firstFamilyInflatedTau
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
such that [p is congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r)
of [order k](hyp:hr), the [inflated distinguished irreducible representation](goal)
is the distinguished representation of the finite family group extended to the full
semidirect product by letting the complex vector subgroup act trivially. -/
noncomputable def firstFamilyInflatedTau : GroupIrreducibleRepresentation GG :=
  semidirectInflateIrreducible B FF GA
    ⟨τ, distinguishedRepresentation_irreducible m k h p hp hpk r hr⟩

-- @node: helper:firstFamilyInflatedTau-finiteDimensional
/-- For the first-family parameters,
[the inflated distinguished representation has a finite-dimensional complex space](goal). -/
lemma firstFamilyInflatedTau_finiteDimensional :
    FiniteDimensional ℂ (firstFamilyInflatedTau m k h p hp hpk r hr).1.H := by
  change FiniteDimensional ℂ (EuclideanSpace ℂ (Fin k))
  infer_instance

-- @node: helper:firstFamilySubgroupCharacterIrreducible
/-- For [dimensions m and k](hyp:m,k) satisfying [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
with [p congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r) of
[order k](hyp:hr), take [a subgroup H of the finite family group](hyp:H) with
[trivial cyclic components](hyp:hH) and [a coordinate j](hyp:j).
The [coordinate irreducible representation of H](goal) is the one-dimensional unitary
representation associated with its j-th coordinate character. -/
noncomputable def firstFamilySubgroupCharacterIrreducible
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j : Fin k) :
    GroupIrreducibleRepresentation H :=
  ⟨circleCharacterUnitaryRepresentation
    (firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH j),
    circleCharacterUnitaryRepresentation_irreducible _⟩

-- @node: helper:firstFamilySubgroupZeroInduction
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
satisfying [p congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r) of
[order k](hyp:hr), take [a subgroup H of the finite family group](hyp:H) whose
[cyclic components are trivial](hyp:hH), and [a coordinate j](hyp:j).
The [zero-character induced representation](goal) is little-group induction to the full
family group from the j-th coordinate representation of H and the trivial vector character. -/
noncomputable def firstFamilySubgroupZeroInduction
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j : Fin k) :
    GroupUnitaryRepresentation GG :=
  littleGroupInduction B FF GA (1 : PontryaginDual B) H
    (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j).1
    (subgroup_le_semidirectStabilizer_one B FF GA H)

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilySubgroupZeroInduction-tauMultiplicity-ge
/-- For the first-family parameters, suppose
[H has trivial cyclic components](hyp:hH). Then [the multiplicity of the inflated
distinguished representation in zero-character induction from coordinate j of H is
at least the number of coordinates in the subgroup piece of j](goal). -/
lemma firstFamilySubgroupZeroInduction_tauMultiplicity_ge
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j : Fin k) :
    ((firstFamilySubgroupPiece m k h p hp hpk r hr H j).card : ℕ∞) ≤
      unitaryMultiplicity (firstFamilyInflatedTau m k h p hp hpk r hr).1
        (firstFamilySubgroupZeroInduction m k h p hp hpk r hr H hH j) := by
  let ρ : GroupIrreducibleRepresentation FF :=
    ⟨τ, distinguishedRepresentation_irreducible m k h p hp hpk r hr⟩
  let σ := firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j
  have heq := inflationInductionMultiplicity B FF GA H σ ρ
  exact (firstFamilySubgroupPiece_card_le_multiplicity m k h p hp hpk r hr H hH j).trans heq.symm.le

-- @node: helper:FirstFamilyCharacterStratum
/-- For [dimensions m and k](hyp:m,k) satisfying [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
with [p congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r) of
[order k](hyp:hr), the [character stratum for a subgroup H of the finite family group](hyp:H)
is the [space of nonzero complex k-vectors whose stabilizer is exactly H](goal). -/
def FirstFamilyCharacterStratum (H : Subgroup FF) :=
  {x : {x : Fin k → ℂ // x ≠ 0} // MulAction.stabilizer FF x.1 = H}

-- @node: helper:firstFamilyStratumFixedCharacter
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
satisfying [p congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r) of
[order k](hyp:hr), take [a subgroup H of the finite family group](hyp:H) and
[a nonzero vector x whose stabilizer is H](hyp:x). The [associated H-fixed character](goal)
is the vector character corresponding to x under the complex character identification. -/
noncomputable def firstFamilyStratumFixedCharacter (H : Subgroup FF)
    (x : FirstFamilyCharacterStratum m k h p hp hpk r hr H) :
    fixedStabilizerCharacters B FF GA H :=
  ⟨complexCharacterIdentification k x.1.1,
    ((firstFamilyCharacterStabilizer m k h p hp hpk r hr x.1.1).trans x.2).ge⟩

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilyStratumIrreducible
/-- For [dimensions m and k](hyp:m,k) satisfying [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
with [p congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r) of
[order k](hyp:hr), take [a subgroup H of the finite family group](hyp:H) with
[trivial cyclic components](hyp:hH), [a coordinate j](hyp:j), and [a nonzero vector x
whose stabilizer is H](hyp:x). The [stratum irreducible representation](goal) uses
[the vector character corresponding to x](step:1) and [the j-th coordinate irreducible
representation of H](step:2) to [form their irreducible little-group induction](step:3). -/
noncomputable def firstFamilyStratumIrreducible
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j : Fin k)
    (x : FirstFamilyCharacterStratum m k h p hp hpk r hr H) :
    GroupIrreducibleRepresentation GG := by
  let c := firstFamilyStratumFixedCharacter m k h p hp hpk r hr H x
  let σ := firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j
  refine ⟨littleGroupInduction B FF GA c.1 H σ.1 c.2, ?_⟩
  apply littleGroupInduction_irreducible_of_stabilizer_eq B FF GA c.1 H c.2 _ σ
  exact ((firstFamilyCharacterStabilizer m k h p hp hpk r hr x.1.1).trans x.2).symm

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilyStratum-character-tendsto-zero
/-- For the first-family parameters, if
[a sequence of vectors with stabilizer H converges to zero](hyp:hz), then
[their associated H-fixed characters converge to the trivial character within the
space of H-fixed characters](goal). -/
lemma firstFamilyStratum_character_tendsto_zero
    (H : Subgroup FF) (z : ℕ → FirstFamilyCharacterStratum m k h p hp hpk r hr H)
    (hz : Tendsto (fun n ↦ (z n).1.1) atTop (𝓝 (0 : Fin k → ℂ))) :
    Tendsto (fun n ↦ firstFamilyStratumFixedCharacter m k h p hp hpk r hr H (z n)) atTop
      (𝓝 (⟨(1 : PontryaginDual B), subgroup_le_semidirectStabilizer_one B FF GA H⟩ :
        fixedStabilizerCharacters B FF GA H)) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n ↦ complexCharacterIdentification k (z n).1.1) atTop
    (𝓝 (1 : PontryaginDual B))
  rw [← complexCharacterIdentification_zero k]
  exact ((complexCharacterIdentification k).continuous.tendsto 0).comp hz

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilyStratum-classes-tendsto-tau
/-- For the first-family parameters, suppose
[H has trivial cyclic components](hyp:hH) and [a sequence of vectors with stabilizer H
converges to zero](hyp:hz). Then [the unitary equivalence classes induced from these
vectors and coordinate j converge to the class of the inflated distinguished
representation](goal). -/
lemma firstFamilyStratum_classes_tendsto_tau
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j : Fin k)
    (z : ℕ → FirstFamilyCharacterStratum m k h p hp hpk r hr H)
    (hz : Tendsto (fun n ↦ (z n).1.1) atTop (𝓝 (0 : Fin k → ℂ))) :
    Tendsto (fun n ↦ Quotient.mk _ (firstFamilyStratumIrreducible m k h p hp hpk r hr H hH j (z n)))
      atTop (𝓝 (Quotient.mk _ (firstFamilyInflatedTau m k h p hp hpk r hr) : UnitaryDual GG)) := by
  let σ := firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j
  let π := firstFamilyInflatedTau m k h p hp hpk r hr
  let δ := firstFamilySubgroupZeroInduction m k h p hp hpk r hr H hH j
  let : FiniteDimensional ℂ σ.1.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ π.1.H := firstFamilyInflatedTau_finiteDimensional m k h p hp hpk r hr
  let : FiniteDimensional ℂ δ.H := inducedCovariantSpace_finiteDimensional FF H σ.1
  have hM : 0 < ((firstFamilySubgroupPiece m k h p hp hpk r hr H j).card : ℕ∞) := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨j, firstFamilySubgroupPiece_self m k h p hp hpk r hr H j⟩
  have hmu : 0 < unitaryMultiplicity π.1 δ :=
    hM.trans_le (firstFamilySubgroupZeroInduction_tauMultiplicity_ge m k h p hp hpk r hr H hH j)
  obtain ⟨T, hT, hTi⟩ := exists_nonzero_reverse_intertwiner_of_multiplicity_pos π.1 δ hmu
  exact littleGroupInduction_class_tendsto_of_quotient_intertwiner B FF GA H σ.1
    (firstFamilyStratum_character_tendsto_zero m k h p hp hpk r hr H z hz)
    (fun n ↦ (firstFamilyStratumIrreducible m k h p hp hpk r hr H hH j (z n)).2)
    π T hT hTi

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilyStratum-rank-eventually-ge-tau
/-- For the first-family parameters, suppose
[H has trivial cyclic components](hyp:hH) and [a sequence of vectors with stabilizer H
converges to zero](hyp:hz). For any group-algebra element, [its operator rank in the
representations induced from coordinate j is eventually at least its rank in the inflated
distinguished representation times the size of the subgroup piece of j](goal). -/
lemma firstFamilyStratum_rank_eventually_ge_tau
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j : Fin k)
    (z : ℕ → FirstFamilyCharacterStratum m k h p hp hpk r hr H)
    (hz : Tendsto (fun n ↦ (z n).1.1) atTop (𝓝 (0 : Fin k → ℂ)))
    (a : GroupAlgebra GG) :
    ∀ᶠ n in atTop,
      (firstFamilySubgroupPiece m k h p hp hpk r hr H j).card *
        Module.finrank ℂ (LinearMap.range ((groupIntegratedRepresentation GG
          (firstFamilyInflatedTau m k h p hp hpk r hr).1).ρ a).toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range ((groupIntegratedRepresentation GG
        (firstFamilyStratumIrreducible m k h p hp hpk r hr H hH j (z n)).1).ρ a).toLinearMap) := by
  let σ := firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j
  let π := firstFamilyInflatedTau m k h p hp hpk r hr
  let δ := firstFamilySubgroupZeroInduction m k h p hp hpk r hr H hH j
  let : FiniteDimensional ℂ σ.1.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ π.1.H := firstFamilyInflatedTau_finiteDimensional m k h p hp hpk r hr
  let : FiniteDimensional ℂ δ.H := inducedCovariantSpace_finiteDimensional FF H σ.1
  have hbound := unitaryMultiplicity_mul_integrated_finrank_le π.1 δ π.2
    (firstFamilySubgroupPiece m k h p hp hpk r hr H j).card
    (firstFamilySubgroupZeroInduction_tauMultiplicity_ge m k h p hp hpk r hr H hH j) a
  have hlim := littleGroupInduction_eventually_finrank_range B FF GA H σ.1
    (firstFamilyStratum_character_tendsto_zero m k h p hp hpk r hr H z hz) a
  filter_upwards [hlim] with n hn
  exact hbound.trans hn



end Papers.PedersenFellMooreRanks

