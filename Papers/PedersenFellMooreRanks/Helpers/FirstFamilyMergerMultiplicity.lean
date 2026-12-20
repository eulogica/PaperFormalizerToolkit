module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilySubgroupModels

/-! # FirstFamilyMergerMultiplicity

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
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "v" => firstFamilyV m k h p hp hpk r hr

-- @node: helper:firstFamily-phase-injective
/-- [The finite-field phase character
for the first family takes distinct values at distinct field elements](goal). -/
lemma firstFamily_phase_injective :
    Function.Injective (finiteFieldPhase P
      (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos) := by
  let hpP := (firstFamilyPrimeFact m k h p hp hpk r hr).out
  let : NeZero P := ⟨hpP.ne_zero⟩
  apply AddChar.injective_iff.mpr
  intro u hu
  have hroot : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (P : ℂ))) P :=
    Complex.isPrimitiveRoot_exp P hpP.ne_zero
  have hprim : AddChar.IsPrimitive
      (finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos) := by
    change AddChar.IsPrimitive (AddChar.zmodChar P (phaseRoot_pow P hpP.pos))
    exact AddChar.zmodChar_primitive_of_primitive_root P hroot
  exact (AddChar.IsPrimitive.zmod_char_eq_one_iff P hprim u).mp hu

-- @node: helper:firstFamilySubgroupCoordinateCharacter-eq-iff
/-- For [a subgroup H of the finite first-family group](hyp:H) and [coordinate indices i and j](hyp:i,j),
if [every element of H has trivial
cyclic component](hyp:hH), then [the coordinate characters indexed by i and j on H are equal
exactly when i belongs to the coordinate piece of j determined by H](goal). -/
lemma firstFamilySubgroupCoordinateCharacter_eq_iff
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (i j : Fin k) :
    firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH i =
      firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH j ↔
      i ∈ firstFamilySubgroupPiece m k h p hp hpk r hr H j := by
  classical
  simp only [firstFamilySubgroupPiece, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro he n
    have hn := congrArg (fun χ : PontryaginDual H ↦ (χ n : ℂ)) he
    rw [firstFamilySubgroupCoordinateCharacter_apply,
      firstFamilySubgroupCoordinateCharacter_apply] at hn
    exact firstFamily_phase_injective m k h p hp hpk r hr hn
  · intro he
    apply PontryaginDual.ext
    intro n
    apply Subtype.ext
    rw [firstFamilySubgroupCoordinateCharacter_apply,
      firstFamilySubgroupCoordinateCharacter_apply, he n]

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilySubgroupCharacter-restrict-equivalent
/-- For [subgroups H and K of the finite first-family group](hyp:H,K) and
[coordinate indices i and j](hyp:i,j), if [H has trivial cyclic
components](hyp:hH), [K has trivial cyclic components](hyp:hK), [H is contained in K](hyp:hHK),
and [i belongs to the coordinate piece of j on H](hyp:hij), then [the character representation
indexed by j on H is unitarily equivalent to the restriction of that indexed by i on K](goal). -/
lemma firstFamilySubgroupCharacter_restrict_equivalent
    (H K : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1)
    (hK : ∀ g ∈ K, g.right = 1) (hHK : H ≤ K) (i j : Fin k)
    (hij : i ∈ firstFamilySubgroupPiece m k h p hp hpk r hr H j) :
    GroupRepresentationUnitaryEquivalent H
      (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j).1
      (restrictUnitary
        (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr K hK i).1
        (Subgroup.inclusion hHK) (continuous_subtype_val.subtype_mk _)) := by
  refine ⟨LinearIsometryEquiv.refl ℂ ℂ, ?_⟩
  intro n z
  change
    (firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH j n : ℂ) • z =
    (firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr K hK i
      (Subgroup.inclusion hHK n) : ℂ) • z
  have hval : v i.val n.1.left.toAdd = v j.val n.1.left.toAdd := by
    have hall : ∀ n : H, v i.val n.1.left.toAdd = v j.val n.1.left.toAdd := by
      simpa only [firstFamilySubgroupPiece, Finset.mem_filter, Finset.mem_univ, true_and]
        using hij
    exact hall n
  rw [firstFamilySubgroupCoordinateCharacter_apply,
    firstFamilySubgroupCoordinateCharacter_apply]
  exact congrArg (fun a : ZMod P ↦
    finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos a • z) hval.symm



end Papers.PedersenFellMooreRanks



namespace Papers.PedersenFellMooreRanks
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "GA" => firstFamilyGroupAction m k h p hp hpk r hr
local notation "B" => Multiplicative (Fin k → ℂ)

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilySubgroupInductionMultiplicity
/-- For [a character x of the normal complex vector group](hyp:x),
[subgroups H and K of the finite first-family group](hyp:H,K), and
[coordinate indices i and j](hyp:i,j), suppose [H has trivial cyclic
components](hyp:hH), [K has trivial cyclic components](hyp:hK), [H is contained in K](hyp:hHK),
[K fixes the character x](hyp:hKx), [K is its full stabilizer](hyp:heq), and [i belongs to
the coordinate piece of j on H](hyp:hij). Then [the representation induced from coordinate i
on K occurs with multiplicity one in the representation induced from coordinate j on H,
both induced using x](goal). -/
lemma firstFamilySubgroupInductionMultiplicity
    (x : SemidirectCharacters B FF GA)
    (H K : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1)
    (hK : ∀ g ∈ K, g.right = 1) (hHK : H ≤ K)
    (hKx : K ≤ semidirectStabilizer B FF GA x)
    (heq : K = semidirectStabilizer B FF GA x) (i j : Fin k)
    (hij : i ∈ firstFamilySubgroupPiece m k h p hp hpk r hr H j) :
    unitaryMultiplicity
      (littleGroupInduction B FF GA x K
        (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr K hK i).1 hKx)
      (littleGroupInduction B FF GA x H
        (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j).1
        (hHK.trans hKx)) = 1 := by
  let σ := firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j
  let ρ := firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr K hK i
  let : FiniteDimensional ℂ σ.1.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ ρ.1.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ
      (restrictUnitary ρ.1 (Subgroup.inclusion hHK)
        (continuous_subtype_val.subtype_mk _)).H := by
    change FiniteDimensional ℂ ρ.1.H
    infer_instance
  have hm := littleGroupMultiplicity_of_stabilizer_eq B FF GA x H K hHK hKx heq σ ρ
  apply hm.trans
  exact unitaryMultiplicity_eq_one_of_unitaryEquivalent σ.1
    (restrictUnitary ρ.1 (Subgroup.inclusion hHK) (continuous_subtype_val.subtype_mk _))
    σ.2 (firstFamilySubgroupCharacter_restrict_equivalent m k h p hp hpk r hr
      H K hH hK hHK i j hij)

end Papers.PedersenFellMooreRanks



namespace Papers.PedersenFellMooreRanks
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "GA" => firstFamilyGroupAction m k h p hp hpk r hr
local notation "B" => Multiplicative (Fin k → ℂ)

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilySubgroupInduction-inequivalent
/-- For [a character x of the normal complex vector group](hyp:x),
[a subgroup H of the finite first-family group](hyp:H), and [coordinate indices i and j](hyp:i,j),
if [H has trivial cyclic
components](hyp:hH), [H fixes the character x](hyp:hHx), [H is the full stabilizer of x](hyp:heq),
and [i lies outside the coordinate piece of j on H](hyp:hij), then [the representations
induced using x from coordinates j and i on H are not unitarily equivalent](goal). -/
lemma firstFamilySubgroupInduction_inequivalent
    (x : SemidirectCharacters B FF GA)
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1)
    (hHx : H ≤ semidirectStabilizer B FF GA x)
    (heq : H = semidirectStabilizer B FF GA x) (i j : Fin k)
    (hij : i ∉ firstFamilySubgroupPiece m k h p hp hpk r hr H j) :
    ¬ GroupRepresentationUnitaryEquivalent (SemidirectGroup B FF GA)
      (littleGroupInduction B FF GA x H
        (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j).1 hHx)
      (littleGroupInduction B FF GA x H
        (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH i).1 hHx) := by
  let σ := firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH i
  let ρ := firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j
  let θ := restrictUnitary ρ.1 (Subgroup.inclusion (le_rfl : H ≤ H))
    (continuous_subtype_val.subtype_mk _)
  let π := littleGroupInduction B FF GA x H ρ.1 hHx
  let δ := littleGroupInduction B FF GA x H σ.1 hHx
  let : FiniteDimensional ℂ σ.1.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ ρ.1.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ θ.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ π.H := inducedCovariantSpace_finiteDimensional FF H ρ.1
  let : FiniteDimensional ℂ δ.H := inducedCovariantSpace_finiteDimensional FF H σ.1
  have hrθ : GroupRepresentationUnitaryEquivalent H ρ.1 θ :=
    firstFamilySubgroupCharacter_restrict_equivalent m k h p hp hpk r hr
      H H hH hH le_rfl j j (firstFamilySubgroupPiece_self m k h p hp hpk r hr H j)
  have hμ : unitaryMultiplicity π δ = unitaryMultiplicity σ.1 θ :=
    littleGroupMultiplicity_of_stabilizer_eq B FF GA x H H le_rfl hHx heq σ ρ
  have hμθ : unitaryMultiplicity σ.1 θ = unitaryMultiplicity σ.1 ρ.1 :=
    unitaryMultiplicity_congr_unitary σ.1 σ.1 θ ρ.1
      (groupRepresentationUnitaryEquivalent_refl H σ.1)
      (groupRepresentationUnitaryEquivalent_symm H hrθ)
  have hχ :
      firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH i ≠
        firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH j :=
    fun he ↦ hij ((firstFamilySubgroupCoordinateCharacter_eq_iff
      m k h p hp hpk r hr H hH i j).mp he)
  have hzero : unitaryMultiplicity σ.1 ρ.1 = 0 :=
    circleCharacterMultiplicity_eq_zero_of_ne _ _ hχ
  intro hEq
  have hone : unitaryMultiplicity π δ = 1 :=
    unitaryMultiplicity_eq_one_of_unitaryEquivalent π δ
      (littleGroupInduction_irreducible_of_stabilizer_eq B FF GA x H hHx heq ρ) hEq
  have hz : (1 : ℕ∞) = 0 := hone.symm.trans (hμ.trans (hμθ.trans hzero))
  exact one_ne_zero hz
end Papers.PedersenFellMooreRanks

