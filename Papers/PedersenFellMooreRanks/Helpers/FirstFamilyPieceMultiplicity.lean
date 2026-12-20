module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyMergerMultiplicity

/-! # Exact piece multiplicity

The draft's equality is proved by coordinate evaluation on the actual character piece.
No literature axiom is introduced.
-/
@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "tauF" => distinguishedRepresentation m k h p hp hpk r hr
set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilySubgroupPiece-multiplicity-eq-card
/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
if [every element of H has trivial cyclic component](hyp:hH), then [the multiplicity of the
character at j in the distinguished representation restricted to H equals the number of
positions in the subgroup piece of j](goal). -/
lemma firstFamilySubgroupPiece_multiplicity_eq_card
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j : Fin k) :
    unitaryMultiplicity
      (circleCharacterUnitaryRepresentation
        (firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH j))
      (restrictUnitary tauF H.subtype continuous_subtype_val) =
        ((firstFamilySubgroupPiece m k h p hp hpk r hr H j).card : ℕ∞) := by
  classical
  let χ := firstFamilySubgroupCoordinateCharacter m k h p hp hpk r hr H hH j
  let σ := circleCharacterUnitaryRepresentation χ
  let ρ := restrictUnitary tauF H.subtype continuous_subtype_val
  let I := firstFamilySubgroupPiece m k h p hp hpk r hr H j
  let E := EuclideanSpace ℂ (Fin k)
  have hcoord (T : intertwinerSpace σ ρ) (i : Fin k) (hi : i ∉ I) :
      (show E from T.1 (1 : ℂ)) i = 0 := by
    by_contra hzi
    have hTi := (Classical.choose_spec (intertwinerSpace_exists σ ρ) T.1).mp T.2
    apply hi
    apply (firstFamilySubgroupCoordinateCharacter_eq_iff m k h p hp hpk r hr H hH i j).mp
    apply PontryaginDual.ext
    intro n
    apply Subtype.ext
    have hn := hTi n (1 : ℂ)
    let A : ℂ →L[ℂ] E := T.1
    change A ((χ n : ℂ) • (1 : ℂ)) = (tauF).op n.1 (A 1) at hn
    rw [map_smul] at hn
    have hv := congrArg (fun ξ : E ↦ ξ i) hn
    rw [distinguishedRepresentation_vectorSubgroup_apply m k h p hp hpk r hr
      n.1 (hH n.1 n.2)] at hv
    change (χ n : ℂ) * (A 1) i =
      _ * (A 1) i at hv
    have hc := (mul_right_cancel₀ hzi hv).symm
    rw [firstFamilySubgroupCoordinateCharacter_apply]
    exact hc
  let ev : intertwinerSpace σ ρ →ₗ[ℂ] (I → ℂ) := {
    toFun T i := (show E from T.1 (1 : ℂ)) i.1
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hev : Function.Injective ev := by
    intro T S hTS
    have h1 : (show E from T.1 (1 : ℂ)) = (show E from S.1 (1 : ℂ)) := by
      ext i
      by_cases hi : i ∈ I
      · exact congrFun hTS ⟨i, hi⟩
      · rw [hcoord T i hi, hcoord S i hi]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    change ∀ z : ℂ, T.1 z = S.1 z
    intro z
    have hz : z = z • (1 : ℂ) := by simp
    rw [hz, map_smul, map_smul]
    exact congrArg (fun ξ : E ↦ z • ξ) h1
  let : FiniteDimensional ℂ σ.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ ρ.H := by change FiniteDimensional ℂ E; infer_instance
  let hfd : FiniteDimensional ℂ (intertwinerSpace σ ρ) := intertwinerSpace_finiteDimensional σ ρ
  have hd : Module.finrank ℂ (intertwinerSpace σ ρ) ≤ I.card := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective hev
  apply le_antisymm
  · change linearDimension (intertwinerSpace σ ρ) ≤ (I.card : ℕ∞)
    rw [linearDimension, if_pos hfd]
    exact_mod_cast hd
  · exact firstFamilySubgroupPiece_card_le_multiplicity m k h p hp hpk r hr H hH j
end Papers.PedersenFellMooreRanks


namespace Papers.PedersenFellMooreRanks
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilyPiece-multiplicity-eq-card
/-- Fix [a nonzero complex coordinate vector x](hyp:x). With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
[the multiplicity of a piece's character in the distinguished representation restricted to
the stabilizer of a nonzero vector equals the number of positions in that piece](goal). -/
lemma firstFamilyPiece_multiplicity_eq_card
    (x : {x : Fin k → ℂ // x ≠ 0}) (C : FirstFamilyPiece m k h p hp hpk r hr x) :
    unitaryMultiplicity
      (circleCharacterUnitaryRepresentation (firstFamilyPieceCharacter m k h p hp hpk r hr x C))
      (restrictUnitary (distinguishedRepresentation m k h p hp hpk r hr)
        (MulAction.stabilizer (FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1).subtype
        continuous_subtype_val) = (C.1.card : ℕ∞) := by
  classical
  obtain ⟨j, hj, hC⟩ := C.2.2
  let H := MulAction.stabilizer (FirstFamilyFiniteGroup m k h p hp hpk r hr) x.1
  let hH := fun g hg ↦
    (firstFamily_stabilizer_le_vectorGroup m k h p hp hpk r hr x.1 x.2).1 g hg
  have hI : firstFamilySubgroupPiece m k h p hp hpk r hr H j = C.1 := by
    ext i
    simp only [firstFamilySubgroupPiece, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hC i).symm
  have hm := firstFamilySubgroupPiece_multiplicity_eq_card m k h p hp hpk r hr H hH j
  rw [hI, firstFamilySubgroupCoordinateCharacter_eq_piece m k h p hp hpk r hr x C j hj] at hm
  exact hm
end Papers.PedersenFellMooreRanks

