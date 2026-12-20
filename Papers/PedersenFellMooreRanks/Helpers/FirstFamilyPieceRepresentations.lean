module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyPieceCombinatorics
public import Papers.PedersenFellMooreRanks.Helpers.CircleCharacterRepresentation

/-! # FirstFamilyPieceRepresentations

Paper-owned proof helper; no new literature axioms.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "P" => firstFamilyPrime m k h p hp hpk r hr
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "τ" => distinguishedRepresentation m k h p hp hpk r hr
local notation "v" => firstFamilyV m k h p hp hpk r hr

/-- Fix [a nonzero complex coordinate vector x](hyp:x). With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
[applying a stabilizer element to a vector in the distinguished representation multiplies
its j-th coordinate by the finite-field phase of the j-th functional evaluated on the vector
component of that element](goal). -/
lemma distinguishedRepresentation_stabilizer_apply
    (x : {x : Fin k → ℂ // x ≠ 0}) (n : MulAction.stabilizer FF x.1)
    (ξ : EuclideanSpace ℂ (Fin k)) (j : Fin k) :
    (show EuclideanSpace ℂ (Fin k) from (τ).op n.1 ξ) j =
      finiteFieldPhase P (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
      (v j.val n.1.left.toAdd) * ξ j := by
  have hn := (firstFamily_stabilizer_le_vectorGroup m k h p hp hpk r hr x.1 x.2).1 n.1 n.2
  have heq : SemidirectProduct.inl n.1.left = n.1 := by
    apply SemidirectProduct.ext
    · rfl
    · exact hn.symm
  change Classical.choose (distinguishedAction_exists m k h p hp hpk r hr) n.1 ξ j = _
  rw [← heq]
  exact (Classical.choose_spec (distinguishedAction_exists m k h p hp hpk r hr)).2.2.1
    n.1.left.toAdd ξ j

/-- Fix [a nonzero complex coordinate vector x](hyp:x). With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
if [i belongs to the piece C](hyp:hi), then [the i-th coordinate unit vector is an eigenvector
for every stabilizer element in the distinguished representation, with eigenvalue given by
the character of C](goal). -/
lemma firstFamilyPiece_basis_eigenvector
    (x : {x : Fin k → ℂ // x ≠ 0}) (C : FirstFamilyPiece m k h p hp hpk r hr x)
    (i : Fin k) (hi : i ∈ C.1) (n : MulAction.stabilizer FF x.1) :
    (show EuclideanSpace ℂ (Fin k) from (τ).op n.1 (EuclideanSpace.single i (1 : ℂ))) =
      (firstFamilyPieceCharacter m k h p hp hpk r hr x C n : ℂ) •
        EuclideanSpace.single i (1 : ℂ) := by
  ext j
  rw [distinguishedRepresentation_stabilizer_apply m k h p hp hpk r hr]
  by_cases hji : j = i
  · subst j
    have hc := Classical.choose_spec (pieceCharacter_exists m k h p hp hpk r hr x C) n i hi
    exact congrArg (fun c : ℂ ↦ c * (EuclideanSpace.single i (1 : ℂ) i)) hc.symm
  · simp [hji]

set_option backward.isDefEq.respectTransparency false in
/-- For [dimension m](hyp:m), [cycle length k](hyp:k) with [zero less than m less than k](hyp:h),
[modulus p](hyp:p) that is [prime](hyp:hp) and [congruent to one modulo k](hyp:hpk),
[a nonzero residue r](hyp:r) of [exact order k](hyp:hr), [a nonzero complex vector x](hyp:x),
[a first-family piece C at x](hyp:C), and [a position i in C](hyp:i), the [coordinate
intertwiner](goal) uses [the linear map sending each complex scalar to that scalar times the
i-th coordinate unit vector](step:1) to intertwine the character of C with the distinguished
representation restricted to the stabilizer of x. -/
noncomputable def firstFamilyPieceCoordinateIntertwiner
    (x : {x : Fin k → ℂ // x ≠ 0}) (C : FirstFamilyPiece m k h p hp hpk r hr x)
    (i : C.1) :
    intertwinerSpace (circleCharacterUnitaryRepresentation
      (firstFamilyPieceCharacter m k h p hp hpk r hr x C))
      (restrictUnitary τ (MulAction.stabilizer FF x.1).subtype continuous_subtype_val) := by
  let T : ℂ →L[ℂ] EuclideanSpace ℂ (Fin k) :=
    (1 : ℂ →L[ℂ] ℂ).smulRight (EuclideanSpace.single i.1 (1 : ℂ))
  refine ⟨T, ?_⟩
  apply (Classical.choose_spec (intertwinerSpace_exists
    (circleCharacterUnitaryRepresentation (firstFamilyPieceCharacter m k h p hp hpk r hr x C))
    (restrictUnitary τ (MulAction.stabilizer FF x.1).subtype continuous_subtype_val)) T).mpr
  change ∀ (n : MulAction.stabilizer FF x.1) (z : ℂ),
    ((firstFamilyPieceCharacter m k h p hp hpk r hr x C n : ℂ) * z) •
      EuclideanSpace.single i.1 (1 : ℂ) =
    (τ).op n.1 (z • EuclideanSpace.single i.1 (1 : ℂ))
  intro n z
  rw [map_smul]
  calc
    _ = z • ((firstFamilyPieceCharacter m k h p hp hpk r hr x C n : ℂ) •
        EuclideanSpace.single i.1 (1 : ℂ)) := by rw [smul_smul, mul_comm]
    _ = _ := congrArg (fun η : EuclideanSpace ℂ (Fin k) ↦ z • η)
      (firstFamilyPiece_basis_eigenvector m k h p hp hpk r hr x C i.1 i.2 n).symm


set_option backward.isDefEq.respectTransparency false in
/-- Fix [a nonzero complex coordinate vector x](hyp:x). With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
[the coordinate intertwiners indexed by the positions in a first-family piece are linearly
independent over the complex numbers](goal). -/
lemma firstFamilyPieceCoordinateIntertwiner_linearIndependent
    (x : {x : Fin k → ℂ // x ≠ 0}) (C : FirstFamilyPiece m k h p hp hpk r hr x) :
    LinearIndependent ℂ (firstFamilyPieceCoordinateIntertwiner m k h p hp hpk r hr x C) := by
  let σ := circleCharacterUnitaryRepresentation (firstFamilyPieceCharacter m k h p hp hpk r hr x C)
  let τH := restrictUnitary τ (MulAction.stabilizer FF x.1).subtype continuous_subtype_val
  let ev : intertwinerSpace σ τH →ₗ[ℂ] EuclideanSpace ℂ (Fin k) := {
    toFun T := (show ℂ →L[ℂ] EuclideanSpace ℂ (Fin k) from T.1) 1
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  apply LinearIndependent.of_comp ev
  have heq : ev ∘ (firstFamilyPieceCoordinateIntertwiner m k h p hp hpk r hr x C) =
      fun i : C.1 ↦ EuclideanSpace.single i.1 (1 : ℂ) := by
    funext i
    change (1 : ℂ) • EuclideanSpace.single i.1 (1 : ℂ) = _
    exact one_smul ℂ _
  rw [heq]
  simpa only [Function.comp_def, EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun (Fin k) ℂ).orthonormal.linearIndependent.comp
      (fun i : C.1 ↦ i.1) Subtype.val_injective)

set_option backward.isDefEq.respectTransparency false in
-- keep: Preserve the verified public firstFamilyPiece_card_le_multiplicity interface in FirstFamilyPieceRepresentations from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- Fix [a nonzero complex coordinate vector x](hyp:x). With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
[the number of positions in a first-family piece is at most the multiplicity of its character
in the distinguished representation restricted to the stabilizer of the underlying vector](goal). -/
lemma firstFamilyPiece_card_le_multiplicity
    (x : {x : Fin k → ℂ // x ≠ 0}) (C : FirstFamilyPiece m k h p hp hpk r hr x) :
    (C.1.card : ℕ∞) ≤ unitaryMultiplicity
      (circleCharacterUnitaryRepresentation (firstFamilyPieceCharacter m k h p hp hpk r hr x C))
      (restrictUnitary τ (MulAction.stabilizer FF x.1).subtype continuous_subtype_val) := by
  let σ := circleCharacterUnitaryRepresentation (firstFamilyPieceCharacter m k h p hp hpk r hr x C)
  let τH := restrictUnitary τ (MulAction.stabilizer FF x.1).subtype continuous_subtype_val
  let : FiniteDimensional ℂ σ.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ τH.H := by
    change FiniteDimensional ℂ (EuclideanSpace ℂ (Fin k)); infer_instance
  let : FiniteDimensional ℂ (intertwinerSpace σ τH) := intertwinerSpace_finiteDimensional σ τH
  have h := firstFamilyPieceCoordinateIntertwiner_linearIndependent m k h p hp hpk r hr x C
  have hcard := h.fintype_card_le_finrank
  change (C.1.card : ℕ∞) ≤ linearDimension (intertwinerSpace σ τH)
  rw [linearDimension, if_pos (inferInstance : FiniteDimensional ℂ (intertwinerSpace σ τH))]
  exact_mod_cast (show C.1.card ≤ Module.finrank ℂ (intertwinerSpace σ τH) by simpa using hcard)

end Papers.PedersenFellMooreRanks



