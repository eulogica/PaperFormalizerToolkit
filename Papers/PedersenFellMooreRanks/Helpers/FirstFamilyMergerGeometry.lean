module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyMergerMultiplicity
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyUniformNeighborhoods

/-! # FirstFamilyMergerGeometry

Paper-owned proof helpers for the first-family Fell rank; no new literature axioms.
-/

@[expose] public section

universe u


namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "P" => firstFamilyPrime m k h p hp hpk r hr
local notation "N" => FirstFamilyVectorGroup m k h p hp hpk r hr
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "GA" => firstFamilyGroupAction m k h p hp hpk r hr
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr
local notation "B" => Multiplicative (Fin k → ℂ)
local notation "stK" => firstFamilyStabilizerKernel m k h p hp hpk r hr
local notation "rc" => firstFamilyCodimension m k h p hp hpk r hr
local notation "lam" => firstFamilyLambda m k h p hp hpk r hr
local notation "next" => cycleIndex k (Nat.zero_lt_of_lt (And.right h))

-- @node: helper:firstFamily-stabilizer-le-of-kernel-le
/-- For [nonzero complex vectors x and y with k coordinates](hyp:x,y),
if [the stabilizer kernel of x is contained in that of y](hyp:hxy),
then [every element of the finite first-family group fixing x also fixes y](goal). -/
lemma firstFamily_stabilizer_le_of_kernel_le
    (x y : {x : Fin k → ℂ // x ≠ 0}) (hxy : stK x ≤ stK y) :
    MulAction.stabilizer FF x.1 ≤ MulAction.stabilizer FF y.1 := by
  intro g hg
  rw [firstFamilyStabilizerKernel_eq] at hg ⊢
  obtain ⟨n, hn, rfl⟩ := hg
  exact ⟨n, hxy hn, rfl⟩

-- @node: helper:firstFamily-stabilizer-eq-of-kernel-eq
/-- For [nonzero complex vectors x and y with k coordinates](hyp:x,y),
if [x and y have equal stabilizer kernels](hyp:hxy), then
[their stabilizer subgroups in the finite first-family group are equal](goal). -/
lemma firstFamily_stabilizer_eq_of_kernel_eq
    (x y : {x : Fin k → ℂ // x ≠ 0}) (hxy : stK x = stK y) :
    MulAction.stabilizer FF x.1 = MulAction.stabilizer FF y.1 :=
  le_antisymm (firstFamily_stabilizer_le_of_kernel_le m k h p hp hpk r hr x y hxy.le)
    (firstFamily_stabilizer_le_of_kernel_le m k h p hp hpk r hr y x hxy.ge)

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamilyCoordinateIrreducible-eq-of-piece
/-- For [a nonzero complex vector x with k coordinates](hyp:x) and [coordinate indices i and j](hyp:i,j),
if [i and j lie in the same piece, meaning their
v functionals agree on the stabilizer kernel of x](hyp:hij), then [the coordinate
irreducible representations associated with x at i and j are equal](goal). -/
lemma firstFamilyCoordinateIrreducible_eq_of_piece
    (x : {x : Fin k → ℂ // x ≠ 0}) (i j : Fin k)
    (hij : i ∈ firstFamilyKernelPiece m k h p hp hpk r hr (stK x) j) :
    firstFamilyCoordinateIrreducible m k h p hp hpk r hr x i =
      firstFamilyCoordinateIrreducible m k h p hp hpk r hr x j := by
  let H := MulAction.stabilizer FF x.1
  let hH := fun g hg ↦
    (firstFamily_stabilizer_le_vectorGroup m k h p hp hpk r hr x.1 x.2).1 g hg
  have hpiece : i ∈ firstFamilySubgroupPiece m k h p hp hpk r hr H j := by
    rw [firstFamilySubgroupPiece_eq_kernelPiece]
    exact hij
  have hχ := (firstFamilySubgroupCoordinateCharacter_eq_iff
    m k h p hp hpk r hr H hH i j).mpr hpiece
  have hσ : (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH i).1 =
      (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j).1 :=
    congrArg circleCharacterUnitaryRepresentation hχ
  have hHx : H ≤ semidirectStabilizer B FF GA (complexCharacterIdentification k x.1) :=
    (firstFamilyCharacterStabilizer m k h p hp hpk r hr x.1).symm.le
  apply Subtype.ext
  change littleGroupInduction B FF GA (complexCharacterIdentification k x.1) H
    (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH i).1 hHx =
    littleGroupInduction B FF GA (complexCharacterIdentification k x.1) H
    (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j).1 hHx
  rw [hσ]

-- @node: helper:firstFamily-piece-boundary-rank-increase
/-- For [a nonzero complex vector x with k coordinates](hyp:x) and [a coordinate index j₀](hyp:j₀),
if [the codimension of x is less than m](hyp:hx), then
[the kernel piece containing j₀ contains an index j where x is zero,
whose cyclic successor lies outside its piece, and replacing coordinate j by any nonzero
complex number increases the codimension of x by exactly one](goal).

A kernel piece consists of indices whose v functionals agree on the stabilizer kernel. -/
lemma firstFamily_piece_boundary_rank_increase
    (x : {x : Fin k → ℂ // x ≠ 0}) (hx : rc x < m) (j₀ : Fin k) :
    ∃ (j : Fin k) (hj : x.1 j = 0),
      j ∈ firstFamilyKernelPiece m k h p hp hpk r hr (stK x) j₀ ∧
      next j ∉ firstFamilyKernelPiece m k h p hp hpk r hr (stK x) j ∧
      ∀ ε : ℂ, ε ≠ 0 →
        rc (perturbCoordinateNonzero k x j hj ε) = rc x + 1 := by
  have hKne : stK x ≠ ⊥ := by
    intro he
    have hd : rc x = m := by
      change Module.finrank (ZMod P) (N ⧸ stK x) = m
      rw [he, Submodule.finrank_quotient]
      simp [FirstFamilyVectorGroup]
    omega
  obtain ⟨j, hjC, hnext⟩ := firstFamilyKernelPiece_boundary
    m k h p hp hpk r hr _ hKne j₀
  have heq := firstFamilyKernelPiece_eq_of_mem m k h p hp hpk r hr (stK x) j j₀ hjC
  have hnext' : next j ∉ firstFamilyKernelPiece m k h p hp hpk r hr (stK x) j := by
    rw [heq]
    exact hnext
  obtain ⟨n, hn, hln⟩ := firstFamilyKernelPiece_boundary_nonzero
    m k h p hp hpk r hr _ j hnext'
  have hj : x.1 j = 0 := by
    by_contra hj
    have hm := hn
    simp only [firstFamilyStabilizerKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hm
    exact hln (hm j hj)
  refine ⟨j, hj, hjC, hnext', fun ε hε ↦ ?_⟩
  change Module.finrank (ZMod P) (N ⧸ stK (perturbCoordinateNonzero k x j hj ε)) = _
  rw [firstFamilyStabilizerKernel_perturb m k h p hp hpk r hr x j hj ε hε]
  exact finrank_quotient_inf_ker_eq_add_one (stK x) (lam j.val) ⟨n, hn, hln⟩

end Papers.PedersenFellMooreRanks

