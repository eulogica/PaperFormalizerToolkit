module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyMergerGeometry
public import Papers.PedersenFellMooreRanks.Helpers.TwoIrreducibleIntegratedRanks

/-! # FirstFamilyMergerSequences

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
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "GA" => firstFamilyGroupAction m k h p hp hpk r hr
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr
local notation "B" => Multiplicative (Fin k → ℂ)
set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamily-merger-sequence
/-- For [a nonzero complex vector x with k coordinates](hyp:x),
[subgroups H and K of the finite first-family group](hyp:H,K), [coordinate indices i and j](hyp:i,j),
[a sequence z of nonzero vectors with stabilizer H](hyp:z), and
[a group-algebra element a](hyp:a), suppose [H has trivial cyclic
components](hyp:hH), [K has trivial cyclic components](hyp:hK), [H is contained in K](hyp:hHK),
[K is the stabilizer of the nonzero vector x](hyp:heq), [i and j belong to the same coordinate
piece for H](hyp:hmerge), [they belong to different pieces for K](hyp:hsep), and [the vectors
of the sequence z, each with stabilizer H, converge to x](hyp:hz). Then [the classes induced
from coordinate j along z converge in the unitary dual to the class induced from coordinate j
at x, and eventually the operator rank of a along z is at least the sum of its ranks in the
representations induced from coordinates j and i at x](goal). -/
lemma firstFamily_merger_sequence
    (x : {x : Fin k → ℂ // x ≠ 0})
    (H K : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1)
    (hK : ∀ g ∈ K, g.right = 1) (hHK : H ≤ K)
    (heq : K = MulAction.stabilizer FF x.1)
    (i j : Fin k)
    (hmerge : i ∈ firstFamilySubgroupPiece m k h p hp hpk r hr H j)
    (hsep : i ∉ firstFamilySubgroupPiece m k h p hp hpk r hr K j)
    (z : ℕ → FirstFamilyCharacterStratum m k h p hp hpk r hr H)
    (hz : Tendsto (fun n ↦ (z n).1.1) atTop (𝓝 x.1)) (a : GroupAlgebra GG) :
    let hKx : K ≤ semidirectStabilizer B FF GA (complexCharacterIdentification k x.1) :=
      (heq.trans (firstFamilyCharacterStabilizer m k h p hp hpk r hr x.1).symm).le
    let πj := littleGroupInduction B FF GA (complexCharacterIdentification k x.1) K
      (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr K hK j).1 hKx
    let πi := littleGroupInduction B FF GA (complexCharacterIdentification k x.1) K
      (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr K hK i).1 hKx
    Tendsto (fun n ↦ Quotient.mk _
      (firstFamilyStratumIrreducible m k h p hp hpk r hr H hH j (z n))) atTop
      (𝓝 (Quotient.mk _ ⟨πj, littleGroupInduction_irreducible_of_stabilizer_eq B FF GA
        _ K hKx (heq.trans
          (firstFamilyCharacterStabilizer m k h p hp hpk r hr x.1).symm)
        (firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr K hK j)⟩ :
          UnitaryDual GG)) ∧
      ∀ᶠ n in atTop,
        firstFamilyOperatorFinrank m k h p hp hpk r hr a πj +
        firstFamilyOperatorFinrank m k h p hp hpk r hr a πi ≤
        firstFamilyOperatorFinrank m k h p hp hpk r hr a
          (firstFamilyStratumIrreducible m k h p hp hpk r hr H hH j (z n)).1 := by
  dsimp only
  let c : SemidirectCharacters B FF GA := complexCharacterIdentification k x.1
  have hKe : K = semidirectStabilizer B FF GA c :=
    heq.trans (firstFamilyCharacterStabilizer m k h p hp hpk r hr x.1).symm
  let hKx : K ≤ semidirectStabilizer B FF GA c := hKe.le
  let σ := firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr H hH j
  let ρj := firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr K hK j
  let ρi := firstFamilySubgroupCharacterIrreducible m k h p hp hpk r hr K hK i
  let πj := littleGroupInduction B FF GA c K ρj.1 hKx
  let πi := littleGroupInduction B FF GA c K ρi.1 hKx
  let δ := littleGroupInduction B FF GA c H σ.1 (hHK.trans hKx)
  let : FiniteDimensional ℂ σ.1.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ ρj.1.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ ρi.1.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ πj.H := inducedCovariantSpace_finiteDimensional FF K ρj.1
  let : FiniteDimensional ℂ πi.H := inducedCovariantSpace_finiteDimensional FF K ρi.1
  let : FiniteDimensional ℂ δ.H := inducedCovariantSpace_finiteDimensional FF H σ.1
  have hpj := littleGroupInduction_irreducible_of_stabilizer_eq B FF GA c K hKx hKe ρj
  have hpi := littleGroupInduction_irreducible_of_stabilizer_eq B FF GA c K hKx hKe ρi
  have hμj : unitaryMultiplicity πj δ = 1 :=
    firstFamilySubgroupInductionMultiplicity m k h p hp hpk r hr c H K hH hK hHK
      hKx hKe j j (firstFamilySubgroupPiece_self m k h p hp hpk r hr H j)
  have hμi : unitaryMultiplicity πi δ = 1 :=
    firstFamilySubgroupInductionMultiplicity m k h p hp hpk r hr c H K hH hK hHK
      hKx hKe i j hmerge
  obtain ⟨U, hU, hUi⟩ := exists_nonzero_unitary_intertwiner_of_multiplicity_pos πj δ
    (by rw [hμj]; exact zero_lt_one)
  obtain ⟨V, hV, hVi⟩ := exists_nonzero_unitary_intertwiner_of_multiplicity_pos πi δ
    (by rw [hμi]; exact zero_lt_one)
  obtain ⟨Q, hQ, hQi⟩ := exists_nonzero_reverse_intertwiner_of_multiplicity_pos πj δ
    (by rw [hμj]; exact zero_lt_one)
  have hneq := firstFamilySubgroupInduction_inequivalent m k h p hp hpk r hr c K hK hKx hKe i j hsep
  let cl : fixedStabilizerCharacters B FF GA H := ⟨c, hHK.trans hKx⟩
  have hzc : Tendsto (fun n ↦ firstFamilyStratumFixedCharacter
      m k h p hp hpk r hr H (z n)) atTop (𝓝 cl) := by
    apply tendsto_subtype_rng.mpr
    exact ((complexCharacterIdentification k).continuous.tendsto x.1).comp hz
  constructor
  · exact littleGroupInduction_class_tendsto_of_quotient_intertwiner B FF GA H σ.1 hzc
      (fun n ↦ (firstFamilyStratumIrreducible m k h p hp hpk r hr H hH j (z n)).2)
      ⟨πj, hpj⟩ Q hQ hQi
  · have hbound := two_irreducibles_integrated_finrank_add_le πj πi δ hpj hpi
      hneq U V hU hV hUi hVi a
    have hlim := littleGroupInduction_eventually_finrank_range B FF GA H σ.1 hzc a
    exact hlim.mono (fun n hn ↦ hbound.trans hn)
end Papers.PedersenFellMooreRanks



namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "rc" => firstFamilyCodimension m k h p hp hpk r hr
local notation "stK" => firstFamilyStabilizerKernel m k h p hp hpk r hr
local notation "lam" => firstFamilyLambda m k h p hp hpk r hr
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr
local notation "q" => firstFamilyCoordinateIrreducible m k h p hp hpk r hr
local notation "next" => cycleIndex k (Nat.zero_lt_of_lt (And.right h))
set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamily-coordinate-merger-sequence
/-- For [a nonzero complex vector x with k coordinates](hyp:x), [a coordinate index j₀](hyp:j₀),
and [a group-algebra element a](hyp:a), if [the stabilizer-kernel codimension
of x is less than m](hyp:hx), then [there are coordinates l and j and
nonzero vectors z tending to x whose stabilizer-kernel codimensions all exceed that of x by
one, such that the coordinate-j representation classes along z converge to the coordinate-j₀
class at x and eventually the operator rank of a along z is at least the sum of its ranks
at coordinates j₀ and l at x](goal). -/
lemma firstFamily_coordinate_merger_sequence
    (x : {x : Fin k → ℂ // x ≠ 0}) (hx : rc x < m) (j₀ : Fin k) (a : GroupAlgebra GG) :
    ∃ (l j : Fin k) (z : ℕ → {x : Fin k → ℂ // x ≠ 0}),
      Tendsto z atTop (𝓝 x) ∧ (∀ n, rc (z n) = rc x + 1) ∧
      Tendsto (fun n ↦ Quotient.mk _ (q (z n) j)) atTop
        (𝓝 (Quotient.mk _ (q x j₀) : UnitaryDual GG)) ∧
      ∀ᶠ n in atTop,
        firstFamilyOperatorFinrank m k h p hp hpk r hr a (q x j₀).1 +
          firstFamilyOperatorFinrank m k h p hp hpk r hr a (q x l).1 ≤
        firstFamilyOperatorFinrank m k h p hp hpk r hr a (q (z n) j).1 := by
  classical
  obtain ⟨j, hj, hjC, hsep, hrc⟩ :=
    firstFamily_piece_boundary_rank_increase m k h p hp hpk r hr x hx j₀
  let y := perturbCoordinateNonzero k x j hj 1
  let H := MulAction.stabilizer FF y.1
  let K := MulAction.stabilizer FF x.1
  let hH := fun g hg ↦
    (firstFamily_stabilizer_le_vectorGroup m k h p hp hpk r hr y.1 y.2).1 g hg
  let hK := fun g hg ↦
    (firstFamily_stabilizer_le_vectorGroup m k h p hp hpk r hr x.1 x.2).1 g hg
  have hKy : stK y = stK x ⊓ (lam j.val).ker :=
    firstFamilyStabilizerKernel_perturb m k h p hp hpk r hr x j hj 1 one_ne_zero
  have hHK : H ≤ K := firstFamily_stabilizer_le_of_kernel_le
    m k h p hp hpk r hr y x (hKy.le.trans inf_le_left)
  have hmerge : next j ∈ firstFamilySubgroupPiece m k h p hp hpk r hr H j := by
    rw [firstFamilySubgroupPiece_eq_kernelPiece, hKy]
    exact firstFamilyKernelPiece_next_merged m k h p hp hpk r hr _ j
  have hsep' : next j ∉ firstFamilySubgroupPiece m k h p hp hpk r hr K j := by
    rw [firstFamilySubgroupPiece_eq_kernelPiece]
    exact hsep
  let z : ℕ → {x : Fin k → ℂ // x ≠ 0} :=
    fun n ↦ perturbCoordinateNonzero k x j hj (1 / ((n : ℂ) + 1))
  have hε (n : ℕ) : (1 / ((n : ℂ) + 1)) ≠ 0 := by
    apply one_div_ne_zero
    exact_mod_cast Nat.succ_ne_zero n
  have hzs (n : ℕ) : MulAction.stabilizer FF (z n).1 = H := by
    apply firstFamily_stabilizer_eq_of_kernel_eq
    rw [firstFamilyStabilizerKernel_perturb m k h p hp hpk r hr x j hj _ (hε n), hKy]
  let zH : ℕ → FirstFamilyCharacterStratum m k h p hp hpk r hr H :=
    fun n ↦ ⟨z n, hzs n⟩
  have hz : Tendsto z atTop (𝓝 x) := by
    have ht := ((perturbCoordinateNonzero_continuous k x j hj).tendsto (0 : ℂ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    simpa only [Function.comp_def, z, perturbCoordinateNonzero_zero] using ht
  have hmerger := firstFamily_merger_sequence m k h p hp hpk r hr x H K hH hK hHK
    rfl (next j) j hmerge hsep' zH (continuous_subtype_val.tendsto x |>.comp hz) a
  have heqj : q x j = q x j₀ :=
    firstFamilyCoordinateIrreducible_eq_of_piece m k h p hp hpk r hr x j j₀ hjC
  have heqz (n : ℕ) : q (z n) j =
      firstFamilyStratumIrreducible m k h p hp hpk r hr H hH j (zH n) :=
    firstFamilyCoordinateIrreducible_eq_stratum m k h p hp hpk r hr H hH j (zH n)
  refine ⟨next j, j, z, hz, fun n ↦ hrc _ (hε n), ?_, ?_⟩
  · have ht := hmerger.1
    change Tendsto (fun n ↦ Quotient.mk _
      (firstFamilyStratumIrreducible m k h p hp hpk r hr H hH j (zH n))) atTop
      (𝓝 (Quotient.mk _ (q x j) : UnitaryDual GG)) at ht
    simp only [← heqz] at ht
    simpa only [heqj] using ht
  · have ht := hmerger.2
    change ∀ᶠ n in atTop,
      firstFamilyOperatorFinrank m k h p hp hpk r hr a (q x j).1 +
        firstFamilyOperatorFinrank m k h p hp hpk r hr a (q x (next j)).1 ≤
      firstFamilyOperatorFinrank m k h p hp hpk r hr a
        (firstFamilyStratumIrreducible m k h p hp hpk r hr H hH j (zH n)).1 at ht
    simpa only [← heqz, heqj] using ht
end Papers.PedersenFellMooreRanks

