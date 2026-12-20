module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilySubgroupModels
public import Papers.PedersenFellMooreRanks.Helpers.FiniteSequenceTools

/-! # FirstFamilyUniformNeighborhoods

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
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr

-- @node: helper:firstFamilyCoordinateIrreducible
/-- For [dimensions m and k](hyp:m,k) satisfying [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
with [p congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r) of
[order k](hyp:hr), take [a nonzero complex k-vector x](hyp:x) and [a coordinate j](hyp:j).
The [coordinate irreducible representation at x](goal) is induced from the vector
character of x and the j-th coordinate character of its stabilizer. -/
noncomputable def firstFamilyCoordinateIrreducible
    (x : {x : Fin k → ℂ // x ≠ 0}) (j : Fin k) : GroupIrreducibleRepresentation GG :=
  firstFamilyStratumIrreducible m k h p hp hpk r hr (MulAction.stabilizer FF x.1)
    (fun g hg ↦ (firstFamily_stabilizer_le_vectorGroup m k h p hp hpk r hr x.1 x.2).1 g hg)
    j ⟨x, rfl⟩

-- @node: helper:firstFamilyCoordinateIrreducible-eq-stratum
/-- For the first-family parameters, suppose
[H has trivial cyclic components](hyp:hH). Then [for a vector x in the stratum with
stabilizer H, the coordinate irreducible representation at x and j equals the stratum
irreducible representation constructed using H and j](goal). -/
lemma firstFamilyCoordinateIrreducible_eq_stratum
    (H : Subgroup FF) (hH : ∀ g ∈ H, g.right = 1) (j : Fin k)
    (x : FirstFamilyCharacterStratum m k h p hp hpk r hr H) :
    firstFamilyCoordinateIrreducible m k h p hp hpk r hr x.1 j =
      firstFamilyStratumIrreducible m k h p hp hpk r hr H hH j x := by
  rcases x with ⟨x, hx⟩
  subst H
  rfl

-- @node: helper:firstFamilyOperatorFinrank
/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
satisfying [p congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r) of
[order k](hyp:hr), take [a group-algebra element a of the full family group](hyp:a)
and [a unitary representation of that group](hyp:π). Its [operator rank at a](goal)
is the complex dimension of the range of the integrated operator, recorded as a natural
number (and recorded as zero if that range is infinite-dimensional). -/
noncomputable def firstFamilyOperatorFinrank (a : GroupAlgebra GG)
    (π : GroupUnitaryRepresentation GG) : ℕ :=
  Module.finrank ℂ (LinearMap.range ((groupIntegratedRepresentation GG π).ρ a).toLinearMap)

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamily-uniform-piece-neighborhood
/-- For the first-family parameters, let
[U be open in the unitary dual](hyp:hU) and [contain the inflated distinguished
representation class](hyp:hτU). For any group-algebra element a, [there is an open
neighborhood of the zero vector such that, for every nonzero vector x in it and every
coordinate j, the coordinate representation class lies in U and its operator rank at a
is at least the size of the stabilizer kernel piece of j times the operator rank at a
in the inflated distinguished representation](goal). -/
theorem firstFamily_uniform_piece_neighborhood
    (U : Set (UnitaryDual GG)) (hU : IsOpen U)
    (hτU : (Quotient.mk _ (firstFamilyInflatedTau m k h p hp hpk r hr) : UnitaryDual GG) ∈ U)
    (a : GroupAlgebra GG) :
    let rankA := firstFamilyOperatorFinrank m k h p hp hpk r hr a
    ∃ W : Set (Fin k → ℂ), IsOpen W ∧ (0 : Fin k → ℂ) ∈ W ∧
      ∀ (x : {x : Fin k → ℂ // x ≠ 0}) (j : Fin k), x.1 ∈ W →
        (Quotient.mk _ (firstFamilyCoordinateIrreducible m k h p hp hpk r hr x j) :
          UnitaryDual GG) ∈ U ∧
        (firstFamilyKernelPiece m k h p hp hpk r hr
          (firstFamilyStabilizerKernel m k h p hp hpk r hr x) j).card *
            rankA (firstFamilyInflatedTau m k h p hp hpk r hr).1 ≤
          rankA (firstFamilyCoordinateIrreducible m k h p hp hpk r hr x j).1 := by
  let rankA := firstFamilyOperatorFinrank m k h p hp hpk r hr a
  let I := {H : Subgroup FF // ∀ g ∈ H, g.right = 1} × Fin k
  let A : I → Type := fun i ↦ FirstFamilyCharacterStratum m k h p hp hpk r hr i.1.1
  let f : ∀ i, A i → (Fin k → ℂ) := fun _ x ↦ x.1.1
  let P : ∀ i, A i → Prop := fun i x ↦
    (Quotient.mk _ (firstFamilyStratumIrreducible m k h p hp hpk r hr
      i.1.1 i.1.2 i.2 x) : UnitaryDual GG) ∈ U ∧
      (firstFamilySubgroupPiece m k h p hp hpk r hr i.1.1 i.2).card *
        rankA (firstFamilyInflatedTau m k h p hp hpk r hr).1 ≤
      rankA (firstFamilyStratumIrreducible m k h p hp hpk r hr i.1.1 i.1.2 i.2 x).1
  have hseq : ∀ i (z : ℕ → A i), Tendsto (fun n ↦ f i (z n)) atTop (𝓝 0) →
      ∀ᶠ n in atTop, P i (z n) := by
    intro i z hz
    have hc := firstFamilyStratum_classes_tendsto_tau m k h p hp hpk r hr
      i.1.1 i.1.2 i.2 z hz
    have hu := hc (hU.mem_nhds hτU)
    have hrank := firstFamilyStratum_rank_eventually_ge_tau m k h p hp hpk r hr
      i.1.1 i.1.2 i.2 z hz a
    exact Filter.Eventually.and hu hrank
  obtain ⟨W, hWopen, h0W, hW⟩ :=
    exists_open_uniform_neighborhood_of_finite_strata_sequences (0 : Fin k → ℂ) A f P hseq
  refine ⟨W, hWopen, h0W, ?_⟩
  intro x j hxW
  let H : {H : Subgroup FF // ∀ g ∈ H, g.right = 1} :=
    ⟨MulAction.stabilizer FF x.1,
      fun g hg ↦ (firstFamily_stabilizer_le_vectorGroup m k h p hp hpk r hr x.1 x.2).1 g hg⟩
  let i : I := (H, j)
  let xH : A i := ⟨x, rfl⟩
  have hP := hW i xH hxW
  have heq := firstFamilyCoordinateIrreducible_eq_stratum m k h p hp hpk r hr H.1 H.2 j xH
  have hM := congrArg Finset.card
    (firstFamilySubgroupPiece_eq_kernelPiece m k h p hp hpk r hr x j)
  constructor
  · exact (congrArg (fun π : GroupIrreducibleRepresentation GG ↦
      (Quotient.mk _ π : UnitaryDual GG)) heq).symm ▸ hP.1
  · calc
      _ = (firstFamilySubgroupPiece m k h p hp hpk r hr H.1 j).card *
          rankA (firstFamilyInflatedTau m k h p hp hpk r hr).1 :=
        congrArg (fun M : ℕ ↦ M * rankA (firstFamilyInflatedTau m k h p hp hpk r hr).1) hM.symm
      _ ≤ _ := hP.2
      _ = _ := (congrArg (fun π : GroupIrreducibleRepresentation GG ↦ rankA π.1) heq).symm


end Papers.PedersenFellMooreRanks

