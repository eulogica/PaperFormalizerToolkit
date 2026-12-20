module
public import Papers.PedersenFellMooreRanks.Helpers.CommonEigencharacters
public import Mathlib.GroupTheory.Index
/-! # Irreducible dimension bound from an abelian finite-index subgroup

A common eigenline for the subgroup and translates along chosen quotient representatives
span an irreducible representation. Normality of the subgroup is not needed.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set

/-- Given [a finite-index subgroup A of a group](hyp:A) whose
[elements commute](hyp:hcomm), and [a representation on a finite-dimensional complex vector
space](hyp:ρ) that [is irreducible](hyp:hi),
[the dimension of that vector space is at most the index of A](goal). -/
lemma abelianFiniteIndex_finrank_le {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Subgroup G) [A.FiniteIndex] (hcomm : ∀ a b : A, a*b=b*a)
    (ρ : Representation ℂ G V) (hi : ρ.IsIrreducible) :
    Module.finrank ℂ V ≤ A.index := by
  classical
  have : ρ.IsIrreducible := hi
  have : Nontrivial V := hi.nontrivial
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := hcomm }
  let : Fintype (G ⧸ A) := Fintype.ofFinite _
  obtain ⟨W, hWd, hWi⟩ := abelian_invariantLine (ρ.comp A.subtype)
  have hWne : W ≠ ⊥ := by
    intro he
    have hz : Module.finrank ℂ W = 0 := by simp [he]
    omega
  obtain ⟨w, hw, hwne⟩ := W.ne_bot_iff.mp hWne
  have hWspan := eq_span_singleton_of_mem_of_finrank_eq_one hWd hw hwne
  have hc : ∀ a : A, ∃ c : ℂ, ρ a.1 w = c • w := by
    intro a
    have hm := hWi a w hw
    rw [hWspan] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨c, hc.symm⟩
  let b : (G ⧸ A) → V := fun q ↦ ρ q.out w
  let U := Submodule.span ℂ (Set.range b)
  have hgen (g : G) : ρ g w ∈ U := by
    let q : G ⧸ A := g
    let a : A := ⟨q.out⁻¹*g, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩
    have heq : q.out * a.1 = g := mul_inv_cancel_left _ _
    obtain ⟨c, hc⟩ := hc a
    rw [← heq, map_mul, Module.End.mul_apply, hc, map_smul]
    exact U.smul_mem c (Submodule.subset_span ⟨q, rfl⟩)
  have hinv (g : G) (x : V) (hx : x ∈ U) : ρ g x ∈ U := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      change ρ g (ρ q.out w) ∈ U
      rw [← Module.End.mul_apply, ← map_mul]
      exact hgen _
    | zero => simpa only [map_zero] using U.zero_mem
    | add x y hx hy ihx ihy => simpa only [map_add] using U.add_mem ihx ihy
    | smul a x hx ih => simpa only [map_smul] using U.smul_mem a ih
  have hwU : w ∈ U := by simpa only [map_one, Module.End.one_apply] using hgen 1
  let T : Subrepresentation ρ := ⟨U, hinv⟩
  have hTne : T ≠ ⊥ := by
    intro he
    have hz : w = 0 := by
      have hmem : w ∈ T.toSubmodule := hwU
      simpa only [he, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] using hmem
    exact hwne hz
  have ht : T = ⊤ := (eq_bot_or_eq_top T).resolve_left hTne
  have hUtop : U = ⊤ := congrArg Subrepresentation.toSubmodule ht
  have hd : Module.finrank ℂ U ≤ Fintype.card (G ⧸ A) := finrank_range_le_card b
  rw [hUtop, finrank_top] at hd
  simpa [Subgroup.index, Nat.card_eq_fintype_card] using hd
end Papers.PedersenFellMooreRanks


