/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.Algebra.Group.Subgroup.ZPowers
import Mathlib.Algebra.Group.TypeTags.Finite

/-! Narrow paper-owned extraction of rotations and reflection complements from
TauCeti commit 7550358f47732d3a41117cdb6dc90d7aae03dcad. -/

@[expose] public section

namespace TauCeti

/-! ## The rotation subgroup

The rotations form a subgroup of index `2`, and the cleanest way to get it — together with its
normality — is as the kernel of the **reflection parity**, the homomorphism onto `ZMod 2` that
records whether an element is a rotation or a reflection. The relation that makes the dihedral
group dihedral, `s r s⁻¹ = r⁻¹`, is then the statement that conjugation by anything outside the
rotation subgroup inverts every rotation. -/

section Rotations

variable {n : ℕ}

/-- For [a nonnegative integer n](hyp:n), [reflection parity](goal) is the homomorphism from the
dihedral group of degree n to integers modulo two, with addition written multiplicatively,
assigning [zero to rotations](step:1) and [one to reflections](step:2). -/
def dihedralReflectionParity (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr] <;>
      decide

/-- [The reflection parity of the rotation with index i is zero, written as the multiplicative
identity](goal). -/
@[simp]
theorem dihedralReflectionParity_r (i : ZMod n) :
    dihedralReflectionParity n (DihedralGroup.r i) = 1 :=
  (rfl)

/-- [The reflection parity of the reflection with index i is one modulo two, written
multiplicatively](goal). -/
@[simp]
theorem dihedralReflectionParity_sr (i : ZMod n) :
    dihedralReflectionParity n (DihedralGroup.sr i) = Multiplicative.ofAdd 1 :=
  (rfl)

/-- [Reflection parity attains every value in the integers modulo two](goal). -/
theorem dihedralReflectionParity_surjective (n : ℕ) :
    Function.Surjective (dihedralReflectionParity n) := by
  intro y
  fin_cases y
  exacts [⟨DihedralGroup.r 0, rfl⟩, ⟨DihedralGroup.sr 0, rfl⟩]

/-- For [a nonnegative integer n](hyp:n), [the rotation subgroup of the dihedral group of degree
n](goal) is the kernel of reflection parity, consisting of all rotations. -/
def dihedralRotations (n : ℕ) : Subgroup (DihedralGroup n) :=
  (dihedralReflectionParity n).ker

/-- For [a nonnegative integer n](hyp:n), [the rotation subgroup of the dihedral group of degree n
is normal](goal), so conjugation by any group element preserves it. -/
instance dihedralRotations_normal (n : ℕ) : (dihedralRotations n).Normal :=
  (dihedralReflectionParity n).normal_ker

/-- [An element belongs to the rotation subgroup if and only if it is the rotation associated
with some index modulo n](goal). -/
theorem mem_dihedralRotations_iff {g : DihedralGroup n} :
    g ∈ dihedralRotations n ↔ ∃ i : ZMod n, g = DihedralGroup.r i := by
  cases g with
  | r i => exact iff_of_true (by simp [dihedralRotations, MonoidHom.mem_ker]) ⟨i, rfl⟩
  | sr i =>
    refine iff_of_false (by simp [dihedralRotations, MonoidHom.mem_ker]) ?_
    rintro ⟨j, hj⟩
    simp at hj

/-- [The rotation with index i belongs to the rotation subgroup](goal). -/
@[simp]
theorem r_mem_dihedralRotations (i : ZMod n) : DihedralGroup.r i ∈ dihedralRotations n :=
  mem_dihedralRotations_iff.mpr ⟨i, rfl⟩

/-- [The reflection with index i does not belong to the rotation subgroup](goal). -/
@[simp]
theorem sr_notMem_dihedralRotations (i : ZMod n) :
    DihedralGroup.sr i ∉ dihedralRotations n := fun h => by
  obtain ⟨j, hj⟩ := mem_dihedralRotations_iff.mp h
  simp at hj

/-- [The rotation subgroup has index two in the dihedral group of degree n](goal). -/
@[simp]
theorem index_dihedralRotations (n : ℕ) : (dihedralRotations n).index = 2 := by
  rw [dihedralRotations, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (dihedralReflectionParity_surjective n)]
  simp

/-- The rotation subgroup has finite index, for every `n` -- including `n = 0`, where
`DihedralGroup n` is infinite. -/
instance finiteIndex_dihedralRotations (n : ℕ) : (dihedralRotations n).FiniteIndex :=
  ⟨by simp⟩

/-- [The natural-number cardinality of the rotation subgroup is n](goal), with cardinality
recorded as zero for an infinite group when n is zero. -/
@[simp]
theorem card_dihedralRotations (n : ℕ) : Nat.card (dihedralRotations n) = n := by
  have h := (dihedralRotations n).card_mul_index
  rw [index_dihedralRotations, DihedralGroup.nat_card] at h
  omega

/-- If [s lies outside the rotation subgroup](hyp:hs) and [g belongs to the rotation
subgroup](hyp:hg), then [conjugating g by s gives the inverse of g](goal). -/
theorem conj_eq_inv_of_notMem_dihedralRotations {s g : DihedralGroup n}
    (hs : s ∉ dihedralRotations n) (hg : g ∈ dihedralRotations n) : s * g * s⁻¹ = g⁻¹ := by
  obtain ⟨i, rfl⟩ := mem_dihedralRotations_iff.mp hg
  cases s with
  | r j => exact absurd (r_mem_dihedralRotations j) hs
  | sr j =>
    rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr,
      DihedralGroup.inv_r]
    exact congrArg DihedralGroup.r (by ring)

/-- If [s lies outside the rotation subgroup](hyp:hs), then [its conjugation action on any element
x of the rotation subgroup gives the inverse of x, as an equality within that subgroup](goal). -/
@[simp]
theorem conjNormal_eq_inv_of_notMem_dihedralRotations {s : DihedralGroup n}
    (hs : s ∉ dihedralRotations n) (x : dihedralRotations n) :
    MulAut.conjNormal s x = x⁻¹ :=
  Subtype.ext (by
    rw [MulAut.conjNormal_apply]
    simpa using conj_eq_inv_of_notMem_dihedralRotations hs x.2)

/-- The [rotation-index function](goal) on the dihedral group of degree n returns [the index of
a rotation](step:1) and [zero for a reflection](step:2). -/
def dihedralRotationIndex {n : ℕ} : DihedralGroup n → ZMod n
  | DihedralGroup.r i => i
  | DihedralGroup.sr _ => 0

/-- If [g belongs to the rotation subgroup](hyp:hg), then [the rotation with the rotation index
of g is g itself](goal). -/
theorem r_dihedralRotationIndex {g : DihedralGroup n} (hg : g ∈ dihedralRotations n) :
    DihedralGroup.r (dihedralRotationIndex g) = g := by
  obtain ⟨i, rfl⟩ := mem_dihedralRotations_iff.mp hg
  rfl

/-- If [g belongs to the rotation subgroup](hyp:hg) and [h belongs to the rotation
subgroup](hyp:hh), then [the rotation index of their product is the sum of their rotation
indices](goal). -/
theorem dihedralRotationIndex_mul {g h : DihedralGroup n} (hg : g ∈ dihedralRotations n)
    (hh : h ∈ dihedralRotations n) :
    dihedralRotationIndex (g * h) = dihedralRotationIndex g + dihedralRotationIndex h := by
  obtain ⟨i, rfl⟩ := mem_dihedralRotations_iff.mp hg
  obtain ⟨j, rfl⟩ := mem_dihedralRotations_iff.mp hh
  rw [DihedralGroup.r_mul_r]
  rfl

/-- For [a nonnegative integer n](hyp:n), [the canonical group isomorphism from the rotation
subgroup to integers modulo n with addition written multiplicatively](goal) sends each rotation
to its index and sends each index back to its rotation. -/
def dihedralRotationsMulEquiv (n : ℕ) : dihedralRotations n ≃* Multiplicative (ZMod n) where
  toFun x := Multiplicative.ofAdd (dihedralRotationIndex (x : DihedralGroup n))
  invFun i := ⟨DihedralGroup.r (Multiplicative.toAdd i), r_mem_dihedralRotations _⟩
  left_inv x := Subtype.ext (r_dihedralRotationIndex x.2)
  right_inv _ := rfl
  map_mul' x y := congrArg Multiplicative.ofAdd (dihedralRotationIndex_mul x.2 y.2)

/-- [The canonical isomorphism sends the rotation with index i to i, written
multiplicatively](goal). -/
@[simp]
theorem dihedralRotationsMulEquiv_r (i : ZMod n) :
    dihedralRotationsMulEquiv n ⟨DihedralGroup.r i, r_mem_dihedralRotations i⟩ =
      Multiplicative.ofAdd i :=
  (rfl)

/-- [The inverse canonical isomorphism sends a multiplicatively written index i to the rotation
with that index, viewed in the ambient dihedral group](goal). -/
@[simp]
theorem coe_dihedralRotationsMulEquiv_symm (i : Multiplicative (ZMod n)) :
    ((dihedralRotationsMulEquiv n).symm i : DihedralGroup n) =
      DihedralGroup.r (Multiplicative.toAdd i) :=
  (rfl)

/-- The rotation subgroup is cyclic, `Multiplicative (ZMod n)` being so; in particular it is
commutative. -/
instance isCyclic_dihedralRotations (n : ℕ) : IsCyclic (dihedralRotations n) :=
  isCyclic_of_surjective _ (dihedralRotationsMulEquiv n).symm.surjective

end Rotations

/-! ### The subgroup generated by a reflection -/

section Reflection

variable {n : ℕ}

/-- [The reflection with index i is not the identity element](goal). -/
@[simp]
theorem dihedralSr_ne_one (i : ZMod n) : DihedralGroup.sr i ≠ 1 := fun h =>
  sr_notMem_dihedralRotations i (by rw [h]; exact one_mem _)

/-- [An element g belongs to the subgroup generated by the reflection with index i if and only
if g is the identity or that reflection](goal). -/
@[simp]
theorem mem_zpowers_dihedralSr_iff {i : ZMod n} {g : DihedralGroup n} :
    g ∈ Subgroup.zpowers (DihedralGroup.sr i) ↔ g = 1 ∨ g = DihedralGroup.sr i :=
  Subgroup.mem_zpowers_iff_of_orderOf_eq_two (DihedralGroup.orderOf_sr i)

-- keep: Preserve zpowers_dihedralSr_ne_top as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If [n is not one](hyp:hn), then [the subgroup generated by the reflection with index i is
not the entire dihedral group](goal). -/
theorem zpowers_dihedralSr_ne_top (hn : n ≠ 1) (i : ZMod n) :
    Subgroup.zpowers (DihedralGroup.sr i) ≠ ⊤ := by
  intro htop
  have h := Subgroup.card_top (G := DihedralGroup n)
  rw [← htop, Nat.card_zpowers, DihedralGroup.orderOf_sr, DihedralGroup.nat_card] at h
  omega

/-- If [g belongs to the rotation subgroup](hyp:hg) and [g also belongs to the subgroup generated
by the reflection with index i](hyp:hgs), then [g is the identity](goal). -/
theorem eq_one_of_mem_dihedralRotations_of_mem_zpowers_sr {i : ZMod n} {g : DihedralGroup n}
    (hg : g ∈ dihedralRotations n) (hgs : g ∈ Subgroup.zpowers (DihedralGroup.sr i)) : g = 1 := by
  rcases mem_zpowers_dihedralSr_iff.mp hgs with h | h
  · exact h
  · exact absurd (h ▸ hg) (sr_notMem_dihedralRotations i)

/-- [The rotation subgroup and the subgroup generated by the reflection with index i are
complementary: every dihedral element has a unique expression as a rotation times an element
of that reflection subgroup](goal). -/
theorem isComplement'_dihedralRotations_zpowers_sr (i : ZMod n) :
    (dihedralRotations n).IsComplement' (Subgroup.zpowers (DihedralGroup.sr i)) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (Subgroup.disjoint_def.2 fun hg hgs =>
      eq_one_of_mem_dihedralRotations_of_mem_zpowers_sr hg hgs)
    (Set.eq_univ_of_forall fun g => Set.mem_mul.2 ?_)
  rcases g with j | m
  · exact ⟨DihedralGroup.r j, r_mem_dihedralRotations j, 1, one_mem _, mul_one _⟩
  · exact ⟨DihedralGroup.r (i - m), r_mem_dihedralRotations _, DihedralGroup.sr i,
      Subgroup.mem_zpowers _, by rw [DihedralGroup.r_mul_sr, sub_sub_cancel]⟩

end Reflection

end TauCeti
