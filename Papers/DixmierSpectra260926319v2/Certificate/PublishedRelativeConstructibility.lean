module

public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibleChoice

/-! The published inner-model results used for the ZF endpoint, with their proofs. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u

/-- **The class L[a] is an inner model of ZFC**: [it satisfies the axioms of ZFC and contains all
ordinals](goal).

This is Theorem 13.22(i) of T. Jech, *Set Theory*, 3rd millennium ed., Chapter 13, p. 192, with the
definition of an inner model on p. 182. The class is defined by (13.20) and (13.22) and has the
inherited membership. The file `RelativeConstructibility` proves that it is transitive, the file
`RelativeConstructibleZF` proves the axioms of ZF by the reflection principle, and the file
`RelativeConstructibleChoice` proves the axiom of choice by the canonical well-orders of the
stages. -/
theorem jech_theorem_13_22_i_relative_inner_model (a : ZFSet.{u}) :
    (setMembershipModel (relativeConstructibleClass a)).SatisfiesZFC ∧
      ∀ o : ZFSet.{u}, o.IsOrdinal → o ∈ relativeConstructibleClass a :=
  ⟨relativeConstructibleClass_satisfiesZFC a,
    fun _ ho ↦ isOrdinal_mem_relativeConstructibleClass ho⟩

/-- [The part of a which lies in L[a] is an element of L[a]](goal).

This is the membership statement in Lemma 13.23 of T. Jech, *Set Theory*, Chapter 13, p. 193. -/
theorem jech_lemma_13_23_oracle_inter_mem (a : ZFSet.{u}) :
    ZFSet.sep (fun x => x ∈ relativeConstructibleClass a) a ∈ relativeConstructibleClass a :=
  oracle_inter_mem_relativeConstructibleClass a

theorem oracle_mem_relativeConstructibleClass_of_entries (a : ZFSet.{u})
    (h : ∀ x ∈ a, x ∈ relativeConstructibleClass a) :
    a ∈ relativeConstructibleClass a := by
  have he : ZFSet.sep (fun x => x ∈ relativeConstructibleClass a) a = a := by
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_sep]
    exact ⟨And.left, fun hx => ⟨hx, h x hx⟩⟩
  have hMem := jech_lemma_13_23_oracle_inter_mem a
  rwa [he] at hMem

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
