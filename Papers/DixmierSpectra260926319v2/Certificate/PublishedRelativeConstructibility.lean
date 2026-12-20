module

public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibility
public import Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF

/-! The published inner-model result used for the ZF endpoint. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u

/-- Jech, *Set Theory*, 3rd millennium ed., Chapter 13, Theorem
13.22(i), printed p. 192, with the definition of inner model on p. 182.
The class defined by (13.20) and (13.22) has inherited membership, models
ZFC, and contains all ambient ordinals. The hierarchy module proves
transitivity. -/
axiom jech_theorem_13_22_i_relative_inner_model (a : ZFSet.{u}) :
    (setMembershipModel (relativeConstructibleClass a)).SatisfiesZFC ∧
      ∀ o : ZFSet.{u}, o.IsOrdinal → o ∈ relativeConstructibleClass a

/-- Jech, *Set Theory*, Chapter 13, Lemma 13.23, printed p. 193.
The membership conclusion of the lemma puts the part of the oracle
that lies in the relative constructible class into that class. -/
axiom jech_lemma_13_23_oracle_inter_mem (a : ZFSet.{u}) :
    ZFSet.sep (fun x => x ∈ relativeConstructibleClass a) a ∈ relativeConstructibleClass a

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
