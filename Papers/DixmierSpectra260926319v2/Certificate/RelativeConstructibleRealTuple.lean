module

public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibleTaggedSections

/-!
# One relative constructible model for a finite tuple of reals

The unary predicate comprises the tagged graph entries. Jech's
Lemma 13.23 puts this oracle in the model. Separation then recovers
each untagged real graph.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u
variable {k : ℕ}

/-- The graph entries of each real carry their finite slot as a tag. -/
noncomputable def taggedRealGraphs (slots : Fin k → ℕ → ℕ) : ZFSet.{u} :=
  ZFSet.range (fun v : Fin k × ℕ =>
    ZFSet.pair (setNumeral v.1.val) (ZFSet.pair (setNumeral v.2) (setNumeral (slots v.1 v.2))))

theorem pair_mem_taggedRealGraphs_iff (slots : Fin k → ℕ → ℕ) (i : Fin k) (z : ZFSet.{u}) :
    ZFSet.pair (setNumeral i.val) z ∈ taggedRealGraphs slots ↔ z ∈ unarySetGraph (slots i) := by
  rw [taggedRealGraphs, unarySetGraph, ZFSet.mem_range, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨j, n⟩, h⟩
    obtain ⟨hIndex, hEntry⟩ := ZFSet.pair_inj.mp h
    have hji : j = i := Fin.ext (setNumeral_injective hIndex)
    subst j
    exact ⟨n, hEntry⟩
  · rintro ⟨n, hn⟩
    exact ⟨(i, n), congrArg (ZFSet.pair (setNumeral i.val)) hn⟩

theorem taggedRealGraphs_mem_relativeConstructibleClass (slots : Fin k → ℕ → ℕ) :
    taggedRealGraphs.{u} slots ∈ relativeConstructibleClass (taggedRealGraphs slots) := by
  let a := taggedRealGraphs.{u} slots
  apply oracle_mem_relativeConstructibleClass_of_entries a
  intro entry hEntry
  change entry ∈ taggedRealGraphs slots at hEntry
  rw [taggedRealGraphs, ZFSet.mem_range] at hEntry
  obtain ⟨⟨i, n⟩, rfl⟩ := hEntry
  have hTrans := relativeConstructibleClass_isTransitive a
  have hZFC := (jech_theorem_13_22_i_relative_inner_model a).1
  have hOmega := omega_mem_relativeConstructibleClass a
  have hNum (m : ℕ) : setNumeral.{u} m ∈ relativeConstructibleClass a :=
    hTrans hOmega ((mem_setOmega_iff _).mpr ⟨m, rfl⟩)
  exact pair_mem_transitiveZFC hTrans hZFC (hNum i.val)
    (pair_mem_transitiveZFC hTrans hZFC (hNum n) (hNum (slots i n)))

theorem unarySetGraph_mem_relativeTaggedCarrier (slots : Fin k → ℕ → ℕ) (i : Fin k) :
    unarySetGraph.{u} (slots i) ∈ relativeConstructibleClass (taggedRealGraphs slots) := by
  let a := taggedRealGraphs.{u} slots
  have he : taggedSection a i.val = unarySetGraph (slots i) :=
    ZFSet.ext fun z =>
      (mem_taggedSection_iff a i.val z).trans (pair_mem_taggedRealGraphs_iff slots i z)
  rw [← he]
  exact taggedSection_mem_transitiveZFC (relativeConstructibleClass_isTransitive a)
    (omega_mem_relativeConstructibleClass a) (jech_theorem_13_22_i_relative_inner_model a).1
    (taggedRealGraphs_mem_relativeConstructibleClass slots) i.val

/-- A single relative constructible carrier contains all graph
parameters from the given finite tuple. -/
theorem relativeTaggedCarrier_model (slots : Fin k → ℕ → ℕ) :
    IsTransitiveCarrier (relativeConstructibleClass (taggedRealGraphs.{u} slots)) ∧
      ZFSet.omega.{u} ∈ relativeConstructibleClass (taggedRealGraphs slots) ∧
      (setMembershipModel (relativeConstructibleClass (taggedRealGraphs.{u} slots))).SatisfiesZFC ∧
      ∀ i, unarySetGraph.{u} (slots i) ∈ relativeConstructibleClass (taggedRealGraphs slots) :=
  ⟨relativeConstructibleClass_isTransitive _, omega_mem_relativeConstructibleClass _,
    (jech_theorem_13_22_i_relative_inner_model _).1, unarySetGraph_mem_relativeTaggedCarrier slots⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
