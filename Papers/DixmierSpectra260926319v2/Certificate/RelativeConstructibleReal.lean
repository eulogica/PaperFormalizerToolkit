module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedRelativeConstructibility

/-!
# A relative constructible model containing a real

Use the actual set graph of the real as the unary predicate. The
natural numbers and the entries of the graph belong to the class.
The membership conclusion of Jech's Lemma 13.23 then puts the full
graph in the model.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics

universe u

/-- The oracle coding the real wellordering can be any subset of an ordinal. -/
theorem oracle_mem_relativeConstructibleClass_of_subset_ordinal {a o : ZFSet.{u}}
    (h : a ⊆ o) (ho : o.IsOrdinal) : a ∈ relativeConstructibleClass a := by
  apply oracle_mem_relativeConstructibleClass_of_entries a
  intro x hx
  exact (jech_theorem_13_22_i_relative_inner_model a).2 x (ho.mem (h hx))

/-- Pairing in a transitive carrier constructs the actual Kuratowski pair. -/
theorem pair_mem_transitiveZFC {carrier : Set ZFSet.{u}} (hTrans : IsTransitiveCarrier carrier)
    (hZFC : (setMembershipModel carrier).SatisfiesZFC) {x y : ZFSet.{u}}
    (hx : x ∈ carrier) (hy : y ∈ carrier) : ZFSet.pair x y ∈ carrier := by
  let x' : carrier := ⟨x, hx⟩
  let y' : carrier := ⟨y, hy⟩
  obtain ⟨singleton, hs⟩ := hZFC.pairing x' x'
  obtain ⟨unordered, hu⟩ := hZFC.pairing x' y'
  obtain ⟨pair, hp⟩ := hZFC.pairing singleton unordered
  have hSingleton : IsSingleton (setMembershipModel carrier) x' singleton := by
    intro z
    simpa only [or_self] using hs z
  have hPair : IsKuratowskiPair (setMembershipModel carrier) x' y' pair :=
    ⟨singleton, unordered, hSingleton, hu, hp⟩
  have he : pair.val = ZFSet.pair x y := (model_kuratowskiPair_iff hTrans x' y' pair).mp hPair
  rw [← he]
  exact pair.property

/-- The model obtained by using the graph of the given Baire real as
the relative constructibility predicate. -/
def relativeRealCarrier (r : ℕ → ℕ) : Set ZFSet.{u} :=
  relativeConstructibleClass (unarySetGraph r)

theorem unarySetGraph_mem_relativeRealCarrier (r : ℕ → ℕ) :
    unarySetGraph.{u} r ∈ relativeRealCarrier r := by
  let a := unarySetGraph.{u} r
  apply oracle_mem_relativeConstructibleClass_of_entries a
  intro entry hEntry
  change entry ∈ unarySetGraph r at hEntry
  rw [unarySetGraph, ZFSet.mem_range] at hEntry
  obtain ⟨n, rfl⟩ := hEntry
  have hTrans := relativeConstructibleClass_isTransitive a
  have hOmega := omega_mem_relativeConstructibleClass a
  have hNum (k : ℕ) : setNumeral.{u} k ∈ relativeConstructibleClass a :=
    hTrans hOmega ((mem_setOmega_iff _).mpr ⟨k, rfl⟩)
  exact pair_mem_transitiveZFC hTrans (jech_theorem_13_22_i_relative_inner_model a).1
    (hNum n) (hNum (r n))

/-- The parameterized carrier supplies the model and real hypotheses
needed for the paper's model-transfer arguments. -/
theorem relativeRealCarrier_model (r : ℕ → ℕ) :
    IsTransitiveCarrier (relativeRealCarrier.{u} r) ∧
      ZFSet.omega.{u} ∈ relativeRealCarrier r ∧
      (setMembershipModel (relativeRealCarrier.{u} r)).SatisfiesZFC ∧
      unarySetGraph.{u} r ∈ relativeRealCarrier r :=
  ⟨relativeConstructibleClass_isTransitive _, omega_mem_relativeConstructibleClass _,
    (jech_theorem_13_22_i_relative_inner_model _).1, unarySetGraph_mem_relativeRealCarrier r⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
