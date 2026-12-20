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

private theorem mem_setNumeral_cases (x : ZFSet.{u}) (n : ℕ) :
    x ∈ setNumeral n → ∃ m < n, setNumeral m = x := by
  induction n with
  | zero =>
      rw [setNumeral_zero]
      exact fun h => (ZFSet.notMem_empty x h).elim
  | succ n ih =>
      rw [setNumeral_succ, ZFSet.mem_insert_iff]
      rintro (hEq | hMem)
      · exact ⟨n, Nat.lt_succ_self n, hEq.symm⟩
      · obtain ⟨m, hm, hEq⟩ := ih hMem
        exact ⟨m, hm.trans (Nat.lt_succ_self n), hEq⟩

theorem isOrdinal_setOmega : ZFSet.IsOrdinal (ZFSet.omega.{u}) := by
  constructor
  · intro x hx y hy
    obtain ⟨n, rfl⟩ := (mem_setOmega_iff x).mp hx
    obtain ⟨m, _, rfl⟩ := mem_setNumeral_cases y n hy
    exact (mem_setOmega_iff _).mpr ⟨m, rfl⟩
  · intro x y z hxy hyz hz
    obtain ⟨n, rfl⟩ := (mem_setOmega_iff z).mp hz
    obtain ⟨m, hm, rfl⟩ := mem_setNumeral_cases y n hyz
    obtain ⟨k, hk, rfl⟩ := mem_setNumeral_cases x m hxy
    exact setNumeral_mem_of_lt (hk.trans hm)

theorem omega_mem_relativeConstructibleClass (a : ZFSet.{u}) :
    ZFSet.omega.{u} ∈ relativeConstructibleClass a :=
  (jech_theorem_13_22_i_relative_inner_model a).2 _ isOrdinal_setOmega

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
