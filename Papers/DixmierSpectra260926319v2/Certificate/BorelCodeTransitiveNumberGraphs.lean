module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTransitiveOmega
public import Papers.DixmierSpectra260926319v2.Helpers.ForcingSemantics

/-!
# Reading number graphs in a transitive set carrier

For contained sets the internal ordered-pair test agrees with the
ambient Kuratowski pair. Consequently a contained arithmetic graph
returns the same value in the membership structure and in the ambient
set universe.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics

universe u

/-- A transitive carrier in the ambient set universe. -/
def IsTransitiveCarrier (carrier : Set ZFSet.{u}) : Prop :=
  ∀ ⦃x y : ZFSet.{u}⦄, y ∈ carrier → x ∈ y → x ∈ carrier

variable {carrier : Set ZFSet.{u}}

private theorem model_singleton_iff (hTrans : IsTransitiveCarrier carrier) (a s : carrier) :
    IsSingleton (setMembershipModel carrier) a s ↔ s.val = ({a.val} : ZFSet) := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_singleton]
    constructor
    · intro hz
      have hEq := (h ⟨z, hTrans s.property hz⟩).mp hz
      exact congrArg Subtype.val hEq
    · rintro rfl
      exact (h a).mpr rfl
  · intro h x
    change x.val ∈ s.val ↔ x = a
    rw [h, ZFSet.mem_singleton]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩

private theorem model_unorderedPair_iff (hTrans : IsTransitiveCarrier carrier)
    (a b p : carrier) :
    IsUnorderedPair (setMembershipModel carrier) a b p ↔ p.val = ({a.val, b.val} : ZFSet) := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      rcases (h ⟨z, hTrans p.property hz⟩).mp hz with he | he
      · exact Or.inl (congrArg Subtype.val he)
      · exact Or.inr (congrArg Subtype.val he)
    · rintro (rfl | rfl)
      · exact (h a).mpr (Or.inl rfl)
      · exact (h b).mpr (Or.inr rfl)
  · intro h x
    change x.val ∈ p.val ↔ x = a ∨ x = b
    rw [h, ZFSet.mem_pair]
    exact or_congr ⟨Subtype.ext, congrArg Subtype.val⟩ ⟨Subtype.ext, congrArg Subtype.val⟩

/-- Transitivity makes the model's ordered-pair test exact on its carrier. -/
theorem model_kuratowskiPair_iff (hTrans : IsTransitiveCarrier carrier) (a b entry : carrier) :
    IsKuratowskiPair (setMembershipModel carrier) a b entry ↔
      entry.val = ZFSet.pair a.val b.val := by
  constructor
  · rintro ⟨s, t, hs, ht, he⟩
    have hs' := (model_singleton_iff hTrans a s).mp hs
    have ht' := (model_unorderedPair_iff hTrans a b t).mp ht
    have he' := (model_unorderedPair_iff hTrans s t entry).mp he
    rw [hs', ht'] at he'
    exact he'
  · intro h
    have hs : ({a.val} : ZFSet) ∈ entry.val := by
      rw [h, ZFSet.pair, ZFSet.mem_pair]
      exact Or.inl rfl
    have ht : ({a.val, b.val} : ZFSet) ∈ entry.val := by
      rw [h, ZFSet.pair, ZFSet.mem_pair]
      exact Or.inr rfl
    let s : carrier := ⟨{a.val}, hTrans entry.property hs⟩
    let t : carrier := ⟨{a.val, b.val}, hTrans entry.property ht⟩
    exact ⟨s, t, (model_singleton_iff hTrans a s).mpr rfl,
      (model_unorderedPair_iff hTrans a b t).mpr rfl, (model_unorderedPair_iff hTrans s t entry).mpr h⟩

/-- Reading an ordered pair from the unary graph in a membership model. -/
def ReadsUnaryNumberGraph (M : MembershipModel) (graph x y : M.Carrier) : Prop :=
  ∃ entry, M.mem entry graph ∧ IsKuratowskiPair M x y entry

/-- Reading a nested ordered pair from the binary graph. -/
def ReadsBinaryNumberGraph (M : MembershipModel) (graph x y value : M.Carrier) : Prop :=
  ∃ argument entry, M.mem entry graph ∧
    IsKuratowskiPair M x y argument ∧ IsKuratowskiPair M argument value entry

theorem readsUnarySetGraph_iff (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (f : ℕ → ℕ) (hGraph : unarySetGraph f ∈ carrier)
    (i j : ℕ) :
    ReadsUnaryNumberGraph (setMembershipModel carrier) ⟨unarySetGraph f, hGraph⟩
      ((standardOmegaOfTransitive carrier hTrans hOmega).numeral i)
      ((standardOmegaOfTransitive carrier hTrans hOmega).numeral j) ↔ f i = j := by
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  constructor
  · rintro ⟨entry, hEntry, hPair⟩
    have he := (model_kuratowskiPair_iff hTrans (N.numeral i) (N.numeral j) entry).mp hPair
    change entry.val ∈ unarySetGraph f at hEntry
    rw [he] at hEntry
    exact (mem_unarySetGraph_iff f i j).mp hEntry
  · intro h
    have hEntry := (mem_unarySetGraph_iff.{u} f i j).mpr h
    let entry : carrier := ⟨ZFSet.pair (setNumeral i) (setNumeral j), hTrans hGraph hEntry⟩
    exact ⟨entry, hEntry, (model_kuratowskiPair_iff hTrans (N.numeral i) (N.numeral j) entry).mpr rfl⟩

theorem readsBinarySetGraph_iff (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (f : ℕ → ℕ → ℕ) (hGraph : binarySetGraph f ∈ carrier)
    (i j k : ℕ) :
    ReadsBinaryNumberGraph (setMembershipModel carrier) ⟨binarySetGraph f, hGraph⟩
      ((standardOmegaOfTransitive carrier hTrans hOmega).numeral i)
      ((standardOmegaOfTransitive carrier hTrans hOmega).numeral j)
      ((standardOmegaOfTransitive carrier hTrans hOmega).numeral k) ↔ f i j = k := by
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  constructor
  · rintro ⟨argument, entry, hEntry, hArgument, hPair⟩
    have ha := (model_kuratowskiPair_iff hTrans (N.numeral i) (N.numeral j) argument).mp hArgument
    have he := (model_kuratowskiPair_iff hTrans argument (N.numeral k) entry).mp hPair
    change entry.val ∈ binarySetGraph f at hEntry
    rw [he, ha] at hEntry
    exact (mem_binarySetGraph_iff f i j k).mp hEntry
  · intro h
    let arg := ZFSet.pair (setNumeral.{u} i) (setNumeral j)
    let value := ZFSet.pair arg (setNumeral k)
    have hEntry : value ∈ binarySetGraph f := (mem_binarySetGraph_iff f i j k).mpr h
    have hValue := hTrans hGraph hEntry
    have hOuter : ({arg} : ZFSet) ∈ value :=
      ZFSet.mem_pair.mpr (Or.inl rfl)
    have hArgument : arg ∈ carrier :=
      hTrans (hTrans hValue hOuter) (ZFSet.mem_singleton.mpr rfl)
    let argument : carrier := ⟨arg, hArgument⟩
    let entry : carrier := ⟨value, hValue⟩
    exact ⟨argument, entry, hEntry,
      (model_kuratowskiPair_iff hTrans (N.numeral i) (N.numeral j) argument).mpr rfl,
      (model_kuratowskiPair_iff hTrans argument (N.numeral k) entry).mpr rfl⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
