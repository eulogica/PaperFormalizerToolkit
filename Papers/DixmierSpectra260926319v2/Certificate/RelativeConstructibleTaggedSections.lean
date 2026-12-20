module

public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibleReal
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTransitiveReals

/-! Reading a natural-tagged section by Separation in a transitive carrier. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open FirstOrder
open Papers.DixmierSpectra260926319v2.ModelTheory

universe u
variable {carrier : Set ZFSet.{u}}

private theorem sUnion_mem_transitiveZFC
    (hTrans : IsTransitiveCarrier carrier) (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    {x : ZFSet.{u}} (hx : x ∈ carrier) : ZFSet.sUnion x ∈ carrier := by
  obtain ⟨uSet, hUnion⟩ := hZFC.union ⟨x, hx⟩
  have he : uSet.val = ZFSet.sUnion x := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hz
      let z' : carrier := ⟨z, hTrans uSet.property hz⟩
      obtain ⟨t, ht, hzT⟩ := (hUnion z').mp hz
      exact ⟨t.val, ht, hzT⟩
    · rintro ⟨t, ht, hzT⟩
      let t' : carrier := ⟨t, hTrans hx ht⟩
      let z' : carrier := ⟨z, hTrans t'.property hzT⟩
      exact (hUnion z').mpr ⟨t', ht, hzT⟩
  rw [← he]
  exact uSet.property

private theorem mem_doubleUnion_of_pair_mem {a x y : ZFSet.{u}} (h : ZFSet.pair x y ∈ a) :
    y ∈ ZFSet.sUnion (ZFSet.sUnion a) := by
  have hPair : ({x, y} : ZFSet.{u}) ∈ ZFSet.pair x y := by
    rw [ZFSet.pair, ZFSet.mem_pair]
    exact Or.inr rfl
  exact ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.mpr (Or.inr rfl))
    (ZFSet.mem_sUnion_of_mem hPair h)

private noncomputable def readTagBounded : MembershipLanguage.BoundedFormula Empty 3 :=
  Language.BoundedFormula.relabel (Sum.inr : Fin 3 → Empty ⊕ Fin 3)
    (unaryGraphAt (0 : Fin 3) 1 2)

private theorem readTagBounded_realizes (M : MembershipModel) (a i z : M.Carrier) :
    M.realizesBounded readTagBounded (Fin.snoc ![a, i] z) ↔
      ReadsUnaryNumberGraph M a i z := by
  letI := M.instMembershipLanguageStructure
  exact (Language.Formula.realize_relabel_sumInr (unaryGraphAt (0 : Fin 3) 1 2)).trans
    (unaryGraphAt_realizes M (Fin.snoc ![a, i] z) 0 1 2)

/-- The set of second coordinates paired with the specified natural tag. -/
noncomputable def taggedSection (a : ZFSet.{u}) (i : ℕ) : ZFSet.{u} :=
  ZFSet.sep (fun z => ZFSet.pair (setNumeral i) z ∈ a) (ZFSet.sUnion (ZFSet.sUnion a))

theorem mem_taggedSection_iff (a : ZFSet.{u}) (i : ℕ) (z : ZFSet.{u}) :
    z ∈ taggedSection a i ↔ ZFSet.pair (setNumeral i) z ∈ a := by
  rw [taggedSection, ZFSet.mem_sep]
  exact ⟨And.right, fun h => ⟨mem_doubleUnion_of_pair_mem h, h⟩⟩

/-- A transitive ZFC carrier containing omega and an oracle contains
each of its natural-tagged sections. -/
theorem taggedSection_mem_transitiveZFC (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    {a : ZFSet.{u}} (ha : a ∈ carrier) (i : ℕ) : taggedSection a i ∈ carrier := by
  let a' : carrier := ⟨a, ha⟩
  let index : carrier := (standardOmegaOfTransitive carrier hTrans hOmega).numeral i
  let support := ZFSet.sUnion (ZFSet.sUnion a)
  have hSupport : support ∈ carrier :=
    sUnion_mem_transitiveZFC hTrans hZFC (sUnion_mem_transitiveZFC hTrans hZFC ha)
  obtain ⟨sectionSet, hSection⟩ :=
    hZFC.separation readTagBounded ![a', index] ⟨support, hSupport⟩
  have hRead (z : carrier) :
      z.val ∈ sectionSet.val ↔ z.val ∈ support ∧ ZFSet.pair (setNumeral i) z.val ∈ a := by
    exact (hSection z).trans (and_congr Iff.rfl
      ((readTagBounded_realizes (setMembershipModel carrier) a' index z).trans
        (readsUnaryNumberGraph_iff_pair_mem hTrans a' index z)))
  have he : sectionSet.val = taggedSection a i := by
    apply ZFSet.ext
    intro z
    rw [mem_taggedSection_iff]
    constructor
    · intro hz
      let z' : carrier := ⟨z, hTrans sectionSet.property hz⟩
      exact ((hRead z').mp hz).2
    · intro hz
      have hzSupport : z ∈ support := mem_doubleUnion_of_pair_mem hz
      let z' : carrier := ⟨z, hTrans hSupport hzSupport⟩
      exact (hRead z').mpr ⟨hzSupport, hz⟩
  rw [← he]
  exact sectionSet.property

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
