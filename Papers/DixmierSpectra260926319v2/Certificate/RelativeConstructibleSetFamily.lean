module

public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibleTaggedSections

/-!
# Relative constructibility from a family of set sections

An injective assignment of natural tags lets one oracle record a
family of sets. If the entries of all those sets already belong to
the relative model, the full tagged oracle belongs to it as well.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

universe u v
variable {ι : Type v} [Small.{u} ι]

/-- Attach a natural tag to every element of each set in the family. -/
noncomputable def taggedSetFamily (tag : ι → ℕ) (sets : ι → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun i => ZFSet.range (fun z : sets i => ZFSet.pair (setNumeral (tag i)) z.val)

theorem mem_taggedSetFamily_iff (tag : ι → ℕ) (sets : ι → ZFSet.{u}) (x : ZFSet.{u}) :
    x ∈ taggedSetFamily tag sets ↔ ∃ i z, z ∈ sets i ∧ ZFSet.pair (setNumeral (tag i)) z = x := by
  rw [taggedSetFamily, ZFSet.mem_iUnion]
  constructor
  · rintro ⟨i, h⟩
    obtain ⟨z, hz⟩ := ZFSet.mem_range.mp h
    exact ⟨i, z.val, z.property, hz⟩
  · rintro ⟨i, z, hz, hEq⟩
    exact ⟨i, ZFSet.mem_range.mpr ⟨⟨z, hz⟩, hEq⟩⟩

theorem taggedSection_taggedSetFamily (tag : ι → ℕ) (hTag : Function.Injective tag)
    (sets : ι → ZFSet.{u}) (i : ι) :
    taggedSection (taggedSetFamily tag sets) (tag i) = sets i := by
  apply ZFSet.ext
  intro z
  rw [mem_taggedSection_iff, mem_taggedSetFamily_iff]
  constructor
  · rintro ⟨j, x, hx, hPair⟩
    obtain ⟨hIndex, hEntry⟩ := ZFSet.pair_inj.mp hPair
    have hji : j = i := hTag (setNumeral_injective hIndex)
    subst j
    exact hEntry ▸ hx
  · intro hz
    exact ⟨i, z, hz, rfl⟩

theorem taggedSetFamily_mem_relativeConstructibleClass (tag : ι → ℕ) (sets : ι → ZFSet.{u})
    (hEntries : ∀ i z, z ∈ sets i → z ∈ relativeConstructibleClass (taggedSetFamily tag sets)) :
    taggedSetFamily tag sets ∈ relativeConstructibleClass (taggedSetFamily tag sets) := by
  let a := taggedSetFamily tag sets
  apply oracle_mem_relativeConstructibleClass_of_entries a
  intro x hx
  obtain ⟨i, z, hz, rfl⟩ := (mem_taggedSetFamily_iff tag sets x).mp hx
  have hTrans := relativeConstructibleClass_isTransitive a
  have hOmega := omega_mem_relativeConstructibleClass a
  have hNum : setNumeral.{u} (tag i) ∈ relativeConstructibleClass a :=
    hTrans hOmega ((mem_setOmega_iff _).mpr ⟨tag i, rfl⟩)
  exact pair_mem_transitiveZFC hTrans (jech_theorem_13_22_i_relative_inner_model a).1
    hNum (hEntries i z hz)

theorem setFamily_mem_relativeConstructibleClass (tag : ι → ℕ) (hTag : Function.Injective tag)
    (sets : ι → ZFSet.{u})
    (hEntries : ∀ i z, z ∈ sets i → z ∈ relativeConstructibleClass (taggedSetFamily tag sets))
    (i : ι) : sets i ∈ relativeConstructibleClass (taggedSetFamily tag sets) := by
  let a := taggedSetFamily tag sets
  rw [← taggedSection_taggedSetFamily tag hTag sets i]
  exact taggedSection_mem_transitiveZFC (relativeConstructibleClass_isTransitive a)
    (omega_mem_relativeConstructibleClass a) (jech_theorem_13_22_i_relative_inner_model a).1
    (taggedSetFamily_mem_relativeConstructibleClass tag sets hEntries) (tag i)

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
