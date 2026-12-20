module

public import Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationRecursion
public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanReflexivity

/-!
# Equality in one normalization step

If each old child has Boolean equality value one with its normalized image, joining coefficients
of coincident images preserves both inclusion bounds of the parent name.
-/

public section

namespace Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationEqualityStep

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationFibers
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanReflexivity
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (fallback : M.1.Carrier)

local notation "Names" => InternalName A.booleanNamePreorder
local notation "value" => atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder

/-- If each entry coefficient is below membership in the other name, equality has value one. -/
theorem atomicEquality_eq_top_of_entry_bounds (s t : Names)
    (hST : ∀ (child : Names) (b : B), IsNameEntry M.1 s.1 child.1 (A.encode b) →
      b ≤ (value child t).2)
    (hTS : ∀ (child : Names) (b : B), IsNameEntry M.1 t.1 child.1 (A.encode b) →
      b ≤ (value child s).2) : (value s t).1 = ⊤ := by
  obtain ⟨_, left, right, hLeft, hRight, hValue⟩ :=
    atomicBooleanValuationOfNames_equations M A fallback A.booleanNamePreorder s t
  have hInclusion (x y : Names) (i : B)
      (hi : IsGLB (atomicInclusionTerms M A fallback A.booleanNamePreorder x y) i)
      (hEntries : ∀ (child : Names) (b : B), IsNameEntry M.1 x.1 child.1 (A.encode b) →
        b ≤ (value child y).2) : i = ⊤ := by
    apply top_le_iff.mp
    apply hi.2
    rintro _ ⟨child, b, hEntry, rfl⟩
    calc
      ⊤ = bᶜ ⊔ b := compl_sup_eq_top.symm
      _ ≤ bᶜ ⊔ (value child y).2 := sup_le_sup_left (hEntries child b hEntry) _
  rw [hValue, hInclusion s t left hLeft hST, hInclusion t s right hRight hTS, inf_idem]

/-- A normalization step preserves Boolean equality when it preserves every child. -/
theorem normalizationStep_equality_top (previous : M.1.Carrier) (node output : Names)
    (hStep : IsNormalizationStep M A previous node.1 output.1)
    (hTotal : ∀ old (b : B), IsNameEntry M.1 node.1 old (A.encode b) →
      ∃ child, HasInternalNameRank M.1 previous old child)
    (hValues : ∀ old child (b : B), IsNameEntry M.1 node.1 old (A.encode b) →
      HasInternalNameRank M.1 previous old child →
      ∃ s t : Names, s.1 = old ∧ t.1 = child ∧ (value s t).1 = ⊤) :
    (value node output).1 = ⊤ := by
  apply atomicEquality_eq_top_of_entry_bounds M A fallback node output
  · intro old b hOldEntry
    obtain ⟨child, hLookup⟩ := hTotal old.1 b hOldEntry
    obtain ⟨s, t, hs, ht, hEqual⟩ := hValues old.1 child b hOldEntry hLookup
    have hsEq : s = old := Subtype.ext hs
    subst s
    have hFiber : IsNormalizationCoefficient M previous node.1 child (A.encode b) := by
      obtain ⟨entry, hEntry, hPair⟩ := hOldEntry
      obtain ⟨lookup, hLookupEntry, hLookupPair⟩ := hLookup
      exact ⟨old.1, entry, lookup, hEntry, hPair, hLookupEntry, hLookupPair⟩
    let c := normalizedCoefficient M A previous node.1 child
    have hBC : b ≤ c := normalizationCoefficient_le_join M A previous node.1 child b hFiber
    obtain ⟨entry, hPair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M child (A.encode c)
    have hEntry : IsNameEntry M.1 output.1 t.1 (A.encode c) := by
      rw [ht]
      exact ⟨entry, (hStep entry).mpr ⟨child, ⟨b, hFiber⟩, hPair⟩, hPair⟩
    have hC := atomicMembership_coefficient_inf_le M A fallback A.booleanNamePreorder
      old output t c hEntry
    rw [hEqual, inf_top_eq] at hC
    exact hBC.trans hC
  · intro child c hOutputEntry
    obtain ⟨entry, hEntry, hPair⟩ := hOutputEntry
    obtain ⟨child', hSupport, hNormalizedPair⟩ := (hStep entry).mp hEntry
    obtain ⟨hChild, hCoefficient⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_injective M hNormalizedPair hPair
    have hC : normalizedCoefficient M A previous node.1 child' = c :=
      A.encode_injective hCoefficient
    rw [← hC]
    apply (normalizedCoefficient_le_iff M A previous node.1 child' _).mpr
    intro b hFiber
    obtain ⟨old, oldEntry, lookup, hOldEntry, hOldPair, hLookupEntry, hLookupPair⟩ := hFiber
    have hOld : IsNameEntry M.1 node.1 old (A.encode b) := ⟨oldEntry, hOldEntry, hOldPair⟩
    obtain ⟨s, t, hs, ht, hEqual⟩ := hValues old child' b hOld ⟨lookup, hLookupEntry, hLookupPair⟩
    have htEq : t = child := Subtype.ext (ht.trans hChild)
    subst t
    have hOriginal : IsNameEntry M.1 node.1 s.1 (A.encode b) := by
      rw [hs]
      exact hOld
    have hC' := atomicMembership_coefficient_inf_le M A fallback A.booleanNamePreorder
      child node s b hOriginal
    have hSym : (value child s).1 = ⊤ :=
      (atomicBooleanValuationOfNames_equality_symm M A fallback A.booleanNamePreorder child s).trans
        hEqual
    rw [hSym, inf_top_eq] at hC'
    exact hC'

end Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationEqualityStep

end
