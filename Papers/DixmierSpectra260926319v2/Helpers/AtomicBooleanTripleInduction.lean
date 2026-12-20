module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleMinimum
public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleStep

/-!
# Reduction of the atomic laws to Separation for their counterexamples

The simultaneous Boolean proof and the model-internal minimum theorem combine as
soon as the exact set of bad triples has been coded. The code must detect failure
of any of the three laws for any reordering.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleInduction

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleMinimum
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleStep
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.JechRank

universe v

variable (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
variable (P : InternalPreorder M.1)

local notation "Names" => Subtype (IsInternalName P)
local notation "value" => atomicBooleanValuationOfNames M A defaultOutputPair P

/-- An exact set code for the failures of the atomic laws on a single closed name domain. -/
structure IsAtomicCounterexampleCode (domain bad : M.1.Carrier) : Prop where
  contained : ∀ t, M.1.mem t bad → ∃ x y z,
    M.1.mem x domain ∧ M.1.mem y domain ∧ M.1.mem z domain ∧ IsNameTripleCode M.1 x y z t
  detects : ∀ (x y z : Names) t,
    M.1.mem x.1 domain → M.1.mem y.1 domain → M.1.mem z.1 domain →
    IsNameTripleCode M.1 x.1 y.1 z.1 t →
      (M.1.mem t bad ↔ ¬ AtomicLawsAtReorderings M A defaultOutputPair P x y z)

private theorem subname_mem_of_closed {domain parent sub coeff : M.1.Carrier}
    (hClosure : IsForcingNameClosure P domain) (hParent : M.1.mem parent domain)
    (hEntry : IsNameEntry M.1 parent sub coeff) : M.1.mem sub domain := by
  obtain ⟨entry, hIn, hPair⟩ := hEntry
  obtain ⟨sub', _, hPair', hSub', _⟩ := hClosure parent hParent entry hIn
  exact (NameRankFormula.zfcModel_kuratowskiPair_injective M hPair' hPair).1 ▸ hSub'

/-- A least bad triple has only good immediate coordinate replacements, so the simultaneous
Boolean step forces it to be good as well. -/
theorem zfcModel_atomicCounterexampleCode_empty
    (J : DefinableRank) (domain rankGraph bad : M.1.Carrier)
    (hClosure : IsForcingNameClosure P domain)
    (hRank : IsInternalNameRankGraph M.1 domain rankGraph)
    (hJech : IsJechDefinableRankGraphOn M J domain rankGraph)
    (hBad : IsAtomicCounterexampleCode M A defaultOutputPair P domain bad) :
    ∀ t, ¬ M.1.mem t bad := by
  intro t ht
  obtain ⟨q, a, b, c, hq, ha, hb, hc, hCode, hMinA, hMinB, hMinC⟩ :=
    zfcModel_subnameMinimalTriple M J P domain rankGraph bad
      hClosure hRank hJech hBad.contained ⟨t, ht⟩
  let x : Names := ⟨a, domain, ha, hClosure⟩
  let y : Names := ⟨b, domain, hb, hClosure⟩
  let z : Names := ⟨c, domain, hc, hClosure⟩
  apply (hBad.detects x y z q ha hb hc hCode).mp hq
  apply atomicLawsAtReorderings_of_childLaws M A defaultOutputPair P x y z
  constructor
  · intro sub coeff hEntry
    have hs := subname_mem_of_closed M P hClosure ha hEntry
    obtain ⟨r, hr⟩ := zfcModel_nameTripleCode_exists M sub.1 b c
    by_contra hLaws
    exact hMinA sub.1 (A.encode coeff) r hEntry hr
      ((hBad.detects sub y z r hs hb hc hr).mpr hLaws)
  · intro sub coeff hEntry
    have hs := subname_mem_of_closed M P hClosure hb hEntry
    obtain ⟨r, hr⟩ := zfcModel_nameTripleCode_exists M a sub.1 c
    by_contra hLaws
    exact hMinB sub.1 (A.encode coeff) r hEntry hr
      ((hBad.detects x sub z r ha hs hc hr).mpr hLaws)
  · intro sub coeff hEntry
    have hs := subname_mem_of_closed M P hClosure hc hEntry
    obtain ⟨r, hr⟩ := zfcModel_nameTripleCode_exists M a b sub.1
    by_contra hLaws
    exact hMinC sub.1 (A.encode coeff) r hEntry hr
      ((hBad.detects x y sub r ha hb hs hr).mpr hLaws)

/-- Separation for the exact failures suffices for the full three-law conclusion on the stage. -/
theorem atomicLawsAtReorderings_of_codedCounterexamples
    (J : DefinableRank) (domain rankGraph bad : M.1.Carrier)
    (hClosure : IsForcingNameClosure P domain)
    (hRank : IsInternalNameRankGraph M.1 domain rankGraph)
    (hJech : IsJechDefinableRankGraphOn M J domain rankGraph)
    (hBad : IsAtomicCounterexampleCode M A defaultOutputPair P domain bad)
    (x y z : Names) (hx : M.1.mem x.1 domain) (hy : M.1.mem y.1 domain)
    (hz : M.1.mem z.1 domain) :
    AtomicLawsAtReorderings M A defaultOutputPair P x y z := by
  obtain ⟨t, ht⟩ := zfcModel_nameTripleCode_exists M x.1 y.1 z.1
  by_contra h
  exact zfcModel_atomicCounterexampleCode_empty M A defaultOutputPair P J domain rankGraph bad
    hClosure hRank hJech hBad t ((hBad.detects x y z t hx hy hz ht).mpr h)


/-- A read at any pair of names in the closed stage gives exactly the two
coordinates of the selected valuation. This is the bridge used to test inequalities
by first-order formulas with the stage graph as a parameter. -/
theorem atomicStageGraph_read_iff
    (domain pairs relation graph : M.1.Carrier)
    (hClosure : IsForcingNameClosure P domain)
    (hPairs : ∀ node, M.1.mem node pairs ↔ ∃ s t,
      M.1.mem s domain ∧ M.1.mem t domain ∧ IsKuratowskiPair M.1 s t node)
    (hRelation : IsAtomicChildDependencyRelationCode M.1 pairs relation)
    (hOn : IsRelationCodeOn M.1 pairs relation)
    (hWF : IsInternallyWellFounded M.1 pairs relation)
    (hSolution : IsModelRelativeRecursionSolution M pairs relation graph
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
      (atomicBooleanStepOperationFormula A.orderFormula))
    (s t : Names) (hs : M.1.mem s.1 domain) (ht : M.1.mem t.1 domain)
    (e m : M.1.Carrier) :
    (∃ node, IsKuratowskiPair M.1 s.1 t.1 node ∧
      IsAtomicValueGraphEntry M.1 A.carrierCode graph node e m) ↔
      e = A.encode (value s t).1 ∧ m = A.encode (value s t).2 := by
  obtain ⟨node, hNode⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M s.1 t.1
  have hNodeMem := (hPairs node).mpr ⟨s.1, t.1, hs, ht, hNode⟩
  obtain ⟨code, entry, hEntry, hEntryPair⟩ := hSolution.1.2.1 node hNodeMem
  have hStage : IsAtomicBooleanStageValueCode M A defaultOutputPair P s.1 t.1 code :=
    ⟨domain, pairs, relation, graph, node, entry, hClosure, hs, ht, hPairs, hRelation,
      hOn, hWF, hSolution, hNode, hNodeMem, hEntry, hEntryPair⟩
  have hCodeEq := atomicBooleanStageValueCode_unique M A defaultOutputPair P
    s.1 t.1 code (atomicBooleanStageValueCodeOfNames M A defaultOutputPair P s t)
    hStage (atomicBooleanStageValueCodeOfNames_spec M A defaultOutputPair P s t)
  have hCode : IsKuratowskiPair M.1 (A.encode (value s t).1) (A.encode (value s t).2) code := by
    rw [hCodeEq]
    exact atomicBooleanValuationOfNames_spec M A defaultOutputPair P s t
  constructor
  · rintro ⟨otherNode, hOtherNode, _, _, otherCode, hOtherCode,
      otherEntry, hOtherEntry, hOtherEntryPair⟩
    have hNodeEq := NameRankFormula.zfcModel_kuratowskiPair_unique M hOtherNode hNode
    subst otherNode
    have hOtherEq := hSolution.1.2.2 node otherCode code otherEntry entry
      hOtherEntry hEntry hOtherEntryPair hEntryPair
    subst otherCode
    exact NameRankFormula.zfcModel_kuratowskiPair_injective M hOtherCode hCode
  · rintro ⟨rfl, rfl⟩
    exact ⟨node, hNode, (A.encode_mem_iff _).mpr ⟨_, rfl⟩,
      (A.encode_mem_iff _).mpr ⟨_, rfl⟩, code, hCode, entry, hEntry, hEntryPair⟩

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleInduction

end
