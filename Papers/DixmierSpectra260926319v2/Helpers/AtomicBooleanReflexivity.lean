module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
import Mathlib.Tactic.FinCases

/-!
# Reflexivity of the atomic Boolean equality value

A counterexample set is formed by Separation inside a single closed name stage. The rank-pair
relation is well-founded on these coded subsets, even if the model's membership relation is
externally ill-founded.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanReflexivity

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

universe v

private abbrev F (α : Type*) := NameRankFormula.Formula α

/-- A diagonal node with an equality code different from top in the given stage graph.
Free variables are the Boolean carrier, graph, top code, and diagonal node. -/
private noncomputable def badDiagonalBody : F (Fin 4 ⊕ Fin 3) :=
  NameFormula.kuratowskiPair.relabel ![Sum.inr 0, Sum.inr 0, Sum.inl 3] ⊓
    (atomicValueGraphFormula.relabel ![Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inr 1, Sum.inr 2] ⊓
      (Term.equal (Term.var (Sum.inr 1)) (Term.var (Sum.inl 2))).not)

private noncomputable def badDiagonalFormula : F (Fin 4) :=
  Formula.iExs (Fin 3) badDiagonalBody

private theorem badDiagonalFormula_realizes (M : MembershipModel)
    (carrier graph topCode node : M.Carrier) :
    badDiagonalFormula.Realize ![carrier, graph, topCode, node] ↔
      ∃ name eqCode memCode, IsKuratowskiPair M name name node ∧
        IsAtomicValueGraphEntry M carrier graph node eqCode memCode ∧ eqCode ≠ topCode := by
  have hBody (w : Fin 3 → M.Carrier) :
      badDiagonalBody.Realize (Sum.elim ![carrier, graph, topCode, node] w) ↔
        IsKuratowskiPair M (w 0) (w 0) node ∧
          IsAtomicValueGraphEntry M carrier graph node (w 1) (w 2) ∧ w 1 ≠ topCode := by
    rw [badDiagonalBody, Formula.realize_inf, Formula.realize_inf,
      Formula.realize_relabel, Formula.realize_relabel, Formula.realize_not,
      Formula.realize_equal]
    have hPair :
        Sum.elim ![carrier, graph, topCode, node] w ∘
          ![Sum.inr 0, Sum.inr 0, Sum.inl 3] = ![w 0, w 0, node] := by
      funext i
      fin_cases i <;> rfl
    have hGraph :
        Sum.elim ![carrier, graph, topCode, node] w ∘
          ![Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inr 1, Sum.inr 2] =
            ![carrier, graph, node, w 1, w 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hPair, hGraph, NameFormula.kuratowskiPair_realizes, atomicValueGraphFormula_realizes]
    rfl
  rw [badDiagonalFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w 0, w 1, w 2, (hBody w).mp hw⟩
  · rintro ⟨name, eqCode, memCode, h⟩
    exact ⟨![name, eqCode, memCode], (hBody ![name, eqCode, memCode]).mpr h⟩

private theorem separateBadDiagonals (M : ZFCModel)
    (carrier graph topCode pairs : M.1.Carrier) :
    ∃ bad, ∀ node, M.1.mem node bad ↔
      M.1.mem node pairs ∧ ∃ name eqCode memCode,
        IsKuratowskiPair M.1 name name node ∧
          IsAtomicValueGraphEntry M.1 carrier graph node eqCode memCode ∧ eqCode ≠ topCode := by
  obtain ⟨bad, hBad⟩ := M.2.separation
    (φ := NameRankFormula.asBounded badDiagonalFormula)
    (params := ![carrier, graph, topCode]) pairs
  refine ⟨bad, fun node ↦ ?_⟩
  have h := hBad node
  change M.1.mem node bad ↔ M.1.mem node pairs ∧
    (NameRankFormula.asBounded badDiagonalFormula).Realize
      (fun e ↦ nomatch e) (Fin.snoc ![carrier, graph, topCode] node) at h
  have hIndex : Fin.snoc ![carrier, graph, topCode] node = ![carrier, graph, topCode, node] := by
    funext i
    fin_cases i <;> rfl
  rw [hIndex] at h
  have hReal := NameRankFormula.realize_asBounded badDiagonalFormula M.1
    ![carrier, graph, topCode, node]
  exact h.trans (and_congr Iff.rfl (hReal.trans
    (badDiagonalFormula_realizes M.1 carrier graph topCode node)))

section Reflexivity

variable (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
variable (P : InternalPreorder M.1)

local notation "Names" => Subtype (IsInternalName P)
local notation "value" => atomicBooleanValuationOfNames M A defaultOutputPair P

/-- The equality clause preserves reflexivity from the immediate subnames. -/
theorem atomicEquality_top_of_subnameEquality_top (sigma : Names)
    (hSub : ∀ (sub : Names) (c : B), IsNameEntry M.1 sigma.1 sub.1 (A.encode c) →
      (value sub sub).1 = ⊤) :
    (value sigma sigma).1 = ⊤ := by
  obtain ⟨_, left, right, hLeft, hRight, hValue⟩ :=
    atomicBooleanValuationOfNames_equations M A defaultOutputPair P sigma sigma
  have hAllTop : ∀ b ∈ atomicInclusionTerms M A defaultOutputPair P sigma sigma, b = ⊤ := by
    rintro b ⟨sub, c, hEntry, rfl⟩
    have hMem := (atomicBooleanValuationOfNames_equations M A defaultOutputPair P sub sigma).1
    have hTerm : c ∈ atomicMembershipTerms M A defaultOutputPair P sub sigma :=
      ⟨sub, c, hEntry, by rw [hSub sub c hEntry, inf_top_eq]⟩
    have hLe : c ≤ (value sub sigma).2 := hMem.1 hTerm
    exact top_unique ((compl_sup_eq_top (x := c)).symm.le.trans
      (sup_le_sup_left hLe cᶜ))
  have hLower : (⊤ : B) ∈ lowerBounds
      (atomicInclusionTerms M A defaultOutputPair P sigma sigma) := by
    intro b hb
    exact (hAllTop b hb).symm.le
  rw [hValue, top_unique (hLeft.2 hLower), top_unique (hRight.2 hLower), inf_idem]

/-- Boolean equality of any internal name with itself is top. The induction uses the
model-coded set of bad diagonal nodes of one stage and the existing rank-pair order. -/
theorem atomicBooleanValuationOfNames_equality_refl (sigma : Names) :
    (value sigma sigma).1 = ⊤ := by
  obtain ⟨domain, hSigma, hClosure⟩ := sigma.2
  obtain ⟨rankGraph, pairs, childRelation, root, hRankGraph, hRankProvenance,
    hPairs, hChildRelation, hRelationOn, hChildWellFounded, hRoot, _,
    graph, hSolution, _⟩ :=
    zfcModel_atomicBooleanStep_exactSetStage_recursion_on_closure
      M A defaultOutputPair P domain sigma.1 sigma.1 hClosure hSigma hSigma
  obtain ⟨rankPairs, rankRelation, hRankPairs, _, hRankRelation, hRankWellFounded⟩ :=
    zfcModel_rankPairDomain_internallyWellFounded M domain rankGraph domain rankGraph
      hRankGraph hRankGraph
  obtain ⟨nameRankRelation, hNameRankRelation, _⟩ :=
    zfcModel_namePairRankRelationCode_with_relationOn M rankGraph pairs
  have hNameRankWellFounded := zfcModel_namePairRankRelation_internallyWellFounded M
    domain rankGraph pairs nameRankRelation rankPairs rankRelation
    hRankGraph hPairs hNameRankRelation hRankPairs hRankRelation hRankWellFounded
  obtain ⟨bad, hBad⟩ := separateBadDiagonals M A.carrierCode graph (A.encode ⊤) pairs
  have hBadIff (s : Names) (hs : M.1.mem s.1 domain) (node : M.1.Carrier)
      (hNode : IsKuratowskiPair M.1 s.1 s.1 node) :
      M.1.mem node bad ↔ (value s s).1 ≠ ⊤ := by
    have hInPairs := (hPairs node).mpr ⟨s.1, s.1, hs, hs, hNode⟩
    obtain ⟨code, entry, hEntry, hEntryPair⟩ := hSolution.1.2.1 node hInPairs
    have hStage : IsAtomicBooleanStageValueCode M A defaultOutputPair P s.1 s.1 code :=
      ⟨domain, pairs, childRelation, graph, node, entry, hClosure, hs, hs, hPairs,
        hChildRelation, hRelationOn, hChildWellFounded, hSolution, hNode, hInPairs,
        hEntry, hEntryPair⟩
    have hCodeEq := atomicBooleanStageValueCode_unique M A defaultOutputPair P
      s.1 s.1 code (atomicBooleanStageValueCodeOfNames M A defaultOutputPair P s s)
      hStage (atomicBooleanStageValueCodeOfNames_spec M A defaultOutputPair P s s)
    have hCode : IsKuratowskiPair M.1 (A.encode (value s s).1)
        (A.encode (value s s).2) code := by
      rw [hCodeEq]
      exact atomicBooleanValuationOfNames_spec M A defaultOutputPair P s s
    constructor
    · intro hb hTop
      obtain ⟨_, _, e, m, _, ⟨_, _, other, hOther, f, hf, hF⟩, hNe⟩ :=
        (hBad node).mp hb
      have hCode' := hSolution.1.2.2 node other code f entry hf hEntry hF hEntryPair
      subst other
      have he := (NameRankFormula.zfcModel_kuratowskiPair_injective M hOther hCode).1
      exact hNe (he.trans (congrArg A.encode hTop))
    · intro hNe
      exact (hBad node).mpr ⟨hInPairs, s.1, A.encode (value s s).1,
        A.encode (value s s).2, hNode,
        ⟨(A.encode_mem_iff _).mpr ⟨_, rfl⟩, (A.encode_mem_iff _).mpr ⟨_, rfl⟩,
          code, hCode, entry, hEntry, hEntryPair⟩,
        fun h ↦ hNe (A.encode_injective h)⟩
  by_contra hSigmaBad
  obtain ⟨node, hNodeBad, hMinimal⟩ :=
    hNameRankWellFounded bad (fun x hx ↦ ((hBad x).mp hx).1)
      ⟨root, (hBadIff sigma hSigma root hRoot).mpr hSigmaBad⟩
  obtain ⟨hNodeMem, name, _, _, hNodePair, _, _⟩ := (hBad node).mp hNodeBad
  obtain ⟨s, t, hS, _, hPair⟩ := (hPairs node).mp hNodeMem
  have hs : M.1.mem name domain :=
    (NameRankFormula.zfcModel_kuratowskiPair_injective M hPair hNodePair).1 ▸ hS
  let parent : Names := ⟨name, domain, hs, hClosure⟩
  apply (hBadIff parent hs node hNodePair).mp hNodeBad
  apply atomicEquality_top_of_subnameEquality_top M A defaultOutputPair P parent
  intro sub c hSubEntry
  obtain ⟨entry, hEntry, hEntryPair⟩ := hSubEntry
  obtain ⟨sub', _, hSubPair, hSub', _⟩ := hClosure name hs entry hEntry
  have hSub : M.1.mem sub.1 domain :=
    (NameRankFormula.zfcModel_kuratowskiPair_injective M hSubPair hEntryPair).1 ▸ hSub'
  by_contra hSubBad
  obtain ⟨subNode, hSubNode⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists M sub.1 sub.1
  have hSubNodeBad := (hBadIff sub hSub subNode hSubNode).mpr hSubBad
  apply hMinimal subNode hSubNodeBad
  have hSubNodeMem := ((hBad subNode).mp hSubNodeBad).1
  apply (hNameRankRelation subNode node hSubNodeMem hNodeMem).mpr
  obtain ⟨subRank, parentRank, hSubRank, hParentRank, hRankLt⟩ :=
    zfcModel_internalNameEntry_rankStrictlyLowers M _ P domain rankGraph
      hClosure hRankGraph hRankProvenance name sub.1 (A.encode c) entry hs hEntry hEntryPair
  obtain ⟨subRanks, hSubRanks⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists M subRank subRank
  obtain ⟨parentRanks, hParentRanks⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_exists M parentRank parentRank
  exact ⟨subRanks, parentRanks,
    (namePairRankFormula_realizes M.1 rankGraph subNode subRanks).mpr
      ⟨sub.1, sub.1, subRank, subRank, hSubNode, hSubRanks, hSubRank, hSubRank⟩,
    (namePairRankFormula_realizes M.1 rankGraph node parentRanks).mpr
      ⟨name, name, parentRank, parentRank, hNodePair, hParentRanks, hParentRank, hParentRank⟩,
    subRank, subRank, parentRank, parentRank, hSubRanks, hParentRanks,
    Or.inl ⟨⟨Or.inr hRankLt, Or.inr hRankLt⟩, Or.inl hRankLt⟩⟩

/-- A term of the membership join bounds the membership value from below. -/
theorem atomicMembership_coefficient_inf_le (sigma tau sub : Names) (c : B)
    (hEntry : IsNameEntry M.1 tau.1 sub.1 (A.encode c)) :
    c ⊓ (value sigma sub).1 ≤ (value sigma tau).2 :=
  (atomicBooleanValuationOfNames_equations M A defaultOutputPair P sigma tau).1.1
    ⟨sub, c, hEntry, rfl⟩

/-- In particular, a name-entry coefficient is below the entry's membership value. -/
theorem atomicMembership_coefficient_le (tau sub : Names) (c : B)
    (hEntry : IsNameEntry M.1 tau.1 sub.1 (A.encode c)) :
    c ≤ (value sub tau).2 := by
  simpa only [atomicBooleanValuationOfNames_equality_refl M A defaultOutputPair P sub,
    inf_top_eq] using
    atomicMembership_coefficient_inf_le M A defaultOutputPair P sub tau sub c hEntry

/-- Under Boolean equality of two names, an entry coefficient implies membership in the other. -/
theorem atomicEquality_inf_coefficient_le_membership (sigma tau sub : Names) (c : B)
    (hEntry : IsNameEntry M.1 sigma.1 sub.1 (A.encode c)) :
    (value sigma tau).1 ⊓ c ≤ (value sub tau).2 := by
  obtain ⟨_, left, right, hLeft, _, hVal⟩ :=
    atomicBooleanValuationOfNames_equations M A defaultOutputPair P sigma tau
  apply le_himp_iff.mp
  rw [himp_eq, sup_comm, hVal]
  exact inf_le_left.trans (hLeft.1 ⟨sub, c, hEntry, rfl⟩)

end Reflexivity

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanReflexivity

end
