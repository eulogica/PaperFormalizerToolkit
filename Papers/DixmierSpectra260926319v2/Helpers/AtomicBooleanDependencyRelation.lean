module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFunctionality
public import Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeRecursionCoherence

/-
# Exact child dependencies for atomic Boolean recursion

The broad pair-rank relation is useful for proving well-foundedness but has unrelated lower-rank
pairs as predecessors. This module defines the exact pair nodes read by the membership and equality
clauses, as a first step toward coherent subname stages.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics

open Toolkit.Foundations.SetTheory.ModelInternalRecursion

abbrev Formula (α : Type*) := Papers.DixmierSpectra260926319v2.ModelTheory.MembershipLanguage.Formula α

/-- Exact child dependency for a target pair (sigma,tau):
equality children (name,tau) for entries of sigma, equality children (name,sigma) for entries
of tau, and membership children (sigma,name) for entries of tau. -/
def IsAtomicChildDependency (M : MembershipModel) (source target : M.Carrier) : Prop :=
  ∃ sigma tau name coefficient,
    IsKuratowskiPair M sigma tau target ∧
      ((Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.IsNameEntry M sigma name coefficient ∧
          IsKuratowskiPair M name tau source) ∨
        (Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.IsNameEntry M tau name coefficient ∧
          IsKuratowskiPair M name sigma source) ∨
        (Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.IsNameEntry M tau name coefficient ∧
          IsKuratowskiPair M sigma name source))

def atomicChildTargetMap : Fin 3 → Fin 2 ⊕ Fin 4 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 1]

def atomicChildLeftEntryMap : Fin 3 → Fin 2 ⊕ Fin 4 :=
  ![Sum.inr 0, Sum.inr 2, Sum.inr 3]

def atomicChildLeftPairMap : Fin 3 → Fin 2 ⊕ Fin 4 :=
  ![Sum.inr 2, Sum.inr 1, Sum.inl 0]

def atomicChildRightEntryMap : Fin 3 → Fin 2 ⊕ Fin 4 :=
  ![Sum.inr 1, Sum.inr 2, Sum.inr 3]

def atomicChildRightEqualityMap : Fin 3 → Fin 2 ⊕ Fin 4 :=
  ![Sum.inr 2, Sum.inr 0, Sum.inl 0]

def atomicChildRightMembershipMap : Fin 3 → Fin 2 ⊕ Fin 4 :=
  ![Sum.inr 0, Sum.inr 2, Sum.inl 0]

/-- Formula witness over free source and target, and witnesses sigma, tau, name, coefficient. -/
noncomputable def atomicChildDependencyWitness : Formula (Fin 2 ⊕ Fin 4) :=
  (Papers.DixmierSpectra260926319v2.ForcingSemantics.NameFormula.kuratowskiPair.relabel atomicChildTargetMap) ⊓
    (((Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.entryFormula.relabel atomicChildLeftEntryMap ⊓
        Papers.DixmierSpectra260926319v2.ForcingSemantics.NameFormula.kuratowskiPair.relabel atomicChildLeftPairMap) ⊔
      (Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.entryFormula.relabel atomicChildRightEntryMap ⊓
        Papers.DixmierSpectra260926319v2.ForcingSemantics.NameFormula.kuratowskiPair.relabel atomicChildRightEqualityMap)) ⊔
      (Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.entryFormula.relabel atomicChildRightEntryMap ⊓
        Papers.DixmierSpectra260926319v2.ForcingSemantics.NameFormula.kuratowskiPair.relabel atomicChildRightMembershipMap))

/-- Formula for the exact recursive child relation, with free variables source and target. -/
noncomputable def atomicChildDependencyFormula : Formula (Fin 2) :=
  Formula.iExs (Fin 4) atomicChildDependencyWitness

theorem atomicChildDependencyWitness_realizes (M : MembershipModel)
    (source target : M.Carrier) (witnesses : Fin 4 → M.Carrier) :
    atomicChildDependencyWitness.Realize (Sum.elim ![source, target] witnesses) ↔
      IsKuratowskiPair M (witnesses 0) (witnesses 1) target ∧
        ((Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.IsNameEntry M (witnesses 0) (witnesses 2) (witnesses 3) ∧
            IsKuratowskiPair M (witnesses 2) (witnesses 1) source) ∨
          (Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.IsNameEntry M (witnesses 1) (witnesses 2) (witnesses 3) ∧
            IsKuratowskiPair M (witnesses 2) (witnesses 0) source) ∨
          (Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.IsNameEntry M (witnesses 1) (witnesses 2) (witnesses 3) ∧
            IsKuratowskiPair M (witnesses 0) (witnesses 2) source)) := by
  have hTargetMap :
      Sum.elim ![source, target] witnesses ∘ atomicChildTargetMap =
        ![witnesses 0, witnesses 1, target] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  have hLeftEntryMap :
      Sum.elim ![source, target] witnesses ∘ atomicChildLeftEntryMap =
        ![witnesses 0, witnesses 2, witnesses 3] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  have hLeftPairMap :
      Sum.elim ![source, target] witnesses ∘ atomicChildLeftPairMap =
        ![witnesses 2, witnesses 1, source] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  have hRightEntryMap :
      Sum.elim ![source, target] witnesses ∘ atomicChildRightEntryMap =
        ![witnesses 1, witnesses 2, witnesses 3] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  have hRightEqualityMap :
      Sum.elim ![source, target] witnesses ∘ atomicChildRightEqualityMap =
        ![witnesses 2, witnesses 0, source] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  have hRightMembershipMap :
      Sum.elim ![source, target] witnesses ∘ atomicChildRightMembershipMap =
        ![witnesses 0, witnesses 2, source] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  simp only [atomicChildDependencyWitness, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_relabel, Formula.realize_relabel, Formula.realize_relabel,
    Formula.realize_relabel, Formula.realize_relabel, Formula.realize_relabel,
    hTargetMap, hLeftEntryMap, hLeftPairMap, hRightEntryMap, hRightEqualityMap,
    hRightMembershipMap, Papers.DixmierSpectra260926319v2.ForcingSemantics.NameFormula.kuratowskiPair_realizes, Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.entryFormula_realizes]
  simp only [or_assoc]

theorem atomicChildDependencyFormula_realizes (M : MembershipModel)
    (source target : M.Carrier) :
    atomicChildDependencyFormula.Realize ![source, target] ↔
      IsAtomicChildDependency M source target := by
  simp only [atomicChildDependencyFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨witnesses, hWitness⟩
    rcases (atomicChildDependencyWitness_realizes M source target witnesses).mp hWitness with
      ⟨hTarget, hBranch⟩
    exact ⟨witnesses 0, witnesses 1, witnesses 2, witnesses 3, hTarget, hBranch⟩
  · rintro ⟨sigma, tau, name, coefficient, hTarget, hBranch⟩
    refine ⟨![sigma, tau, name, coefficient], ?_⟩
    exact (atomicChildDependencyWitness_realizes M source target
      ![sigma, tau, name, coefficient]).mpr ⟨hTarget, hBranch⟩



def atomicChildEntryPairMap : Fin 3 → Fin 1 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 0]

def atomicChildEntryDependencyMap : Fin 2 → Fin 1 ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inr 1]

/-- Entry formula witnessing a Kuratowski-coded edge between an exact dependency and its parent. -/
noncomputable def atomicChildDependencyEntryWitness : Formula (Fin 1 ⊕ Fin 2) :=
  (Papers.DixmierSpectra260926319v2.ForcingSemantics.NameFormula.kuratowskiPair.relabel
    atomicChildEntryPairMap) ⊓
    (atomicChildDependencyFormula.relabel atomicChildEntryDependencyMap)

noncomputable def atomicChildDependencyEntryFormula : Formula (Fin 1) :=
  Formula.iExs (Fin 2) atomicChildDependencyEntryWitness

theorem atomicChildDependencyEntryWitness_realizes (M : MembershipModel)
    (entry : M.Carrier) (witnesses : Fin 2 → M.Carrier) :
    atomicChildDependencyEntryWitness.Realize (Sum.elim ![entry] witnesses) ↔
      IsKuratowskiPair M (witnesses 0) (witnesses 1) entry ∧
        IsAtomicChildDependency M (witnesses 0) (witnesses 1) := by
  have hPairMap :
      Sum.elim ![entry] witnesses ∘ atomicChildEntryPairMap =
        ![witnesses 0, witnesses 1, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  have hDependencyMap :
      Sum.elim ![entry] witnesses ∘ atomicChildEntryDependencyMap =
        ![witnesses 0, witnesses 1] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  simp only [atomicChildDependencyEntryWitness, Formula.realize_inf,
    Formula.realize_relabel, hPairMap, hDependencyMap,
    Papers.DixmierSpectra260926319v2.ForcingSemantics.NameFormula.kuratowskiPair_realizes,
    atomicChildDependencyFormula_realizes]

theorem atomicChildDependencyEntryFormula_realizes (M : MembershipModel)
    (entry : M.Carrier) :
    atomicChildDependencyEntryFormula.Realize ![entry] ↔
      ∃ source target, IsKuratowskiPair M source target entry ∧
        IsAtomicChildDependency M source target := by
  simp only [atomicChildDependencyEntryFormula, Formula.realize_iExs,
    atomicChildDependencyEntryWitness_realizes]
  constructor
  · rintro ⟨witnesses, hWitness⟩
    exact ⟨witnesses 0, witnesses 1, hWitness⟩
  · rintro ⟨source, target, hPair, hDependency⟩
    exact ⟨![source, target], hPair, hDependency⟩

/-- A separation-coded relation agrees exactly with the three child forms in the step formula. -/
def IsAtomicChildDependencyRelationCode (M : MembershipModel)
    (domain relation : M.Carrier) : Prop :=
  ∀ source target, M.mem source domain → M.mem target domain →
    (InternalRelation M relation source target ↔ IsAtomicChildDependency M source target)

/-- Separation codes the exact child dependency relation on the name-pair domain and proves that
every coded edge has both endpoints in that domain. -/
theorem zfcModel_atomicChildDependencyRelationCode (Z : ZFCModel) (domain : Z.1.Carrier) :
    ∃ relation, IsAtomicChildDependencyRelationCode Z.1 domain relation ∧
      IsRelationCodeOn Z.1 domain relation := by
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z domain
  obtain ⟨relation, hRelation⟩ := Z.2.separation
    (φ := NameRankFormula.asBounded
      atomicChildDependencyEntryFormula)
    (params := ![]) square
  have hSeparation : ∀ entry, Z.1.mem entry relation ↔
      Z.1.mem entry square ∧
        atomicChildDependencyEntryFormula.Realize ![entry] := by
    intro entry
    have hsep := hRelation entry
    change Z.1.mem entry relation ↔ Z.1.mem entry square ∧
      (NameRankFormula.asBounded
        atomicChildDependencyEntryFormula).Realize
          (fun e => nomatch e) (Fin.snoc ![] entry) at hsep
    have hindexEntry : Fin.snoc (![] : Fin 0 → Z.1.Carrier) entry = ![entry] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    rw [hindexEntry] at hsep
    have hreal :=
      NameRankFormula.realize_asBounded
        atomicChildDependencyEntryFormula Z.1 ![entry]
    constructor
    · intro hMember
      rcases hsep.mp hMember with ⟨hSquareEntry, hBounded⟩
      exact ⟨hSquareEntry, hreal.mp hBounded⟩
    · rintro ⟨hSquareEntry, hFormula⟩
      exact hsep.mpr ⟨hSquareEntry, hreal.mpr hFormula⟩
  refine ⟨relation, ?_, ?_⟩
  · intro source target hSource hTarget
    constructor
    · rintro ⟨entry, hEntry, hPair⟩
      rcases (hSeparation entry).mp hEntry with ⟨_, hFormula⟩
      rcases (atomicChildDependencyEntryFormula_realizes Z.1 entry).mp hFormula with
        ⟨source', target', hPair', hDependency⟩
      obtain ⟨rfl, rfl⟩ :=
        NameRankFormula.zfcModel_kuratowskiPair_injective Z hPair' hPair
      exact hDependency
    · intro hDependency
      obtain ⟨entry, hPair⟩ :=
        NameRankFormula.zfcModel_kuratowskiPair_exists Z source target
      have hProductEntry := (hSquare entry).2 ⟨source, target, hSource, hTarget, hPair⟩
      have hFormula :=
        (atomicChildDependencyEntryFormula_realizes Z.1 entry).mpr
          ⟨source, target, hPair, hDependency⟩
      exact ⟨entry, (hSeparation entry).mpr ⟨hProductEntry, hFormula⟩, hPair⟩
  · intro entry hEntry
    obtain ⟨hProductEntry, _⟩ := (hSeparation entry).mp hEntry
    obtain ⟨source, target, hSource, hTarget, hPair⟩ := (hSquare entry).mp hProductEntry
    exact ⟨source, target, hSource, hTarget, hPair⟩
end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

end
@[expose] public section
namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing

/-- Every semantic atomic-child dependency is an edge in the broad rank-pair relation. The second
symmetric equality child uses the target-swap invariance of the multiset pair-rank order. -/
theorem zfcModel_atomicChildDependency_subrelation_namePairRank (Z : ZFCModel)
    (J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank)
    (P : InternalPreorder Z.1) (domain rankGraph namePairs rankRelation : Z.1.Carrier)
    (source target : Z.1.Carrier)
    (hClosure : IsForcingNameClosure P domain)
    (hRankGraph : IsInternalNameRankGraph Z.1 domain rankGraph)
    (hRankProvenance : IsJechDefinableRankGraphOn Z J domain rankGraph)
    (hNamePairs : ∀ node, Z.1.mem node namePairs ↔
      ∃ left right, Z.1.mem left domain ∧ Z.1.mem right domain ∧
        IsKuratowskiPair Z.1 left right node)
    (hRankRelation : IsNamePairRankRelationCode Z.1 rankGraph namePairs rankRelation)
    (hTarget : Z.1.mem target namePairs)
    (hDependency : IsAtomicChildDependency Z.1 source target) :
    InternalRelation Z.1 rankRelation source target := by
  obtain ⟨sigma, tau, name, coefficient, hTargetCode, hBranches⟩ := hDependency
  obtain ⟨left, right, hLeft, hRight, hTargetCode'⟩ := (hNamePairs target).mp hTarget
  obtain ⟨hLeftEq, hRightEq⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective Z hTargetCode' hTargetCode
  subst left
  subst right
  rcases hBranches with hLeftEntry | hOther
  · obtain ⟨entry, hEntry, hEntryPair⟩ := hLeftEntry.1
    obtain ⟨sourceNode, targetNode, hSourceCode, hTargetCode', hEdge⟩ :=
      zfcModel_equalityChildNamePairEdge Z J P domain rankGraph namePairs rankRelation
        hClosure hRankGraph hRankProvenance hNamePairs hRankRelation
        sigma tau name coefficient entry hLeft hRight hEntry hEntryPair
    have hSourceEq := NameRankFormula.zfcModel_kuratowskiPair_unique Z
      hSourceCode hLeftEntry.2
    have hTargetEq := NameRankFormula.zfcModel_kuratowskiPair_unique Z
      hTargetCode' hTargetCode
    rw [hSourceEq, hTargetEq] at hEdge
    exact hEdge
  · rcases hOther with hRightEntry | hMembershipEntry
    · obtain ⟨entry, hEntry, hEntryPair⟩ := hRightEntry.1
      obtain ⟨subname, condition, hClosurePair, hSubname, _⟩ :=
        hClosure tau hRight entry hEntry
      have hSubnameEq :=
        (NameRankFormula.zfcModel_kuratowskiPair_injective Z hClosurePair hEntryPair).1
      subst subname
      obtain ⟨nameRank, tauRank, sigmaRank, hNameRank, hTauRank, hSigmaRank, hBelow⟩ :=
        zfcModel_equalityChildPairRankBelow Z J P domain rankGraph hClosure
          hRankGraph hRankProvenance tau sigma name coefficient entry
          hRight hLeft hEntry hEntryPair
      have hBelow' : IsPairRankBelow Z.1 nameRank sigmaRank sigmaRank tauRank :=
        pairRankBelow_swapTarget hBelow
      obtain ⟨sourceNode, targetNode, hSourceCode, hTargetCode', hEdge⟩ :=
        zfcModel_pairRankBelow_implies_namePairEdge Z domain rankGraph namePairs rankRelation
          hNamePairs hRankRelation name sigma sigma tau nameRank sigmaRank sigmaRank tauRank
          hSubname hLeft hLeft hRight hNameRank hSigmaRank hSigmaRank hTauRank hBelow'
      have hSourceEq := NameRankFormula.zfcModel_kuratowskiPair_unique Z
        hSourceCode hRightEntry.2
      have hTargetEq := NameRankFormula.zfcModel_kuratowskiPair_unique Z
        hTargetCode' hTargetCode
      rw [hSourceEq, hTargetEq] at hEdge
      exact hEdge
    · obtain ⟨entry, hEntry, hEntryPair⟩ := hMembershipEntry.1
      obtain ⟨sourceNode, targetNode, hSourceCode, hTargetCode', hEdge⟩ :=
        zfcModel_membershipChildNamePairEdge Z J P domain rankGraph namePairs rankRelation
          hClosure hRankGraph hRankProvenance hNamePairs hRankRelation
          sigma tau name coefficient entry hLeft hRight hEntry hEntryPair
      have hSourceEq := NameRankFormula.zfcModel_kuratowskiPair_unique Z
        hSourceCode hMembershipEntry.2
      have hTargetEq := NameRankFormula.zfcModel_kuratowskiPair_unique Z
        hTargetCode' hTargetCode
      rw [hSourceEq, hTargetEq] at hEdge
      exact hEdge

/-- A model-coded set of exact atomic dependencies is internally well-founded whenever it is a
subrelation of a model-coded internally well-founded rank-pair relation. This is a direct
minimum-transfer argument over the same represented subsets. -/
theorem zfcModel_atomicChildDependency_internallyWellFounded (Z : ZFCModel)
    (J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank)
    (P : InternalPreorder Z.1) (domain rankGraph namePairs nameRelation rankRelation : Z.1.Carrier)
    (hClosure : IsForcingNameClosure P domain)
    (hRankGraph : IsInternalNameRankGraph Z.1 domain rankGraph)
    (hRankProvenance : IsJechDefinableRankGraphOn Z J domain rankGraph)
    (hNamePairs : ∀ node, Z.1.mem node namePairs ↔
      ∃ left right, Z.1.mem left domain ∧ Z.1.mem right domain ∧
        IsKuratowskiPair Z.1 left right node)
    (hDependencyCode : IsAtomicChildDependencyRelationCode Z.1 namePairs nameRelation)
    (hDependencyRelationOn : IsRelationCodeOn Z.1 namePairs nameRelation)
    (hRankRelation : IsNamePairRankRelationCode Z.1 rankGraph namePairs rankRelation)
    (hRankWellFounded : IsInternallyWellFounded Z.1 namePairs rankRelation) :
    IsInternallyWellFounded Z.1 namePairs nameRelation := by
  apply isInternallyWellFounded_of_subrelation hRankWellFounded
  intro source target hEdge
  obtain ⟨entry, hEntry, hPair⟩ := hEdge
  obtain ⟨source', target', hSource, hTarget, hPair'⟩ := hDependencyRelationOn entry hEntry
  obtain ⟨hSourceEq, hTargetEq⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective Z hPair' hPair
  subst source'
  subst target'
  have hDependency := (hDependencyCode source target hSource hTarget).mp
    ⟨entry, hEntry, hPair'⟩
  exact zfcModel_atomicChildDependency_subrelation_namePairRank Z J P domain rankGraph namePairs
    rankRelation source target hClosure hRankGraph hRankProvenance hNamePairs hRankRelation
    hTarget hDependency

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation
end
@[expose] public section
namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.JechRank

/-- Set-stage recursion for the exact child-dependency relation on the common closure of a fixed
pair of internal names. This remains local to the set-sized stage. -/
theorem zfcModel_atomicBooleanStep_exactSetStage_recursion_for_pair
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1) (sigma tau : M.1.Carrier)
    (hSigma : IsInternalName P sigma) (hTau : IsInternalName P tau) :
    ∃ domain rankGraph namePairs childRelation node,
      M.1.mem sigma domain ∧
      M.1.mem tau domain ∧
      IsForcingNameClosure P domain ∧
      IsInternalNameRankGraph M.1 domain rankGraph ∧
      IsJechDefinableRankGraphOn M
        Toolkit.Foundations.SetTheory.JechRank.jech_ch6_lemma6_3_definable_rank
        domain rankGraph ∧
      (∀ pair, M.1.mem pair namePairs ↔
        ∃ left right, M.1.mem left domain ∧ M.1.mem right domain ∧
          IsKuratowskiPair M.1 left right pair) ∧
      IsAtomicChildDependencyRelationCode M.1 namePairs childRelation ∧
      IsRelationCodeOn M.1 namePairs childRelation ∧
      IsInternallyWellFounded M.1 namePairs childRelation ∧
      IsKuratowskiPair M.1 sigma tau node ∧
      M.1.mem node namePairs ∧
      ∃! graph, IsModelRelativeRecursionSolution M namePairs childRelation graph
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
        (atomicBooleanStepOperationFormula A.orderFormula) := by
  let J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank :=
    Toolkit.Foundations.SetTheory.JechRank.jech_ch6_lemma6_3_definable_rank
  obtain ⟨domain, rankGraph, namePairs, hSigmaMember, hTauMember, hClosure,
    hRankGraph, hRankFormula, hNamePairs⟩ :=
    zfcModel_commonNamePairContextWithRankFormula M J P sigma tau hSigma hTau
  obtain ⟨rankPairs, rankRelation, hRankPairs, _, hRankRelation, hRankWellFounded⟩ :=
    zfcModel_rankPairDomain_internallyWellFounded M domain rankGraph domain rankGraph
      hRankGraph hRankGraph
  obtain ⟨rankNameRelation, hRankNameRelation, _⟩ :=
    zfcModel_namePairRankRelationCode_with_relationOn M rankGraph namePairs
  have hRankNameWellFounded := zfcModel_namePairRankRelation_internallyWellFounded
    M domain rankGraph namePairs rankNameRelation rankPairs rankRelation
    hRankGraph hNamePairs hRankNameRelation hRankPairs hRankRelation hRankWellFounded
  obtain ⟨childRelation, hChildRelation, hChildRelationOn⟩ :=
    zfcModel_atomicChildDependencyRelationCode M namePairs
  have hChildWellFounded := zfcModel_atomicChildDependency_internallyWellFounded
    M J P domain rankGraph namePairs childRelation rankNameRelation hClosure hRankGraph
    hRankFormula hNamePairs hChildRelation hChildRelationOn hRankNameRelation
    hRankNameWellFounded
  obtain ⟨node, hNodePair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M sigma tau
  have hNodeMember : M.1.mem node namePairs :=
    (hNamePairs node).2 ⟨sigma, tau, hSigmaMember, hTauMember, hNodePair⟩
  have hOperation := atomicBooleanStepOperationFormula_totalFunctional_for_A
    M A defaultOutputPair
  have hRecursion := jech_ch6_theorem6_11_model_relative
    M namePairs childRelation
    ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
    (atomicBooleanStepOperationFormula A.orderFormula)
    hChildRelationOn hChildWellFounded hOperation
  exact ⟨domain, rankGraph, namePairs, childRelation, node, hSigmaMember, hTauMember,
    hClosure, hRankGraph, hRankFormula, hNamePairs, hChildRelation, hChildRelationOn,
    hChildWellFounded, hNodePair, hNodeMember, hRecursion⟩

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation
end

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeRecursionCoherence
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula

/-- Inclusion of name domains induces inclusion of their Kuratowski-coded square stages. -/
theorem atomicChildDependency_namePairDomain_subset (Z : ZFCModel)
    (smallDomain bigDomain smallPairs bigPairs : Z.1.Carrier)
    (hDomainSubset : ∀ name, Z.1.mem name smallDomain → Z.1.mem name bigDomain)
    (hSmallPairs : ∀ pair, Z.1.mem pair smallPairs ↔
      ∃ left right, Z.1.mem left smallDomain ∧ Z.1.mem right smallDomain ∧
        IsKuratowskiPair Z.1 left right pair)
    (hBigPairs : ∀ pair, Z.1.mem pair bigPairs ↔
      ∃ left right, Z.1.mem left bigDomain ∧ Z.1.mem right bigDomain ∧
        IsKuratowskiPair Z.1 left right pair) :
    ∀ pair, Z.1.mem pair smallPairs → Z.1.mem pair bigPairs := by
  intro pair hPair
  obtain ⟨left, right, hLeft, hRight, hCode⟩ := (hSmallPairs pair).mp hPair
  exact (hBigPairs pair).mpr
    ⟨left, right, hDomainSubset left hLeft, hDomainSubset right hRight, hCode⟩

/-- Exact child relation codes agree on a smaller pair domain when both code the semantic
three-child predicate. -/
theorem atomicChildDependency_relation_agrees (Z : ZFCModel)
    (smallPairs bigPairs smallRelation bigRelation : Z.1.Carrier)
    (hPairSubset : ∀ pair, Z.1.mem pair smallPairs → Z.1.mem pair bigPairs)
    (hSmallCode : IsAtomicChildDependencyRelationCode Z.1 smallPairs smallRelation)
    (hBigCode : IsAtomicChildDependencyRelationCode Z.1 bigPairs bigRelation) :
    ∀ y x, Z.1.mem y smallPairs → Z.1.mem x smallPairs →
      (InternalRelation Z.1 smallRelation y x ↔
        InternalRelation Z.1 bigRelation y x) := by
  intro y x hy hx
  exact (hSmallCode y x hy hx).trans
    (hBigCode y x (hPairSubset y hy) (hPairSubset x hx)).symm

/-- The exact atomic dependency relation is predecessor-closed on a subname stage. Each of its
three cases reads one entry of a name in the target pair; `IsForcingNameClosure` places that
subname back in the smaller domain. -/
theorem atomicChildDependency_predecessor_closed (Z : ZFCModel)
    (P : InternalPreorder Z.1) (smallDomain smallPairs bigPairs bigRelation : Z.1.Carrier)
    (hSmallClosure : IsForcingNameClosure P smallDomain)
    (hSmallPairs : ∀ pair, Z.1.mem pair smallPairs ↔
      ∃ left right, Z.1.mem left smallDomain ∧ Z.1.mem right smallDomain ∧
        IsKuratowskiPair Z.1 left right pair)
    (hBigCode : IsAtomicChildDependencyRelationCode Z.1 bigPairs bigRelation)
    (hPairSubset : ∀ pair, Z.1.mem pair smallPairs → Z.1.mem pair bigPairs) :
    ∀ target source, Z.1.mem target smallPairs → Z.1.mem source bigPairs →
      InternalRelation Z.1 bigRelation source target → Z.1.mem source smallPairs := by
  have hEntryNameSmall : ∀ {parent name coefficient},
      Z.1.mem parent smallDomain → IsNameEntry Z.1 parent name coefficient →
        Z.1.mem name smallDomain := by
    intro parent name coefficient hParent hEntry
    obtain ⟨entry, hEntryMember, hEntryPair⟩ := hEntry
    obtain ⟨subname, condition, hClosurePair, hSubname, _⟩ :=
      hSmallClosure parent hParent entry hEntryMember
    have hNameEq :=
      (NameRankFormula.zfcModel_kuratowskiPair_injective Z hClosurePair hEntryPair).1
    subst subname
    exact hSubname
  intro target source hTargetSmall hSourceBig hRelation
  have hTargetBig := hPairSubset target hTargetSmall
  have hDependency := (hBigCode source target hSourceBig hTargetBig).mp hRelation
  obtain ⟨sigma, tau, hSigmaSmall, hTauSmall, hTargetPair⟩ :=
    (hSmallPairs target).mp hTargetSmall
  obtain ⟨sigma', tau', name, coefficient, hTargetPair', hChildren⟩ := hDependency
  obtain ⟨hSigmaEq, hTauEq⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective Z hTargetPair hTargetPair'
  subst sigma'
  subst tau'
  rcases hChildren with hLeftEntry | hOther
  · have hNameSmall := hEntryNameSmall hSigmaSmall hLeftEntry.1
    exact (hSmallPairs source).mpr
      ⟨name, tau, hNameSmall, hTauSmall, hLeftEntry.2⟩
  · rcases hOther with hRightEntry | hMembershipEntry
    · have hNameSmall := hEntryNameSmall hTauSmall hRightEntry.1
      exact (hSmallPairs source).mpr
        ⟨name, sigma, hNameSmall, hSigmaSmall, hRightEntry.2⟩
    · have hNameSmall := hEntryNameSmall hTauSmall hMembershipEntry.1
      exact (hSmallPairs source).mpr
        ⟨sigma, name, hSigmaSmall, hNameSmall, hMembershipEntry.2⟩

/-- Restrict an exact atomic-step solution from a larger name closure to a nested smaller closure.
The smaller and larger relation codes need only be their Separation codes of the same exact
child predicate; name-domain inclusion and closure supply the restriction hypotheses. Jech
uniqueness on the small set identifies the restriction with its unique stage solution. -/
theorem zfcModel_atomicBooleanStep_nestedNameClosure_coherence
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1)
    (smallDomain bigDomain smallPairs bigPairs smallRelation bigRelation bigGraph : M.1.Carrier)
    (hSmallClosure : IsForcingNameClosure P smallDomain)
    (hSmallPairs : ∀ pair, M.1.mem pair smallPairs ↔
      ∃ left right, M.1.mem left smallDomain ∧ M.1.mem right smallDomain ∧
        IsKuratowskiPair M.1 left right pair)
    (hBigPairs : ∀ pair, M.1.mem pair bigPairs ↔
      ∃ left right, M.1.mem left bigDomain ∧ M.1.mem right bigDomain ∧
        IsKuratowskiPair M.1 left right pair)
    (hDomainSubset : ∀ name, M.1.mem name smallDomain → M.1.mem name bigDomain)
    (hSmallCode : IsAtomicChildDependencyRelationCode M.1 smallPairs smallRelation)
    (hBigCode : IsAtomicChildDependencyRelationCode M.1 bigPairs bigRelation)
    (hSmallRelationOn : IsRelationCodeOn M.1 smallPairs smallRelation)
    (hSmallWellFounded : IsInternallyWellFounded M.1 smallPairs smallRelation)
    (hBigSolution : IsModelRelativeRecursionSolution M bigPairs bigRelation bigGraph
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
      (atomicBooleanStepOperationFormula A.orderFormula)) :
    ∃ restrictedGraph, IsGraphRestriction M.1 bigGraph smallPairs restrictedGraph ∧
      IsModelRelativeRecursionSolution M smallPairs smallRelation restrictedGraph
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
        (atomicBooleanStepOperationFormula A.orderFormula) ∧
      ∀ graph, IsModelRelativeRecursionSolution M smallPairs smallRelation graph
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
        (atomicBooleanStepOperationFormula A.orderFormula) → restrictedGraph = graph := by
  have hPairSubset := atomicChildDependency_namePairDomain_subset M smallDomain bigDomain
    smallPairs bigPairs hDomainSubset hSmallPairs hBigPairs
  have hRelationAgree := atomicChildDependency_relation_agrees M smallPairs bigPairs
    smallRelation bigRelation hPairSubset hSmallCode hBigCode
  have hPredecessorClosed := atomicChildDependency_predecessor_closed M P smallDomain
    smallPairs bigPairs bigRelation hSmallClosure hSmallPairs hBigCode hPairSubset
  have hOperation := atomicBooleanStepOperationFormula_totalFunctional_for_A
    M A defaultOutputPair
  obtain ⟨restrictedGraph, hRestriction, hRestrictedSolution⟩ :=
    zfcModel_restrictRecursionSolution M smallPairs bigPairs smallRelation bigRelation bigGraph
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
      (atomicBooleanStepOperationFormula A.orderFormula) hBigSolution hPairSubset
      hRelationAgree hPredecessorClosed
  obtain ⟨uniqueGraph, hUniqueSolution, hUnique⟩ :=
    jech_ch6_theorem6_11_model_relative M smallPairs smallRelation
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
      (atomicBooleanStepOperationFormula A.orderFormula)
      hSmallRelationOn hSmallWellFounded hOperation
  have hRestrictedEq := hUnique restrictedGraph hRestrictedSolution
  refine ⟨restrictedGraph, hRestriction, hRestrictedSolution, ?_⟩
  intro graph hGraph
  exact hRestrictedEq.trans (hUnique graph hGraph).symm

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

end

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.JechRank

/-- Re-export the Toolkit closure result next to the exact-relation stage construction. -/
theorem zfcModel_binaryUnionOfForcingNameClosures (Z : ZFCModel)
    (P : InternalPreorder Z.1) (leftDomain rightDomain : Z.1.Carrier)
    (hLeftClosure : IsForcingNameClosure P leftDomain)
    (hRightClosure : IsForcingNameClosure P rightDomain) :
    ∃ domain, (∀ name, Z.1.mem name domain ↔
      Z.1.mem name leftDomain ∨ Z.1.mem name rightDomain) ∧
      IsForcingNameClosure P domain :=
  Toolkit.Foundations.SetTheory.ModelInternalRecursion.zfcModel_binaryUnionOfForcingNameClosures
    Z P leftDomain rightDomain hLeftClosure hRightClosure

/-- Apply the exact atomic-step recursion theorem on any supplied closed set of names containing
the input pair. This general form lets independently chosen stages be compared inside their union.
-/
theorem zfcModel_atomicBooleanStep_exactSetStage_recursion_on_closure
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1) (domain sigma tau : M.1.Carrier)
    (hClosure : IsForcingNameClosure P domain)
    (hSigma : M.1.mem sigma domain) (hTau : M.1.mem tau domain) :
    ∃ rankGraph namePairs childRelation node,
      IsInternalNameRankGraph M.1 domain rankGraph ∧
      IsJechDefinableRankGraphOn M
        Toolkit.Foundations.SetTheory.JechRank.jech_ch6_lemma6_3_definable_rank
        domain rankGraph ∧
      (∀ pair, M.1.mem pair namePairs ↔
        ∃ left right, M.1.mem left domain ∧ M.1.mem right domain ∧
          IsKuratowskiPair M.1 left right pair) ∧
      IsAtomicChildDependencyRelationCode M.1 namePairs childRelation ∧
      IsRelationCodeOn M.1 namePairs childRelation ∧
      IsInternallyWellFounded M.1 namePairs childRelation ∧
      IsKuratowskiPair M.1 sigma tau node ∧
      M.1.mem node namePairs ∧
      ∃! graph, IsModelRelativeRecursionSolution M namePairs childRelation graph
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
        (atomicBooleanStepOperationFormula A.orderFormula) := by
  let J : Toolkit.Foundations.SetTheory.JechRank.DefinableRank :=
    Toolkit.Foundations.SetTheory.JechRank.jech_ch6_lemma6_3_definable_rank
  obtain ⟨rankGraph, hRankGraph, hRankFormula⟩ :=
    NameRankFormula.zfcModel_definableRankGraphOn M J domain
  obtain ⟨namePairs, hNamePairs⟩ := zfcModel_kuratowskiProduct M domain
  obtain ⟨rankPairs, rankRelation, hRankPairs, _, hRankRelation, hRankWellFounded⟩ :=
    zfcModel_rankPairDomain_internallyWellFounded M domain rankGraph domain rankGraph
      hRankGraph hRankGraph
  obtain ⟨rankNameRelation, hRankNameRelation, _⟩ :=
    zfcModel_namePairRankRelationCode_with_relationOn M rankGraph namePairs
  have hRankNameWellFounded := zfcModel_namePairRankRelation_internallyWellFounded
    M domain rankGraph namePairs rankNameRelation rankPairs rankRelation
    hRankGraph hNamePairs hRankNameRelation hRankPairs hRankRelation hRankWellFounded
  obtain ⟨childRelation, hChildRelation, hChildRelationOn⟩ :=
    zfcModel_atomicChildDependencyRelationCode M namePairs
  have hChildWellFounded := zfcModel_atomicChildDependency_internallyWellFounded
    M J P domain rankGraph namePairs childRelation rankNameRelation hClosure hRankGraph
    hRankFormula hNamePairs hChildRelation hChildRelationOn hRankNameRelation
    hRankNameWellFounded
  obtain ⟨node, hNodePair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M sigma tau
  have hNodeMember : M.1.mem node namePairs :=
    (hNamePairs node).2 ⟨sigma, tau, hSigma, hTau, hNodePair⟩
  have hOperation := atomicBooleanStepOperationFormula_totalFunctional_for_A
    M A defaultOutputPair
  have hRecursion := jech_ch6_theorem6_11_model_relative
    M namePairs childRelation
    ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
    (atomicBooleanStepOperationFormula A.orderFormula)
    hChildRelationOn hChildWellFounded hOperation
  exact ⟨rankGraph, namePairs, childRelation, node, hRankGraph, hRankFormula, hNamePairs,
    hChildRelation, hChildRelationOn, hChildWellFounded, hNodePair, hNodeMember, hRecursion⟩

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

end

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.JechRank

/-- Recursion values from any two supplied closed name domains agree on their overlap. A ZFC
binary union is again closed, so one exact-dependency solution on the union restricts to the unique
solution on each input stage. This compares set stages without choosing minimal closures. -/
theorem zfcModel_atomicBooleanStep_twoClosedStages_coherent
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1) (smallDomain bigDomain sigma tau : M.1.Carrier)
    (hSmallClosure : IsForcingNameClosure P smallDomain)
    (hBigClosure : IsForcingNameClosure P bigDomain)
    (hSigmaSmall : M.1.mem sigma smallDomain) (hTauSmall : M.1.mem tau smallDomain)
    (hSigmaBig : M.1.mem sigma bigDomain) (hTauBig : M.1.mem tau bigDomain) :
    ∃ unionDomain unionPairs unionRelation unionGraph
      smallPairs smallRelation smallGraph bigPairs bigRelation bigGraph,
      (∀ name, M.1.mem name unionDomain ↔
        M.1.mem name smallDomain ∨ M.1.mem name bigDomain) ∧
      IsForcingNameClosure P unionDomain ∧
      (∀ pair, M.1.mem pair unionPairs ↔
        ∃ left right, M.1.mem left unionDomain ∧ M.1.mem right unionDomain ∧
          IsKuratowskiPair M.1 left right pair) ∧
      IsAtomicChildDependencyRelationCode M.1 unionPairs unionRelation ∧
      IsRelationCodeOn M.1 unionPairs unionRelation ∧
      IsInternallyWellFounded M.1 unionPairs unionRelation ∧
      (∀ pair, M.1.mem pair smallPairs ↔
        ∃ left right, M.1.mem left smallDomain ∧ M.1.mem right smallDomain ∧
          IsKuratowskiPair M.1 left right pair) ∧
      IsAtomicChildDependencyRelationCode M.1 smallPairs smallRelation ∧
      IsRelationCodeOn M.1 smallPairs smallRelation ∧
      IsInternallyWellFounded M.1 smallPairs smallRelation ∧
      (∀ pair, M.1.mem pair bigPairs ↔
        ∃ left right, M.1.mem left bigDomain ∧ M.1.mem right bigDomain ∧
          IsKuratowskiPair M.1 left right pair) ∧
      IsAtomicChildDependencyRelationCode M.1 bigPairs bigRelation ∧
      IsRelationCodeOn M.1 bigPairs bigRelation ∧
      IsInternallyWellFounded M.1 bigPairs bigRelation ∧
      IsModelRelativeRecursionSolution M unionPairs unionRelation unionGraph
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
        (atomicBooleanStepOperationFormula A.orderFormula) ∧
      IsModelRelativeRecursionSolution M smallPairs smallRelation smallGraph
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
        (atomicBooleanStepOperationFormula A.orderFormula) ∧
      IsModelRelativeRecursionSolution M bigPairs bigRelation bigGraph
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
        (atomicBooleanStepOperationFormula A.orderFormula) ∧
      IsGraphRestriction M.1 unionGraph smallPairs smallGraph ∧
      IsGraphRestriction M.1 unionGraph bigPairs bigGraph ∧
      (∀ graph, IsModelRelativeRecursionSolution M smallPairs smallRelation graph
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
        (atomicBooleanStepOperationFormula A.orderFormula) → smallGraph = graph) ∧
      (∀ graph, IsModelRelativeRecursionSolution M bigPairs bigRelation graph
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
        (atomicBooleanStepOperationFormula A.orderFormula) → bigGraph = graph) := by
  obtain ⟨unionDomain, hUnionDomain, hUnionClosure⟩ :=
    zfcModel_binaryUnionOfForcingNameClosures M P smallDomain bigDomain
      hSmallClosure hBigClosure
  obtain ⟨_, unionPairs, unionRelation, _, _, _, hUnionPairDomain,
      hUnionCode, hUnionRelationOn, hUnionWellFounded, _, _, hUnionRecursion⟩ :=
    zfcModel_atomicBooleanStep_exactSetStage_recursion_on_closure M A defaultOutputPair P
      unionDomain sigma tau hUnionClosure
      ((hUnionDomain sigma).2 (Or.inl hSigmaSmall))
      ((hUnionDomain tau).2 (Or.inl hTauSmall))
  obtain ⟨unionGraph, hUnionSolution, _⟩ := hUnionRecursion
  obtain ⟨_, smallPairs, smallRelation, _, _, _, hSmallPairDomain,
      hSmallCode, hSmallRelationOn, hSmallWellFounded, _, _, _⟩ :=
    zfcModel_atomicBooleanStep_exactSetStage_recursion_on_closure M A defaultOutputPair P
      smallDomain sigma tau hSmallClosure hSigmaSmall hTauSmall
  obtain ⟨_, bigPairs, bigRelation, _, _, _, hBigPairDomain,
      hBigCode, hBigRelationOn, hBigWellFounded, _, _, _⟩ :=
    zfcModel_atomicBooleanStep_exactSetStage_recursion_on_closure M A defaultOutputPair P
      bigDomain sigma tau hBigClosure hSigmaBig hTauBig
  have hSmallDomainSubset : ∀ name, M.1.mem name smallDomain → M.1.mem name unionDomain := by
    intro name hName
    exact (hUnionDomain name).2 (Or.inl hName)
  have hBigDomainSubset : ∀ name, M.1.mem name bigDomain → M.1.mem name unionDomain := by
    intro name hName
    exact (hUnionDomain name).2 (Or.inr hName)
  obtain ⟨smallGraph, hSmallRestriction, hSmallSolution, hSmallUnique⟩ :=
    zfcModel_atomicBooleanStep_nestedNameClosure_coherence M A defaultOutputPair P
      smallDomain unionDomain smallPairs unionPairs smallRelation unionRelation unionGraph
      hSmallClosure hSmallPairDomain hUnionPairDomain hSmallDomainSubset hSmallCode hUnionCode
      hSmallRelationOn hSmallWellFounded hUnionSolution
  obtain ⟨bigGraph, hBigRestriction, hBigSolution, hBigUnique⟩ :=
    zfcModel_atomicBooleanStep_nestedNameClosure_coherence M A defaultOutputPair P
      bigDomain unionDomain bigPairs unionPairs bigRelation unionRelation unionGraph
      hBigClosure hBigPairDomain hUnionPairDomain hBigDomainSubset hBigCode hUnionCode
      hBigRelationOn hBigWellFounded
      hUnionSolution
  exact ⟨unionDomain, unionPairs, unionRelation, unionGraph,
    smallPairs, smallRelation, smallGraph, bigPairs, bigRelation, bigGraph,
    hUnionDomain, hUnionClosure, hUnionPairDomain, hUnionCode, hUnionRelationOn,
    hUnionWellFounded, hSmallPairDomain, hSmallCode, hSmallRelationOn,
    hSmallWellFounded, hBigPairDomain, hBigCode, hBigRelationOn, hBigWellFounded,
    hUnionSolution, hSmallSolution, hBigSolution,
    hSmallRestriction, hBigRestriction, hSmallUnique, hBigUnique⟩

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

end

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing

/-- Two graph restrictions of a shared recursion solution agree pointwise on their common
inputs. In particular, the two-stage construction above gives equal atomic-step values wherever
both set stages contain a graph entry for the same node. -/
theorem atomicBooleanStep_graphRestrictions_value_agree
    (M : ZFCModel) {n : ℕ} (unionPairs unionRelation unionGraph smallPairs smallGraph bigPairs bigGraph :
      M.1.Carrier) (params : Fin n → M.1.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3))
    (hUnionSolution : IsModelRelativeRecursionSolution M unionPairs unionRelation unionGraph
      params operation)
    (hSmallRestriction : IsGraphRestriction M.1 unionGraph smallPairs smallGraph)
    (hBigRestriction : IsGraphRestriction M.1 unionGraph bigPairs bigGraph)
    (node valueSmall valueBig smallEntry bigEntry : M.1.Carrier)
    (hSmallEntry : M.1.mem smallEntry smallGraph) (hBigEntry : M.1.mem bigEntry bigGraph)
    (hSmallPair : IsKuratowskiPair M.1 node valueSmall smallEntry)
    (hBigPair : IsKuratowskiPair M.1 node valueBig bigEntry) :
    valueSmall = valueBig := by
  have hSmallUnionEntry : M.1.mem smallEntry unionGraph :=
    ((hSmallRestriction smallEntry).mp hSmallEntry).1
  have hBigUnionEntry : M.1.mem bigEntry unionGraph :=
    ((hBigRestriction bigEntry).mp hBigEntry).1
  exact hUnionSolution.1.2.2 node valueSmall valueBig smallEntry bigEntry
    hSmallUnionEntry hBigUnionEntry hSmallPair hBigPair

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

end
