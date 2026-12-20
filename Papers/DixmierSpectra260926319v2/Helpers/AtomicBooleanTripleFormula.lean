module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleInduction
import Mathlib.Tactic.FinCases

/-!
# First-order tests for the atomic laws

The finite formulas read encoded Boolean values from a supplied stage graph.
Meets and comparisons are read using the algebra's internal operation graphs.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleFormula

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleStep
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleInduction
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleMinimum
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula

universe v

private abbrev F (α : Type*) := NameRankFormula.Formula α

private theorem comp_vecCons {α β : Type*} {n : ℕ} (f : α → β)
    (head : α) (tail : Fin n → α) :
    f ∘ Matrix.vecCons head tail = Matrix.vecCons (f head) (f ∘ tail) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem comp_vecNil {α β : Type*} (f : α → β) :
    f ∘ (![] : Fin 0 → α) = ![] := by
  funext i
  exact Fin.elim0 i

/-- Free variables are the Boolean carrier, graph, the two names and the two output codes. -/
private noncomputable def readFormula : F (Fin 6) :=
  Formula.iExs (Fin 1)
    (NameFormula.kuratowskiPair.relabel ![Sum.inl 2, Sum.inl 3, Sum.inr 0] ⊓
      atomicValueGraphFormula.relabel ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 4, Sum.inl 5])

private theorem readFormula_realizes (M : MembershipModel)
    (carrier graph x y e m : M.Carrier) :
    readFormula.Realize ![carrier, graph, x, y, e, m] ↔
      ∃ node, IsKuratowskiPair M x y node ∧ IsAtomicValueGraphEntry M carrier graph node e m := by
  have h (w : Fin 1 → M.Carrier) :
      (NameFormula.kuratowskiPair.relabel ![Sum.inl 2, Sum.inl 3, Sum.inr 0] ⊓
        atomicValueGraphFormula.relabel
          ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 4, Sum.inl 5] :
          F (Fin 6 ⊕ Fin 1)).Realize (Sum.elim ![carrier, graph, x, y, e, m] w) ↔
      IsKuratowskiPair M x y (w 0) ∧ IsAtomicValueGraphEntry M carrier graph (w 0) e m := by
    simp only [Formula.realize_inf, Formula.realize_relabel, comp_vecCons, comp_vecNil,
      Sum.elim_inl, Sum.elim_inr]
    exact and_congr (NameFormula.kuratowskiPair_realizes M x y (w 0))
      (atomicValueGraphFormula_realizes M carrier graph (w 0) e m)
  rw [readFormula, Formula.realize_iExs]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, (h w).mp hw⟩, fun ⟨node, hn⟩ ↦ ⟨![node], (h ![node]).mpr hn⟩⟩

private noncomputable def orderAsFormula (φ : MembershipLanguage.BoundedFormula Empty 2) :
    F (Fin 2) :=
  φ.toFormula.relabel (Sum.elim (fun e ↦ nomatch e) id)

private theorem orderAsFormula_realizes (M : MembershipModel)
    (φ : MembershipLanguage.BoundedFormula Empty 2) (x y : M.Carrier) :
    (orderAsFormula φ).Realize ![x, y] ↔ φ.Realize (fun e ↦ nomatch e) ![x, y] := by
  rw [orderAsFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have h : (![x, y] ∘ Sum.elim (fun e : Empty ↦ nomatch e) id) ∘ Sum.inl =
      (fun e : Empty ↦ nomatch e) := by
    funext e
    exact e.elim
  rw [h]
  rfl

/-- The meet of the next two codes is at most the final code. The first free
variable is the coded meet graph. -/
private noncomputable def meetLeFormula (φ : MembershipLanguage.BoundedFormula Empty 2) :
    F (Fin 4) :=
  Formula.iExs (Fin 1)
    (binaryGraphFormula.relabel ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0] ⊓
      (orderAsFormula φ).relabel ![Sum.inr 0, Sum.inl 3])

private theorem meetLeFormula_realizes (M : MembershipModel)
    (φ : MembershipLanguage.BoundedFormula Empty 2) (infGraph x y z : M.Carrier) :
    (meetLeFormula φ).Realize ![infGraph, x, y, z] ↔
      ∃ meet, IsBinaryGraphEntry M infGraph x y meet ∧
        φ.Realize (fun e ↦ nomatch e) ![meet, z] := by
  have h (w : Fin 1 → M.Carrier) :
      (binaryGraphFormula.relabel ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0] ⊓
        (orderAsFormula φ).relabel ![Sum.inr 0, Sum.inl 3] :
          F (Fin 4 ⊕ Fin 1)).Realize (Sum.elim ![infGraph, x, y, z] w) ↔
      IsBinaryGraphEntry M infGraph x y (w 0) ∧ φ.Realize (fun e ↦ nomatch e) ![w 0, z] := by
    simp only [Formula.realize_inf, Formula.realize_relabel, comp_vecCons, comp_vecNil,
      Sum.elim_inl, Sum.elim_inr]
    exact and_congr (binaryGraphFormula_realizes M infGraph x y (w 0))
      (orderAsFormula_realizes M φ (w 0) z)
  rw [meetLeFormula, Formula.realize_iExs]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, (h w).mp hw⟩, fun ⟨node, hn⟩ ↦ ⟨![node], (h ![node]).mpr hn⟩⟩

private theorem codedMeetEntry_iff (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (x y : B) (c : M.1.Carrier) :
    IsBinaryGraphEntry M.1 A.infGraph (A.encode x) (A.encode y) c ↔
      c = A.encode (x ⊓ y) := by
  constructor
  · rintro ⟨p, entry, hEntry, hIn, hOut⟩
    obtain ⟨x', y', p', hIn', hOut'⟩ := (A.infGraph_correct entry).mp hEntry
    obtain ⟨hp, hc⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hOut hOut'
    subst p'
    obtain ⟨hx, hy⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hIn hIn'
    simpa only [(A.encode_injective hx).symm, (A.encode_injective hy).symm] using hc
  · rintro rfl
    obtain ⟨p, hIn⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M (A.encode x) (A.encode y)
    obtain ⟨entry, hOut⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M p (A.encode (x ⊓ y))
    exact ⟨p, entry, (A.infGraph_correct entry).mpr ⟨x, y, p, hIn, hOut⟩, hIn, hOut⟩

private theorem meetLeFormula_on_values (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (x y z : B) :
    (meetLeFormula A.orderFormula).Realize ![A.infGraph, A.encode x, A.encode y, A.encode z] ↔
      x ⊓ y ≤ z := by
  rw [meetLeFormula_realizes]
  constructor
  · rintro ⟨code, hCode, hOrder⟩
    rw [(codedMeetEntry_iff M A x y code).mp hCode] at hOrder
    obtain ⟨b, c, hb, hc, hbc⟩ := (A.orderFormula_correct _ _).mp hOrder
    simpa only [A.encode_injective hb, A.encode_injective hc] using hbc
  · intro hLe
    refine ⟨A.encode (x ⊓ y), (codedMeetEntry_iff M A x y _).mpr rfl, ?_⟩
    exact (A.orderFormula_correct _ _).mpr ⟨x ⊓ y, z, rfl, rfl, hLe⟩


/-- Test the three ordered laws. The free slots are the Boolean carrier, the stage graph,
the meet graph, and the names x, y, z. The eight quantified slots are the two outputs
at each of (x,y), (y,z), (x,z), and (z,y), in that order. -/
private noncomputable def orderedLawsBody (φ : MembershipLanguage.BoundedFormula Empty 2) :
    F (Fin 6 ⊕ Fin 8) :=
  (readFormula.relabel ![Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inr 0, Sum.inr 1] ⊓
    (readFormula.relabel ![Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inr 2, Sum.inr 3] ⊓
      (readFormula.relabel ![Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 5, Sum.inr 4, Sum.inr 5] ⊓
        readFormula.relabel
          ![Sum.inl 0, Sum.inl 1, Sum.inl 5, Sum.inl 4, Sum.inr 6, Sum.inr 7]))).imp
    ((meetLeFormula φ).relabel ![Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 4] ⊓
      ((meetLeFormula φ).relabel ![Sum.inl 2, Sum.inr 1, Sum.inr 4, Sum.inr 7] ⊓
        (meetLeFormula φ).relabel ![Sum.inl 2, Sum.inr 1, Sum.inr 2, Sum.inr 5]))

private noncomputable def orderedLawsFormula (φ : MembershipLanguage.BoundedFormula Empty 2) :
    F (Fin 6) :=
  Formula.iAlls (Fin 8) (orderedLawsBody φ)

variable (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
variable (P : InternalPreorder M.1)

local notation "Names" => Subtype (IsInternalName P)
local notation "value" => atomicBooleanValuationOfNames M A defaultOutputPair P

/-- The graph reads for pairs in a fixed closed name domain are the selected atomic values. -/
def AtomicStageReads (domain graph : M.1.Carrier) : Prop :=
  ∀ (s t : Names), M.1.mem s.1 domain → M.1.mem t.1 domain → ∀ e m,
    (∃ node, IsKuratowskiPair M.1 s.1 t.1 node ∧
      IsAtomicValueGraphEntry M.1 A.carrierCode graph node e m) ↔
      e = A.encode (value s t).1 ∧ m = A.encode (value s t).2

private theorem orderedLawsFormula_on_values (domain graph : M.1.Carrier)
    (hReads : AtomicStageReads M A defaultOutputPair P domain graph)
    (x y z : Names) (hx : M.1.mem x.1 domain) (hy : M.1.mem y.1 domain)
    (hz : M.1.mem z.1 domain) :
    (orderedLawsFormula A.orderFormula).Realize ![A.carrierCode, graph, A.infGraph, x.1, y.1, z.1] ↔
      AtomicLaws M A defaultOutputPair P x y z := by
  have hRead (s t : Names) (hs : M.1.mem s.1 domain) (ht : M.1.mem t.1 domain) (e m) :
      readFormula.Realize ![A.carrierCode, graph, s.1, t.1, e, m] ↔
        e = A.encode (value s t).1 ∧ m = A.encode (value s t).2 :=
    (readFormula_realizes M.1 A.carrierCode graph s.1 t.1 e m).trans (hReads s t hs ht e m)
  have hBody (w : Fin 8 → M.1.Carrier) :
      (orderedLawsBody A.orderFormula).Realize
        (Sum.elim ![A.carrierCode, graph, A.infGraph, x.1, y.1, z.1] w) ↔
      (((w 0 = A.encode (value x y).1 ∧ w 1 = A.encode (value x y).2) ∧
        ((w 2 = A.encode (value y z).1 ∧ w 3 = A.encode (value y z).2) ∧
          ((w 4 = A.encode (value x z).1 ∧ w 5 = A.encode (value x z).2) ∧
            (w 6 = A.encode (value z y).1 ∧ w 7 = A.encode (value z y).2)))) →
        (meetLeFormula A.orderFormula).Realize ![A.infGraph, w 0, w 2, w 4] ∧
          (meetLeFormula A.orderFormula).Realize ![A.infGraph, w 1, w 4, w 7] ∧
          (meetLeFormula A.orderFormula).Realize ![A.infGraph, w 1, w 2, w 5]) := by
    simp only [orderedLawsBody, Formula.realize_imp, Formula.realize_inf,
      Formula.realize_relabel, comp_vecCons, comp_vecNil, Sum.elim_inl, Sum.elim_inr]
    exact imp_congr
      (and_congr (hRead x y hx hy _ _) (and_congr (hRead y z hy hz _ _)
        (and_congr (hRead x z hx hz _ _) (hRead z y hz hy _ _)))) Iff.rfl
  rw [orderedLawsFormula, Formula.realize_iAlls]
  constructor
  · intro h
    let w : Fin 8 → M.1.Carrier :=
      ![A.encode (value x y).1, A.encode (value x y).2,
        A.encode (value y z).1, A.encode (value y z).2,
        A.encode (value x z).1, A.encode (value x z).2,
        A.encode (value z y).1, A.encode (value z y).2]
    obtain ⟨hT, hM, hC⟩ := (hBody w).mp (h w)
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact ⟨(meetLeFormula_on_values M A _ _ _).mp hT,
      (meetLeFormula_on_values M A _ _ _).mp hM, (meetLeFormula_on_values M A _ _ _).mp hC⟩
  · intro h w
    apply (hBody w).mpr
    rintro ⟨⟨h0, h1⟩, ⟨h2, _⟩, ⟨h4, h5⟩, ⟨_, h7⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, h2, h4]
      exact (meetLeFormula_on_values M A _ _ _).mpr h.transitivity
    · rw [h1, h4, h7]
      exact (meetLeFormula_on_values M A _ _ _).mpr h.memberCongr
    · rw [h1, h2, h5]
      exact (meetLeFormula_on_values M A _ _ _).mpr h.containerCongr

private noncomputable def allLawsFormula (φ : MembershipLanguage.BoundedFormula Empty 2) :
    F (Fin 6) :=
  let f := orderedLawsFormula φ
  f ⊓ (f.relabel ![0, 1, 2, 3, 5, 4] ⊓
    (f.relabel ![0, 1, 2, 4, 3, 5] ⊓ (f.relabel ![0, 1, 2, 4, 5, 3] ⊓
      (f.relabel ![0, 1, 2, 5, 3, 4] ⊓ f.relabel ![0, 1, 2, 5, 4, 3]))))

private theorem allLawsFormula_on_values (domain graph : M.1.Carrier)
    (hReads : AtomicStageReads M A defaultOutputPair P domain graph)
    (x y z : Names) (hx : M.1.mem x.1 domain) (hy : M.1.mem y.1 domain)
    (hz : M.1.mem z.1 domain) :
    (allLawsFormula A.orderFormula).Realize ![A.carrierCode, graph, A.infGraph, x.1, y.1, z.1] ↔
      AtomicLawsAtReorderings M A defaultOutputPair P x y z := by
  simp only [allLawsFormula, Formula.realize_inf, Formula.realize_relabel,
    comp_vecCons, comp_vecNil]
  let law := orderedLawsFormula_on_values M A defaultOutputPair P domain graph hReads
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨(law x y z hx hy hz).mp h1, (law x z y hx hz hy).mp h2,
      (law y x z hy hx hz).mp h3, (law y z x hy hz hx).mp h4,
      (law z x y hz hx hy).mp h5, (law z y x hz hy hx).mp h6⟩
  · intro h
    exact ⟨(law x y z hx hy hz).mpr h.abc, (law x z y hx hz hy).mpr h.acb,
      (law y x z hy hx hz).mpr h.bac, (law y z x hy hz hx).mpr h.bca,
      (law z x y hz hx hy).mpr h.cab, (law z y x hz hy hx).mpr h.cba⟩


/-- Read the three name coordinates of a triple and test failure of any ordered law.
Free slots are the Boolean carrier, stage graph, meet graph, and triple. -/
private noncomputable def badTripleBody (φ : MembershipLanguage.BoundedFormula Empty 2) :
    F (Fin 4 ⊕ Fin 4) :=
  NameFormula.kuratowskiPair.relabel ![Sum.inr 1, Sum.inr 2, Sum.inr 3] ⊓
    (NameFormula.kuratowskiPair.relabel ![Sum.inr 0, Sum.inr 3, Sum.inl 3] ⊓
      ((allLawsFormula φ).relabel
        ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2]).not)

private noncomputable def badTripleFormula (φ : MembershipLanguage.BoundedFormula Empty 2) :
    F (Fin 4) :=
  Formula.iExs (Fin 4) (badTripleBody φ)

private theorem badTripleFormula_realizes (S : MembershipModel)
    (φ : MembershipLanguage.BoundedFormula Empty 2) (carrier graph infGraph triple : S.Carrier) :
    (badTripleFormula φ).Realize ![carrier, graph, infGraph, triple] ↔
      ∃ x y z, IsNameTripleCode S x y z triple ∧
        ¬ (allLawsFormula φ).Realize ![carrier, graph, infGraph, x, y, z] := by
  have h (w : Fin 4 → S.Carrier) :
      (badTripleBody φ).Realize (Sum.elim ![carrier, graph, infGraph, triple] w) ↔
        IsKuratowskiPair S (w 1) (w 2) (w 3) ∧
          IsKuratowskiPair S (w 0) (w 3) triple ∧
          ¬ (allLawsFormula φ).Realize ![carrier, graph, infGraph, w 0, w 1, w 2] := by
    simp only [badTripleBody, Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
      comp_vecCons, comp_vecNil, Sum.elim_inl, Sum.elim_inr]
    exact and_congr (NameFormula.kuratowskiPair_realizes S (w 1) (w 2) (w 3))
      (and_congr (NameFormula.kuratowskiPair_realizes S (w 0) (w 3) triple) Iff.rfl)
  rw [badTripleFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hInner, hOuter, hBad⟩ := (h w).mp hw
    exact ⟨w 0, w 1, w 2, ⟨w 3, hInner, hOuter⟩, hBad⟩
  · rintro ⟨x, y, z, ⟨tail, hInner, hOuter⟩, hBad⟩
    exact ⟨![x, y, z, tail], (h ![x, y, z, tail]).mpr ⟨hInner, hOuter, hBad⟩⟩

/-- Separation inside the closed stage constructs exactly the counterexamples to the
three atomic laws across all orderings. -/
theorem zfcModel_separateAtomicCounterexamples (domain graph : M.1.Carrier)
    (hReads : AtomicStageReads M A defaultOutputPair P domain graph) :
    ∃ bad, IsAtomicCounterexampleCode M A defaultOutputPair P domain bad := by
  obtain ⟨pairs, hPairs⟩ := zfcModel_kuratowskiProduct M domain
  obtain ⟨triples, hTriples⟩ := zfcModel_kuratowskiCrossProduct M domain pairs
  have hTriple (t : M.1.Carrier) : M.1.mem t triples ↔ ∃ x y z,
      M.1.mem x domain ∧ M.1.mem y domain ∧ M.1.mem z domain ∧
        IsNameTripleCode M.1 x y z t := by
    constructor
    · intro ht
      obtain ⟨x, tail, hx, hTail, hOuter⟩ := (hTriples t).mp ht
      obtain ⟨y, z, hy, hz, hInner⟩ := (hPairs tail).mp hTail
      exact ⟨x, y, z, hx, hy, hz, tail, hInner, hOuter⟩
    · rintro ⟨x, y, z, hx, hy, hz, tail, hInner, hOuter⟩
      exact (hTriples t).mpr ⟨x, tail, hx, (hPairs tail).mpr ⟨y, z, hy, hz, hInner⟩, hOuter⟩
  obtain ⟨bad, hBad⟩ := M.2.separation
    (φ := NameRankFormula.asBounded (badTripleFormula A.orderFormula))
    (params := ![A.carrierCode, graph, A.infGraph]) triples
  have hBad' (t : M.1.Carrier) : M.1.mem t bad ↔ M.1.mem t triples ∧
      ∃ x y z, IsNameTripleCode M.1 x y z t ∧
        ¬ (allLawsFormula A.orderFormula).Realize ![A.carrierCode, graph, A.infGraph, x, y, z] := by
    have hIndex : Fin.snoc ![A.carrierCode, graph, A.infGraph] t =
        ![A.carrierCode, graph, A.infGraph, t] := by
      funext i
      fin_cases i <;> rfl
    exact (hBad t).trans (and_congr Iff.rfl
      ((NameRankFormula.realize_asBounded (badTripleFormula A.orderFormula) M.1
        (Fin.snoc ![A.carrierCode, graph, A.infGraph] t)).trans
        (hIndex.symm ▸ badTripleFormula_realizes M.1 A.orderFormula A.carrierCode graph
          A.infGraph t)))
  refine ⟨bad, ⟨fun t ht ↦ (hTriple t).mp ((hBad' t).mp ht).1, ?_⟩⟩
  intro x y z t hx hy hz ht
  have hReal := allLawsFormula_on_values M A defaultOutputPair P domain graph hReads
    x y z hx hy hz
  constructor
  · intro hMem hLaws
    obtain ⟨_, x', y', z', ht', hFail⟩ := (hBad' t).mp hMem
    obtain ⟨hX, hY, hZ⟩ := zfcModel_nameTripleCode_coordinates M ht' ht
    rw [hX, hY, hZ] at hFail
    exact hFail (hReal.mpr hLaws)
  · intro hFail
    exact (hBad' t).mpr ⟨(hTriple t).mpr ⟨x.1, y.1, z.1, hx, hy, hz, ht⟩,
      x.1, y.1, z.1, ht, fun h ↦ hFail (hReal.mp h)⟩

/-- All three Boolean equality and membership inequalities hold for the selected values of
any three internal names. The proof uses one closed stage containing all three names. -/
theorem atomicBooleanValuationOfNames_atomicLaws (x y z : Names) :
    AtomicLaws M A defaultOutputPair P x y z := by
  obtain ⟨left, hLeftX, hLeftY, hLeft⟩ :=
    zfcModel_unionNameClosures M P x.1 y.1 x.2 y.2
  obtain ⟨right, hRightZ, hRight⟩ := z.2
  obtain ⟨domain, hDomain, hClosure⟩ :=
    Toolkit.Foundations.SetTheory.ModelInternalRecursion.zfcModel_binaryUnionOfForcingNameClosures
      M P left right hLeft hRight
  have hx := (hDomain x.1).mpr (Or.inl hLeftX)
  have hy := (hDomain y.1).mpr (Or.inl hLeftY)
  have hz := (hDomain z.1).mpr (Or.inr hRightZ)
  obtain ⟨rankGraph, pairs, relation, _, hRank, hJech, hPairs, hRelation,
    hOn, hWF, _, _, graph, hSolution, _⟩ :=
    zfcModel_atomicBooleanStep_exactSetStage_recursion_on_closure
      M A defaultOutputPair P domain x.1 y.1 hClosure hx hy
  have hReads : AtomicStageReads M A defaultOutputPair P domain graph :=
    atomicStageGraph_read_iff M A defaultOutputPair P domain pairs relation graph
      hClosure hPairs hRelation hOn hWF hSolution
  obtain ⟨bad, hBad⟩ := zfcModel_separateAtomicCounterexamples M A defaultOutputPair P
    domain graph hReads
  exact (atomicLawsAtReorderings_of_codedCounterexamples M A defaultOutputPair P
    _ domain rankGraph bad hClosure hRank hJech hBad x y z hx hy hz).abc

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleFormula

end
