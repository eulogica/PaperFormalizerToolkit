module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
import Mathlib.Tactic.FinCases

/-!
# Minima of coded triples of forcing names

Project a coded set of triples onto the first coordinate. Choose a subname-minimal
element, pass to its fiber, and repeat for the two remaining coordinates. Every
projection and fiber used to find a minimum is a set of the model.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleMinimum

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Toolkit.Foundations.SetTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula
open Toolkit.Foundations.SetTheory.JechRank

private abbrev F (α : Type*) := NameRankFormula.Formula α

/-- Encode an ordered triple by the Kuratowski pair of its first coordinate and
the Kuratowski pair of its remaining two coordinates. -/
def IsNameTripleCode (M : MembershipModel) (x y z triple : M.Carrier) : Prop :=
  ∃ tail, IsKuratowskiPair M y z tail ∧ IsKuratowskiPair M x tail triple

theorem zfcModel_nameTripleCode_exists (M : ZFCModel) (x y z : M.1.Carrier) :
    ∃ triple, IsNameTripleCode M.1 x y z triple := by
  obtain ⟨tail, hTail⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M y z
  obtain ⟨triple, hTriple⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M x tail
  exact ⟨triple, tail, hTail, hTriple⟩

theorem zfcModel_nameTripleCode_coordinates (M : ZFCModel)
    {x y z x' y' z' triple : M.1.Carrier}
    (h : IsNameTripleCode M.1 x y z triple) (h' : IsNameTripleCode M.1 x' y' z' triple) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨tail, hTail, hTriple⟩ := h
  obtain ⟨tail', hTail', hTriple'⟩ := h'
  obtain ⟨hX, hRest⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hTriple hTriple'
  subst tail'
  exact ⟨hX, NameRankFormula.zfcModel_kuratowskiPair_injective M hTail hTail'⟩

private theorem separateFormula {n : ℕ} (M : ZFCModel)
    (φ : F (Fin (n + 1))) (params : Fin n → M.1.Carrier) (domain : M.1.Carrier) :
    ∃ D, ∀ x, M.1.mem x D ↔ M.1.mem x domain ∧ φ.Realize (Fin.snoc params x) := by
  obtain ⟨D, hD⟩ := M.2.separation (φ := NameRankFormula.asBounded φ) (params := params) domain
  refine ⟨D, fun x ↦ (hD x).trans ?_⟩
  exact and_congr Iff.rfl (NameRankFormula.realize_asBounded φ M.1 (Fin.snoc params x))

/-- Free variables are the pair set and the first coordinate. -/
private noncomputable def firstImageFormula : F (Fin 2) :=
  Formula.iExs (Fin 2)
    (ModelInternalRecursion.mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
      NameFormula.kuratowskiPair.relabel ![Sum.inl 1, Sum.inr 1, Sum.inr 0])

private theorem firstImageFormula_realizes (M : MembershipModel) (D a : M.Carrier) :
    firstImageFormula.Realize ![D, a] ↔
      ∃ p b, M.mem p D ∧ IsKuratowskiPair M a b p := by
  have h (w : Fin 2 → M.Carrier) :
      (ModelInternalRecursion.mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
        NameFormula.kuratowskiPair.relabel ![Sum.inl 1, Sum.inr 1, Sum.inr 0] :
          F (Fin 2 ⊕ Fin 2)).Realize (Sum.elim ![D, a] w) ↔
        M.mem (w 0) D ∧ IsKuratowskiPair M a (w 1) (w 0) := by
    have hm : Sum.elim ![D, a] w ∘ ![Sum.inl 1, Sum.inr 1, Sum.inr 0] =
        ![a, w 1, w 0] := by
      funext i
      fin_cases i <;> rfl
    simp only [ModelInternalRecursion.mem, Formula.realize_inf, Formula.realize_rel₂,
      Term.realize_var, MembershipModel.relMap_membership, Formula.realize_relabel, hm,
      NameFormula.kuratowskiPair_realizes]
    rfl
  rw [firstImageFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w 0, w 1, (h w).mp hw⟩
  · rintro ⟨p, b, hp⟩
    exact ⟨![p, b], (h ![p, b]).mpr hp⟩

/-- Free variables are the pair set, the fixed first coordinate, and the second coordinate. -/
private noncomputable def rightFiberFormula : F (Fin 3) :=
  Formula.iExs (Fin 1)
    (ModelInternalRecursion.mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
      NameFormula.kuratowskiPair.relabel ![Sum.inl 1, Sum.inl 2, Sum.inr 0])

private theorem rightFiberFormula_realizes (M : MembershipModel) (D a b : M.Carrier) :
    rightFiberFormula.Realize ![D, a, b] ↔
      ∃ p, M.mem p D ∧ IsKuratowskiPair M a b p := by
  have h (w : Fin 1 → M.Carrier) :
      (ModelInternalRecursion.mem (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
        NameFormula.kuratowskiPair.relabel ![Sum.inl 1, Sum.inl 2, Sum.inr 0] :
          F (Fin 3 ⊕ Fin 1)).Realize (Sum.elim ![D, a, b] w) ↔
        M.mem (w 0) D ∧ IsKuratowskiPair M a b (w 0) := by
    have hm : Sum.elim ![D, a, b] w ∘ ![Sum.inl 1, Sum.inl 2, Sum.inr 0] =
        ![a, b, w 0] := by
      funext i
      fin_cases i <;> rfl
    simp only [ModelInternalRecursion.mem, Formula.realize_inf, Formula.realize_rel₂,
      Term.realize_var, MembershipModel.relMap_membership, Formula.realize_relabel, hm,
      NameFormula.kuratowskiPair_realizes]
    rfl
  rw [rightFiberFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w 0, (h w).mp hw⟩
  · rintro ⟨p, hp⟩
    exact ⟨![p], (h ![p]).mpr hp⟩

private theorem zfcModel_pairFirstImage (M : ZFCModel) (D : M.1.Carrier)
    (hD : ∀ p, M.1.mem p D → ∃ a b, IsKuratowskiPair M.1 a b p) :
    ∃ first, ∀ a, M.1.mem a first ↔ ∃ p b, M.1.mem p D ∧ IsKuratowskiPair M.1 a b p := by
  obtain ⟨coords, hCoords⟩ := zfcModel_doubleUnion_pairCoordinates M D hD
  obtain ⟨first, hFirst⟩ := separateFormula M firstImageFormula ![D] coords
  refine ⟨first, fun a ↦ ?_⟩
  have hIndex : Fin.snoc ![D] a = ![D, a] := by
    funext i
    fin_cases i <;> rfl
  rw [hFirst a, hIndex, firstImageFormula_realizes]
  exact ⟨And.right, fun ⟨p, b, hp, hPair⟩ ↦
    ⟨(hCoords a).mpr ⟨p, a, b, hp, hPair, Or.inl rfl⟩, p, b, hp, hPair⟩⟩

private theorem zfcModel_pairRightFiber (M : ZFCModel) (D a : M.1.Carrier)
    (hD : ∀ p, M.1.mem p D → ∃ x y, IsKuratowskiPair M.1 x y p) :
    ∃ fiber, ∀ b, M.1.mem b fiber ↔ ∃ p, M.1.mem p D ∧ IsKuratowskiPair M.1 a b p := by
  obtain ⟨coords, hCoords⟩ := zfcModel_doubleUnion_pairCoordinates M D hD
  obtain ⟨fiber, hFiber⟩ := separateFormula M rightFiberFormula ![D, a] coords
  refine ⟨fiber, fun b ↦ ?_⟩
  have hIndex : Fin.snoc ![D, a] b = ![D, a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [hFiber b, hIndex, rightFiberFormula_realizes]
  exact ⟨And.right, fun ⟨p, hp, hPair⟩ ↦
    ⟨(hCoords b).mpr ⟨p, a, b, hp, hPair, Or.inr rfl⟩, p, hp, hPair⟩⟩

/-- Every nonempty coded subset of a closed stage has a subname-minimal member. -/
theorem zfcModel_subnameMinimum (M : ZFCModel)
    (J : DefinableRank) (P : InternalPreorder M.1) (domain rankGraph D : M.1.Carrier)
    (hClosure : IsForcingNameClosure P domain)
    (hRank : IsInternalNameRankGraph M.1 domain rankGraph)
    (hJech : IsJechDefinableRankGraphOn M J domain rankGraph)
    (hSubset : ∀ x, M.1.mem x D → M.1.mem x domain)
    (hNonempty : ∃ x, M.1.mem x D) :
    ∃ x, M.1.mem x D ∧ ∀ sub coeff, M.1.mem sub D → ¬ IsNameEntry M.1 x sub coeff := by
  have hUnique x (hx : M.1.mem x D) :
      ∃! r, NameRankFormula.hasRank.Realize ![rankGraph, x, r] := by
    obtain ⟨r, hr, hUnique⟩ := hRank.2 x (hSubset x hx)
    exact ⟨r, (NameRankFormula.hasRank_realizes M.1 rankGraph x r).mpr hr,
      fun r' hr' ↦ hUnique r' ((NameRankFormula.hasRank_realizes M.1 rankGraph x r').mp hr')⟩
  obtain ⟨ranks, hRanks⟩ := zfcModel_replacementImageWithParameter M
    NameRankFormula.hasRank rankGraph D hUnique
  have hRanksNonempty : ∃ r, M.1.mem r ranks := by
    obtain ⟨x, hx⟩ := hNonempty
    obtain ⟨r, hr, _⟩ := hUnique x hx
    exact ⟨r, (hRanks r).mpr ⟨x, hx, hr⟩⟩
  obtain ⟨r, hr, hMinimal⟩ := M.2.foundation ranks hRanksNonempty
  obtain ⟨x, hx, hXR⟩ := (hRanks r).mp hr
  refine ⟨x, hx, ?_⟩
  rintro sub coeff hSub ⟨entry, hEntry, hPair⟩
  obtain ⟨rs, rx, hRs, hRx, hLt⟩ :=
    zfcModel_internalNameEntry_rankStrictlyLowers M J P domain rankGraph
      hClosure hRank hJech x sub coeff entry (hSubset x hx) hEntry hPair
  have hRx' : rx = r :=
    ExistsUnique.unique (hUnique x hx)
      ((NameRankFormula.hasRank_realizes M.1 rankGraph x rx).mpr hRx) hXR
  subst rx
  exact hMinimal rs hLt ((hRanks rs).mpr ⟨sub, hSub,
    (NameRankFormula.hasRank_realizes M.1 rankGraph sub rs).mpr hRs⟩)

/-- Choose a triple in a coded nonempty set which cannot remain in the set after replacing
exactly one of its names by an immediate subname. -/
theorem zfcModel_subnameMinimalTriple (M : ZFCModel)
    (J : DefinableRank) (P : InternalPreorder M.1) (domain rankGraph D : M.1.Carrier)
    (hClosure : IsForcingNameClosure P domain)
    (hRank : IsInternalNameRankGraph M.1 domain rankGraph)
    (hJech : IsJechDefinableRankGraphOn M J domain rankGraph)
    (hD : ∀ t, M.1.mem t D → ∃ x y z,
      M.1.mem x domain ∧ M.1.mem y domain ∧ M.1.mem z domain ∧ IsNameTripleCode M.1 x y z t)
    (hNonempty : ∃ t, M.1.mem t D) :
    ∃ t x y z, M.1.mem t D ∧
      M.1.mem x domain ∧ M.1.mem y domain ∧ M.1.mem z domain ∧ IsNameTripleCode M.1 x y z t ∧
      (∀ sub coeff p, IsNameEntry M.1 x sub coeff → IsNameTripleCode M.1 sub y z p →
        ¬ M.1.mem p D) ∧
      (∀ sub coeff p, IsNameEntry M.1 y sub coeff → IsNameTripleCode M.1 x sub z p →
        ¬ M.1.mem p D) ∧
      (∀ sub coeff p, IsNameEntry M.1 z sub coeff → IsNameTripleCode M.1 x y sub p →
        ¬ M.1.mem p D) := by
  have hOuter p (hp : M.1.mem p D) : ∃ a b, IsKuratowskiPair M.1 a b p := by
    obtain ⟨x, _, _, _, _, _, tail, _, hPair⟩ := hD p hp
    exact ⟨x, tail, hPair⟩
  obtain ⟨firsts, hFirsts⟩ := zfcModel_pairFirstImage M D hOuter
  have hFirstSubset a (ha : M.1.mem a firsts) : M.1.mem a domain := by
    obtain ⟨p, tail, hp, hPair⟩ := (hFirsts a).mp ha
    obtain ⟨x, _, _, hx, _, _, tail', _, hPair'⟩ := hD p hp
    exact (NameRankFormula.zfcModel_kuratowskiPair_injective M hPair' hPair).1 ▸ hx
  have hFirstNonempty : ∃ a, M.1.mem a firsts := by
    obtain ⟨p, hp⟩ := hNonempty
    obtain ⟨a, b, hPair⟩ := hOuter p hp
    exact ⟨a, (hFirsts a).mpr ⟨p, b, hp, hPair⟩⟩
  obtain ⟨x, hx, hMinX⟩ := zfcModel_subnameMinimum M J P domain rankGraph firsts
    hClosure hRank hJech hFirstSubset hFirstNonempty
  obtain ⟨rest, hRest⟩ := zfcModel_pairRightFiber M D x hOuter
  have hInner tail (ht : M.1.mem tail rest) :
      ∃ y z, M.1.mem y domain ∧ M.1.mem z domain ∧ IsKuratowskiPair M.1 y z tail := by
    obtain ⟨p, hp, hOuter⟩ := (hRest tail).mp ht
    obtain ⟨_, y, z, _, hy, hz, tail', hInner, hOuter'⟩ := hD p hp
    have hTail := (NameRankFormula.zfcModel_kuratowskiPair_injective M hOuter' hOuter).2
    exact ⟨y, z, hy, hz, hTail ▸ hInner⟩
  have hInner' tail (ht : M.1.mem tail rest) : ∃ a b, IsKuratowskiPair M.1 a b tail := by
    obtain ⟨a, b, _, _, hPair⟩ := hInner tail ht
    exact ⟨a, b, hPair⟩
  obtain ⟨seconds, hSeconds⟩ := zfcModel_pairFirstImage M rest hInner'
  have hSecondSubset a (ha : M.1.mem a seconds) : M.1.mem a domain := by
    obtain ⟨tail, b, ht, hPair⟩ := (hSeconds a).mp ha
    obtain ⟨y, z, hy, _, hPair'⟩ := hInner tail ht
    exact (NameRankFormula.zfcModel_kuratowskiPair_injective M hPair' hPair).1 ▸ hy
  have hSecondNonempty : ∃ a, M.1.mem a seconds := by
    obtain ⟨p, tail, hp, hPair⟩ := (hFirsts x).mp hx
    have ht := (hRest tail).mpr ⟨p, hp, hPair⟩
    obtain ⟨a, b, hInnerPair⟩ := hInner' tail ht
    exact ⟨a, (hSeconds a).mpr ⟨tail, b, ht, hInnerPair⟩⟩
  obtain ⟨y, hy, hMinY⟩ := zfcModel_subnameMinimum M J P domain rankGraph seconds
    hClosure hRank hJech hSecondSubset hSecondNonempty
  obtain ⟨thirds, hThirds⟩ := zfcModel_pairRightFiber M rest y hInner'
  have hThirdSubset b (hb : M.1.mem b thirds) : M.1.mem b domain := by
    obtain ⟨tail, ht, hPair⟩ := (hThirds b).mp hb
    obtain ⟨y', z, _, hz, hPair'⟩ := hInner tail ht
    exact (NameRankFormula.zfcModel_kuratowskiPair_injective M hPair' hPair).2 ▸ hz
  have hThirdNonempty : ∃ b, M.1.mem b thirds := by
    obtain ⟨tail, b, ht, hPair⟩ := (hSeconds y).mp hy
    exact ⟨b, (hThirds b).mpr ⟨tail, ht, hPair⟩⟩
  obtain ⟨z, hz, hMinZ⟩ := zfcModel_subnameMinimum M J P domain rankGraph thirds
    hClosure hRank hJech hThirdSubset hThirdNonempty
  obtain ⟨tail, ht, hInnerPair⟩ := (hThirds z).mp hz
  obtain ⟨t, htD, hOuterPair⟩ := (hRest tail).mp ht
  refine ⟨t, x, y, z, htD, hFirstSubset x hx, hSecondSubset y hy, hThirdSubset z hz,
    ⟨tail, hInnerPair, hOuterPair⟩, ?_, ?_, ?_⟩
  · rintro sub coeff p hEntry ⟨rest', _, hOuter'⟩ hp
    exact hMinX sub coeff ((hFirsts sub).mpr ⟨p, rest', hp, hOuter'⟩) hEntry
  · rintro sub coeff p hEntry ⟨rest', hInner', hOuter'⟩ hp
    exact hMinY sub coeff ((hSeconds sub).mpr
      ⟨rest', z, (hRest rest').mpr ⟨p, hp, hOuter'⟩, hInner'⟩) hEntry
  · rintro sub coeff p hEntry ⟨rest', hInner', hOuter'⟩ hp
    exact hMinZ sub coeff ((hThirds sub).mpr
      ⟨rest', (hRest rest').mpr ⟨p, hp, hOuter'⟩, hInner'⟩) hEntry

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleMinimum

end
