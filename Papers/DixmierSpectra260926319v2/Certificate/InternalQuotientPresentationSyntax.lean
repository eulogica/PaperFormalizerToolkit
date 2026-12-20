module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalQuotientBorelIsoSyntax

/-!
# Internal quotient carriers and their measurable families

The model represents the relation by a set of ordered pairs. Its quotient
carrier contains the fibers of the relation on the given set, and the
projection sends each representative to its fiber. A subset of
the quotient belongs to the induced measurable family exactly when its
pullback belongs to the supplied measurable family on representatives.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation
  zfcModel_predecessorSet zfcModel_kuratowskiProduct)

/-- The fiber of the model's relation graph at a specified point. -/
def IsInternalRelationFiber (M : MembershipModel) (a r x c : M.Carrier) : Prop :=
  ∀ y : M.Carrier, M.mem y c ↔ M.mem y a ∧ InternalRelation M r y x

/-- When `r` represents an equivalence relation on `a`, this is its quotient
set of equivalence classes. -/
def IsInternalQuotientCarrier (M : MembershipModel) (a r q : M.Carrier) : Prop :=
  ∀ c : M.Carrier, M.mem c q ↔
    ∃ x : M.Carrier, M.mem x a ∧ IsInternalRelationFiber M a r x c

/-- The graph has the given domain and assigns to each representative its fiber. -/
def IsInternalQuotientProjection (M : MembershipModel) (a r graph : M.Carrier) : Prop :=
  IsFunctionGraphOn M a graph ∧
    ∀ x c : M.Carrier, InternalFunctionValue M graph x c ↔
      M.mem x a ∧ IsInternalRelationFiber M a r x c

/-- The internal measurable family induced from the family on representatives. -/
def IsInternalQuotientMeasurableFamily (M : MembershipModel)
    (a q graph sigma quotientSigma : M.Carrier) : Prop :=
  ∀ v : M.Carrier, M.mem v quotientSigma ↔
    (∀ c : M.Carrier, M.mem c v → M.mem c q) ∧
      ∃ u : M.Carrier, M.mem u sigma ∧ IsInternalPullback M a graph v u

@[no_expose] noncomputable def internalRelationFiberFormula {α : Type*}
    (a r x c : α) : MembershipLanguage.Formula α :=
  allOne fun i y => (memAt y (i c)).iff (memAt y (i a) ⊓ valueAt (i r) y (i x))

theorem internalRelationFiberFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (a r x c : α) :
    (internalRelationFiberFormula a r x c).Realize valuation ↔
      IsInternalRelationFiber M (valuation a) (valuation r) (valuation x) (valuation c) := by
  simp only [internalRelationFiberFormula, realize_allOne M, Formula.realize_iff,
    Formula.realize_inf, realize_memAt M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr,
    IsInternalRelationFiber, InternalRelation, InternalFunctionValue,
    ForcingSemantics.IsKuratowskiPair, ForcingSemantics.IsSingleton, ForcingSemantics.IsUnorderedPair,
    MembershipModel.IsKuratowskiPair, MembershipModel.IsUnorderedPair]

@[no_expose] noncomputable def internalQuotientMemberFormula {α : Type*}
    (a r c : α) : MembershipLanguage.Formula α :=
  exOne fun i x => memAt x (i a) ⊓ internalRelationFiberFormula (i a) (i r) x (i c)

theorem internalQuotientMemberFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (a r c : α) :
    (internalQuotientMemberFormula a r c).Realize valuation ↔
      ∃ x : M.Carrier, M.mem x (valuation a) ∧
        IsInternalRelationFiber M (valuation a) (valuation r) x (valuation c) := by
  simp only [internalQuotientMemberFormula, realize_exOne M, Formula.realize_inf,
    realize_memAt M, internalRelationFiberFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalQuotientProjectionEntryFormula {α : Type*}
    (a r entry : α) : MembershipLanguage.Formula α :=
  exOne fun i x => exOne fun j c => memAt (j x) (j (i a)) ⊓
    (internalRelationFiberFormula (j (i a)) (j (i r)) (j x) c ⊓ pairAt (j x) c (j (i entry)))

theorem internalQuotientProjectionEntryFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (a r entry : α) :
    (internalQuotientProjectionEntryFormula a r entry).Realize valuation ↔
      ∃ x c : M.Carrier, M.mem x (valuation a) ∧
        IsInternalRelationFiber M (valuation a) (valuation r) x c ∧
        M.IsKuratowskiPair x c (valuation entry) := by
  simp only [internalQuotientProjectionEntryFormula, realize_exOne M, Formula.realize_inf,
    realize_memAt M, internalRelationFiberFormula_realizes M, realize_pairAt M,
    Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalQuotientMeasurableMemberFormula {α : Type*}
    (a graph sigma v : α) : MembershipLanguage.Formula α :=
  exOne fun i u => memAt u (i sigma) ⊓ internalPullbackFormula (i a) (i graph) (i v) u

theorem internalQuotientMeasurableMemberFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (a graph sigma v : α) :
    (internalQuotientMeasurableMemberFormula a graph sigma v).Realize valuation ↔
      ∃ u : M.Carrier, M.mem u (valuation sigma) ∧
        IsInternalPullback M (valuation a) (valuation graph) (valuation v) u := by
  simp only [internalQuotientMeasurableMemberFormula, realize_exOne M, Formula.realize_inf,
    realize_memAt M, internalPullbackFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

theorem zfcModel_separateMembershipFormula {n : ℕ} (Z : ZFCModel)
    (formula : MembershipLanguage.Formula (Fin (n + 1)))
    (params : Fin n → Z.1.Carrier) (domain : Z.1.Carrier) :
    ∃ s, ∀ x, Z.1.mem x s ↔ Z.1.mem x domain ∧ formula.Realize (Fin.snoc params x) := by
  obtain ⟨s, hs⟩ := Z.2.separation (φ := ForcingSemantics.NameRankFormula.asBounded formula)
    (params := params) domain
  refine ⟨s, fun x => (hs x).trans ?_⟩
  exact and_congr Iff.rfl (ForcingSemantics.NameRankFormula.realize_asBounded
    formula Z.1 (Fin.snoc params x))

/-- Power set and Separation form the quotient set of all represented fibers. -/
theorem zfcModel_internalQuotientCarrier (Z : ZFCModel) (a r : Z.1.Carrier) :
    ∃ q, IsInternalQuotientCarrier Z.1 a r q := by
  let formula : MembershipLanguage.Formula (Fin 3) := internalQuotientMemberFormula 0 1 2
  obtain ⟨p, hp⟩ := Z.2.power_set a
  obtain ⟨q, hq⟩ := zfcModel_separateMembershipFormula Z formula ![a, r] p
  refine ⟨q, fun c => ?_⟩
  have hTruth : formula.Realize (Fin.snoc ![a, r] c) ↔
      ∃ x : Z.1.Carrier, Z.1.mem x a ∧ IsInternalRelationFiber Z.1 a r x c :=
    internalQuotientMemberFormula_realizes Z.1 (Fin.snoc ![a, r] c) 0 1 2
  constructor
  · intro h
    exact hTruth.mp ((hq c).mp h).2
  · rintro ⟨x, hx, hFiber⟩
    exact (hq c).mpr ⟨(hp c).mpr (fun y hy => ((hFiber y).mp hy).1), hTruth.mpr ⟨x, hx, hFiber⟩⟩

/-- Restrict the square of the union of the two carriers to the
Kuratowski pairs specifying the quotient projection. -/
theorem zfcModel_internalQuotientProjection (Z : ZFCModel) (a r q : Z.1.Carrier)
    (hq : IsInternalQuotientCarrier Z.1 a r q) :
    ∃ graph, IsInternalQuotientProjection Z.1 a r graph := by
  obtain ⟨pair, hPair⟩ := Z.2.pairing a q
  obtain ⟨domain, hDomain⟩ := Z.2.union pair
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z domain
  let formula : MembershipLanguage.Formula (Fin 3) := internalQuotientProjectionEntryFormula 0 1 2
  obtain ⟨graph, hGraph⟩ := zfcModel_separateMembershipFormula Z formula ![a, r] square
  have hEntry (entry : Z.1.Carrier) :
      Z.1.mem entry graph ↔ ∃ x c : Z.1.Carrier, Z.1.mem x a ∧
        IsInternalRelationFiber Z.1 a r x c ∧ Z.1.IsKuratowskiPair x c entry := by
    have hTruth : formula.Realize (Fin.snoc ![a, r] entry) ↔
        ∃ x c : Z.1.Carrier, Z.1.mem x a ∧ IsInternalRelationFiber Z.1 a r x c ∧
          Z.1.IsKuratowskiPair x c entry :=
      internalQuotientProjectionEntryFormula_realizes Z.1 (Fin.snoc ![a, r] entry) 0 1 2
    constructor
    · intro h
      exact hTruth.mp ((hGraph entry).mp h).2
    · rintro ⟨x, c, hx, hc, hEntryPair⟩
      have hxDomain := (hDomain x).mpr ⟨a, (hPair a).mpr (Or.inl rfl), hx⟩
      have hcDomain := (hDomain c).mpr ⟨q, (hPair q).mpr (Or.inr rfl), (hq c).mpr ⟨x, hx, hc⟩⟩
      exact (hGraph entry).mpr ⟨(hSquare entry).mpr ⟨x, c, hxDomain, hcDomain, hEntryPair⟩,
        hTruth.mpr ⟨x, c, hx, hc, hEntryPair⟩⟩
  have hValue (x c : Z.1.Carrier) : InternalFunctionValue Z.1 graph x c ↔
      Z.1.mem x a ∧ IsInternalRelationFiber Z.1 a r x c := by
    constructor
    · rintro ⟨entry, hEntryMem, hEntryPair⟩
      obtain ⟨x', c', hx', hc', hEntryPair'⟩ := (hEntry entry).mp hEntryMem
      obtain ⟨rfl, rfl⟩ :=
        ForcingSemantics.NameRankFormula.zfcModel_kuratowskiPair_injective Z hEntryPair hEntryPair'
      exact ⟨hx', hc'⟩
    · rintro ⟨hx, hc⟩
      obtain ⟨entry, hEntryPair⟩ := ForcingSemantics.NameRankFormula.zfcModel_kuratowskiPair_exists Z x c
      exact ⟨entry, (hEntry entry).mpr ⟨x, c, hx, hc, hEntryPair⟩, hEntryPair⟩
  refine ⟨graph, ?_, hValue⟩
  refine ⟨?_, ?_, ?_⟩
  · intro entry h
    obtain ⟨x, c, hx, _, hp⟩ := (hEntry entry).mp h
    exact ⟨x, c, hx, hp⟩
  · intro x hx
    obtain ⟨c, hc⟩ := zfcModel_predecessorSet Z a r x
    obtain ⟨entry, hEntryMem, hEntryPair⟩ := (hValue x c).mpr ⟨hx, hc⟩
    exact ⟨c, entry, hEntryMem, hEntryPair⟩
  · intro x c c' entry entry' h h' hp hp'
    have hc := ((hValue x c).mp ⟨entry, h, hp⟩).2
    have hc' := ((hValue x c').mp ⟨entry', h', hp'⟩).2
    exact Z.2.extensionality c c' fun y => (hc y).trans (hc' y).symm

/-- The model contains both its quotient carrier and its projection graph. -/
theorem zfcModel_internalQuotientPresentation (Z : ZFCModel) (a r : Z.1.Carrier) :
    ∃ q graph : Z.1.Carrier, IsInternalQuotientCarrier Z.1 a r q ∧
      IsInternalQuotientProjection Z.1 a r graph := by
  obtain ⟨q, hq⟩ := zfcModel_internalQuotientCarrier Z a r
  obtain ⟨graph, hGraph⟩ := zfcModel_internalQuotientProjection Z a r q hq
  exact ⟨q, graph, hq, hGraph⟩

/-- Power set and Separation form the quotient's induced measurable family. -/
theorem zfcModel_internalQuotientMeasurableFamily (Z : ZFCModel)
    (a q graph sigma : Z.1.Carrier) :
    ∃ quotientSigma, IsInternalQuotientMeasurableFamily Z.1 a q graph sigma quotientSigma := by
  let formula : MembershipLanguage.Formula (Fin 4) :=
    internalQuotientMeasurableMemberFormula 0 1 2 3
  obtain ⟨p, hp⟩ := Z.2.power_set q
  obtain ⟨quotientSigma, hSigma⟩ := zfcModel_separateMembershipFormula Z formula ![a, graph, sigma] p
  refine ⟨quotientSigma, fun v => (hSigma v).trans ?_⟩
  exact and_congr (hp v)
    (internalQuotientMeasurableMemberFormula_realizes Z.1 (Fin.snoc ![a, graph, sigma] v) 0 1 2 3)

end Papers.DixmierSpectra260926319v2.Certificate
