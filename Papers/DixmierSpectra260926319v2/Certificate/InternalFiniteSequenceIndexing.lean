module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalCylinderBasisEnumeration

/-!
# Internal indexing of finite cylinder sequences

Represented composition and a choice function on the represented fibers
of the cylinder enumeration lift every finite cylinder sequence to a
sequence of indices. Replacement transports an enumeration of the latter
sequences to an enumeration of all finite cylinder sequence graphs.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
  (zfcModel_predecessorSet zfcModel_replacementImageWithParams)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_unique zfcModel_kuratowskiPair_injective)

theorem graphValue_unique (M : MembershipModel) {d graph i a b : M.Carrier}
    (hGraph : IsFunctionGraphOn M d graph)
    (ha : InternalFunctionValue M graph i a) (hb : InternalFunctionValue M graph i b) : a = b := by
  obtain ⟨p, hp, hep⟩ := ha
  obtain ⟨q, hq, heq⟩ := hb
  exact hGraph.2.2 i a b p q hp hq hep heq

private theorem graphValue_mem_domain (Z : ZFCModel) {d graph i a : Z.1.Carrier}
    (hGraph : IsFunctionGraphOn Z.1 d graph) (ha : InternalFunctionValue Z.1 graph i a) :
    Z.1.mem i d := by
  obtain ⟨p, hp, hep⟩ := ha
  obtain ⟨j, _, hj, heq⟩ := hGraph.1 p hp
  exact (zfcModel_kuratowskiPair_injective Z hep heq).1.symm ▸ hj

private theorem functionGraphs_eq_of_values (Z : ZFCModel) {d d' graph graph' : Z.1.Carrier}
    (hGraph : IsFunctionGraphOn Z.1 d graph) (hGraph' : IsFunctionGraphOn Z.1 d' graph')
    (hValues : ∀ i a, InternalFunctionValue Z.1 graph i a ↔
      InternalFunctionValue Z.1 graph' i a) : graph = graph' := by
  apply Z.2.extensionality graph graph'
  intro p
  constructor
  · intro hp
    obtain ⟨i, a, _, hep⟩ := hGraph.1 p hp
    obtain ⟨q, hq, heq⟩ := (hValues i a).mp ⟨p, hp, hep⟩
    exact (zfcModel_kuratowskiPair_unique Z hep heq).symm ▸ hq
  · intro hp
    obtain ⟨i, a, _, hep⟩ := hGraph'.1 p hp
    obtain ⟨q, hq, heq⟩ := (hValues i a).mpr ⟨p, hp, hep⟩
    exact (zfcModel_kuratowskiPair_unique Z hep heq).symm ▸ hq

private noncomputable def pairOutputFormula {n : ℕ}
    (relation : MembershipLanguage.Formula (Fin (n + 2))) :
    MembershipLanguage.Formula (Fin (n + 2)) :=
  exOne fun inj b => pairAt (inj (Fin.last n).castSucc) b (inj (Fin.last (n + 1))) ⊓
    relation.relabel (Fin.snoc (fun j : Fin (n + 1) => inj j.castSucc) b)

private theorem pairOutputFormula_realizes {n : ℕ} (M : MembershipModel)
    (relation : MembershipLanguage.Formula (Fin (n + 2)))
    (params : Fin n → M.Carrier) (a p : M.Carrier) :
    (pairOutputFormula relation).Realize (Fin.snoc (Fin.snoc params a) p) ↔
      ∃ b : M.Carrier, M.IsKuratowskiPair a b p ∧
        relation.Realize (Fin.snoc (Fin.snoc params a) b) := by
  have hValuation (b : M.Carrier) :
      Sum.elim (Fin.snoc (Fin.snoc params a) p) (fun _ : Unit => b) ∘
        Fin.snoc (fun j : Fin (n + 1) => Sum.inl j.castSucc) (Sum.inr ()) =
          Fin.snoc (Fin.snoc params a) b := by
    have hPrefix : Sum.elim (Fin.snoc (Fin.snoc params a) p) (fun _ : Unit => b) ∘
        (fun j : Fin (n + 1) => Sum.inl j.castSucc) = Fin.snoc params a := by
      funext j
      simp only [Function.comp_apply, Sum.elim_inl, Fin.snoc_castSucc]
    rw [Fin.comp_snoc, hPrefix] <;> rfl
  simp only [pairOutputFormula, realize_exOne M, Formula.realize_inf, realize_pairAt M,
    Formula.realize_relabel, hValuation, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc,
    Fin.snoc_last]

/-- Collect the ordered pairs of a uniquely realized map by internal Replacement. -/
theorem zfcModel_graphOfRealizedFunction {n : ℕ} (Z : ZFCModel)
    (domain : Z.1.Carrier) (relation : MembershipLanguage.Formula (Fin (n + 2)))
    (params : Fin n → Z.1.Carrier) (R : Z.1.Carrier → Z.1.Carrier → Prop)
    (hRelation : ∀ a b, relation.Realize (Fin.snoc (Fin.snoc params a) b) ↔ R a b)
    (hFunction : ∀ a, Z.1.mem a domain → ∃! b, R a b) :
    ∃ graph, IsFunctionGraphOn Z.1 domain graph ∧
      ∀ a b, InternalFunctionValue Z.1 graph a b ↔ Z.1.mem a domain ∧ R a b := by
  have hPairReal (a p : Z.1.Carrier) :
      (pairOutputFormula relation).Realize (Fin.snoc (Fin.snoc params a) p) ↔
        ∃ b, Z.1.IsKuratowskiPair a b p ∧ R a b := by
    simp only [pairOutputFormula_realizes Z.1, hRelation]
  have hPairFunction (a : Z.1.Carrier) (ha : Z.1.mem a domain) :
      ∃! p, (pairOutputFormula relation).Realize (Fin.snoc (Fin.snoc params a) p) := by
    obtain ⟨b, hb, hUnique⟩ := hFunction a ha
    obtain ⟨p, hp⟩ := zfcModel_kuratowskiPair_exists Z a b
    refine ⟨p, (hPairReal a p).mpr ⟨b, hp, hb⟩, ?_⟩
    intro q hq
    obtain ⟨c, hqc, hc⟩ := (hPairReal a q).mp hq
    have hEq : c = b := hUnique c hc
    subst c
    exact zfcModel_kuratowskiPair_unique Z hqc hp
  obtain ⟨graph, hGraph⟩ := zfcModel_replacementImageWithParams Z (pairOutputFormula relation)
    params domain hPairFunction
  have hEntry (p : Z.1.Carrier) : Z.1.mem p graph ↔
      ∃ a b, Z.1.mem a domain ∧ Z.1.IsKuratowskiPair a b p ∧ R a b := by
    constructor
    · intro hp
      obtain ⟨a, ha, hReal⟩ := (hGraph p).mp hp
      obtain ⟨b, hp, hb⟩ := (hPairReal a p).mp hReal
      exact ⟨a, b, ha, hp, hb⟩
    · rintro ⟨a, b, ha, hp, hb⟩
      exact (hGraph p).mpr ⟨a, ha, (hPairReal a p).mpr ⟨b, hp, hb⟩⟩
  have hValue (a b : Z.1.Carrier) :
      InternalFunctionValue Z.1 graph a b ↔ Z.1.mem a domain ∧ R a b := by
    constructor
    · rintro ⟨p, hp, hpPair⟩
      obtain ⟨a', b', ha', hpPair', hb'⟩ := (hEntry p).mp hp
      obtain ⟨rfl, rfl⟩ := zfcModel_kuratowskiPair_injective Z hpPair hpPair'
      exact ⟨ha', hb'⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨p, hp⟩ := zfcModel_kuratowskiPair_exists Z a b
      exact ⟨p, (hEntry p).mpr ⟨a, b, ha, hp, hb⟩, hp⟩
  refine ⟨graph, ⟨?_, ?_, ?_⟩, hValue⟩
  · intro p hp
    obtain ⟨a, b, ha, hpPair, _⟩ := (hEntry p).mp hp
    exact ⟨a, b, ha, hpPair⟩
  · intro a ha
    obtain ⟨b, hb, _⟩ := hFunction a ha
    exact ⟨b, (hValue a b).mpr ⟨ha, hb⟩⟩
  · intro a b c p q hp hq hpPair hqPair
    obtain ⟨ha, hb⟩ := (hValue a b).mp ⟨p, hp, hpPair⟩
    have hc := ((hValue a c).mp ⟨q, hq, hqPair⟩).2
    obtain ⟨_, _, hUnique⟩ := hFunction a ha
    exact (hUnique b hb).trans (hUnique c hc).symm

def InternalCompositionValue (M : MembershipModel) (left right a b : M.Carrier) : Prop :=
  ∃ c : M.Carrier, InternalFunctionValue M left a c ∧ InternalFunctionValue M right c b

@[no_expose] noncomputable def internalCompositionValueFormula {α : Type*}
    (left right a b : α) : MembershipLanguage.Formula α :=
  exOne fun i c => valueAt (i left) (i a) c ⊓ valueAt (i right) c (i b)

theorem internalCompositionValueFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (left right a b : α) :
    (internalCompositionValueFormula left right a b).Realize v ↔
      InternalCompositionValue M (v left) (v right) (v a) (v b) := by
  simp only [internalCompositionValueFormula, realize_exOne M, Formula.realize_inf,
    realize_valueAt M, Sum.elim_inl, Sum.elim_inr, InternalCompositionValue]

/-- Compose two represented graphs with a common intermediate carrier. -/
theorem zfcModel_internalSequenceComposition (Z : ZFCModel)
    {domain middle codomain left right : Z.1.Carrier}
    (hLeft : IsInternalSequenceIn Z.1 domain middle left)
    (hRight : IsInternalSequenceIn Z.1 middle codomain right) :
    ∃ graph, IsInternalSequenceIn Z.1 domain codomain graph ∧
      ∀ a b, InternalFunctionValue Z.1 graph a b ↔ InternalCompositionValue Z.1 left right a b := by
  have hFunction (a : Z.1.Carrier) (ha : Z.1.mem a domain) :
      ∃! b, InternalCompositionValue Z.1 left right a b := by
    obtain ⟨c, hc⟩ : ∃ c, InternalFunctionValue Z.1 left a c := hLeft.1.2.1 a ha
    obtain ⟨b, hb⟩ : ∃ b, InternalFunctionValue Z.1 right c b :=
      hRight.1.2.1 c (hLeft.2 a c hc)
    refine ⟨b, ⟨c, hc, hb⟩, ?_⟩
    rintro b' ⟨c', hc', hb'⟩
    have hEq := graphValue_unique Z.1 hLeft.1 hc' hc
    subst c'
    exact graphValue_unique Z.1 hRight.1 hb' hb
  let formula : MembershipLanguage.Formula (Fin 4) := internalCompositionValueFormula 0 1 2 3
  let params : Fin 2 → Z.1.Carrier := ![left, right]
  obtain ⟨graph, hGraph, hValue⟩ := zfcModel_graphOfRealizedFunction Z domain formula params
    (InternalCompositionValue Z.1 left right)
    (fun a b => internalCompositionValueFormula_realizes Z.1
      (Fin.snoc (Fin.snoc params a) b) 0 1 2 3) hFunction
  refine ⟨graph, ⟨hGraph, ?_⟩, ?_⟩
  · intro a b h
    obtain ⟨c, _, hc⟩ := ((hValue a b).mp h).2
    exact hRight.2 c b hc
  · intro a b
    refine (hValue a b).trans ⟨And.right, ?_⟩
    rintro ⟨c, hc, hb⟩
    exact ⟨graphValue_mem_domain Z hLeft.1 hc, c, hc, hb⟩

private def IsEnumerationFiber (M : MembershipModel)
    (domain enumeration a fiber : M.Carrier) : Prop :=
  ∀ i, M.mem i fiber ↔ M.mem i domain ∧ InternalFunctionValue M enumeration i a

private theorem enumerationFiberFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (domain enumeration a fiber : α) :
    (internalRelationFiberFormula domain enumeration a fiber).Realize v ↔
      IsEnumerationFiber M (v domain) (v enumeration) (v a) (v fiber) :=
  internalRelationFiberFormula_realizes M v domain enumeration a fiber

private noncomputable def enumerationFiberMemberFormula {α : Type*}
    (domain target enumeration fiber : α) : MembershipLanguage.Formula α :=
  exOne fun i a => memAt a (i target) ⊓ internalRelationFiberFormula (i domain) (i enumeration) a
    (i fiber)

private theorem enumerationFiberMemberFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (domain target enumeration fiber : α) :
    (enumerationFiberMemberFormula domain target enumeration fiber).Realize v ↔
      ∃ a, M.mem a (v target) ∧ IsEnumerationFiber M (v domain) (v enumeration) a (v fiber) := by
  simp only [enumerationFiberMemberFormula, realize_exOne M, Formula.realize_inf, realize_memAt M,
    enumerationFiberFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

private def EnumerationSectionValue (M : MembershipModel)
    (domain enumeration choices a k : M.Carrier) : Prop :=
  ∃ fiber, IsEnumerationFiber M domain enumeration a fiber ∧ M.mem k fiber ∧
    InternalFunctionValue M choices fiber k

private noncomputable def enumerationSectionValueFormula {α : Type*}
    (domain enumeration choices a k : α) : MembershipLanguage.Formula α :=
  exOne fun i fiber => internalRelationFiberFormula (i domain) (i enumeration) (i a) fiber ⊓
    (memAt (i k) fiber ⊓ valueAt (i choices) fiber (i k))

private theorem enumerationSectionValueFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (domain enumeration choices a k : α) :
    (enumerationSectionValueFormula domain enumeration choices a k).Realize v ↔
      EnumerationSectionValue M (v domain) (v enumeration) (v choices) (v a) (v k) := by
  simp only [enumerationSectionValueFormula, realize_exOne M, Formula.realize_inf,
    enumerationFiberFormula_realizes M, realize_memAt M, realize_valueAt M, Sum.elim_inl,
    Sum.elim_inr, EnumerationSectionValue]

/-- A choice function on the represented nonempty fibers gives a represented right inverse. -/
theorem zfcModel_internalEnumerationSection (Z : ZFCModel)
    (domain target enumeration : Z.1.Carrier)
    (hSurj : ∀ a, Z.1.mem a target →
      ∃ k, Z.1.mem k domain ∧ InternalFunctionValue Z.1 enumeration k a) :
    ∃ inverse, IsInternalSequenceIn Z.1 target domain inverse ∧
      ∀ a k, InternalFunctionValue Z.1 inverse a k →
        InternalFunctionValue Z.1 enumeration k a := by
  obtain ⟨p, hp⟩ := Z.2.power_set domain
  let fiberFormula : MembershipLanguage.Formula (Fin 4) := enumerationFiberMemberFormula 0 1 2 3
  obtain ⟨fibers, hFibers⟩ :=
    zfcModel_separateMembershipFormula Z fiberFormula ![domain, target, enumeration] p
  have hFiberMem (fiber : Z.1.Carrier) : Z.1.mem fiber fibers ↔
      ∃ a, Z.1.mem a target ∧ IsEnumerationFiber Z.1 domain enumeration a fiber := by
    have hTruth : fiberFormula.Realize (Fin.snoc ![domain, target, enumeration] fiber) ↔
        ∃ a, Z.1.mem a target ∧ IsEnumerationFiber Z.1 domain enumeration a fiber :=
      enumerationFiberMemberFormula_realizes Z.1 (Fin.snoc ![domain, target, enumeration] fiber)
        0 1 2 3
    constructor
    · intro h
      exact hTruth.mp ((hFibers fiber).mp h).2
    · rintro ⟨a, ha, hf⟩
      exact (hFibers fiber).mpr
        ⟨(hp fiber).mpr (fun k hk => ((hf k).mp hk).1), hTruth.mpr ⟨a, ha, hf⟩⟩
  obtain ⟨choices, hChoices⟩ := Z.2.choice fibers (by
    intro fiber hf
    obtain ⟨a, ha, hFiber⟩ := (hFiberMem fiber).mp hf
    obtain ⟨k, hk⟩ := hSurj a ha
    exact ⟨k, (hFiber k).mpr hk⟩)
  have hFunction (a : Z.1.Carrier) (ha : Z.1.mem a target) :
      ∃! k, EnumerationSectionValue Z.1 domain enumeration choices a k := by
    obtain ⟨fiber, hf⟩ := zfcModel_predecessorSet Z domain enumeration a
    have hf' : IsEnumerationFiber Z.1 domain enumeration a fiber := hf
    obtain ⟨k, ⟨hk, hChoice⟩, hUnique⟩ := hChoices.2 fiber ((hFiberMem fiber).mpr ⟨a, ha, hf'⟩)
    refine ⟨k, ⟨fiber, hf', hk, hChoice⟩, ?_⟩
    rintro k' ⟨fiber', hf'', hk', hChoice'⟩
    have hEq : fiber = fiber' := Z.2.extensionality fiber fiber' fun z =>
      (hf' z).trans (hf'' z).symm
    subst fiber'
    exact hUnique k' ⟨hk', hChoice'⟩
  let formula : MembershipLanguage.Formula (Fin 5) := enumerationSectionValueFormula 0 1 2 3 4
  let params : Fin 3 → Z.1.Carrier := ![domain, enumeration, choices]
  obtain ⟨inverse, hInverse, hValue⟩ := zfcModel_graphOfRealizedFunction Z target formula params
    (EnumerationSectionValue Z.1 domain enumeration choices)
    (fun a k => enumerationSectionValueFormula_realizes Z.1
      (Fin.snoc (Fin.snoc params a) k) 0 1 2 3 4) hFunction
  have hChosen (a k : Z.1.Carrier) (h : InternalFunctionValue Z.1 inverse a k) :
      Z.1.mem k domain ∧ InternalFunctionValue Z.1 enumeration k a := by
    obtain ⟨fiber, hf, hk, _⟩ := ((hValue a k).mp h).2
    exact (hf k).mp hk
  exact ⟨inverse, ⟨hInverse, fun a k h => (hChosen a k h).1⟩, fun a k h => (hChosen a k h).2⟩

/-- Lift a represented cylinder sequence through a represented right inverse at each entry. -/
theorem zfcModel_internalCylinderSequenceIndexLift (Z : ZFCModel)
    {omega cylinders enumeration inverse n sequence : Z.1.Carrier}
    (hEnumeration : IsInternalSequenceIn Z.1 omega cylinders enumeration)
    (hInverse : IsInternalSequenceIn Z.1 cylinders omega inverse)
    (hSection : ∀ a k, InternalFunctionValue Z.1 inverse a k →
      InternalFunctionValue Z.1 enumeration k a)
    (hSequence : IsInternalSequenceIn Z.1 n cylinders sequence) :
    ∃ indices, IsInternalSequenceIn Z.1 n omega indices ∧
      ∀ i a, InternalFunctionValue Z.1 sequence i a ↔
        InternalCompositionValue Z.1 indices enumeration i a := by
  obtain ⟨indices, hIndices, hValues⟩ := zfcModel_internalSequenceComposition Z hSequence hInverse
  refine ⟨indices, hIndices, fun i a => ?_⟩
  constructor
  · intro ha
    obtain ⟨k, hk⟩ : ∃ k, InternalFunctionValue Z.1 inverse a k :=
      hInverse.1.2.1 a (hSequence.2 i a ha)
    exact ⟨k, (hValues i k).mpr ⟨a, ha, hk⟩, hSection a k hk⟩
  · rintro ⟨k, hk, ha⟩
    obtain ⟨b, hb, hk'⟩ := (hValues i k).mp hk
    have hEq := graphValue_unique Z.1 hEnumeration.1 (hSection b k hk') ha
    exact hEq ▸ hb

private def IsCylinderSequenceImage (M : MembershipModel)
    (omega enumeration source image : M.Carrier) : Prop :=
  (∃ n : M.Carrier, M.mem n omega ∧ IsFunctionGraphOn M n image) ∧
    ∀ i a, InternalFunctionValue M image i a ↔ InternalCompositionValue M source enumeration i a

private noncomputable def cylinderSequenceImageFormula {α : Type*}
    (omega enumeration source image : α) : MembershipLanguage.Formula α :=
  (exOne fun i n => memAt n (i omega) ⊓ functionAt n (i image)) ⊓
    allOne fun i k => allOne fun j a => (valueAt (j (i image)) (j k) a).iff
      (internalCompositionValueFormula (j (i source)) (j (i enumeration)) (j k) a)

private theorem cylinderSequenceImageFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega enumeration source image : α) :
    (cylinderSequenceImageFormula omega enumeration source image).Realize v ↔
      IsCylinderSequenceImage M (v omega) (v enumeration) (v source) (v image) := by
  simp only [cylinderSequenceImageFormula, Formula.realize_inf, realize_exOne M, realize_memAt M,
    realize_functionAt M, realize_allOne M, Formula.realize_iff, realize_valueAt M,
    internalCompositionValueFormula_realizes M, Sum.elim_inl, Sum.elim_inr, IsCylinderSequenceImage]

private def CylinderSequenceImageAt (M : MembershipModel)
    (omega enumeration naturalEnumeration i image : M.Carrier) : Prop :=
  ∃ source, InternalFunctionValue M naturalEnumeration i source ∧
    IsCylinderSequenceImage M omega enumeration source image

private noncomputable def cylinderSequenceImageAtFormula {α : Type*}
    (omega enumeration naturalEnumeration i image : α) : MembershipLanguage.Formula α :=
  exOne fun j source => valueAt (j naturalEnumeration) (j i) source ⊓
    cylinderSequenceImageFormula (j omega) (j enumeration) source (j image)

private theorem cylinderSequenceImageAtFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega enumeration naturalEnumeration i image : α) :
    (cylinderSequenceImageAtFormula omega enumeration naturalEnumeration i image).Realize v ↔
      CylinderSequenceImageAt M (v omega) (v enumeration) (v naturalEnumeration) (v i)
        (v image) := by
  simp only [cylinderSequenceImageAtFormula, realize_exOne M, Formula.realize_inf,
    realize_valueAt M, cylinderSequenceImageFormula_realizes M, Sum.elim_inl, Sum.elim_inr,
    CylinderSequenceImageAt]

/-- Transport finite sequences through an enumeration with a supplied represented section. -/
theorem zfcModel_internalFiniteCylinderSequences_of_section (Z : ZFCModel)
    (omega cylinders enumeration naturalEnumeration : Z.1.Carrier)
    {inverse : Z.1.Carrier}
    (hEnumeration : IsInternalBasisEnumeration Z.1 omega cylinders enumeration)
    (hNatural : IsInternalFiniteCylinderSequenceEnumeration Z.1 omega omega naturalEnumeration)
    (hInverse : IsInternalSequenceIn Z.1 cylinders omega inverse)
    (hSection : ∀ a k, InternalFunctionValue Z.1 inverse a k →
      InternalFunctionValue Z.1 enumeration k a) :
    ∃ enumerated, IsInternalFiniteCylinderSequenceEnumeration Z.1 omega cylinders enumerated := by
  have hCylinderValues : IsInternalSequenceIn Z.1 omega cylinders enumeration := by
    refine ⟨hEnumeration.1, fun i a ha => (hEnumeration.2 a).mpr ?_⟩
    exact ⟨i, graphValue_mem_domain Z hEnumeration.1 ha, ha⟩
  have hFunction (i : Z.1.Carrier) (hi : Z.1.mem i omega) :
      ∃! image, CylinderSequenceImageAt Z.1 omega enumeration naturalEnumeration i image := by
    obtain ⟨source, hSource⟩ : ∃ source, InternalFunctionValue Z.1 naturalEnumeration i source :=
      hNatural.1.2.1 i hi
    obtain ⟨n, hn, hSequence⟩ := (hNatural.2 source).mpr ⟨i, hi, hSource⟩
    obtain ⟨image, hImage, hValues⟩ :=
      zfcModel_internalSequenceComposition Z hSequence hCylinderValues
    refine ⟨image, ⟨source, hSource, ⟨n, hn, hImage.1⟩, hValues⟩, ?_⟩
    rintro image' ⟨source', hSource', ⟨_, _, hGraph'⟩, hValues'⟩
    have hEq := graphValue_unique Z.1 hNatural.1 hSource' hSource
    subst source'
    exact functionGraphs_eq_of_values Z hGraph' hImage.1
      (fun i a => (hValues' i a).trans (hValues i a).symm)
  let formula : MembershipLanguage.Formula (Fin 5) := cylinderSequenceImageAtFormula 0 1 2 3 4
  let params : Fin 3 → Z.1.Carrier := ![omega, enumeration, naturalEnumeration]
  obtain ⟨enumerated, hEnumerated, hValue⟩ := zfcModel_graphOfRealizedFunction Z omega formula
    params (CylinderSequenceImageAt Z.1 omega enumeration naturalEnumeration)
    (fun i image => cylinderSequenceImageAtFormula_realizes Z.1
      (Fin.snoc (Fin.snoc params i) image) 0 1 2 3 4) hFunction
  refine ⟨enumerated, hEnumerated, fun sequence => ?_⟩
  constructor
  · rintro ⟨n, hn, hSequence⟩
    obtain ⟨source, hSource, hValues⟩ := zfcModel_internalCylinderSequenceIndexLift Z
      hCylinderValues hInverse hSection hSequence
    obtain ⟨i, hi, hSourceValue⟩ := (hNatural.2 source).mp ⟨n, hn, hSource⟩
    exact ⟨i, hi, (hValue i sequence).mpr
      ⟨hi, source, hSourceValue, ⟨n, hn, hSequence.1⟩, hValues⟩⟩
  · rintro ⟨i, _, hOut⟩
    obtain ⟨source, _, ⟨n, hn, hGraph⟩, hValues⟩ := ((hValue i sequence).mp hOut).2
    refine ⟨n, hn, hGraph, fun j a h => ?_⟩
    obtain ⟨k, _, hk⟩ := (hValues j a).mp h
    exact hCylinderValues.2 k a hk

/-- Transport an internal enumeration of finite natural-number sequences to cylinder sequences. -/
theorem zfcModel_internalFiniteCylinderSequences_of_indexEnumeration (Z : ZFCModel)
    (omega cylinders enumeration naturalEnumeration : Z.1.Carrier)
    (hEnumeration : IsInternalBasisEnumeration Z.1 omega cylinders enumeration)
    (hNatural : IsInternalFiniteCylinderSequenceEnumeration Z.1 omega omega naturalEnumeration) :
    ∃ enumerated, IsInternalFiniteCylinderSequenceEnumeration Z.1 omega cylinders enumerated := by
  obtain ⟨inverse, hInverse, hSection⟩ := zfcModel_internalEnumerationSection Z omega cylinders
    enumeration (fun a => (hEnumeration.2 a).mp)
  exact zfcModel_internalFiniteCylinderSequences_of_section Z omega cylinders enumeration
    naturalEnumeration hEnumeration hNatural hInverse hSection

end Papers.DixmierSpectra260926319v2.Certificate
