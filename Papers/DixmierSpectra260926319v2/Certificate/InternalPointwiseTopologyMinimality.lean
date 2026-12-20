module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalPointwiseTopologyPresentation

/-!
# Minimality of the represented pointwise topology

Every represented topology containing the cylinders contains all the
finite cylinder intersections. This uses induction on internally
represented sequence lengths and then union closure on the actual
represented family of basic neighborhoods.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

private noncomputable def finiteIntersectionOpenAt {α : Type*}
    (length carrier cylinders opens : α) : MembershipLanguage.Formula α :=
  allOne fun i graph =>
    (internalFunctionGraphIntoFormula (i length) (i cylinders) graph).imp
      (allOne fun j b =>
        (internalSequenceIntersectionFormula (j (i length)) (j (i carrier)) (j graph) b).imp
          (memAt b (j (i opens))))

private theorem realize_finiteIntersectionOpenAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (length carrier cylinders opens : α) :
    (finiteIntersectionOpenAt length carrier cylinders opens).Realize v ↔
      ∀ graph : M.Carrier, IsInternalSequenceIn M (v length) (v cylinders) graph →
        ∀ b : M.Carrier, IsInternalSequenceIntersection M (v length) (v carrier) graph b →
          M.mem b (v opens) := by
  simp only [finiteIntersectionOpenAt, realize_allOne M, Formula.realize_imp, realize_memAt M,
    internalFunctionGraphIntoFormula_realizes M, internalSequenceIntersectionFormula_realizes M,
    Sum.elim_inl, Sum.elim_inr, IsInternalFunctionGraphInto, IsInternalSequenceIn]

/-- The topology contains every represented finite intersection of its opens. -/
theorem zfcModel_internalSequenceIntersection_mem_topology (Z : ZFCModel)
    {omega x cylinders opens n graph b : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hTop : IsInternalTopology Z.1 x opens)
    (hCylindersOpen : InternalSubset Z.1 cylinders opens) (hn : Z.1.mem n omega)
    (hSequence : IsInternalSequenceIn Z.1 n cylinders graph)
    (hInter : IsInternalSequenceIntersection Z.1 n x graph b) :
    Z.1.mem b opens := by
  let formula : MembershipLanguage.Formula (Fin 4) := finiteIntersectionOpenAt 3 0 1 2
  let params : Fin 3 → Z.1.Carrier := ![x, cylinders, opens]
  have hAt (length : Z.1.Carrier) : formula.Realize (Fin.snoc params length) ↔
      ∀ g : Z.1.Carrier, IsInternalSequenceIn Z.1 length cylinders g →
        ∀ d : Z.1.Carrier, IsInternalSequenceIntersection Z.1 length x g d →
          Z.1.mem d opens :=
    realize_finiteIntersectionOpenAt Z.1 (Fin.snoc params length) 3 0 1 2
  have hBase (e : Z.1.Carrier) (hEmpty : Z.1.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    intro g _ d hd
    have hdEq : d = x :=
      Z.2.extensionality d x (internalSequenceIntersection_empty_index Z.1 hEmpty hd)
    exact hdEq.symm ▸ hTop.2.2.1
  have hStep (l s : Z.1.Carrier) (_ : Z.1.mem l omega) (hs : Z.1.IsSuccessor l s)
      (hPrev : formula.Realize (Fin.snoc params l)) : formula.Realize (Fin.snoc params s) := by
    apply (hAt s).mpr
    intro g hG d hd
    obtain ⟨initial, hInitial, hInitialValue⟩ :=
      zfcModel_internalSequence_restrictSuccessor Z hs hG
    obtain ⟨firstInter, hFirstInter⟩ := zfcModel_internalSequenceIntersection Z l x initial
    have hFirstOpen := (hAt l).mp hPrev initial hInitial firstInter hFirstInter
    have hl : Z.1.mem l s := (hs l).mpr (Or.inr rfl)
    obtain ⟨last, entry, he, hp⟩ := hG.1.2.1 l hl
    have hLast : InternalFunctionValue Z.1 g l last := ⟨entry, he, hp⟩
    have hLastOpen := hCylindersOpen last (hG.2 l last hLast)
    obtain ⟨w, hw, hWOpen⟩ := hTop.2.2.2.1 firstInter last hFirstOpen hLastOpen
    have hEq : d = w := Z.2.extensionality d w fun y => by
      refine Iff.trans (hd y) (Iff.trans ?_ (hw y).symm)
      constructor
      · rintro ⟨hyX, hAll⟩
        refine ⟨(hFirstInter y).mpr ⟨hyX, ?_⟩, hAll l hl last hLast⟩
        intro i hi a ha
        exact hAll i ((hs i).mpr (Or.inl hi)) a ((hInitialValue i a).mp ha).2
      · rintro ⟨hyFirst, hyLast⟩
        have ⟨hyX, hAllFirst⟩ := (hFirstInter y).mp hyFirst
        refine ⟨hyX, ?_⟩
        intro i hi a ha
        rcases (hs i).mp hi with hiL | hiEq
        · exact hAllFirst i hiL a ((hInitialValue i a).mpr ⟨hiL, ha⟩)
        · subst i
          obtain ⟨p, hpG, hpPair⟩ := ha
          have haEq : a = last := hG.1.2.2 l a last p entry hpG he hpPair hp
          exact haEq.symm ▸ hyLast
    exact hEq.symm ▸ hWOpen
  exact (hAt n).mp (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep n hn)
    graph hSequence b hInter

/-- Any represented topology containing the evaluation cylinders contains the pointwise opens. -/
theorem zfcModel_internalPointwiseTopology_least (Z : ZFCModel)
    {omega states coordinates scalarOpens opens candidate : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega)
    (hPointwise : IsInternalPointwiseTopologyPresentation Z.1 omega states coordinates scalarOpens opens)
    (hCandidate : IsInternalTopology Z.1 states candidate)
    (hEvaluationOpen : ∀ a scalarOpen c : Z.1.Carrier,
      Z.1.mem a coordinates → Z.1.mem scalarOpen scalarOpens →
      IsInternalEvaluationCylinder Z.1 states a scalarOpen c → Z.1.mem c candidate) :
    InternalSubset Z.1 opens candidate := by
  obtain ⟨cylinders, basis, hC, hB, hOpens⟩ := hPointwise
  have hCylindersOpen : InternalSubset Z.1 cylinders candidate := by
    intro c hc
    obtain ⟨a, ha, scalarOpen, hScalar, hCylinder⟩ := (hC c).mp hc
    exact hEvaluationOpen a scalarOpen c ha hScalar hCylinder
  have hBasisOpen : InternalSubset Z.1 basis candidate := by
    intro b hb
    obtain ⟨n, hn, graph, hSeq, hInter⟩ := (hB b).mp hb
    exact zfcModel_internalSequenceIntersection_mem_topology Z hOmega hCandidate
      hCylindersOpen hn hSeq hInter
  intro u hu
  obtain ⟨covered, hCovered, hUnion⟩ :=
    zfcModel_internalOpenFromBasis_union Z ((hOpens u).mp hu)
  have hCoveredOpen : InternalSubset Z.1 covered candidate :=
    fun b hb => hBasisOpen b ((hCovered b).mp hb).1
  obtain ⟨w, hw, hWOpen⟩ := hCandidate.2.2.2.2 covered hCoveredOpen
  have hEq : u = w := Z.2.extensionality u w fun y => (hUnion y).trans (hw y).symm
  exact hEq.symm ▸ hWOpen

end Papers.DixmierSpectra260926319v2.Certificate
