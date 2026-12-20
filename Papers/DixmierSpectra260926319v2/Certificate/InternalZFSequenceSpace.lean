module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax
public import Papers.DixmierSpectra260926319v2.Certificate.InternalCartesianProduct
public import Toolkit.Foundations.SetTheory.ModelZFCollection

/-!
# Represented sequence spaces in semantic ZF

Two Power Set applications bound the Kuratowski square of the union of the
factors. Separation gives the square, then the mixed product. The represented
sequence space is the family of function graphs in the power set of that
product, filtered by the existing membership-language formula.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF separateMembershipFormula)
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
  (productPairFormula productPairFormula_realizes)

private theorem zfSequenceSpace_pair_mem_doublePower (M : MembershipModel)
    {domain ps pps x y entry : M.Carrier} (hPower : M.IsPowerSet domain ps)
    (hDoublePower : M.IsPowerSet ps pps) (hx : M.mem x domain) (hy : M.mem y domain)
    (hEntry : M.IsKuratowskiPair x y entry) : M.mem entry pps := by
  obtain ⟨singleton, unordered, hSingleton, hUnordered, hPair⟩ := hEntry
  have hSingletonMem : M.mem singleton ps := by
    apply (hPower singleton).mpr
    intro z hz
    exact ((hSingleton z).mp hz).symm ▸ hx
  have hUnorderedMem : M.mem unordered ps := by
    apply (hPower unordered).mpr
    intro z hz
    rcases (hUnordered z).mp hz with hzx | hzy
    · exact hzx.symm ▸ hx
    · exact hzy.symm ▸ hy
  apply (hDoublePower entry).mpr
  intro z hz
  rcases (hPair z).mp hz with hzs | hzu
  · exact hzs.symm ▸ hSingletonMem
  · exact hzu.symm ▸ hUnorderedMem

private theorem zfSequenceSpace_kuratowskiSquare (M : MembershipModel)
    (hZF : SatisfiesZF M) (domain : M.Carrier) :
    ∃ square, IsInternalCartesianProduct M domain domain square := by
  obtain ⟨ps, hPower⟩ := hZF.power_set domain
  obtain ⟨pps, hDoublePower⟩ := hZF.power_set ps
  let params : Fin 1 → M.Carrier := ![domain]
  obtain ⟨square, hSquare⟩ :=
    separateMembershipFormula M hZF productPairFormula params pps
  refine ⟨square, fun entry ↦ ?_⟩
  have hIndex : Fin.snoc params entry = ![domain, entry] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  have hAt : productPairFormula.Realize (Fin.snoc params entry) ↔
      ∃ x y, M.mem x domain ∧ M.mem y domain ∧ M.IsKuratowskiPair x y entry := by
    rw [hIndex]
    exact productPairFormula_realizes M domain entry
  refine ⟨fun h ↦ hAt.mp ((hSquare entry).mp h).2, ?_⟩
  rintro ⟨x, y, hx, hy, hPair⟩
  exact (hSquare entry).mpr
    ⟨zfSequenceSpace_pair_mem_doublePower M hPower hDoublePower hx hy hPair,
      hAt.mpr ⟨x, y, hx, hy, hPair⟩⟩

private noncomputable def zfSequenceSpace_cartesianMemberAt {α : Type*}
    (a b entry : α) : MembershipLanguage.Formula α :=
  exOne fun i x => exOne fun j y =>
    memAt (j x) (j (i a)) ⊓ (memAt y (j (i b)) ⊓ pairAt (j x) y (j (i entry)))

private theorem zfSequenceSpace_cartesianMemberAt_realizes {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier) (a b entry : α) :
    (zfSequenceSpace_cartesianMemberAt a b entry).Realize v ↔
      ∃ x y, M.mem x (v a) ∧ M.mem y (v b) ∧ M.IsKuratowskiPair x y (v entry) := by
  simp only [zfSequenceSpace_cartesianMemberAt, realize_exOne M, Formula.realize_inf,
    realize_memAt M, realize_pairAt M, Sum.elim_inl, Sum.elim_inr]

/-- The mixed product is separated from the Cartesian square of the union in semantic ZF. -/
theorem zfModel_internalCartesianProduct (M : MembershipModel) (hZF : SatisfiesZF M)
    (a b : M.Carrier) : ∃ product, IsInternalCartesianProduct M a b product := by
  obtain ⟨factors, hFactors⟩ := hZF.pairing a b
  obtain ⟨union, hUnion⟩ := hZF.union factors
  obtain ⟨square, hSquare⟩ := zfSequenceSpace_kuratowskiSquare M hZF union
  let formula : MembershipLanguage.Formula (Fin 3) := zfSequenceSpace_cartesianMemberAt 0 1 2
  let params : Fin 2 → M.Carrier := ![a, b]
  obtain ⟨product, hProduct⟩ := separateMembershipFormula M hZF formula params square
  refine ⟨product, fun entry ↦ ?_⟩
  have hAt : formula.Realize (Fin.snoc params entry) ↔
      ∃ x y, M.mem x a ∧ M.mem y b ∧ M.IsKuratowskiPair x y entry :=
    zfSequenceSpace_cartesianMemberAt_realizes M (Fin.snoc params entry) 0 1 2
  refine ⟨fun h ↦ hAt.mp ((hProduct entry).mp h).2, ?_⟩
  rintro ⟨x, y, hx, hy, hPair⟩
  have hxUnion := (hUnion x).mpr ⟨a, (hFactors a).mpr (Or.inl rfl), hx⟩
  have hyUnion := (hUnion y).mpr ⟨b, (hFactors b).mpr (Or.inr rfl), hy⟩
  exact (hProduct entry).mpr
    ⟨(hSquare entry).mpr ⟨x, y, hxUnion, hyUnion, hPair⟩, hAt.mpr ⟨x, y, hx, hy, hPair⟩⟩

/-- Power Set and Separation collect the sequence graphs from a supplied mixed product. -/
theorem zfModel_internalSequenceSpace_of_cartesianProduct (M : MembershipModel)
    (hZF : SatisfiesZF M) {domain target product : M.Carrier}
    (hProduct : IsInternalCartesianProduct M domain target product) :
    ∃ space, ∀ graph, M.mem graph space ↔ IsInternalSequenceIn M domain target graph := by
  obtain ⟨ps, hPower⟩ := hZF.power_set product
  let formula : MembershipLanguage.Formula (Fin 3) := internalFunctionGraphIntoFormula 0 1 2
  let params : Fin 2 → M.Carrier := ![domain, target]
  obtain ⟨space, hSpace⟩ := separateMembershipFormula M hZF formula params ps
  refine ⟨space, fun graph ↦ ?_⟩
  have hAt : formula.Realize (Fin.snoc params graph) ↔ IsInternalSequenceIn M domain target graph :=
    internalFunctionGraphIntoFormula_realizes M (Fin.snoc params graph) 0 1 2
  refine ⟨fun h ↦ hAt.mp ((hSpace graph).mp h).2, ?_⟩
  intro hGraph
  refine (hSpace graph).mpr ⟨(hPower graph).mpr ?_, hAt.mpr hGraph⟩
  intro entry hEntry
  obtain ⟨x, y, hx, hPair⟩ := hGraph.1.1 entry hEntry
  have hy := hGraph.2 x y ⟨entry, hEntry, hPair⟩
  exact (hProduct entry).mpr ⟨x, y, hx, hy, hPair⟩

/-- Semantic ZF represents all function graphs from the supplied domain into the target. -/
theorem zfModel_internalSequenceSpace (M : MembershipModel) (hZF : SatisfiesZF M)
    (domain target : M.Carrier) :
    ∃ space, ∀ graph, M.mem graph space ↔ IsInternalSequenceIn M domain target graph := by
  obtain ⟨product, hProduct⟩ := zfModel_internalCartesianProduct M hZF domain target
  exact zfModel_internalSequenceSpace_of_cartesianProduct M hZF hProduct

end Papers.DixmierSpectra260926319v2.Certificate
