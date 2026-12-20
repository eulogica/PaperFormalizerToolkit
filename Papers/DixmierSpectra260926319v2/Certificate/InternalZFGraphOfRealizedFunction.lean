module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceIndexing
public import Toolkit.Foundations.SetTheory.ModelZFCollection
public import Toolkit.Foundations.SetTheory.ModelZFKuratowskiPair

/-!
# Represented maps in ZF

Replacement applied to the unique ordered pair of each input and its
value constructs the graph of a formula-defined function. The graph
of a composition follows from its membership-language formula.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF
  (SatisfiesZF replacementImageWithParams kuratowskiPair_exists kuratowskiPair_unique
    kuratowskiPair_injective)

private noncomputable def zfPairOutputFormula {n : ℕ}
    (relation : MembershipLanguage.Formula (Fin (n + 2))) :
    MembershipLanguage.Formula (Fin (n + 2)) :=
  exOne fun inj b => pairAt (inj (Fin.last n).castSucc) b (inj (Fin.last (n + 1))) ⊓
    relation.relabel (Fin.snoc (fun j : Fin (n + 1) => inj j.castSucc) b)

private theorem zfPairOutputFormula_realizes {n : ℕ} (M : MembershipModel)
    (relation : MembershipLanguage.Formula (Fin (n + 2)))
    (params : Fin n → M.Carrier) (a p : M.Carrier) :
    (zfPairOutputFormula relation).Realize (Fin.snoc (Fin.snoc params a) p) ↔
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
  simp only [zfPairOutputFormula, realize_exOne M, Formula.realize_inf, realize_pairAt M,
    Formula.realize_relabel, hValuation, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc,
    Fin.snoc_last]

/-- Collect the ordered pairs of a uniquely realized map by internal Replacement. -/
theorem zfModel_graphOfRealizedFunction {n : ℕ} (M : MembershipModel) (hZF : SatisfiesZF M)
    (domain : M.Carrier) (relation : MembershipLanguage.Formula (Fin (n + 2)))
    (params : Fin n → M.Carrier) (R : M.Carrier → M.Carrier → Prop)
    (hRelation : ∀ a b, relation.Realize (Fin.snoc (Fin.snoc params a) b) ↔ R a b)
    (hFunction : ∀ a, M.mem a domain → ∃! b, R a b) :
    ∃ graph, IsFunctionGraphOn M domain graph ∧
      ∀ a b, InternalFunctionValue M graph a b ↔ M.mem a domain ∧ R a b := by
  have hPairReal (a p : M.Carrier) :
      (zfPairOutputFormula relation).Realize (Fin.snoc (Fin.snoc params a) p) ↔
        ∃ b, M.IsKuratowskiPair a b p ∧ R a b := by
    simp only [zfPairOutputFormula_realizes M, hRelation]
  have hPairFunction (a : M.Carrier) (ha : M.mem a domain) :
      ∃! p, (zfPairOutputFormula relation).Realize (Fin.snoc (Fin.snoc params a) p) := by
    obtain ⟨b, hb, hUnique⟩ := hFunction a ha
    obtain ⟨p, hp⟩ := kuratowskiPair_exists M hZF a b
    refine ⟨p, (hPairReal a p).mpr ⟨b, hp, hb⟩, ?_⟩
    intro q hq
    obtain ⟨c, hqc, hc⟩ := (hPairReal a q).mp hq
    have hEq : c = b := hUnique c hc
    subst c
    exact kuratowskiPair_unique M hZF hqc hp
  obtain ⟨graph, hGraph⟩ := replacementImageWithParams M hZF (zfPairOutputFormula relation)
    params domain hPairFunction
  have hEntry (p : M.Carrier) : M.mem p graph ↔
      ∃ a b, M.mem a domain ∧ M.IsKuratowskiPair a b p ∧ R a b := by
    constructor
    · intro hp
      obtain ⟨a, ha, hReal⟩ := (hGraph p).mp hp
      obtain ⟨b, hp, hb⟩ := (hPairReal a p).mp hReal
      exact ⟨a, b, ha, hp, hb⟩
    · rintro ⟨a, b, ha, hp, hb⟩
      exact (hGraph p).mpr ⟨a, ha, (hPairReal a p).mpr ⟨b, hp, hb⟩⟩
  have hValue (a b : M.Carrier) :
      InternalFunctionValue M graph a b ↔ M.mem a domain ∧ R a b := by
    constructor
    · rintro ⟨p, hp, hpPair⟩
      obtain ⟨a', b', ha', hpPair', hb'⟩ := (hEntry p).mp hp
      obtain ⟨rfl, rfl⟩ := kuratowskiPair_injective M hZF hpPair hpPair'
      exact ⟨ha', hb'⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨p, hp⟩ := kuratowskiPair_exists M hZF a b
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

private theorem zfGraphValue_mem_domain (M : MembershipModel) (hZF : SatisfiesZF M)
    {d graph i a : M.Carrier}
    (hGraph : IsFunctionGraphOn M d graph) (ha : InternalFunctionValue M graph i a) :
    M.mem i d := by
  obtain ⟨p, hp, hep⟩ := ha
  obtain ⟨j, _, hj, heq⟩ := hGraph.1 p hp
  exact (kuratowskiPair_injective M hZF hep heq).1.symm ▸ hj

/-- Compose two represented graphs with a common intermediate carrier. -/
theorem zfModel_internalSequenceComposition (M : MembershipModel) (hZF : SatisfiesZF M)
    {domain middle codomain left right : M.Carrier}
    (hLeft : IsInternalSequenceIn M domain middle left)
    (hRight : IsInternalSequenceIn M middle codomain right) :
    ∃ graph, IsInternalSequenceIn M domain codomain graph ∧
      ∀ a b, InternalFunctionValue M graph a b ↔ InternalCompositionValue M left right a b := by
  have hFunction (a : M.Carrier) (ha : M.mem a domain) :
      ∃! b, InternalCompositionValue M left right a b := by
    obtain ⟨c, hc⟩ : ∃ c, InternalFunctionValue M left a c := hLeft.1.2.1 a ha
    obtain ⟨b, hb⟩ : ∃ b, InternalFunctionValue M right c b :=
      hRight.1.2.1 c (hLeft.2 a c hc)
    refine ⟨b, ⟨c, hc, hb⟩, ?_⟩
    rintro b' ⟨c', hc', hb'⟩
    have hEq := graphValue_unique M hLeft.1 hc' hc
    subst c'
    exact graphValue_unique M hRight.1 hb' hb
  let formula : MembershipLanguage.Formula (Fin 4) := internalCompositionValueFormula 0 1 2 3
  let params : Fin 2 → M.Carrier := ![left, right]
  obtain ⟨graph, hGraph, hValue⟩ := zfModel_graphOfRealizedFunction M hZF domain formula params
    (InternalCompositionValue M left right)
    (fun a b => internalCompositionValueFormula_realizes M
      (Fin.snoc (Fin.snoc params a) b) 0 1 2 3) hFunction
  refine ⟨graph, ⟨hGraph, ?_⟩, ?_⟩
  · intro a b h
    obtain ⟨c, _, hc⟩ := ((hValue a b).mp h).2
    exact hRight.2 c b hc
  · intro a b
    refine (hValue a b).trans ⟨And.right, ?_⟩
    rintro ⟨c, hc, hb⟩
    exact ⟨zfGraphValue_mem_domain M hZF hLeft.1 hc, c, hc, hb⟩

/-- The represented composition of two represented injections is an injection. -/
theorem zfModel_internalInjection_comp (M : MembershipModel) (hZF : SatisfiesZF M)
    {domain middle codomain left right : M.Carrier}
    (hLeft : IsInternalInjection M domain middle left)
    (hRight : IsInternalInjection M middle codomain right) :
    ∃ graph, IsInternalInjection M domain codomain graph := by
  obtain ⟨graph, hGraph, hLookup⟩ := zfModel_internalSequenceComposition M hZF
    (domain := domain) (middle := middle) (codomain := codomain) (left := left) (right := right)
    ⟨hLeft.1, hLeft.2.1⟩ ⟨hRight.1, hRight.2.1⟩
  refine ⟨graph, hGraph.1, hGraph.2, ?_⟩
  intro x y output hx hy
  obtain ⟨a, hxa, ha⟩ := (hLookup x output).mp hx
  obtain ⟨b, hyb, hb⟩ := (hLookup y output).mp hy
  have hab := hRight.2.2 a b output ha hb
  subst b
  exact hLeft.2.2 x y a hxa hyb

end Papers.DixmierSpectra260926319v2.Certificate
