module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticWitnessPacking
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTransitiveReals
public import Papers.DixmierSpectra260926319v2.Certificate.RelativeConstructibleReal

/-!
# Extracting a slot of a packed real inside a transitive model

Replacement over omega produces the graph of the selected slot. Its
literal membership formula reads the contained natural-pairing graph
and then the contained packed graph.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open FirstOrder
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics

universe u
variable {carrier : Set ZFSet.{u}}

private noncomputable def slotEntryFormula : MemFormula (Fin 6) :=
  existsNumbers (0 : Fin 6)
    (binaryGraphAt (.inl 1) (.inl 3) (.inl 4) (.inr (0 : Fin 2)) ⊓
      (unaryGraphAt (.inl 2) (.inr 0) (.inr 1) ⊓
        orderedPairAt (.inl 4) (.inr 1) (.inl 5)))

private noncomputable def slotEntryBounded : MembershipLanguage.BoundedFormula Empty 6 :=
  Language.BoundedFormula.relabel (Sum.inr : Fin 6 → Empty ⊕ Fin 6) slotEntryFormula

private theorem slotEntryBounded_realizes (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) (hPair : binarySetGraph Nat.pair ∈ carrier)
    (witness : ContainedBaire carrier) (i n : ℕ) (z : carrier) :
    let N := standardOmegaOfTransitive carrier hTrans hOmega
    (setMembershipModel carrier).realizesBounded slotEntryBounded
      (Fin.snoc (Fin.snoc ![N.omega, ⟨binarySetGraph Nat.pair, hPair⟩,
        ⟨unarySetGraph witness.val, witness.property⟩, N.numeral i] (N.numeral n)) z) ↔
      z.val = ZFSet.pair (setNumeral n) (setNumeral (witness.val (Nat.pair i n))) := by
  let M := setMembershipModel carrier
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  let p : carrier := ⟨binarySetGraph Nat.pair, hPair⟩
  let w : carrier := ⟨unarySetGraph witness.val, witness.property⟩
  let V : Fin 6 → carrier := Fin.snoc (Fin.snoc ![N.omega, p, w, N.numeral i] (N.numeral n)) z
  letI := M.instMembershipLanguageStructure
  change M.realizesBounded slotEntryBounded V ↔ _
  refine (Language.Formula.realize_relabel_sumInr slotEntryFormula).trans ?_
  rw [slotEntryFormula, existsNumbers_realizes N V (omega := 0) rfl]
  simp only [Language.Formula.realize_inf, binaryGraphAt_realizes M, unaryGraphAt_realizes M,
    orderedPairAt_realizes M]
  change (∃ ns : Fin 2 → ℕ,
    ReadsBinaryNumberGraph M p (N.numeral i) (N.numeral n) (N.numeral (ns 0)) ∧
    ReadsUnaryNumberGraph M w (N.numeral (ns 0)) (N.numeral (ns 1)) ∧
    IsKuratowskiPair M (N.numeral n) (N.numeral (ns 1)) z) ↔ _
  constructor
  · rintro ⟨ns, hFirst, hSecond, hz⟩
    have hk := (readsBinarySetGraph_iff hTrans hOmega Nat.pair hPair i n (ns 0)).1 hFirst
    have hj := (readsUnarySetGraph_iff hTrans hOmega witness.val witness.property
      (ns 0) (ns 1)).1 hSecond
    have he := (model_kuratowskiPair_iff hTrans (N.numeral n) (N.numeral (ns 1)) z).1 hz
    change z.val = ZFSet.pair (setNumeral n) (setNumeral (ns 1)) at he
    simpa only [← hj, ← hk] using he
  · intro hz
    refine ⟨![Nat.pair i n, witness.val (Nat.pair i n)], ?_, ?_, ?_⟩
    · exact (readsBinarySetGraph_iff hTrans hOmega Nat.pair hPair i n _).2 rfl
    · exact (readsUnarySetGraph_iff hTrans hOmega witness.val witness.property _ _).2 rfl
    · exact (model_kuratowskiPair_iff hTrans (N.numeral n)
        (N.numeral (witness.val (Nat.pair i n))) z).2 hz

/-- Each selected slot of a contained packed real has its own graph in
the transitive ZFC carrier. -/
theorem unpackRealTuple_graph_mem (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier)
    (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    (hPair : binarySetGraph Nat.pair ∈ carrier) (witness : ContainedBaire carrier)
    {k : ℕ} (i : Fin k) : unarySetGraph (unpackRealTuple witness.val i) ∈ carrier := by
  let M := setMembershipModel carrier
  let N := standardOmegaOfTransitive carrier hTrans hOmega
  let params : Fin 4 → carrier := ![N.omega, ⟨binarySetGraph Nat.pair, hPair⟩,
    ⟨unarySetGraph witness.val, witness.property⟩, N.numeral i.val]
  let entry (n : ℕ) : carrier :=
    ⟨ZFSet.pair (setNumeral n) (setNumeral (witness.val (Nat.pair i.val n))),
      pair_mem_transitiveZFC hTrans hZFC (N.numeral n).property
        (N.numeral (witness.val (Nat.pair i.val n))).property⟩
  have hEntry (n : ℕ) (z : carrier) :
      M.realizesBounded slotEntryBounded (Fin.snoc (Fin.snoc params (N.numeral n)) z) ↔ z = entry n := by
    exact (slotEntryBounded_realizes hTrans hOmega hPair witness i.val n z).trans
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hUnique (x : carrier) (hx : M.mem x N.omega) :
      ∃! y, M.realizesBounded slotEntryBounded (Fin.snoc (Fin.snoc params x) y) := by
    obtain ⟨n, rfl⟩ := N.covers_omega x hx
    exact ⟨entry n, (hEntry n (entry n)).2 rfl, fun y hy => (hEntry n y).1 hy⟩
  obtain ⟨out, hOut⟩ := hZFC.replacement slotEntryBounded params N.omega hUnique
  have hEq : out.val = unarySetGraph (unpackRealTuple witness.val i) := by
    apply ZFSet.ext
    intro z
    rw [unarySetGraph, ZFSet.mem_range]
    constructor
    · intro hz
      let z' : carrier := ⟨z, hTrans out.property hz⟩
      obtain ⟨x, hx, hφ⟩ := (hOut z').1 hz
      obtain ⟨n, rfl⟩ := N.covers_omega x hx
      exact ⟨n, congrArg Subtype.val ((hEntry n z').1 hφ).symm⟩
    · rintro ⟨n, rfl⟩
      exact (hOut (entry n)).2 ⟨N.numeral n, N.numeral_mem n, (hEntry n (entry n)).2 rfl⟩
  rw [← hEq]
  exact out.property

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
