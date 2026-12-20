module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticWitnessBits
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeAnalyticDownwardAbsoluteness
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodePackedRealClosure
import Mathlib.Tactic.FinCases

/-!
# Downward transfer for the projection of a coded Borel set

A single real codes the second coordinate and the positive truth
assignment. The fixed parameters are the product Borel code and the
first coordinate. The arithmetic matrix reads both witness slots.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Set
open Papers.DixmierSpectra260926319v2.ModelTheory

local notation "Baire" => (ℕ → ℕ)

private def projectionParameters (code point : Baire) : Fin 2 → Baire := ![code, point]

private def pairProjectionBitFormula : Formula (Fin 2 ⊕ Fin 2) 0 :=
  pairBitFormula (.inl 0) (.inr 1) (.inl 1) (.inr 0) 1

private def packedPairProjectionFormula : Formula (Fin 2 ⊕ Unit) 0 :=
  formulaOnPackedWitness pairProjectionBitFormula

private theorem holds_packedPairProjectionFormula (code point packed : Baire) :
    Holds (Sum.elim (projectionParameters code point) (fun _ : Unit => packed))
      packedPairProjectionFormula Fin.elim0 ↔
    TruthValueAt bairePairGenerator code
      (point, unpackRealTuple (k := 2) packed 0) (unpackRealTuple (k := 2) packed 1) 1 := by
  exact (holds_formulaOnPackedWitness (projectionParameters code point) packed
    pairProjectionBitFormula Fin.elim0).trans
    (holds_pairBitFormula (Sum.elim (projectionParameters code point)
      (unpackRealTuple (k := 2) packed)) (.inl 0) (.inr 1) (.inl 1) (.inr 0) 1)

private theorem mem_pairProjection_iff_exists_arithmetic
    {S : Set (Baire × Baire)} {code : Baire} (hCode : Represents bairePairGenerator code S)
    (point : Baire) :
    point ∈ Prod.fst '' S ↔ ∃ packed : Baire,
      Holds (Sum.elim (projectionParameters code point) (fun _ : Unit => packed))
        packedPairProjectionFormula Fin.elim0 := by
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨truth, ht⟩ := (hasCodeBit_one_iff hCode (x, y)).2 hxy
    refine ⟨packRealTuple ![y, truth], (holds_packedPairProjectionFormula _ _ _).2 ?_⟩
    rw [unpackRealTuple_packRealTuple]
    exact ht
  · rintro ⟨packed, hp⟩
    let y := unpackRealTuple (k := 2) packed 0
    have hBit := (holds_packedPairProjectionFormula code point packed).1 hp
    exact ⟨(point, y), (hasCodeBit_one_iff hCode (point, y)).1 ⟨_, hBit⟩, rfl⟩

universe u

/-- If the real code and the first coordinate belong to the transitive
model, a point in the ambient projection has a second coordinate and
positive truth-assignment real in the model. -/
theorem exists_contained_pairProjectionWitness
    {carrier : Set ZFSet.{u}} (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier)
    (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    (hPair : binarySetGraph Nat.pair ∈ carrier)
    {S : Set (Baire × Baire)} {code point : Baire}
    (hCode : Represents bairePairGenerator code S)
    (hCodeIn : unarySetGraph code ∈ carrier) (hPoint : unarySetGraph point ∈ carrier)
    (h : point ∈ Prod.fst '' S) :
    ∃ y truth : ContainedBaire carrier,
      TruthValueAt bairePairGenerator code (point, y.val) truth.val 1 ∧ (point, y.val) ∈ S := by
  have hParams (i : Fin 2) : unarySetGraph (projectionParameters code point i) ∈ carrier := by
    fin_cases i
    · exact hCodeIn
    · exact hPoint
  obtain ⟨packed, hp⟩ := exists_containedBaire_of_exists_arithmetic hTrans hOmega hZFC
    packedPairProjectionFormula (projectionParameters code point) hParams
    ((mem_pairProjection_iff_exists_arithmetic hCode point).1 h)
  let y : ContainedBaire carrier := ⟨unpackRealTuple (k := 2) packed.val 0,
    unpackRealTuple_graph_mem hTrans hOmega hZFC hPair packed 0⟩
  let truth : ContainedBaire carrier := ⟨unpackRealTuple (k := 2) packed.val 1,
    unpackRealTuple_graph_mem hTrans hOmega hZFC hPair packed 1⟩
  have hBit : TruthValueAt bairePairGenerator code (point, y.val) truth.val 1 :=
    (holds_packedPairProjectionFormula code point packed.val).1 hp
  exact ⟨y, truth, hBit, (hasCodeBit_one_iff hCode (point, y.val)).1 ⟨truth.val, hBit⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
