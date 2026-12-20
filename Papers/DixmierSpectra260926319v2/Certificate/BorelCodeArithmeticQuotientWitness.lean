module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticQuotientCounterexamples

/-!
# The arithmetic matrix for a coded quotient witness

Membership witnesses turn ambient real points into carrier points.
Truth and table readings then give exactly the fields of the existing
raw witness structure.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

local notation "Baire" => (ℕ → ℕ)

variable {X Y : Set Baire}

private theorem carrierHasTrueBit {S : Set Baire} {code : Baire}
    (h : Represents baireGenerator code S) (x : S) :
    HasCodeBit baireGenerator code x.val 1 :=
  (hasCodeBit_one_iff h x.val).mpr x.property

private def pointInCarrier {S : Set Baire} {code x truth : Baire}
    (h : Represents baireGenerator code S)
    (hBit : TruthValueAt baireGenerator code x truth 1) : S :=
  ⟨x, (hasCodeBit_one_iff h x).mp ⟨truth, hBit⟩⟩

private def assignSlots (entries : List (Fin 13 × Baire)) (slot : Fin 13) : Baire :=
  (entries.lookup slot).getD (fun _ => 0)

local macro "realize_quotient_failure" : tactic =>
  `(tactic| simp only [quotientFailureFormula, holds_inf, holds_sup,
    holds_infiniteBranchFormula, holds_coordinateBranchFormula, holds_pointBitFormula,
    holds_pairBitFormula, holds_tableRowCounterexampleFormula, holds_tableReadingFormula,
    Sum.elim_inl, Sum.elim_inr])

/-- Each failed raw condition supplies a realization of its arithmetic
clause, and any clause realization supplies such a failure. -/
theorem rawQuotientWitnessTests_iff_no_arithmetic_failure (codes : QuotientReal → Baire)
    (hX : Represents baireGenerator (codes .sourceCarrier) X)
    (hY : Represents baireGenerator (codes .targetCarrier) Y) :
    RawQuotientWitnessTests baireGenerator (baireCarrierGenerator X) (baireCarrierGenerator Y)
        (baireCarrierPairGenerator X X) (baireCarrierPairGenerator Y Y)
        (codes .sourceCarrier) (codes .targetCarrier) (codes .sourceRelation) (codes .targetRelation)
        (codes .image) (codes .forward) (codes .backward) ↔
      ∀ (slots : Fin 13 → Baire) (failure : QuotientFailure),
        ¬ Holds (Sum.elim codes slots) (quotientFailureFormula failure) Fin.elim0 := by
  constructor
  · intro h slots failure hBad
    cases failure <;>
      simp only [quotientFailureFormula, holds_inf, holds_sup, holds_infiniteBranchFormula,
        holds_coordinateBranchFormula, holds_pointBitFormula, holds_pairBitFormula,
        holds_tableRowCounterexampleFormula, holds_tableReadingFormula,
        Sum.elim_inl, Sum.elim_inr] at hBad
    case imageBranch =>
      exact h.imageValid (slots 0) hBad
    case forwardBranch =>
      obtain ⟨row, cell, hBranch⟩ := hBad
      exact h.forwardValid row cell (slots 0) hBranch
    case backwardBranch =>
      obtain ⟨row, cell, hBranch⟩ := hBad
      exact h.backwardValid row cell (slots 0) hBranch
    case forwardRow =>
      obtain ⟨guard, row, hTable, hRow⟩ := hBad
      exact h.forwardRows ⟨pointInCarrier hX guard, slots 8, row, hTable, hRow⟩
    case backwardRow =>
      obtain ⟨guard, hImage, row, hTable, hRow⟩ := hBad
      exact h.backwardRows
        ⟨pointInCarrier hY guard, slots 8, row, ⟨slots 10, hImage⟩, hTable, hRow⟩
    case forwardRange =>
      obtain ⟨guard, hReading, hOutside⟩ := hBad
      exact h.forwardRange
        ⟨pointInCarrier hX guard, slots 1, ⟨slots 8, hReading⟩, ⟨slots 10, hOutside⟩⟩
    case backwardRange =>
      obtain ⟨guard, hImage, hReading, hOutside⟩ := hBad
      exact h.backwardRange ⟨pointInCarrier hY guard, slots 1, ⟨slots 10, hImage⟩,
        ⟨slots 8, hReading⟩, ⟨slots 11, hOutside⟩⟩
    case outsideImage =>
      obtain ⟨guardX, guardY, hReading, hOutside⟩ := hBad
      exact h.intoImage ⟨pointInCarrier hX guardX, pointInCarrier hY guardY,
        ⟨slots 8, hReading⟩, ⟨slots 10, hOutside⟩⟩
    case saturation =>
      obtain ⟨guardY, guardZ, hRel, hInside, hOutside⟩ := hBad
      exact h.saturated ⟨pointInCarrier hY guardY, pointInCarrier hY guardZ,
        ⟨slots 12, hRel⟩, ⟨slots 10, hInside⟩, ⟨slots 11, hOutside⟩⟩
    case reduction =>
      obtain ⟨guardX, guardX', guardY, guardY', hReading, hReading', hDisagreement⟩ := hBad
      refine h.reduces ⟨pointInCarrier hX guardX, pointInCarrier hX guardX',
        pointInCarrier hY guardY, pointInCarrier hY guardY',
        ⟨slots 8, hReading⟩, ⟨slots 9, hReading'⟩, ?_⟩
      rcases hDisagreement with ⟨hSource, hTarget⟩ | ⟨hSource, hTarget⟩
      · exact Or.inl ⟨⟨slots 10, hSource⟩, ⟨slots 11, hTarget⟩⟩
      · exact Or.inr ⟨⟨slots 10, hSource⟩, ⟨slots 11, hTarget⟩⟩
    case inverseAfterForward =>
      obtain ⟨guardX, guardY, guardZ, hImage, hForward, hBackward, hRel⟩ := hBad
      exact h.inverseAfterForward ⟨pointInCarrier hX guardX, pointInCarrier hY guardY,
        pointInCarrier hX guardZ, ⟨slots 10, hImage⟩, ⟨slots 8, hForward⟩, ⟨slots 9, hBackward⟩,
        ⟨slots 11, hRel⟩⟩
    case forwardAfterInverse =>
      obtain ⟨guardY, guardX, guardZ, hImage, hBackward, hForward, hRel⟩ := hBad
      exact h.forwardAfterInverse ⟨pointInCarrier hY guardY, pointInCarrier hX guardX,
        pointInCarrier hY guardZ, ⟨slots 10, hImage⟩, ⟨slots 8, hBackward⟩, ⟨slots 9, hForward⟩,
        ⟨slots 11, hRel⟩⟩
  · intro h
    refine
      { imageValid := ?_, forwardValid := ?_, backwardValid := ?_, forwardRows := ?_,
        backwardRows := ?_, forwardRange := ?_, backwardRange := ?_, intoImage := ?_,
        saturated := ?_, reduces := ?_, inverseAfterForward := ?_, forwardAfterInverse := ?_ }
    · intro branch hBranch
      apply h (assignSlots [(0, branch)]) .imageBranch
      realize_quotient_failure
      exact hBranch
    · intro row cell branch hBranch
      apply h (assignSlots [(0, branch)]) .forwardBranch
      realize_quotient_failure
      exact ⟨row, cell, hBranch⟩
    · intro row cell branch hBranch
      apply h (assignSlots [(0, branch)]) .backwardBranch
      realize_quotient_failure
      exact ⟨row, cell, hBranch⟩
    · rintro ⟨x, table, row, hTable, hRow⟩
      obtain ⟨gx, hx⟩ := carrierHasTrueBit hX x
      apply h (assignSlots [(0, x.val), (4, gx), (8, table)]) .forwardRow
      realize_quotient_failure
      exact ⟨hx, row, hTable, hRow⟩
    · rintro ⟨y, table, row, ⟨image, hImage⟩, hTable, hRow⟩
      obtain ⟨gy, hy⟩ := carrierHasTrueBit hY y
      apply h (assignSlots [(0, y.val), (4, gy), (8, table), (10, image)]) .backwardRow
      realize_quotient_failure
      exact ⟨hy, hImage, row, hTable, hRow⟩
    · rintro ⟨x, output, ⟨table, hTable⟩, ⟨out, hOut⟩⟩
      obtain ⟨gx, hx⟩ := carrierHasTrueBit hX x
      apply h (assignSlots [(0, x.val), (1, output), (4, gx), (8, table), (10, out)]) .forwardRange
      realize_quotient_failure
      exact ⟨hx, hTable, hOut⟩
    · rintro ⟨y, output, ⟨image, hImage⟩, ⟨table, hTable⟩, ⟨out, hOut⟩⟩
      obtain ⟨gy, hy⟩ := carrierHasTrueBit hY y
      apply h (assignSlots [(0, y.val), (1, output), (4, gy), (8, table), (10, image), (11, out)])
        .backwardRange
      realize_quotient_failure
      exact ⟨hy, hImage, hTable, hOut⟩
    · rintro ⟨x, y, ⟨table, hTable⟩, ⟨out, hOut⟩⟩
      obtain ⟨gx, hx⟩ := carrierHasTrueBit hX x
      obtain ⟨gy, hy⟩ := carrierHasTrueBit hY y
      apply h (assignSlots [(0, x.val), (1, y.val), (4, gx), (5, gy), (8, table), (10, out)])
        .outsideImage
      realize_quotient_failure
      exact ⟨hx, hy, hTable, hOut⟩
    · rintro ⟨y, z, ⟨rel, hRel⟩, ⟨image, hImage⟩, ⟨out, hOut⟩⟩
      obtain ⟨gy, hy⟩ := carrierHasTrueBit hY y
      obtain ⟨gz, hz⟩ := carrierHasTrueBit hY z
      apply h (assignSlots [(0, y.val), (1, z.val), (4, gy), (5, gz), (10, image), (11, out),
        (12, rel)]) .saturation
      realize_quotient_failure
      exact ⟨hy, hz, hRel, hImage, hOut⟩
    · rintro ⟨x, x', y, y', ⟨table, hTable⟩, ⟨table', hTable'⟩, hDisagreement⟩
      obtain ⟨gx, hx⟩ := carrierHasTrueBit hX x
      obtain ⟨gx', hx'⟩ := carrierHasTrueBit hX x'
      obtain ⟨gy, hy⟩ := carrierHasTrueBit hY y
      obtain ⟨gy', hy'⟩ := carrierHasTrueBit hY y'
      let entries : List (Fin 13 × Baire) := [(0, x.val), (1, x'.val), (2, y.val), (3, y'.val),
        (4, gx), (5, gx'), (6, gy), (7, gy'), (8, table), (9, table')]
      rcases hDisagreement with ⟨⟨source, hSource⟩, ⟨target, hTarget⟩⟩ |
        ⟨⟨source, hSource⟩, ⟨target, hTarget⟩⟩
      · apply h (assignSlots (entries ++ [(10, source), (11, target)])) .reduction
        realize_quotient_failure
        exact ⟨hx, hx', hy, hy', hTable, hTable', Or.inl ⟨hSource, hTarget⟩⟩
      · apply h (assignSlots (entries ++ [(10, source), (11, target)])) .reduction
        realize_quotient_failure
        exact ⟨hx, hx', hy, hy', hTable, hTable', Or.inr ⟨hSource, hTarget⟩⟩
    · rintro ⟨x, y, z, ⟨image, hImage⟩, ⟨forward, hForward⟩, ⟨backward, hBackward⟩, ⟨rel, hRel⟩⟩
      obtain ⟨gx, hx⟩ := carrierHasTrueBit hX x
      obtain ⟨gy, hy⟩ := carrierHasTrueBit hY y
      obtain ⟨gz, hz⟩ := carrierHasTrueBit hX z
      apply h (assignSlots [(0, x.val), (1, y.val), (2, z.val), (4, gx), (5, gy), (6, gz),
        (8, forward), (9, backward), (10, image), (11, rel)]) .inverseAfterForward
      realize_quotient_failure
      exact ⟨hx, hy, hz, hImage, hForward, hBackward, hRel⟩
    · rintro ⟨y, x, z, ⟨image, hImage⟩, ⟨backward, hBackward⟩, ⟨forward, hForward⟩, ⟨rel, hRel⟩⟩
      obtain ⟨gy, hy⟩ := carrierHasTrueBit hY y
      obtain ⟨gx, hx⟩ := carrierHasTrueBit hX x
      obtain ⟨gz, hz⟩ := carrierHasTrueBit hY z
      apply h (assignSlots [(0, y.val), (1, x.val), (2, z.val), (4, gy), (5, gx), (6, gz),
        (8, backward), (9, forward), (10, image), (11, rel)]) .forwardAfterInverse
      realize_quotient_failure
      exact ⟨hy, hx, hz, hImage, hBackward, hForward, hRel⟩

/-- The raw witness conditions are one universal real quantifier over a
number formula, with the presentation and witness codes supplied. -/
theorem rawQuotientWitnessTests_iff_forall_packed (codes : QuotientReal → Baire)
    (hX : Represents baireGenerator (codes .sourceCarrier) X)
    (hY : Represents baireGenerator (codes .targetCarrier) Y) :
    RawQuotientWitnessTests baireGenerator (baireCarrierGenerator X) (baireCarrierGenerator Y)
        (baireCarrierPairGenerator X X) (baireCarrierPairGenerator Y Y)
        (codes .sourceCarrier) (codes .targetCarrier) (codes .sourceRelation) (codes .targetRelation)
        (codes .image) (codes .forward) (codes .backward) ↔
      ∀ witness : Baire, Holds (Sum.elim codes (fun _ : Unit => witness))
        packedQuotientWitnessFormula Fin.elim0 :=
  (rawQuotientWitnessTests_iff_no_arithmetic_failure codes hX hY).trans
    (forall_holds_packedQuotientWitnessFormula_iff codes).symm

/-- Assign the presentation and proposed witness reals to the matrix. -/
def quotientCodeParameters (rX rY rE rR image forward backward : Baire) : QuotientReal → Baire
  | .sourceCarrier => rX
  | .targetCarrier => rY
  | .sourceRelation => rE
  | .targetRelation => rR
  | .image => image
  | .forward => forward
  | .backward => backward

/-- With the presentation codes fixed, existence of a coded witness
has three existential real variables followed by one universal real
variable over the displayed first-order number formula. -/
theorem nonempty_codedQuotientWitness_iff_exists_forall_packed
    [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    {rX rY rE rR : Baire}
    (hX : Represents baireGenerator rX X) (hY : Represents baireGenerator rY Y)
    (hE : Represents (baireCarrierPairGenerator X X) rE {p | P.relation.r p.1 p.2})
    (hR : Represents (baireCarrierPairGenerator Y Y) rR {p | R.relation.r p.1 p.2}) :
    Nonempty (CodedQuotientEmbeddingWitness P R (baireCarrierGenerator X) (baireCarrierGenerator Y)) ↔
      ∃ image forward backward : Baire, ∀ witness : Baire,
        Holds (Sum.elim (quotientCodeParameters rX rY rE rR image forward backward)
          (fun _ : Unit => witness)) packedQuotientWitnessFormula Fin.elim0 := by
  have atCodes (image forward backward : Baire) :
      (∃ w : CodedQuotientEmbeddingWitness P R (baireCarrierGenerator X) (baireCarrierGenerator Y),
        w.imageCode = image ∧ w.forward.real = forward ∧ w.backward.real = backward) ↔
      ∀ witness : Baire,
        Holds (Sum.elim (quotientCodeParameters rX rY rE rR image forward backward)
          (fun _ : Unit => witness)) packedQuotientWitnessFormula Fin.elim0 := by
    exact (rawQuotientWitnessTests_iff_exists P R hX hY hE hR).symm.trans
      (rawQuotientWitnessTests_iff_forall_packed
        (quotientCodeParameters rX rY rE rR image forward backward) hX hY)
  constructor
  · rintro ⟨w⟩
    exact ⟨w.imageCode, w.forward.real, w.backward.real, (atCodes _ _ _).mp ⟨w, rfl, rfl, rfl⟩⟩
  · rintro ⟨image, forward, backward, h⟩
    obtain ⟨w, _, _, _⟩ := (atCodes image forward backward).mpr h
    exact ⟨w⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
