module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticCoordinateTable
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticWitnessBits
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticWitnessPacking

/-!
# The arithmetic counterexamples for a coded quotient witness

The seven code parameters name the two carriers, the two relations,
the proposed image, and the two maps. A counterexample uses the
auxiliary real slots for points, carrier witnesses, tables and truth bits.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

/-- The fixed presentation codes and the three proposed witness codes. -/
inductive QuotientReal where
  | sourceCarrier
  | targetCarrier
  | sourceRelation
  | targetRelation
  | image
  | forward
  | backward

/-- Each clause is a failure of one field of `RawQuotientWitnessTests`. -/
inductive QuotientFailure where
  | imageBranch
  | forwardBranch
  | backwardBranch
  | forwardRow
  | backwardRow
  | forwardRange
  | backwardRange
  | outsideImage
  | saturation
  | reduction
  | inverseAfterForward
  | forwardAfterInverse

def quotientFailures : List QuotientFailure :=
  [.imageBranch, .forwardBranch, .backwardBranch, .forwardRow, .backwardRow,
    .forwardRange, .backwardRange, .outsideImage, .saturation, .reduction,
    .inverseAfterForward, .forwardAfterInverse]

theorem quotientFailure_mem (f : QuotientFailure) : f ∈ quotientFailures := by
  cases f <;> simp [quotientFailures]

abbrev CounterexampleSignature := QuotientReal ⊕ Fin 13

/-- The natural-number formula for the selected counterexample. -/
def quotientFailureFormula (failure : QuotientFailure) : Formula CounterexampleSignature 0 :=
  let bit (c : QuotientReal) (p t : Fin 13) (b : ℕ) :=
    pointBitFormula (Sum.inl c : CounterexampleSignature) (.inr t) (.inr p) b
  let related (c : QuotientReal) (p q t : Fin 13) (b : ℕ) :=
    pairBitFormula (Sum.inl c : CounterexampleSignature) (.inr t) (.inr p) (.inr q) b
  let row (c : QuotientReal) (p t : Fin 13) :=
    tableRowCounterexampleFormula (Sum.inl c : CounterexampleSignature) (.inr t) (.inr p)
  let maps (c : QuotientReal) (p q t : Fin 13) :=
    tableReadingFormula (Sum.inl c : CounterexampleSignature) (.inr t) (.inr p) (.inr q)
  match failure with
  | .imageBranch => infiniteBranchFormula (.inl .image) (.inr 0)
  | .forwardBranch => coordinateBranchFormula (.inl .forward) (.inr 0)
  | .backwardBranch => coordinateBranchFormula (.inl .backward) (.inr 0)
  | .forwardRow => bit .sourceCarrier 0 4 1 ⊓ row .forward 0 8
  | .backwardRow => bit .targetCarrier 0 4 1 ⊓ (bit .image 0 10 1 ⊓ row .backward 0 8)
  | .forwardRange =>
      bit .sourceCarrier 0 4 1 ⊓ (maps .forward 0 1 8 ⊓ bit .targetCarrier 1 10 0)
  | .backwardRange =>
      bit .targetCarrier 0 4 1 ⊓
        (bit .image 0 10 1 ⊓ (maps .backward 0 1 8 ⊓ bit .sourceCarrier 1 11 0))
  | .outsideImage =>
      bit .sourceCarrier 0 4 1 ⊓ (bit .targetCarrier 1 5 1 ⊓
        (maps .forward 0 1 8 ⊓ bit .image 1 10 0))
  | .saturation =>
      bit .targetCarrier 0 4 1 ⊓ (bit .targetCarrier 1 5 1 ⊓
        (related .targetRelation 0 1 12 1 ⊓ (bit .image 0 10 1 ⊓ bit .image 1 11 0)))
  | .reduction =>
      bit .sourceCarrier 0 4 1 ⊓ (bit .sourceCarrier 1 5 1 ⊓
        (bit .targetCarrier 2 6 1 ⊓ (bit .targetCarrier 3 7 1 ⊓
          (maps .forward 0 2 8 ⊓ (maps .forward 1 3 9 ⊓
            ((related .sourceRelation 0 1 10 1 ⊓ related .targetRelation 2 3 11 0) ⊔
              (related .sourceRelation 0 1 10 0 ⊓ related .targetRelation 2 3 11 1)))))))
  | .inverseAfterForward =>
      bit .sourceCarrier 0 4 1 ⊓ (bit .targetCarrier 1 5 1 ⊓ (bit .sourceCarrier 2 6 1 ⊓
        (bit .image 1 10 1 ⊓ (maps .forward 0 1 8 ⊓ (maps .backward 1 2 9 ⊓
          related .sourceRelation 2 0 11 0)))))
  | .forwardAfterInverse =>
      bit .targetCarrier 0 4 1 ⊓ (bit .sourceCarrier 1 5 1 ⊓ (bit .targetCarrier 2 6 1 ⊓
        (bit .image 0 10 1 ⊓ (maps .backward 0 1 8 ⊓ (maps .forward 1 2 9 ⊓
          related .targetRelation 2 0 11 0)))))

/-- At least one of the twelve failed conditions is witnessed. -/
def quotientCounterexampleFormula : Formula CounterexampleSignature 0 :=
  (quotientFailures.map quotientFailureFormula).foldr (· ⊔ ·) ⊥

theorem holds_quotientCounterexampleFormula (reals : CounterexampleSignature → ℕ → ℕ) :
    Holds reals quotientCounterexampleFormula Fin.elim0 ↔
      ∃ failure : QuotientFailure, Holds reals (quotientFailureFormula failure) Fin.elim0 := by
  simp only [quotientCounterexampleFormula, Holds,
    FirstOrder.Language.BoundedFormula.realize_foldr_sup, List.mem_map]
  constructor
  · rintro ⟨_, ⟨failure, _, rfl⟩, h⟩
    exact ⟨failure, h⟩
  · rintro ⟨failure, h⟩
    exact ⟨_, ⟨failure, quotientFailure_mem failure, rfl⟩, h⟩

/-- The absence of any of the counterexamples, read from one real. -/
def packedQuotientWitnessFormula : Formula (QuotientReal ⊕ Unit) 0 :=
  formulaOnPackedWitness quotientCounterexampleFormula.not

theorem forall_holds_packedQuotientWitnessFormula_iff
    (codes : QuotientReal → ℕ → ℕ) :
    (∀ witness : ℕ → ℕ, Holds (Sum.elim codes (fun _ : Unit => witness))
        packedQuotientWitnessFormula Fin.elim0) ↔
      ∀ (slots : Fin 13 → ℕ → ℕ) (failure : QuotientFailure),
        ¬ Holds (Sum.elim codes slots) (quotientFailureFormula failure) Fin.elim0 := by
  rw [packedQuotientWitnessFormula, ← forall_slotFormula_iff_forall_packedFormula]
  simp only [holds_not, holds_quotientCounterexampleFormula, not_exists]

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
