module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticLanguage
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeCounterexamples
public import Mathlib.Computability.Primrec.List

/-!
# Arithmetic formulas for finite paths and truth assignments

Each path quantifier ranges over natural codes for finite lists. The
equivalence with the semantic truth test uses the exact address encoding
of the existing Borel codes.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Encodable FirstOrder.Language

universe u

/-- Decode an address using the same encoding as `labelsOfReal`. -/
def decodeAddress (p : ℕ) : Address :=
  (decode (α := Address) p).getD []

@[simp] theorem decodeAddress_encode (p : Address) : decodeAddress (encode p) = p := by
  simp [decodeAddress]

theorem primrec_decodeAddress : Primrec decodeAddress :=
  Primrec.option_getD_default.comp Primrec.decode

/-- The index at which a raw real stores the label of the decoded path. -/
def addressIndex (p : ℕ) : ℕ := encode (decodeAddress p)

/-- The label index of the prefix of length `i` of the decoded path. -/
def prefixIndex (p i : ℕ) : ℕ := encode ((decodeAddress p).take i)

/-- The label index of the `k`-th child of the decoded path. -/
def childIndex (p k : ℕ) : ℕ := encode (decodeAddress p ++ [k])

/-- The length of the decoded path. -/
def addressLength (p : ℕ) : ℕ := (decodeAddress p).length

/-- The entry at index `i`, with value zero outside the decoded path. -/
def addressEntry (p i : ℕ) : ℕ := ((decodeAddress p)[i]?).getD 0

theorem primrec_addressIndex : Primrec addressIndex :=
  Primrec.encode.comp primrec_decodeAddress

theorem primrec_prefixIndex : Primrec₂ prefixIndex :=
  Primrec.encode.comp₂
    (Primrec.list_take.comp₂ Primrec₂.right (primrec_decodeAddress.comp₂ Primrec₂.left))

theorem primrec_childIndex : Primrec₂ childIndex :=
  Primrec.encode.comp₂
    (Primrec.list_append.comp₂ (primrec_decodeAddress.comp₂ Primrec₂.left)
      (Primrec.list_cons.comp₂ Primrec₂.right (Primrec₂.const ([] : Address))))

theorem primrec_addressLength : Primrec addressLength :=
  Primrec.list_length.comp primrec_decodeAddress

theorem primrec_addressEntry : Primrec₂ addressEntry :=
  Primrec.option_getD_default.comp₂
    (Primrec.list_getElem?.comp₂ (primrec_decodeAddress.comp₂ Primrec₂.left) Primrec₂.right)

/-- Finite activity is checked by the label and chosen child at every
index strictly below the length. -/
theorem activePath_iff_forall_index (labels : Labels) (root path : Address) :
    ActivePath labels root path ↔
      ∀ i : ℕ, i < path.length →
        labels (root ++ path.take i) = 2 ∨
          labels (root ++ path.take i) = 1 ∧ (path[i]?).getD 0 = 0 := by
  induction path generalizing root with
  | nil => simp [ActivePath]
  | cons k path ih =>
      rw [ActivePath, ih]
      constructor
      · rintro ⟨hFirst, hTail⟩ i hi
        cases i with
        | zero => simpa using hFirst
        | succ i =>
            have hi' : i < path.length := Nat.lt_of_succ_lt_succ hi
            simpa [List.append_assoc] using hTail i hi'
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using h 0 (by simp)
        · intro i hi
          simpa [List.append_assoc] using h (i + 1) (Nat.succ_lt_succ hi)

variable {ρ : Type u}

/-- Test the activity of the finite path in natural variable 0. -/
def activePathFormula (code : ρ) : Formula ρ 1 :=
  let p : Term ρ 2 := level ((0 : Fin 1).castSucc)
  let i : Term ρ 2 := level (Fin.last 1)
  let tag := read code (binary prefixIndex primrec_prefixIndex p i)
  .all ((less i (unary addressLength primrec_addressLength p)).imp
    (BoundedFormula.equal tag (number 2) ⊔
      (BoundedFormula.equal tag (number 1) ⊓ BoundedFormula.equal (binary addressEntry primrec_addressEntry p i) (number 0))))

theorem holds_activePathFormula (reals : ρ → ℕ → ℕ) (code : ρ) (p : ℕ) :
    Holds reals (activePathFormula code) (fun _ => p) ↔
      ActivePath (labelsOfReal (reals code)) [] (decodeAddress p) := by
  simp only [activePathFormula, holds_all, holds_imp, holds_less, holds_equal, holds_sup,
    holds_inf, eval_level, eval_unary, eval_binary, eval_read, eval_number, Fin.snoc_castSucc,
    Fin.snoc_last, addressLength, prefixIndex, addressEntry, activePath_iff_forall_index,
    List.nil_append, labelsOfReal]

/-- Test the five truth equations at the path in natural variable 0.
In `leaf`, variable 1 is the generator index. -/
def nodeTruthFormula (code truth : ρ) (leaf : Formula ρ 2) : Formula ρ 1 :=
  let p : Term ρ 1 := level 0
  let tag := read code (unary addressIndex primrec_addressIndex p)
  let value := read truth (unary addressIndex primrec_addressIndex p)
  let outerPath : Term ρ 2 := level ((0 : Fin 1).castSucc)
  let n : Term ρ 2 := level (Fin.last 1)
  let outerTag := read code (unary addressIndex primrec_addressIndex outerPath)
  let outerValue := read truth (unary addressIndex primrec_addressIndex outerPath)
  (BoundedFormula.equal value (number 0) ⊔ BoundedFormula.equal value (number 1)) ⊓
    ((BoundedFormula.equal tag (number 0)).imp (BoundedFormula.equal value (number 0)) ⊓
      (.all ((BoundedFormula.equal outerTag (binary (· + ·) Primrec.nat_add n (number 3))).imp
          ((BoundedFormula.equal outerValue (number 1)).iff leaf)) ⊓
        ((BoundedFormula.equal tag (number 1)).imp ((BoundedFormula.equal value (number 1)).iff
            (BoundedFormula.equal (read truth (binary childIndex primrec_childIndex p (number 0))) (number 0))) ⊓
          (BoundedFormula.equal tag (number 2)).imp ((BoundedFormula.equal value (number 1)).iff
            (FirstOrder.Language.BoundedFormula.ex
              (BoundedFormula.equal (read truth (binary childIndex primrec_childIndex outerPath n))
                (number 1)))))))

theorem holds_nodeTruthFormula (reals : ρ → ℕ → ℕ) (code truth : ρ)
    (leaf : Formula ρ 2) (leafPredicate : ℕ → Prop)
    (hLeaf : ∀ p k : ℕ, Holds reals leaf (Fin.snoc (fun _ : Fin 1 => p) k) ↔ leafPredicate k)
    (p : ℕ) :
    Holds reals (nodeTruthFormula code truth leaf) (fun _ => p) ↔
      NodeTruth (labelsOfReal (reals code)) leafPredicate (labelsOfReal (reals truth))
        (decodeAddress p) := by
  simp only [nodeTruthFormula, holds_inf, holds_sup, holds_all, holds_imp, holds_iff, holds_equal,
    holds_ex, eval_level, eval_unary, eval_binary, eval_read, eval_number, Fin.snoc_castSucc,
    Fin.snoc_last, hLeaf, addressIndex, childIndex, labelsOfReal]
  constructor
  · rintro ⟨hBit, hEmpty, hBasic, hCompl, hUnion⟩
    exact ⟨hBit, hEmpty, hBasic, hCompl, hUnion⟩
  · intro h
    exact ⟨h.bit, h.empty, h.basic, h.compl, h.iUnion⟩

/-- The root truth-assignment test as a closed number formula with the
code and truth reals interpreted as function symbols. -/
def truthAssignmentFormula (code truth : ρ) (leaf : Formula ρ 2) : Formula ρ 0 :=
  .all ((activePathFormula code).imp (nodeTruthFormula code truth leaf))

theorem holds_truthAssignmentFormula (reals : ρ → ℕ → ℕ) (code truth : ρ)
    (leaf : Formula ρ 2) (leafPredicate : ℕ → Prop)
    (hLeaf : ∀ p k : ℕ, Holds reals leaf (Fin.snoc (fun _ : Fin 1 => p) k) ↔ leafPredicate k) :
    Holds reals (truthAssignmentFormula code truth leaf) Fin.elim0 ↔
      TruthAssignment (labelsOfReal (reals code)) leafPredicate [] (reals truth) := by
  rw [truthAssignment_iff_finitePaths]
  simp only [truthAssignmentFormula, holds_all, Fin.snoc_zero, holds_imp, holds_activePathFormula,
    holds_nodeTruthFormula reals code truth leaf leafPredicate hLeaf, List.nil_append]
  constructor
  · intro h path hPath
    have hCode := h (encode path)
    rw [decodeAddress_encode] at hCode
    exact hCode hPath
  · intro h p hp
    exact h (decodeAddress p) hp

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
