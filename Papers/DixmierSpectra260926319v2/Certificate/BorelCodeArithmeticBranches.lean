module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticTruth
import Init.Data.List.OfFn

/-!
# Arithmetic test for a proposed infinite branch

The test checks the next edge of every finite path whose entries agree
with the proposed branch. The path is quantified by a natural code.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Encodable

universe u

variable {ρ : Type u}

/-- The decoded path in number variable 0 agrees with the corresponding
prefix of the named branch real. -/
def branchPrefixFormula (branch : ρ) : Formula ρ 1 :=
  let p : Term ρ 2 := level ((0 : Fin 1).castSucc)
  let i : Term ρ 2 := level (Fin.last 1)
  .all ((less i (unary addressLength primrec_addressLength p)).imp
    (.equal (binary addressEntry primrec_addressEntry p i) (read branch i)))

theorem holds_branchPrefixFormula (reals : ρ → ℕ → ℕ) (branch : ρ) (p : ℕ) :
    Holds reals (branchPrefixFormula branch) (fun _ => p) ↔
      ∀ i : ℕ, i < (decodeAddress p).length →
        (((decodeAddress p)[i]?).getD 0) = reals branch i := by
  simp only [branchPrefixFormula, holds_all, holds_imp, holds_less, holds_equal,
    eval_level, eval_unary, eval_binary, eval_read, Fin.snoc_castSucc, Fin.snoc_last,
    addressLength, addressEntry]

/-- Check all active edges along the sequence of prefixes of a real. -/
def infiniteBranchFormula (code branch : ρ) : Formula ρ 0 :=
  let p : Term ρ 1 := level 0
  let tag := read code (unary addressIndex primrec_addressIndex p)
  let next := read branch (unary addressLength primrec_addressLength p)
  .all ((branchPrefixFormula branch).imp
    (.equal tag (number 2) ⊔ (.equal tag (number 1) ⊓ .equal next (number 0))))

private theorem branchPath_eq_ofFn (b : ℕ → ℕ) (n : ℕ) :
    branchPath [] b n = List.ofFn (fun i : Fin n => b i.val) := by
  induction n with
  | zero => simp [branchPath]
  | succ n ih =>
      rw [branchPath, ih, List.ofFn_succ_last] <;> rfl

private theorem branchPath_of_matches (b : ℕ → ℕ) (path : Address)
    (hMatch : ∀ i : ℕ, i < path.length → (path[i]?).getD 0 = b i) :
    path = branchPath [] b path.length := by
  rw [branchPath_eq_ofFn]
  apply List.ext_getElem (by simp)
  intro i hi hj
  simpa only [getElem?_pos path i hi, Option.getD_some, List.getElem_ofFn] using hMatch i hi

theorem holds_infiniteBranchFormula (reals : ρ → ℕ → ℕ) (code branch : ρ) :
    Holds reals (infiniteBranchFormula code branch) Fin.elim0 ↔
      InfiniteBranchFrom (labelsOfReal (reals code)) [] (reals branch) := by
  simp only [infiniteBranchFormula, holds_all, Fin.snoc_zero, holds_imp, holds_branchPrefixFormula,
    holds_sup, holds_inf, holds_equal, eval_read, eval_unary, eval_number, eval_level,
    addressIndex, addressLength, InfiniteBranchFrom, labelsOfReal]
  constructor
  · intro h n
    let path := branchPath [] (reals branch) n
    have hLength : path.length = n := by simp [path, branchPath_eq_ofFn]
    have hMatch : ∀ i : ℕ, i < path.length → (path[i]?).getD 0 = reals branch i := by
      intro i hi
      simp only [path, branchPath_eq_ofFn] at hi ⊢
      rw [getElem?_pos (List.ofFn (fun j : Fin n => reals branch j.val)) i hi,
        Option.getD_some, List.getElem_ofFn]
    have hPath := h (encode path)
    rw [decodeAddress_encode] at hPath
    simpa only [hLength] using hPath hMatch
  · intro h p hMatch
    have hStep := h (decodeAddress p).length
    rw [← branchPath_of_matches (reals branch) (decodeAddress p) hMatch] at hStep
    exact hStep

/-- Validity of a stand-alone code has a universal real quantifier over
the arithmetic branch test. -/
theorem acc_iff_forall_not_holds_infiniteBranchFormula (code : ℕ → ℕ) :
    Acc (Child (labelsOfReal code)) [] ↔
      ∀ branch : ℕ → ℕ,
        ¬ Holds (fun which : Bool => if which then branch else code)
          (infiniteBranchFormula false true) Fin.elim0 := by
  rw [acc_iff_forall_not_infiniteBranchFrom]
  simp [holds_infiniteBranchFormula]

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
