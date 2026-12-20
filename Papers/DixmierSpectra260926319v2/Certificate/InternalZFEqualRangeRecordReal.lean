module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFEqualRangeLabelFormula
import Mathlib.Tactic.FinCases

/-! The fixed numerical record relation is represented by one real. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

theorem zfModel_equalRangeRecordReal (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals square pairing : M.Carrier}
    (hReals : M.IsPowerSet omega reals) (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing)
    (zero : M.Carrier) (tags : Fin 5 → M.Carrier) :
    ∃ code, M.mem code reals ∧
      ∀ node record, M.mem node omega → M.mem record omega →
        (InternalBorelCodeRecord M pairing code node record ↔
          InternalEqualRangeRecord M omega pairing zero tags node record) := by
  let params : Fin 8 → M.Carrier := ![tags 0, tags 1, tags 2, tags 3, tags 4, omega, pairing, zero]
  obtain ⟨code, hCode, hDecode⟩ :=
    zfModel_realOfLabelFormula M hZF hReals hSquare hPairing internalEqualRangeLabelFormula params
  refine ⟨code, hCode, fun node record hNode hRecord => ?_⟩
  let v : Fin 10 → M.Carrier := Fin.snoc (Fin.snoc params node) record
  have hRealize :
      internalEqualRangeLabelFormula.Realize v ↔
        InternalEqualRangeRecord M omega pairing zero tags node record := by
    have hTags :
        (fun t : Fin 5 => v ⟨t.val, Nat.lt_trans t.isLt (by decide)⟩) = tags := by
      funext t
      fin_cases t <;> rfl
    have hAt := internalEqualRangeLabelFormula_realizes M v
    rw [hTags] at hAt
    exact hAt
  refine (Iff.trans ?_ (hDecode node record hNode hRecord)).trans hRealize
  constructor
  · rintro ⟨index, ⟨entry, hp, hv⟩, hi⟩
    exact ⟨entry, index, hp, hv, hi⟩
  · rintro ⟨entry, index, hp, hv, hi⟩
    exact ⟨index, ⟨entry, hp, hv⟩, hi⟩

end Papers.DixmierSpectra260926319v2.Certificate
