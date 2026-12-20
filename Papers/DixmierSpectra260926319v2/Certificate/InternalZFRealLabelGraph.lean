module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFPackedSequenceDecoding

/-!
# Serializing a definable graph of numerical labels as a represented real

A membership formula may specify any relation between represented indices
and labels. Separation takes its graph on the omega square. The pairing
then serializes that graph to one subset of omega, with a precise decoding
theorem for each represented index and label.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF
  (SatisfiesZF separateMembershipFormula kuratowskiPair_exists kuratowskiPair_injective)

private noncomputable def realLabelEntryAt {n : ℕ}
    (label : MembershipLanguage.Formula (Fin (n + 2))) : MembershipLanguage.Formula (Fin (n + 1)) :=
  exOne fun a index => exOne fun b value =>
    pairAt (b index) value (b (a (Fin.last n))) ⊓
      label.relabel (Fin.snoc (Fin.snoc (fun i : Fin n => b (a i.castSucc)) (b index)) value)

private theorem realize_realLabelEntryAt {n : ℕ} (M : MembershipModel)
    (label : MembershipLanguage.Formula (Fin (n + 2))) (params : Fin n → M.Carrier)
    (entry : M.Carrier) :
    (realLabelEntryAt label).Realize (Fin.snoc params entry) ↔
      ∃ index value, M.IsKuratowskiPair index value entry ∧
        label.Realize (Fin.snoc (Fin.snoc params index) value) := by
  have hAssignments (index value : M.Carrier) :
      Sum.elim (Sum.elim (Fin.snoc params entry) (fun _ : Unit => index)) (fun _ : Unit => value) ∘
        Fin.snoc (Fin.snoc
          (fun i : Fin n => Sum.inl (Sum.inl i.castSucc)) (Sum.inl (Sum.inr ()))) (Sum.inr ()) =
        Fin.snoc (Fin.snoc params index) value := by
    have hPrefix :
        Sum.elim (Sum.elim (Fin.snoc params entry) (fun _ : Unit => index))
            (fun _ : Unit => value) ∘
          (fun i : Fin n => Sum.inl (Sum.inl i.castSucc)) = params := by
      funext i
      simp only [Function.comp_apply, Sum.elim_inl, Fin.snoc_castSucc]
    rw [Fin.comp_snoc, Fin.comp_snoc, hPrefix] <;> rfl
  simp only [realLabelEntryAt, realize_exOne M, Formula.realize_inf, realize_pairAt M,
    Formula.realize_relabel, hAssignments, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]

/-- The real obtained by packing the graph of a definable label test has
exactly the prescribed indexed bits. The proof uses only semantic ZF
and the supplied injection on the represented square. -/
theorem zfModel_realOfLabelFormula {n : ℕ}
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals square pairing : M.Carrier}
    (hReals : M.IsPowerSet omega reals)
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing)
    (label : MembershipLanguage.Formula (Fin (n + 2))) (params : Fin n → M.Carrier) :
    ∃ code, M.mem code reals ∧
      ∀ i j, M.mem i omega → M.mem j omega →
        ((∃ entry bit, M.IsKuratowskiPair i j entry ∧
            InternalFunctionValue M pairing entry bit ∧ M.mem bit code) ↔
          label.Realize (Fin.snoc (Fin.snoc params i) j)) := by
  obtain ⟨table, hTable⟩ := separateMembershipFormula M hZF (realLabelEntryAt label) params square
  have hSubset : InternalSubset M table square := fun entry h => ((hTable entry).mp h).1
  obtain ⟨code, hCode, hDecoded⟩ := zfModel_code_of_bitTable M hZF hReals hPairing hSubset
  refine ⟨code, hCode, fun i j hi hj => ?_⟩
  constructor
  · rintro ⟨entry, bit, hp, hv, hb⟩
    have hMem := (hDecoded entry).mpr ⟨(hSquare entry).mpr ⟨i, j, hi, hj, hp⟩, bit, hv, hb⟩
    obtain ⟨i', j', hp', hLabel⟩ :=
      (realize_realLabelEntryAt M label params entry).mp ((hTable entry).mp hMem).2
    obtain ⟨rfl, rfl⟩ := kuratowskiPair_injective M hZF hp' hp
    exact hLabel
  · intro hLabel
    obtain ⟨entry, hp⟩ := kuratowskiPair_exists M hZF i j
    have hMem := (hTable entry).mpr ⟨(hSquare entry).mpr ⟨i, j, hi, hj, hp⟩,
      (realize_realLabelEntryAt M label params entry).mpr ⟨i, j, hp, hLabel⟩⟩
    obtain ⟨_, bit, hv, hb⟩ := (hDecoded entry).mp hMem
    exact ⟨entry, bit, hp, hv, hb⟩

end Papers.DixmierSpectra260926319v2.Certificate
