module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelQuotientUniqueness

/-!
# The model's natural numbers in the Borel quotient comparison

Infinity and Separation produce the least inductive set in each semantic
ZFC model. Binding that set inside the comparison leaves only the two
representative carriers, equivalence relations, and topologies free.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

private noncomputable def allInductiveMemberFormula {α : Type*}
    (x : α) : MembershipLanguage.Formula α :=
  allOne fun i j => (inductiveAt j).imp (memAt (i x) j)

private theorem allInductiveMemberFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (x : α) :
    (allInductiveMemberFormula x).Realize v ↔
      ∀ j : M.Carrier, M.IsInductiveSet j → M.mem (v x) j := by
  simp only [allInductiveMemberFormula, realize_allOne M, Formula.realize_imp,
    realize_inductiveAt M, realize_memAt M, Sum.elim_inl, Sum.elim_inr]

theorem zfcModel_internalOmega_unique (Z : ZFCModel) {omega omega' : Z.1.Carrier}
    (h : IsInternalOmega Z.1 omega) (h' : IsInternalOmega Z.1 omega') :
    omega = omega' :=
  Z.2.extensionality omega omega' fun x => ⟨h.2 omega' h'.1 x, h'.2 omega h.1 x⟩

/-- The model's unique least inductive set is represented in its carrier. -/
theorem zfcModel_existsUnique_internalOmega (Z : ZFCModel) :
    ∃! omega, IsInternalOmega Z.1 omega := by
  obtain ⟨i, hi⟩ := Z.2.infinity
  let contains : MembershipLanguage.Formula (Fin 1) := allInductiveMemberFormula (Fin.last 0)
  obtain ⟨omega, hOmega⟩ := zfcModel_separateMembershipFormula Z contains Fin.elim0 i
  have hMem (x : Z.1.Carrier) : Z.1.mem x omega ↔
      ∀ j : Z.1.Carrier, Z.1.IsInductiveSet j → Z.1.mem x j := by
    have hRealize := allInductiveMemberFormula_realizes Z.1
      (Fin.snoc (Fin.elim0 : Fin 0 → Z.1.Carrier) x) (Fin.last 0)
    rw [Fin.snoc_last] at hRealize
    exact ((hOmega x).trans (and_congr Iff.rfl hRealize)).trans
      ⟨And.right, fun h => ⟨h i hi, h⟩⟩
  have hInductive : Z.1.IsInductiveSet omega := by
    constructor
    · obtain ⟨e, he⟩ := Z.2.empty_set
      refine ⟨e, he, (hMem e).mpr ?_⟩
      intro j hj
      obtain ⟨e', he', hEntry⟩ := hj.1
      have heq := Z.2.extensionality e e' fun x =>
        ⟨fun h => (he x h).elim, fun h => (he' x h).elim⟩
      exact heq.symm ▸ hEntry
    · intro x hx
      have hxAll := (hMem x).mp hx
      obtain ⟨s, hs, _⟩ := hi.2 x (hxAll i hi)
      refine ⟨s, hs, (hMem s).mpr ?_⟩
      intro j hj
      obtain ⟨s', hs', hEntry⟩ := hj.2 x (hxAll j hj)
      have heq := Z.2.extensionality s s' fun y => (hs y).trans (hs' y).symm
      exact heq.symm ▸ hEntry
  have hLeast : IsInternalOmega Z.1 omega :=
    ⟨hInductive, fun j hj x hx => (hMem x).mp hx j hj⟩
  exact ⟨omega, hLeast, fun omega' h' => zfcModel_internalOmega_unique Z h' hLeast⟩

/-- Compare two represented Borel quotients using the model's own omega. -/
@[no_expose] noncomputable def internalBorelQuotientComparisonAtOmegaFormula {α : Type*}
    (a₀ relation₀ topology₀ a₁ relation₁ topology₁ : α) : MembershipLanguage.Formula α :=
  exOne fun i omega => internalOmegaFormula omega ⊓
    internalBorelQuotientComparisonFormula omega (i a₀) (i relation₀) (i topology₀)
      (i a₁) (i relation₁) (i topology₁)

theorem internalBorelQuotientComparisonAtOmegaFormula_realizes_iff_of_presentations
    {α : Type*} (Z : ZFCModel) (v : α → Z.1.Carrier)
    (a₀ relation₀ topology₀ a₁ relation₁ topology₁ : α)
    {omega family₀ q₀ graph₀ quotientFamily₀ family₁ q₁ graph₁ quotientFamily₁ : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega)
    (h₀ : IsInternalBorelQuotientPresentation Z.1 omega (v a₀) (v relation₀) (v topology₀)
      family₀ q₀ graph₀ quotientFamily₀)
    (h₁ : IsInternalBorelQuotientPresentation Z.1 omega (v a₁) (v relation₁) (v topology₁)
      family₁ q₁ graph₁ quotientFamily₁) :
    (internalBorelQuotientComparisonAtOmegaFormula a₀ relation₀ topology₀
      a₁ relation₁ topology₁).Realize v ↔
    HasInternalQuotientBorelIso Z.1 q₀ quotientFamily₀ q₁ quotientFamily₁ := by
  simp only [internalBorelQuotientComparisonAtOmegaFormula, realize_exOne Z.1,
    Formula.realize_inf, internalOmegaFormula_realizes Z.1, Sum.elim_inr]
  have hCompare :=
    internalBorelQuotientComparisonFormula_realizes_iff_of_presentations Z
      (Sum.elim v (fun _ : Unit => omega)) (.inr ()) (.inl a₀) (.inl relation₀) (.inl topology₀)
      (.inl a₁) (.inl relation₁) (.inl topology₁) h₀ h₁
  constructor
  · rintro ⟨omega', hOmega', h⟩
    have hEq := zfcModel_internalOmega_unique Z hOmega' hOmega
    subst omega'
    exact hCompare.mp h
  · intro h
    exact ⟨omega, hOmega, hCompare.mpr h⟩

end Papers.DixmierSpectra260926319v2.Certificate
