module

public import Toolkit.Foundations.SetTheory.ModelZF
public import Papers.DixmierSpectra260926319v2.Helpers.ForcingSemantics

/-!
# Kuratowski pairs in semantic ZF models

The forcing semantics pair predicate admits existence, uniqueness, and
coordinate recovery using the pairing and extensionality fields of ZF.
-/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.ModelZF

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
  (IsSingleton IsUnorderedPair IsKuratowskiPair)

/-- Pairing gives a Kuratowski-pair code for any two model elements. -/
theorem kuratowskiPair_exists (M : MembershipModel) (hZF : SatisfiesZF M)
    (x y : M.Carrier) : ∃ pair, IsKuratowskiPair M x y pair := by
  obtain ⟨singleton, hsingleton⟩ := hZF.pairing x x
  have hsingleton' : IsSingleton M x singleton := by
    intro z
    simpa [MembershipModel.IsUnorderedPair] using hsingleton z
  obtain ⟨unorderedPair, hunordered⟩ := hZF.pairing x y
  have hunordered' : IsUnorderedPair M x y unorderedPair := by
    intro z
    change M.mem z unorderedPair ↔ z = x ∨ z = y
    simpa [MembershipModel.IsUnorderedPair] using hunordered z
  obtain ⟨pair, hpair⟩ := hZF.pairing singleton unorderedPair
  have hpair' : ∀ z, M.mem z pair ↔ z = singleton ∨ z = unorderedPair := by
    intro z
    change M.mem z pair ↔ z = singleton ∨ z = unorderedPair
    simpa [MembershipModel.IsUnorderedPair] using hpair z
  exact ⟨pair, ⟨singleton, unorderedPair, hsingleton', hunordered', hpair'⟩⟩

/-- Extensionality makes a Kuratowski pair with fixed coordinates unique. -/
theorem kuratowskiPair_unique (M : MembershipModel) (hZF : SatisfiesZF M)
    {x y pair pair' : M.Carrier}
    (hpair : IsKuratowskiPair M x y pair)
    (hpair' : IsKuratowskiPair M x y pair') : pair = pair' := by
  rcases hpair with ⟨singleton, unorderedPair, hs, hu, hp⟩
  rcases hpair' with ⟨singleton', unorderedPair', hs', hu', hp'⟩
  have hsingleton : singleton = singleton' := by
    apply hZF.extensionality singleton singleton'
    intro z
    rw [hs z, hs' z]
  have hunordered : unorderedPair = unorderedPair' := by
    apply hZF.extensionality unorderedPair unorderedPair'
    intro z
    rw [hu z, hu' z]
  apply hZF.extensionality pair pair'
  intro z
  rw [hp z, hp' z, hsingleton, hunordered]

/-- Equality of Kuratowski-pair codes determines both coordinates in an extensional ZF model. -/
theorem kuratowskiPair_injective (M : MembershipModel) (hZF : SatisfiesZF M)
    {x y x' y' pair : M.Carrier}
    (hpair : IsKuratowskiPair M x y pair)
    (hpair' : IsKuratowskiPair M x' y' pair) : x = x' ∧ y = y' := by
  rcases hpair with ⟨singleton, unorderedPair, hs, hu, hp⟩
  rcases hpair' with ⟨singleton', unorderedPair', hs', hu', hp'⟩
  have hsingletonInPair : M.mem singleton' pair :=
    (hp' singleton').2 (Or.inl rfl)
  have hsingletonChoice : singleton' = singleton ∨ singleton' = unorderedPair :=
    (hp singleton').1 hsingletonInPair
  have hx : x = x' := by
    have hmem : M.mem x singleton' := by
      rcases hsingletonChoice with hsEq | huEq
      · rw [hsEq]
        exact (hs x).2 rfl
      · rw [huEq]
        exact (hu x).2 (Or.inl rfl)
    exact (hs' x).1 hmem
  by_cases hyx : y = x
  · have hunorderedEq : unorderedPair = singleton := by
      apply hZF.extensionality unorderedPair singleton
      intro z
      rw [hu z, hs z]
      simp [hyx]
    have hunorderedInPair : M.mem unorderedPair' pair :=
      (hp' unorderedPair').2 (Or.inr rfl)
    have hunorderedChoice : unorderedPair' = singleton ∨
        unorderedPair' = unorderedPair := (hp unorderedPair').1 hunorderedInPair
    have hunorderedSingleton : unorderedPair' = singleton := by
      rcases hunorderedChoice with hsEq | huEq
      · exact hsEq
      · exact huEq.trans hunorderedEq
    have hy' : y' = x := by
      have hmem : M.mem y' singleton := by
        rw [← hunorderedSingleton]
        exact (hu' y').2 (Or.inr rfl)
      exact (hs y').1 hmem
    exact ⟨hx, hyx.trans hy'.symm⟩
  · have hsingletonNe : singleton ≠ unorderedPair := by
      intro hEq
      have hmem : M.mem y singleton := by
        rw [hEq]
        exact (hu y).2 (Or.inr rfl)
      exact hyx ((hs y).1 hmem)
    have hsingletonEq : singleton' = singleton := by
      rcases hsingletonChoice with hsEq | huEq
      · exact hsEq
      · have hmem : M.mem y singleton' := by
          rw [huEq]
          exact (hu y).2 (Or.inr rfl)
        have hyx' : y = x' := (hs' y).1 hmem
        exact False.elim (hyx (hyx'.trans hx.symm))
    have hunorderedInPair : M.mem unorderedPair pair :=
      (hp unorderedPair).2 (Or.inr rfl)
    have hunorderedChoice : unorderedPair = singleton' ∨
        unorderedPair = unorderedPair' := (hp' unorderedPair).1 hunorderedInPair
    have hunorderedEq : unorderedPair = unorderedPair' := by
      rcases hunorderedChoice with hsEq | huEq
      · exact False.elim (hsingletonNe (hsEq.trans hsingletonEq).symm)
      · exact huEq
    have hmem : M.mem y unorderedPair' := by
      rw [← hunorderedEq]
      exact (hu y).2 (Or.inr rfl)
    rcases (hu' y).1 hmem with hyx' | hyy'
    · exact False.elim (hyx (hyx'.trans hx.symm))
    · exact ⟨hx, hyy'⟩

end Toolkit.Foundations.SetTheory.ModelZF
