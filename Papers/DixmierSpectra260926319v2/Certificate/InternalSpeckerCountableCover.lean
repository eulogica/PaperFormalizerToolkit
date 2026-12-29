module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalDefinableInjection

/-!
# Specker's noninjection theorem for a represented countable cover

Here reals are coded by the power set of the model's omega. The cover is
one represented sequence of individually countable sets. The countability
witnesses need not form a represented sequence.

The proof is a diagonal argument. Code pairs of natural numbers by natural
numbers, and let x(n) be the n-th section of a real x. If f is an injection of
the first uncountable ordinal into the reals and the reals are the union of
the countable sets A(n), then for each n there is a least α(n) such that
f(α(n)) is not the n-th section of an element of A(n). The real with sections
f(α(n)) belongs to no A(n).
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

/-- A represented sequence of countable subsets whose union is the target set. -/
def IsInternalCountableCover (M : MembershipModel) (omega target sequence : M.Carrier) : Prop :=
  IsFunctionGraphOn M omega sequence ∧
    (∀ index piece, InternalFunctionValue M sequence index piece →
      (∀ x, M.mem x piece → M.mem x target) ∧
        ∃ injection, IsInternalInjection M piece omega injection) ∧
    ∀ x, M.mem x target →
      ∃ index piece, M.mem index omega ∧
        InternalFunctionValue M sequence index piece ∧ M.mem x piece

universe u

open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion

/-- **Specker's theorem** (L. J. Halbeisen, *Combinatorial Set Theory*, Springer, 2012, Proposition
4.12, pp. 86–87) in [a model of ZF](hyp:hZF): if [the power set of ω](hyp:hReals) is [the union of a
sequence of countable sets](hyp:hCover), then [there is no injection of the first uncountable
ordinal into the power set of ω](goal). -/
theorem halbeisen2012_proposition_4_12_specker
    (M : MembershipModel.{u}) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals) (hCover : IsInternalCountableCover M omega reals sequence) :
    ¬ ∃ injection, IsInternalInjection M omegaOne reals injection := by
  rintro ⟨f, hf, hfR, hfi⟩
  replace hf := ((isFunctionGraphOn_iff hZF).mp hf).2
  obtain ⟨hA, hAc, hAu⟩ := hCover
  replace hA := ((isFunctionGraphOn_iff hZF).mp hA).2
  obtain ⟨hω₁, hω₁c, -⟩ := hOmegaOne
  obtain ⟨c, hc, hct, hcu, hci, -⟩ := exists_definable_pairing hZF hOmega
  -- The set y is the n-th section of x.
  obtain ⟨T, hTe⟩ : ∃ T : M.Carrier → M.Carrier → M.Carrier → Prop, ∀ n x y, T n x y ↔
      ∀ k, M.mem k y ↔ M.mem k omega ∧ ∃ m, c n k m ∧ M.mem m x := ⟨_, fun _ _ _ ↦ Iff.rfl⟩
  have hT : Definable₃ M T := by simp only [Definable₃, hTe]; membership_definable
  have hTu {n x y y' : M.Carrier} (h : T n x y) (h' : T n x y') : y = y' :=
    hZF.extensionality y y' fun k ↦ ((hTe n x y).mp h k).trans ((hTe n x y').mp h' k).symm
  -- The value of f at α is the n-th section of an element of A(n).
  obtain ⟨B, hBe⟩ : ∃ B : M.Carrier → M.Carrier → Prop, ∀ n α, B n α ↔
      ∃ u a x, Related M f α u ∧ Related M sequence n a ∧ M.mem x a ∧ T n x u :=
    ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hB : Definable₂ M B := by simp only [Definable₂, hBe]; membership_definable
  have hBex (n : M.Carrier) (hn : M.mem n omega) : ∃ α, M.mem α omegaOne ∧ ¬ B n α := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha, hau⟩ := hA n hn
    obtain ⟨-, g, hg, hgω, hgi⟩ := hAc n a ha
    replace hg := ((isFunctionGraphOn_iff hZF).mp hg).2
    refine hω₁c (exists_internalInjection_omega hZF hOmega
      (r := fun α i ↦ ∃ u x, Related M f α u ∧ M.mem x a ∧ Related M g x i ∧ T n x u)
      (by membership_definable) (fun α hα ↦ ?_) ?_)
    · obtain ⟨u, a', x, hu, ha', hx, hxu⟩ := (hBe n α).mp (hcon α hα)
      obtain rfl := hau a' ha'
      obtain ⟨i, hi, -⟩ := hg x hx
      exact ⟨i, hgω x i hi, u, x, hu, hx, hi, hxu⟩
    · rintro α β i - - ⟨u, x, hu, -, hi, hxu⟩ ⟨u', x', hu', -, hi', hxu'⟩
      obtain rfl := hgi x x' i hi hi'
      obtain rfl := hTu hxu hxu'
      exact hfi α β u hu hu'
  -- The real whose n-th section is f(α) for the least α such that f(α) is not in the n-th section of
  -- an element of A(n).
  obtain ⟨x, hx⟩ := exists_separation hZF
    (p := fun m ↦ ∃ n k α u, (M.mem α omegaOne ∧ ¬ B n α ∧ ∀ β, M.mem β α → ¬ ¬ B n β) ∧
      Related M f α u ∧ M.mem k u ∧ c n k m)
    (by membership_definable) omega
  obtain ⟨n, a, hn, ha, hxa⟩ := hAu x ((hReals x).mpr fun m hm ↦ ((hx m).mp hm).1)
  obtain ⟨α, hα⟩ := exists_least_of_isMembershipOrdinal hZF hω₁ (p := fun α ↦ ¬ B n α)
    (by membership_definable) (hBex n hn)
  obtain ⟨u, hu, huu⟩ := hf α hα.1
  have huω := (hReals u).mp (hfR α u hu)
  refine hα.2.1 ((hBe n α).mpr ⟨u, a, x, hu, ha, hxa, (hTe n x u).mpr fun k ↦ ⟨fun hk ↦ ?_, ?_⟩⟩)
  · obtain ⟨m, hm, hnk⟩ := hct n k hn (huω k hk)
    exact ⟨huω k hk, m, hnk, (hx m).mpr ⟨hm, n, k, α, u, hα, hu, hk, hnk⟩⟩
  · rintro ⟨-, m, hnk, hm⟩
    obtain ⟨-, n', k', α', u', hα', hu', hk', hnk'⟩ := (hx m).mp hm
    obtain ⟨rfl, rfl⟩ := hci _ _ _ _ m hnk' hnk
    obtain rfl := least_unique_of_isMembershipOrdinal hω₁ (p := fun α ↦ ¬ B n' α) hα' hα
    rwa [← huu u' hu']

end Papers.DixmierSpectra260926319v2.Certificate
