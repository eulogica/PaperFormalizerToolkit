module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalSpeckerCountableCover

/-!
# The quotient-cardinality obstruction from a countable cover

Once the real codes for countable well-orders give a represented surjection
onto the first uncountable ordinal, that ordinal is a represented surjective
image of the reals. Specker's theorem supplies the noninjection.

For the surjection, a real x codes an ordinal α if there is an injection f
of α into omega in the model such that x is the set of the codes of the
pairs (f(β), f(γ)) with β ≤ γ < α. A real codes at most one ordinal, and
each countable ordinal is coded by a real.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

/-- A represented function with the specified domain and exactly the specified range. -/
def IsInternalSurjection (M : MembershipModel) (domain range graph : M.Carrier) : Prop :=
  IsFunctionGraphOn M domain graph ∧
    (∀ x y, InternalFunctionValue M graph x y → M.mem y range) ∧
    ∀ y, M.mem y range → ∃ x, M.mem x domain ∧ InternalFunctionValue M graph x y

universe u

section Proof

open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion
open Toolkit.Foundations.SetTheory.MembershipRank (membership_induction)
open ForcingSemantics (IsMembershipOrdinal)

variable {M : MembershipModel.{u}} {c : M.Carrier → M.Carrier → M.Carrier → Prop}

/-- The real x is the set of the codes of the pairs (f(β), f(γ)) with β ≤ γ < α. -/
def IsOrdinalCode (M : MembershipModel.{u}) (c : M.Carrier → M.Carrier → M.Carrier → Prop)
    (α f x : M.Carrier) : Prop :=
  ∀ m, M.mem m x ↔ ∃ β γ i k, M.mem γ α ∧ (M.mem β γ ∨ β = γ) ∧ Related M f β i ∧
    Related M f γ k ∧ c i k m

/-- [Two injections with the same coded order](hyp:hx,hx') [agree on the first ordinal, which is
contained in the second](goal). -/
theorem IsOrdinalCode.agree (hZF : SatisfiesZF M)
    (hci : ∀ n k n' k' m, c n k m → c n' k' m → n = n' ∧ k = k')
    {omega α α' f f' x : M.Carrier}
    (hct : ∀ n k, M.mem n omega → M.mem k omega → ∃ m, M.mem m omega ∧ c n k m)
    (hα : IsMembershipOrdinal M α) (hα' : IsMembershipOrdinal M α')
    (hf : IsInternalInjection M α omega f) (hf' : IsInternalInjection M α' omega f')
    (hx : IsOrdinalCode M c α f x) (hx' : IsOrdinalCode M c α' f' x) (γ : M.Carrier) :
    M.mem γ α → M.mem γ α' ∧ ∀ i, Related M f γ i → Related M f' γ i := by
  obtain ⟨hf, hfω, hfi⟩ := hf
  obtain ⟨hf', hfω', hfi'⟩ := hf'
  obtain ⟨hf0, hf⟩ := (isFunctionGraphOn_iff hZF).mp hf
  obtain ⟨hf0', hf'⟩ := (isFunctionGraphOn_iff hZF).mp hf'
  have hdom' {β i : M.Carrier} (h : Related M f' β i) : M.mem β α' := by
    obtain ⟨e, he, h⟩ := h
    obtain ⟨β', i', hβ, h'⟩ := hf0' e he
    obtain ⟨rfl, -⟩ := pair_injective hZF h h'
    exact hβ
  have hirr (β : M.Carrier) : ¬ M.mem β β := zfModel_internalMem_irrefl M hZF β
  refine membership_induction hZF (p := fun γ ↦ M.mem γ α → M.mem γ α' ∧
    ∀ i, Related M f γ i → Related M f' γ i) (by membership_definable) (fun γ ih hγ ↦ ?_) γ
  have ih' (β : M.Carrier) (hβ : M.mem β γ) := ih β hβ (hα.1 γ hγ β hβ)
  obtain ⟨k, hk, hku⟩ := hf γ hγ
  -- The value of f at γ is the value of f' at some γ'.
  obtain ⟨m, -, hm⟩ := hct k k (hfω γ k hk) (hfω γ k hk)
  obtain ⟨-, γ', i₁, k₁, hγ', -, -, hk', hm'⟩ :=
    (hx' m).mp ((hx m).mpr ⟨γ, γ, k, k, hγ, Or.inr rfl, hk, hk, hm⟩)
  obtain ⟨-, rfl⟩ := hci _ _ _ _ m hm hm'
  have hγγ' : γ = γ' := by
    refine hZF.extensionality γ γ' fun β ↦ ⟨fun hβ ↦ ?_, fun hβ ↦ ?_⟩
    · obtain ⟨i, hi, -⟩ := hf β (hα.1 γ hγ β hβ)
      obtain ⟨m, -, hm⟩ := hct i k (hfω β i hi) (hfω γ k hk)
      obtain ⟨β', γ'', i', k', -, hβγ, hi', hk'', hm'⟩ :=
        (hx' m).mp ((hx m).mpr ⟨β, γ, i, k, hγ, Or.inl hβ, hi, hk, hm⟩)
      obtain ⟨rfl, rfl⟩ := hci _ _ _ _ m hm hm'
      obtain rfl := hfi' _ _ _ hk' hk''
      obtain rfl := hfi' _ _ _ ((ih' β hβ).2 i hi) hi'
      obtain h | rfl := hβγ
      · exact h
      · obtain rfl := (hf' _ hγ').unique hi' hk'
        obtain rfl := hfi _ _ _ hi hk
        exact (hirr _ hβ).elim
    · obtain ⟨i, hi, -⟩ := hf' β (hα'.1 γ' hγ' β hβ)
      obtain ⟨m, -, hm⟩ := hct i k (hfω' β i hi) (hfω γ k hk)
      obtain ⟨β', γ'', i', k', -, hβγ, hi', hk'', hm'⟩ :=
        (hx m).mp ((hx' m).mpr ⟨β, γ', i, k, hγ', Or.inl hβ, hi, hk', hm⟩)
      obtain ⟨rfl, rfl⟩ := hci _ _ _ _ m hm hm'
      obtain rfl := hfi _ _ _ hk hk''
      obtain h | rfl := hβγ
      · obtain rfl := hfi' _ _ _ ((ih' β' h).2 i hi') hi
        exact h
      · obtain rfl := hku _ hi'
        obtain rfl := hfi' _ _ _ hi hk'
        exact (hirr _ hβ).elim
  subst hγγ'
  exact ⟨hγ', fun i hi ↦ hku i hi ▸ hk'⟩

/-- **The reals map onto the first uncountable ordinal** (L. J. Halbeisen, *Combinatorial Set
Theory*, Springer, 2012, Theorem 4.11, p. 86): in [a model of ZF](hyp:hZF) [there is a surjection of
the power set of ω onto the first uncountable ordinal](goal). -/
theorem halbeisen2012_theorem_4_11_reals_surject_omegaOne
    (M : MembershipModel.{u}) (hZF : SatisfiesZF M)
    {omega omegaOne reals : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals) :
    ∃ graph, IsInternalSurjection M reals omegaOne graph := by
  obtain ⟨hω₁, hω₁c, hω₁i⟩ := hOmegaOne
  obtain ⟨c, hc, hct, -, hci, hcω⟩ := exists_definable_pairing hZF hOmega
  have hord {α : M.Carrier} (hα : M.mem α omegaOne) : IsMembershipOrdinal M α :=
    ⟨hω₁.2.1 α hα, fun x hx ↦ hω₁.2.1 x (hω₁.1 α hα x hx), fun x hx y hy ↦
      hω₁.2.2 x (hω₁.1 α hα x hx) y (hω₁.1 α hα y hy)⟩
  obtain ⟨C, hCe⟩ : ∃ C : M.Carrier → M.Carrier → Prop, ∀ x α, C x α ↔ M.mem α omegaOne ∧
      ∃ f, IsInternalInjection M α omega f ∧ IsOrdinalCode M c α f x := ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hC : Definable₂ M C := by
    simp only [Definable₂, hCe, IsInternalInjection, isFunctionGraphOn_iff hZF, IsOrdinalCode]
    unfold InternalFunctionValue
    membership_definable
  have hCu {x α α' : M.Carrier} (h : C x α) (h' : C x α') : α = α' := by
    obtain ⟨hα, f, hf, hx⟩ := (hCe x α).mp h
    obtain ⟨hα', f', hf', hx'⟩ := (hCe x α').mp h'
    exact hZF.extensionality α α' fun γ ↦
      ⟨fun hγ ↦ (hx.agree hZF hci hct (hord hα) (hord hα') hf hf' hx' γ hγ).1,
        fun hγ ↦ (hx'.agree hZF hci hct (hord hα') (hord hα) hf' hf hx γ hγ).1⟩
  have hCs (α : M.Carrier) (hα : M.mem α omegaOne) : ∃ x, M.mem x reals ∧ C x α := by
    obtain ⟨f, hf⟩ := hω₁i α hα
    obtain ⟨x, hx⟩ := exists_separation hZF
      (p := fun m ↦ ∃ β γ i k, M.mem γ α ∧ (M.mem β γ ∨ β = γ) ∧ Related M f β i ∧
        Related M f γ k ∧ c i k m) (by membership_definable) omega
    refine ⟨x, (hReals x).mpr fun m hm ↦ ((hx m).mp hm).1, (hCe x α).mpr ⟨hα, f, hf, fun m ↦ ?_⟩⟩
    rw [hx]
    refine and_iff_right_of_imp ?_
    rintro ⟨-, -, i, k, -, -, -, -, h⟩
    exact (hcω i k m h).2.2
  -- The first uncountable ordinal has an element.
  obtain ⟨o, ho⟩ : ∃ o, M.mem o omegaOne := by
    by_contra hcon
    push Not at hcon
    exact hω₁c (exists_internalInjection_omega hZF hOmega (r := fun _ _ ↦ False)
      (by membership_definable) (fun α hα ↦ (hcon α hα).elim) fun α _ _ hα ↦ (hcon α hα).elim)
  obtain ⟨g, hg, hg'⟩ := exists_graph hZF
    (r := fun x α ↦ C x α ∨ (¬ ∃ β, C x β) ∧ α = o) (by membership_definable) reals fun x _ ↦ by
      by_cases h : ∃ β, C x β
      · obtain ⟨β, hβ⟩ := h
        refine ⟨β, Or.inl hβ, ?_⟩
        rintro γ (hγ | ⟨h, -⟩)
        · exact hCu hγ hβ
        · exact (h ⟨β, hβ⟩).elim
      · refine ⟨o, Or.inr ⟨h, rfl⟩, ?_⟩
        rintro γ (hγ | ⟨-, hγ⟩)
        · exact (h ⟨γ, hγ⟩).elim
        · exact hγ
  refine ⟨g, (isFunctionGraphOn_iff hZF).mpr ⟨fun e he ↦ ?_, fun x hx ↦ ?_⟩, fun x α h ↦ ?_,
    fun α hα ↦ ?_⟩
  · obtain ⟨x, α, hx, -, h⟩ := (hg e).mp he
    exact ⟨x, α, hx, h⟩
  · by_cases h : ∃ β, C x β
    · obtain ⟨β, hβ⟩ := h
      refine ⟨β, (hg' x β).mpr ⟨hx, Or.inl hβ⟩, fun γ hγ ↦ ?_⟩
      obtain ⟨-, hγ | ⟨h, -⟩⟩ := (hg' x γ).mp hγ
      · exact hCu hγ hβ
      · exact (h ⟨β, hβ⟩).elim
    · refine ⟨o, (hg' x o).mpr ⟨hx, Or.inr ⟨h, rfl⟩⟩, fun γ hγ ↦ ?_⟩
      obtain ⟨-, hγ | ⟨-, hγ⟩⟩ := (hg' x γ).mp hγ
      · exact (h ⟨γ, hγ⟩).elim
      · exact hγ
  · obtain ⟨-, h | ⟨-, rfl⟩⟩ := (hg' x α).mp h
    · exact ((hCe x α).mp h).1
    · exact ho
  · obtain ⟨x, hx, hxα⟩ := hCs α hα
    exact ⟨x, hx, (hg' x α).mpr ⟨hx, Or.inl hxα⟩⟩

end Proof

/-- The first two conclusions of the countable-cover obstruction, with the
real-code surjection onto omega-one supplied as a represented graph. -/
theorem internalQuotientCardinalityObstruction_of_countableCover
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence realOrdinalCode : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals)
    (hCover : IsInternalCountableCover M omega reals sequence)
    (hCode : IsInternalSurjection M reals omegaOne realOrdinalCode) :
    (¬ ∃ injection, IsInternalInjection M omegaOne reals injection) ∧
      ∃ quotient graph, IsInternalSurjection M reals quotient graph ∧
        ¬ ∃ injection, IsInternalInjection M quotient reals injection := by
  have hNoInjection := halbeisen2012_proposition_4_12_specker M hZF hOmega hOmegaOne hReals hCover
  exact ⟨hNoInjection, omegaOne, realOrdinalCode, hCode, hNoInjection⟩

end Papers.DixmierSpectra260926319v2.Certificate
